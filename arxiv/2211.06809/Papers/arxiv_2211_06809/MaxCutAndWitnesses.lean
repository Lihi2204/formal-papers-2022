module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai,
"Stochastic optimization: Glauber dynamics versus stochastic cellular automata",
arXiv:2211.06809 (v1), https://arxiv.org/abs/2211.06809v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied. See
README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2211_06809.MixingTime
public import Papers.arxiv_2211_06809.ZeroTempLimit

/-!
# Max-Cut Ising Formulation, Joint Regime Witnesses, and Pinning-Threshold Sharpness

Ising Hamiltonian formulation of the Maximum Cut problem on simple graphs, explicit spectral
eigenvalue computations $\lambda_{\max}(-J)$ on the antiferromagnetic complete graphs $K_2$ and
$K_3$, a joint intended-domain non-vacuity witness satisfying the hypotheses of Theorems 2.1, 2.2,
and 2.3 simultaneously on $K_3$, and sharpness demonstrations of the pinning threshold
$q_x \ge \lambda_{\max}(-J) / 2$ below $1/2$ on antiferromagnetic $K_2$ and $K_3$, formalizing
Section 2 (`\label{sec:MT}`, line 291) and Section 3 (`\label{sec:sim}`, line 300) of
Fukushima-Kimura, Kamijima, Kawamura, and Sakai (`arXiv:2211.06809v1`).

## Main declarations

- **Max-Cut Ising formulation (`\label{sec:sim}`, line 300)**:
  `maxCutCouplingMatrix`, `simpleGraphCutSize`, `isingHamiltonian_maxCutCouplingMatrix`,
  `isIsingGroundState_maxCutCouplingMatrix_iff`.
- **Spectral eigenvalues & joint intended-domain witness on $K_3$**:
  `triangleAntiferroJ`, `isingNegCouplingMaxEig_triangleAntiferroJ`,
  `exists_joint_witness_triangle`, `joint_witness_triangle_bounds`.
- **Pinning-threshold sharpness on antiferromagnetic $K_2$ and $K_3$ (`\label{sec:MT}`, line 291)**:
  `dimerAntiferroJ`, `isingNegCouplingMaxEig_dimerAntiferroJ`,
  `antiferro_fin_two_oscillation_of_lt_half`,
  `tendsto_tvDistVec_isingSCAGibbsVec_dimerAntiferroJ_zero`,
  `tendsto_tvDistVec_isingSCAGibbsVec_triangleAntiferroJ_of_lt_half`.

## Source correspondence

In `ISCIE.tex`:
- Section 3 (`\label{sec:sim}`, Item 2, line 300): `maxCutCouplingMatrix`, `simpleGraphCutSize`,
  `isingHamiltonian_maxCutCouplingMatrix`, `isIsingGroundState_maxCutCouplingMatrix_iff`.
- Section 2 (`\label{sec:MT}`, Theorems `\ref{thm:mixing}`, `\ref{thm:emixing}`,
  `\ref{thm:SAforSCA}`, and the pinning-threshold discussion at lines 290–292):
  `triangleAntiferroJ`, `isingNegCouplingMaxEig_triangleAntiferroJ`,
  `exists_joint_witness_triangle`, `joint_witness_triangle_bounds`, `dimerAntiferroJ`,
  `isingNegCouplingMaxEig_dimerAntiferroJ`, `antiferro_fin_two_oscillation_of_lt_half`,
  `tendsto_tvDistVec_isingSCAGibbsVec_dimerAntiferroJ_zero`,
  `tendsto_tvDistVec_isingSCAGibbsVec_triangleAntiferroJ_of_lt_half`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2211_06809

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology InnerProductSpace

/-! ### 1. Section 3 Max-Cut Ising Hamiltonian equivalence -/

section MaxCut

/-- Coupling matrix $J_{x, y} = -\mathbf{1}_{\{x, y\} \in E(G)}$ encoding the Maximum Cut problem
on a simple graph $G$. -/
def maxCutCouplingMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun x y ↦ if G.Adj x y then (-1 : ℝ) else 0

/-- Definitional unfolding of `maxCutCouplingMatrix`. -/
theorem maxCutCouplingMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxCutCouplingMatrix G = Matrix.of fun x y ↦ if G.Adj x y then (-1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `maxCutCouplingMatrix`. -/
@[simp, grind =] theorem maxCutCouplingMatrix_apply {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) :
    maxCutCouplingMatrix G x y = if G.Adj x y then (-1 : ℝ) else 0 := rfl

/-- `maxCutCouplingMatrix G` is symmetric for every simple graph $G$. -/
theorem isSymm_maxCutCouplingMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (maxCutCouplingMatrix G).IsSymm := by
  ext x y; simp [G.adj_comm]

/-- `maxCutCouplingMatrix G` has zero diagonal for every simple graph $G$. -/
theorem diag_maxCutCouplingMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    maxCutCouplingMatrix G x x = 0 := by simp

/-- Number of edges of $G$ whose endpoints receive opposite spins under
$\sigma : V \to \mathrm{Bool}$. -/
noncomputable def simpleGraphCutSize {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Bool) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun x y ↦ σ x ≠ σ y, fun _ _ ↦ propext ne_comm⟩ e).card

/-- Definitional unfolding of `simpleGraphCutSize`. -/
theorem simpleGraphCutSize_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Bool) :
    simpleGraphCutSize G σ = by
      classical
      exact (G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun x y ↦ σ x ≠ σ y, fun _ _ ↦ propext ne_comm⟩ e).card := rfl

private lemma sum_adj_ite_one_eq_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ x : V, ∑ y : V, (if H.Adj x y then (1 : ℝ) else 0) = 2 * (H.edgeFinset.card : ℝ) := by
  have hdeg (x : V) : ∑ y : V, (if H.Adj x y then (1 : ℝ) else 0) = (H.degree x : ℝ) := by
    rw [SimpleGraph.degree, H.neighborFinset_eq_filter, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  simp_rw [hdeg, ← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

/-- Exact affine relation $H_{J_G, 0}(\sigma) = |E(G)| - 2 |\mathrm{cut}_G(\sigma)|$ between the
zero-field antiferromagnetic Ising Hamiltonian on `maxCutCouplingMatrix G` and the cut size. -/
theorem isingHamiltonian_maxCutCouplingMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) :
    isingHamiltonian (maxCutCouplingMatrix G) 0 σ =
      (G.edgeFinset.card : ℝ) - 2 * (simpleGraphCutSize G σ : ℝ) := by
  classical
  let Hcut : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ σ x ≠ σ y
      symm := ⟨fun _ _ ⟨hadj, hne⟩ ↦ ⟨(G.adj_comm _ _).mp hadj, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩ }
  have hedge : Hcut.edgeFinset = G.edgeFinset.filter
      fun e ↦ Sym2.lift ⟨fun x y ↦ σ x ≠ σ y, fun _ _ ↦ propext ne_comm⟩ e := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp [Hcut, SimpleGraph.mem_edgeFinset]
  have hcut_card : Hcut.edgeFinset.card = simpleGraphCutSize G σ := by
    rw [hedge, simpleGraphCutSize_def]
  have hpoint (x y : V) :
      maxCutCouplingMatrix G x y * isingSpin (σ x) * isingSpin (σ y) =
        -((if G.Adj x y then (1 : ℝ) else 0) - 2 * (if Hcut.Adj x y then (1 : ℝ) else 0)) := by
    by_cases hadj : G.Adj x y <;>
      rcases Bool.eq_false_or_eq_true (σ x) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (σ y) with h2 | h2 <;>
      simp [Hcut, hadj, h1, h2] <;> norm_num
  rw [isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  simp_rw [hpoint, Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_adj_ite_one_eq_two_mul_card_edgeFinset G,
    sum_adj_ite_one_eq_two_mul_card_edgeFinset Hcut, hcut_card]
  ring

/-- Ground states of `isingHamiltonian (maxCutCouplingMatrix G) 0` coincide with maximum cuts of
the simple graph $G$. -/
theorem isIsingGroundState_maxCutCouplingMatrix_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) :
    IsIsingGroundState (maxCutCouplingMatrix G) 0 σ ↔
      ∀ τ : V → Bool, simpleGraphCutSize G τ ≤ simpleGraphCutSize G σ := by
  rw [isIsingGroundState_iff]
  simp_rw [isingHamiltonian_maxCutCouplingMatrix]
  constructor
  · intro h τ
    have hle := h τ
    have hcast : (simpleGraphCutSize G τ : ℝ) ≤ (simpleGraphCutSize G σ : ℝ) := by linarith
    exact Nat.cast_le.mp hcast
  · intro h τ
    have hle : (simpleGraphCutSize G τ : ℝ) ≤ (simpleGraphCutSize G σ : ℝ) := Nat.cast_le.mpr (h τ)
    linarith

end MaxCut

/-! ### 2. Spectral eigenvalues on $K_3$ and joint intended-domain non-vacuity witness -/

section TriangleWitness

/-- Antiferromagnetic coupling matrix $J_{i, j} = -\mathbf{1}_{i \ne j}$ on the triangle graph
$K_3$ (`Fin 3`). -/
def triangleAntiferroJ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -1

/-- Definitional unfolding of `triangleAntiferroJ`. -/
theorem triangleAntiferroJ_def :
    triangleAntiferroJ = Matrix.of fun i j : Fin 3 ↦ if i = j then 0 else -1 := rfl

/-- Entrywise evaluation of `triangleAntiferroJ`. -/
@[simp, grind =] theorem triangleAntiferroJ_apply (i j : Fin 3) :
    triangleAntiferroJ i j = if i = j then 0 else -1 := rfl

/-- `triangleAntiferroJ` is symmetric. -/
theorem isSymm_triangleAntiferroJ : triangleAntiferroJ.IsSymm := by
  ext i j; simp [eq_comm]

/-- `triangleAntiferroJ` has zero diagonal. -/
theorem diag_triangleAntiferroJ (i : Fin 3) : triangleAntiferroJ i i = 0 := by simp

/-- The largest eigenvalue of `-triangleAntiferroJ` equals $2$ (attained on the constant vector
$(1, 1, 1)$, with remaining eigenvalues $-1, -1$). -/
theorem isingNegCouplingMaxEig_triangleAntiferroJ :
    isingNegCouplingMaxEig triangleAntiferroJ isSymm_triangleAntiferroJ = 2 := by
  apply le_antisymm
  · rw [isingNegCouplingMaxEig_def]
    split_ifs with hV
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      let hA := isHermitian_iff_isSymm.mpr isSymm_triangleAntiferroJ.neg
      let μ := hA.eigenvalues i
      let v : Fin 3 → ℝ := ⇑(hA.eigenvectorBasis i)
      have heig : (-triangleAntiferroJ) *ᵥ v = μ • v := hA.mulVec_eigenvectorBasis i
      have hc0 := congrFun heig 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.neg_apply,
        triangleAntiferroJ_apply, ↓reduceIte, neg_zero, zero_mul, Fin.reduceEq, neg_neg, one_mul,
        zero_add, Pi.smul_apply, smul_eq_mul] at hc0
      have hc1 := congrFun heig 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.neg_apply,
        triangleAntiferroJ_apply, Fin.reduceEq, neg_neg, one_mul, ↓reduceIte, neg_zero, zero_mul,
        add_zero, Pi.smul_apply, smul_eq_mul] at hc1
      have hc2 := congrFun heig 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.neg_apply,
        triangleAntiferroJ_apply, Fin.reduceEq, neg_neg, one_mul, ↓reduceIte, neg_zero, zero_mul,
        add_zero, Pi.smul_apply, smul_eq_mul] at hc2
      have hsum : (μ - 2) * (v 0 + v 1 + v 2) = 0 := by linear_combination -hc0 - hc1 - hc2
      rcases mul_eq_zero.mp hsum with hμ2 | hvsum
      · linarith
      · have hv0 : (μ + 1) * v 0 = 0 := by linear_combination -hc0 + hvsum
        have hv1 : (μ + 1) * v 1 = 0 := by linear_combination -hc1 + hvsum
        have hv2 : (μ + 1) * v 2 = 0 := by linear_combination -hc2 + hvsum
        by_cases hμ1 : μ + 1 = 0
        · linarith
        · have hz0 : v 0 = 0 := (mul_eq_zero.mp hv0).resolve_left hμ1
          have hz1 : v 1 = 0 := (mul_eq_zero.mp hv1).resolve_left hμ1
          have hz2 : v 2 = 0 := (mul_eq_zero.mp hv2).resolve_left hμ1
          have hnorm := hA.eigenvectorBasis.orthonormal.1 i
          have hsq : ∑ x : Fin 3, v x ^ 2 = 1 := by
            have hn1 : ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis i⟫_ℝ = 1 := by
              rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hn1
            simpa [sq, v] using hn1
          rw [Fin.sum_univ_three, hz0, hz1, hz2] at hsq
          norm_num at hsq
    · exact False.elim (hV inferInstance)
  · have hray := sum_neg_coupling_mul_le triangleAntiferroJ isSymm_triangleAntiferroJ (fun _ ↦ 1)
    simp [Fin.sum_univ_three] at hray
    linarith

private lemma tanh_one_div_sixteen_pos : 0 < Real.tanh (1 / 16 : ℝ) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsinh : 0 < Real.sinh (1 / 16 : ℝ) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (show -(1 / 16 : ℝ) < 1 / 16 by norm_num)]
  exact div_pos hsinh (Real.cosh_pos _)

private lemma tanh_one_div_sixteen_lt_one_third : Real.tanh (1 / 16 : ℝ) < 1 / 3 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp_neg : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have hexp_pos : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
    have hmul : (7 / 8 : ℝ) * Real.exp (1 / 8 : ℝ) ≤ 1 := by
      calc (7 / 8 : ℝ) * Real.exp (1 / 8 : ℝ)
          ≤ Real.exp (-(1 / 8 : ℝ)) * Real.exp (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_neg (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hsq : Real.exp (1 / 16 : ℝ) * Real.exp (1 / 16 : ℝ) = Real.exp (1 / 8 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hinv : Real.exp (-(1 / 16 : ℝ)) * Real.exp (1 / 16 : ℝ) = 1 := by
    rw [← Real.exp_add]; simp
  have hden : 0 < (Real.exp (1 / 16 : ℝ) + Real.exp (-(1 / 16 : ℝ))) / 2 := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith [Real.exp_pos (1 / 16 : ℝ), Real.exp_pos (-(1 / 16 : ℝ))]

private lemma joint_witness_triangle_props :
    triangleAntiferroJ ≠ 0 ∧
    (0 : ℝ) ≤ 1 / 8 ∧
    (∀ _x : Fin 3, (0 : ℝ) ≤ 1) ∧
    (1 / 2 : ℝ) ∈ Set.Ioc 0 1 ∧
    (∀ x : Fin 3, triangleAntiferroJ x x = 0) ∧
    (∀ x : Fin 3, isingNegCouplingMaxEig triangleAntiferroJ isSymm_triangleAntiferroJ / 2 ≤
      (fun _ : Fin 3 ↦ (1 : ℝ)) x) ∧
    0 < Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin 3 ↦ Real.tanh ((1 / 8 : ℝ) * 1 / 2) +
        ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ x y| / 2)) ∧
    Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin 3 ↦ Real.tanh ((1 / 8 : ℝ) * 1 / 2) +
        ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ x y| / 2)) < 1 ∧
    0 < (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin 3 ↦ ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ x y| / 2)) ∧
    (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin 3 ↦
        ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ x y| / 2)) < 1 := by
  refine ⟨?_, by norm_num, fun _ ↦ zero_le_one, ⟨by norm_num, by norm_num⟩,
    diag_triangleAntiferroJ, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp at h01
  · intro _
    rw [isingNegCouplingMaxEig_triangleAntiferroJ]
    norm_num
  · have h0 : 0 < Real.tanh ((1 / 8 : ℝ) * 1 / 2) +
        ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ 0 y| / 2) := by
      simp only [Fin.sum_univ_three, triangleAntiferroJ_apply, ↓reduceIte, abs_zero, mul_zero,
        zero_div, Real.tanh_zero, zero_add, Fin.reduceEq, abs_neg, abs_one, mul_one]
      have harg : (1 / 8 : ℝ) / 2 = 1 / 16 := by norm_num
      rw [harg]
      linarith [tanh_one_div_sixteen_pos]
    exact h0.trans_le (Finset.le_sup'
      (f := fun x : Fin 3 ↦ Real.tanh ((1 / 8 : ℝ) * 1 / 2) +
        ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ x y| / 2))
      (Finset.mem_univ (0 : Fin 3)))
  · refine (Finset.sup'_lt_iff _).mpr fun x _ ↦ ?_
    suffices Real.tanh (1 / 16 : ℝ) + 2 * Real.tanh (1 / 16 : ℝ) < 1 by
      fin_cases x <;> simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, triangleAntiferroJ_apply, ↓reduceIte, abs_zero, mul_zero, zero_div,
        Real.tanh_zero, zero_add, Fin.reduceEq, abs_neg, abs_one, mul_one,
        show (1 / 8 : ℝ) / 2 = 1 / 16 by norm_num] <;> linarith
    linarith [tanh_one_div_sixteen_lt_one_third]
  · have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun x : Fin 3 ↦ ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ x y| / 2)) := by
      have h0 : 0 ≤ ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ 0 y| / 2) := by
        simp only [Fin.sum_univ_three, triangleAntiferroJ_apply, ↓reduceIte, abs_zero, mul_zero,
          zero_div, Real.tanh_zero, zero_add, Fin.reduceEq, abs_neg, abs_one, mul_one]
        have harg : (1 / 8 : ℝ) / 2 = 1 / 16 := by norm_num
        rw [harg]
        linarith [tanh_one_div_sixteen_pos]
      exact h0.trans (Finset.le_sup'
        (f := fun x : Fin 3 ↦ ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ x y| / 2))
        (Finset.mem_univ (0 : Fin 3)))
    linarith
  · have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun x : Fin 3 ↦ ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ x y| / 2)) <
        2 / 3 := by
      refine (Finset.sup'_lt_iff _).mpr fun x _ ↦ ?_
      suffices 2 * Real.tanh (1 / 16 : ℝ) < 2 / 3 by
        fin_cases x <;> simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, triangleAntiferroJ_apply, ↓reduceIte, abs_zero, mul_zero, zero_div,
          Real.tanh_zero, zero_add, Fin.reduceEq, abs_neg, abs_one, mul_one,
          show (1 / 8 : ℝ) / 2 = 1 / 16 by norm_num] <;> linarith
      linarith [tanh_one_div_sixteen_lt_one_third]
    linarith

/-- Joint intended-domain non-vacuity witness on `Fin 3` ($K_3$): with
$J = \text{triangleAntiferroJ} \ne 0$, $h = 0$, $q \equiv 1$, $\beta = 1/8$, and
$\varepsilon = 1/2$, the hypotheses of Theorem 2.1 ($0 < r_{\mathrm{SCA}} < 1$), Theorem 2.2
($0 < r_\varepsilon < 1$), and Theorem 2.3 ($q_x \ge \lambda_{\max}(-J)/2$) hold simultaneously. -/
theorem exists_joint_witness_triangle :
    ∃ (J : Matrix (Fin 3) (Fin 3) ℝ) (hJ : J.IsSymm) (h q : Fin 3 → ℝ) (β ε : ℝ),
      J ≠ 0 ∧ h = 0 ∧ 0 ≤ β ∧ (∀ x, 0 ≤ q x) ∧ ε ∈ Set.Ioc 0 1 ∧
      (∀ x, J x x = 0) ∧
      (∀ x, isingNegCouplingMaxEig J hJ / 2 ≤ q x) ∧
      0 < Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ Real.tanh (β * q x / 2) + ∑ y : Fin 3, Real.tanh (β * |J x y| / 2)) ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ Real.tanh (β * q x / 2) + ∑ y : Fin 3, Real.tanh (β * |J x y| / 2)) < 1 ∧
      0 < (1 - ε) + ε * Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ ∑ y : Fin 3, Real.tanh (β * |J x y| / 2)) ∧
      (1 - ε) + ε * Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ ∑ y : Fin 3, Real.tanh (β * |J x y| / 2)) < 1 :=
  ⟨triangleAntiferroJ, isSymm_triangleAntiferroJ, 0, fun _ ↦ 1, 1 / 8, 1 / 2,
    joint_witness_triangle_props.1, rfl, joint_witness_triangle_props.2⟩

/-- Simultaneous instantiation of Theorems 2.1, 2.2, and 2.3 on antiferromagnetic $K_3$ with
$h = 0$, $q \equiv 1$, $\beta = 1/8$, and $\varepsilon = 1/2$. -/
theorem joint_witness_triangle_bounds {δ : ℝ} (hδ0 : 0 < δ) :
    ((isingSCAMatrix (1 / 8) triangleAntiferroJ 0 (fun _ ↦ 1)).mixingTime
        (isingSCAGibbsVec (1 / 8) triangleAntiferroJ 0 (fun _ ↦ 1)) δ ≤
      Nat.ceil ((Real.log 3 - Real.log δ) /
        Real.log (1 / Finset.univ.sup' Finset.univ_nonempty
          (fun x : Fin 3 ↦ Real.tanh ((1 / 8 : ℝ) * 1 / 2) +
            ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ x y| / 2))))) ∧
    ((isingEpsSCAMatrix (1 / 8) (1 / 2) triangleAntiferroJ 0).mixingTime
        (isingEpsSCAStationaryVec (1 / 8) (1 / 2) triangleAntiferroJ 0) δ ≤
      Nat.ceil ((Real.log 3 - Real.log δ) /
        Real.log (1 / ((1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
          (fun x : Fin 3 ↦
            ∑ y : Fin 3, Real.tanh ((1 / 8 : ℝ) * |triangleAntiferroJ x y| / 2)))))) ∧
    Tendsto (fun β : ℝ ↦
        tvDistVec (isingSCAGibbsVec β triangleAntiferroJ 0 (fun _ ↦ 1))
          (isingGroundUniformVec triangleAntiferroJ 0)) atTop (nhds 0) := by
  obtain ⟨_, hβ, hq, hε, hdiag, hpin, hr0, hr1, he0, he1⟩ := joint_witness_triangle_props
  have hcard3 : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  refine ⟨?_, ?_, ?_⟩
  · have hmix := mixingTime_isingSCAMatrix_le (0 : Fin 3 → ℝ) (fun _ ↦ (1 : ℝ)) hβ hq
      isSymm_triangleAntiferroJ hr0 hr1 hδ0
    rwa [hcard3] at hmix
  · have hemix := mixingTime_isingEpsSCAMatrix_le (0 : Fin 3 → ℝ) hβ hε
      isSymm_triangleAntiferroJ he0 he1 hδ0
    rwa [hcard3] at hemix
  · exact tendsto_tvDistVec_isingSCAGibbsVec_atTop 0 isSymm_triangleAntiferroJ hdiag hpin

end TriangleWitness

/-! ### 3. Pinning-threshold sharpness on antiferromagnetic $K_2$ and $K_3$ -/

section PinningSharpness

/-- Antiferromagnetic coupling matrix $J_{i, j} = -\mathbf{1}_{i \ne j}$ on the dimer graph $K_2$
(`Fin 2`). -/
def dimerAntiferroJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -1

/-- Definitional unfolding of `dimerAntiferroJ`. -/
theorem dimerAntiferroJ_def :
    dimerAntiferroJ = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else -1 := rfl

/-- Entrywise evaluation of `dimerAntiferroJ`. -/
@[simp, grind =] theorem dimerAntiferroJ_apply (i j : Fin 2) :
    dimerAntiferroJ i j = if i = j then 0 else -1 := rfl

/-- `dimerAntiferroJ` is symmetric. -/
theorem isSymm_dimerAntiferroJ : dimerAntiferroJ.IsSymm := by
  ext i j; simp [eq_comm]

/-- `dimerAntiferroJ` has zero diagonal. -/
theorem diag_dimerAntiferroJ (i : Fin 2) : dimerAntiferroJ i i = 0 := by simp

/-- The largest eigenvalue of `-dimerAntiferroJ` equals $1$, so the spectral pinning threshold is
$\lambda_{\max}(-J) / 2 = 1 / 2$. -/
theorem isingNegCouplingMaxEig_dimerAntiferroJ :
    isingNegCouplingMaxEig dimerAntiferroJ isSymm_dimerAntiferroJ = 1 := by
  apply le_antisymm
  · rw [isingNegCouplingMaxEig_def]
    split_ifs with hV
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      let hA := isHermitian_iff_isSymm.mpr isSymm_dimerAntiferroJ.neg
      let μ := hA.eigenvalues i
      let v : Fin 2 → ℝ := ⇑(hA.eigenvectorBasis i)
      have heig : (-dimerAntiferroJ) *ᵥ v = μ • v := hA.mulVec_eigenvectorBasis i
      have h0 : v 1 = μ * v 0 := by
        have hc := congrFun heig 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc
      have h1 : v 0 = μ * v 1 := by
        have hc := congrFun heig 1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc
      have hv0 : (μ ^ 2 - 1) * v 0 = 0 := by linear_combination -(μ * h0 + h1)
      have hv1 : (μ ^ 2 - 1) * v 1 = 0 := by linear_combination -(h0 + μ * h1)
      by_cases hμ : μ ^ 2 - 1 = 0
      · nlinarith
      · have hz0 : v 0 = 0 := (mul_eq_zero.mp hv0).resolve_left hμ
        have hz1 : v 1 = 0 := (mul_eq_zero.mp hv1).resolve_left hμ
        have hnorm := hA.eigenvectorBasis.orthonormal.1 i
        have hsq : ∑ x : Fin 2, v x ^ 2 = 1 := by
          have hn1 : ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis i⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hn1
          simpa [sq, v] using hn1
        rw [Fin.sum_univ_two, hz0, hz1] at hsq
        norm_num at hsq
    · exact False.elim (hV inferInstance)
  · have hray := sum_neg_coupling_mul_le dimerAntiferroJ isSymm_dimerAntiferroJ (fun _ ↦ 1)
    simp [Fin.sum_univ_two] at hray
    linarith

private def finTwoBoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun σ := (σ 0, σ 1)
  invFun p := ![p.1, p.2]
  left_inv σ := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma sum_fin_two_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ σ : Fin 2 → Bool, f σ =
      f (fun _ ↦ true) + f (fun _ ↦ false) +
        f (fun i ↦ decide (i = 0)) + f (fun i ↦ decide (i = 1)) := by
  rw [← finTwoBoolEquiv.symm.sum_comp f, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  have e1 : finTwoBoolEquiv.symm (true, true) = fun _ ↦ true := by
    ext i; fin_cases i <;> rfl
  have e2 : finTwoBoolEquiv.symm (true, false) = fun i ↦ decide (i = 0) := by
    ext i; fin_cases i <;> rfl
  have e3 : finTwoBoolEquiv.symm (false, true) = fun i ↦ decide (i = 1) := by
    ext i; fin_cases i <;> rfl
  have e4 : finTwoBoolEquiv.symm (false, false) = fun _ ↦ false := by
    ext i; fin_cases i <;> rfl
  rw [e1, e2, e3, e4]
  ring

private lemma isingHamiltonian_dimerAntiferroJ (σ : Fin 2 → Bool) :
    isingHamiltonian dimerAntiferroJ 0 σ = isingSpin (σ 0) * isingSpin (σ 1) := by
  rw [isingHamiltonian_def]
  simp [Fin.sum_univ_two]
  ring

private lemma isingMinEnergy_dimerAntiferroJ : isingMinEnergy dimerAntiferroJ 0 = -1 := by
  apply le_antisymm
  · exact (isingMinEnergy_le dimerAntiferroJ 0 (fun i ↦ decide (i = 0))).trans_eq (by
      simp [isingHamiltonian_dimerAntiferroJ])
  · rw [isingMinEnergy_def]
    refine Finset.le_inf' _ _ fun σ _ ↦ ?_
    rw [isingHamiltonian_dimerAntiferroJ]
    cases σ 0 <;> cases σ 1 <;> norm_num

private lemma isingGroundUniformVec_dimerAntiferroJ (σ : Fin 2 → Bool) :
    isingGroundUniformVec dimerAntiferroJ 0 σ = if σ 0 ≠ σ 1 then 1 / 2 else 0 := by
  have hcard : (isingGroundStateFinset dimerAntiferroJ 0).card = 2 := by
    have hsum : (∑ τ : Fin 2 → Bool,
        if τ ∈ isingGroundStateFinset dimerAntiferroJ 0 then (1 : ℝ) else 0) = 2 := by
      rw [sum_fin_two_bool]
      simp [isingGroundStateFinset_def, isingHamiltonian_dimerAntiferroJ,
        isingMinEnergy_dimerAntiferroJ]
      norm_num
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact Nat.cast_injective (by simpa using hsum)
  rw [isingGroundUniformVec_apply, hcard]
  by_cases hne : σ 0 ≠ σ 1
  · have hmem : σ ∈ isingGroundStateFinset dimerAntiferroJ 0 := by
      rw [isingGroundStateFinset_def, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [isingHamiltonian_dimerAntiferroJ, isingMinEnergy_dimerAntiferroJ]
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp_all
    simp [hmem, hne]
  · have hnot : σ ∉ isingGroundStateFinset dimerAntiferroJ 0 := by
      rw [isingGroundStateFinset_def, Finset.mem_filter]
      rintro ⟨_, heq⟩
      rw [isingHamiltonian_dimerAntiferroJ, isingMinEnergy_dimerAntiferroJ] at heq
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp_all <;> norm_num at heq
    simp [hnot, hne]

private lemma tendsto_inv_one_add_exp_mul_atTop {c : ℝ} (hc : c < 0) :
    Tendsto (fun β : ℝ ↦ (1 + Real.exp (β * c))⁻¹) atTop (nhds 1) := by
  have hatBot : Tendsto (fun β : ℝ ↦ β * c) atTop atBot :=
    Filter.Tendsto.atTop_mul_const_of_neg hc tendsto_id
  have hexp : Tendsto (fun β : ℝ ↦ Real.exp (β * c)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hatBot
  simpa using (tendsto_const_nhds.add hexp).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)

private lemma exp_neg_div_two_mul_cosh (u : ℝ) :
    Real.exp (-u) / (2 * Real.cosh u) = (1 + Real.exp (2 * u))⁻¹ := by
  rw [Real.cosh_eq, inv_eq_one_div,
    div_eq_div_iff (mul_ne_zero two_ne_zero (by positivity)) (by positivity)]
  have he1 : Real.exp (-u) * Real.exp (2 * u) = Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

/-- **Pinning-threshold period-2 oscillation on antiferromagnetic $K_2$ (`\label{sec:MT}`,
line 291)**: whenever $q_0 < 1/2 = \lambda_{\max}(-J)/2$, as $\beta \to +\infty$ the pinned SCA
chain `isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀)` flips deterministically between $(+1, +1)$
and $(-1, -1)$ on every step, so its two-step transition probability from $(+1, +1)$ back to
$(+1, +1)$ converges to $1$. -/
theorem antiferro_fin_two_oscillation_of_lt_half {q₀ : ℝ} (hq₀_lt : q₀ < 1 / 2) :
    Tendsto (fun β : ℝ ↦ isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀)
        (fun _ ↦ true) (fun _ ↦ false)) atTop (nhds 1) ∧
    Tendsto (fun β : ℝ ↦ isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀)
        (fun _ ↦ false) (fun _ ↦ true)) atTop (nhds 1) ∧
    Tendsto (fun β : ℝ ↦ (isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀) ^ 2)
        (fun _ ↦ true) (fun _ ↦ true)) atTop (nhds 1) := by
  have hq1 : q₀ - 1 < 0 := by linarith
  have h12 : Tendsto (fun β : ℝ ↦ isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀)
      (fun _ ↦ true) (fun _ ↦ false)) atTop (nhds 1) := by
    have heq (β : ℝ) : isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀)
        (fun _ ↦ true) (fun _ ↦ false) =
        (1 + Real.exp (β * (q₀ - 1)))⁻¹ * (1 + Real.exp (β * (q₀ - 1)))⁻¹ := by
      rw [isingSCAMatrix_apply, Fin.prod_univ_two]
      have hloc (x : Fin 2) :
          isingSCALocalProb β dimerAntiferroJ 0 q₀ (fun _ ↦ true) x false =
            (1 + Real.exp (β * (q₀ - 1)))⁻¹ := by
        have hcav : isingCavityField dimerAntiferroJ 0 (fun _ ↦ true) x = -1 := by
          fin_cases x <;> simp [isingCavityField_def, Fin.sum_univ_two]
        rw [isingSCALocalProb_def, hcav, isingSpin_true, isingSpin_false,
          show (β / 2) * (-1 + q₀ * 1) * -1 = -((β / 2) * (-1 + q₀ * 1)) by ring,
          exp_neg_div_two_mul_cosh]
        congr 3; ring
      rw [hloc 0, hloc 1]
    simp_rw [heq]
    simpa using (tendsto_inv_one_add_exp_mul_atTop hq1).mul (tendsto_inv_one_add_exp_mul_atTop hq1)
  have h21 : Tendsto (fun β : ℝ ↦ isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀)
      (fun _ ↦ false) (fun _ ↦ true)) atTop (nhds 1) := by
    have heq (β : ℝ) : isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀)
        (fun _ ↦ false) (fun _ ↦ true) =
        (1 + Real.exp (β * (q₀ - 1)))⁻¹ * (1 + Real.exp (β * (q₀ - 1)))⁻¹ := by
      rw [isingSCAMatrix_apply, Fin.prod_univ_two]
      have hloc (x : Fin 2) :
          isingSCALocalProb β dimerAntiferroJ 0 q₀ (fun _ ↦ false) x true =
            (1 + Real.exp (β * (q₀ - 1)))⁻¹ := by
        have hcav : isingCavityField dimerAntiferroJ 0 (fun _ ↦ false) x = 1 := by
          fin_cases x <;> simp [isingCavityField_def, Fin.sum_univ_two]
        rw [isingSCALocalProb_def, hcav, isingSpin_true, isingSpin_false,
          show (β / 2) * (1 + q₀ * -1) * 1 = -(-((β / 2) * (1 + q₀ * -1))) by ring,
          ← Real.cosh_neg ((β / 2) * (1 + q₀ * -1)),
          exp_neg_div_two_mul_cosh]
        congr 3; ring
      rw [hloc 0, hloc 1]
    simp_rw [heq]
    simpa using (tendsto_inv_one_add_exp_mul_atTop hq1).mul (tendsto_inv_one_add_exp_mul_atTop hq1)
  refine ⟨h12, h21, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h12.mul h21) tendsto_const_nhds
    (fun β ↦ ?_) (fun β ↦ ?_)
  · rw [sq, Matrix.mul_apply]
    exact Finset.single_le_sum
      (f := fun τ : Fin 2 → Bool ↦
        isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀) (fun _ ↦ true) τ *
          isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀) τ (fun _ ↦ true))
      (fun τ _ ↦ mul_nonneg (isingSCAMatrix_nonneg _ _ _ _ _ _)
        (isingSCAMatrix_nonneg _ _ _ _ _ _))
      (Finset.mem_univ (fun _ : Fin 2 ↦ false))
  · have hst := (isStochasticMatrix_isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀)).pow 2
    have hrow := hst.2 (fun _ : Fin 2 ↦ true)
    rw [← hrow]
    exact Finset.single_le_sum
      (f := fun τ : Fin 2 → Bool ↦
        (isingSCAMatrix β dimerAntiferroJ 0 (fun _ ↦ q₀) ^ 2) (fun _ ↦ true) τ)
      (fun τ _ ↦ hst.1 _ _)
      (Finset.mem_univ (fun _ : Fin 2 ↦ true))

/-- At zero pinning $q = 0 < \lambda_{\max}(-J)/2 = 1/2$ on antiferromagnetic $K_2$, the stationary
SCA Gibbs distribution `isingSCAGibbsVec β dimerAntiferroJ 0 0` is uniform over all $4$ states for
every $\beta$, so its total-variation distance to `isingGroundUniformVec dimerAntiferroJ 0` equals
$1 / 2$ identically and does not converge to $0$. -/
theorem tendsto_tvDistVec_isingSCAGibbsVec_dimerAntiferroJ_zero :
    Tendsto (fun β : ℝ ↦ tvDistVec (isingSCAGibbsVec β dimerAntiferroJ 0 0)
      (isingGroundUniformVec dimerAntiferroJ 0)) atTop (nhds (1 / 2)) := by
  have hconst (β : ℝ) :
      tvDistVec (isingSCAGibbsVec β dimerAntiferroJ 0 0)
        (isingGroundUniformVec dimerAntiferroJ 0) = 1 / 2 := by
    have hw (σ : Fin 2 → Bool) :
        isingSCABoltzmannWeight β dimerAntiferroJ 0 0 σ =
          Real.exp β + 2 + Real.exp (-β) := by
      rw [isingSCABoltzmannWeight_def, sum_fin_two_bool]
      simp only [isingSCAPairEnergy_def, Fin.sum_univ_two, dimerAntiferroJ_apply, ↓reduceIte,
        zero_mul, Pi.zero_apply, add_zero, zero_add, Fin.reduceEq, isingSpin_true,
        isingSpin_false, decide_true, decide_false]
      cases σ 0 <;> cases σ 1 <;> simp <;> ring_nf
    have hZ : isingSCAPartition β dimerAntiferroJ 0 0 =
        4 * (Real.exp β + 2 + Real.exp (-β)) := by
      rw [isingSCAPartition_def, sum_fin_two_bool, hw, hw, hw, hw]; ring
    have hg (σ : Fin 2 → Bool) : isingSCAGibbsVec β dimerAntiferroJ 0 0 σ = 1 / 4 := by
      rw [isingSCAGibbsVec_def, hw, hZ]
      have hpos : Real.exp β + 2 + Real.exp (-β) ≠ 0 := by positivity
      field_simp [hpos]
    rw [tvDistVec_apply, sum_fin_two_bool]
    simp only [hg, isingGroundUniformVec_dimerAntiferroJ, ne_eq, not_true_eq_false, ↓reduceIte]
    norm_num
  simp_rw [hconst]
  exact tendsto_const_nhds

private def finThreeBoolEquiv : (Fin 3 → Bool) ≃ Bool × (Fin 2 → Bool) where
  toFun σ := (σ 0, fun i ↦ σ i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv σ := by ext i; fin_cases i <;> rfl
  right_inv p := Prod.ext rfl (by ext i; fin_cases i <;> rfl)

private lemma sum_fin_three_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ σ : Fin 3 → Bool, f σ =
      f (fun _ ↦ true) + f (fun _ ↦ false) +
      f ![true, true, false] + f ![true, false, true] + f ![false, true, true] +
      f ![true, false, false] + f ![false, true, false] + f ![false, false, true] := by
  rw [← finThreeBoolEquiv.symm.sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [sum_fin_two_bool]
  have c1 : finThreeBoolEquiv.symm (true, fun _ ↦ true) = fun _ ↦ true := by
    ext i; fin_cases i <;> rfl
  have c2 : finThreeBoolEquiv.symm (true, fun _ ↦ false) = ![true, false, false] := by
    ext i; fin_cases i <;> rfl
  have c3 : finThreeBoolEquiv.symm (true, fun i ↦ decide (i = 0)) = ![true, true, false] := by
    ext i; fin_cases i <;> rfl
  have c4 : finThreeBoolEquiv.symm (true, fun i ↦ decide (i = 1)) = ![true, false, true] := by
    ext i; fin_cases i <;> rfl
  have c5 : finThreeBoolEquiv.symm (false, fun _ ↦ true) = ![false, true, true] := by
    ext i; fin_cases i <;> rfl
  have c6 : finThreeBoolEquiv.symm (false, fun _ ↦ false) = fun _ ↦ false := by
    ext i; fin_cases i <;> rfl
  have c7 : finThreeBoolEquiv.symm (false, fun i ↦ decide (i = 0)) = ![false, true, false] := by
    ext i; fin_cases i <;> rfl
  have c8 : finThreeBoolEquiv.symm (false, fun i ↦ decide (i = 1)) = ![false, false, true] := by
    ext i; fin_cases i <;> rfl
  rw [c1, c2, c3, c4, c5, c6, c7, c8]
  ring

private lemma tendsto_sum_fin_three_bool {f : (Fin 3 → Bool) → ℝ → ℝ} {g : (Fin 3 → Bool) → ℝ}
    (hf : ∀ σ, Tendsto (f σ) atTop (nhds (g σ))) :
    Tendsto (fun β ↦ ∑ σ : Fin 3 → Bool, f σ β) atTop (nhds (∑ σ : Fin 3 → Bool, g σ)) := by
  simp only [sum_fin_three_bool]
  exact (((((((hf _).add (hf _)).add (hf _)).add (hf _)).add (hf _)).add (hf _)).add
    (hf _)).add (hf _)

private lemma isingHamiltonian_triangleAntiferroJ (σ : Fin 3 → Bool) :
    isingHamiltonian triangleAntiferroJ 0 σ =
      isingSpin (σ 0) * isingSpin (σ 1) + isingSpin (σ 0) * isingSpin (σ 2) +
        isingSpin (σ 1) * isingSpin (σ 2) := by
  rw [isingHamiltonian_def]
  simp [Fin.sum_univ_three]
  ring

private lemma isingMinEnergy_triangleAntiferroJ : isingMinEnergy triangleAntiferroJ 0 = -1 := by
  apply le_antisymm
  · exact (isingMinEnergy_le triangleAntiferroJ 0 ![true, true, false]).trans_eq (by
      simp [isingHamiltonian_triangleAntiferroJ])
  · rw [isingMinEnergy_def]
    refine Finset.le_inf' _ _ fun σ _ ↦ ?_
    rw [isingHamiltonian_triangleAntiferroJ]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> norm_num

private lemma isingGroundUniformVec_triangleAntiferroJ (σ : Fin 3 → Bool) :
    isingGroundUniformVec triangleAntiferroJ 0 σ =
      if σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false) then 0 else 1 / 6 := by
  have hcard : (isingGroundStateFinset triangleAntiferroJ 0).card = 6 := by
    have hsum : (∑ τ : Fin 3 → Bool,
        if τ ∈ isingGroundStateFinset triangleAntiferroJ 0 then (1 : ℝ) else 0) = 6 := by
      rw [sum_fin_three_bool]
      simp [isingGroundStateFinset_def, isingHamiltonian_triangleAntiferroJ,
        isingMinEnergy_triangleAntiferroJ]
      norm_num
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact Nat.cast_injective (by simpa using hsum)
  rw [isingGroundUniformVec_apply, hcard]
  by_cases hmono : σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false)
  · have hnot : σ ∉ isingGroundStateFinset triangleAntiferroJ 0 := by
      rw [isingGroundStateFinset_def, Finset.mem_filter]
      rintro ⟨_, heq⟩
      rcases hmono with rfl | rfl <;>
        · simp [isingHamiltonian_triangleAntiferroJ, isingMinEnergy_triangleAntiferroJ] at heq
          norm_num at heq
    simp [hnot, hmono]
  · have hmem : σ ∈ isingGroundStateFinset triangleAntiferroJ 0 := by
      rw [isingGroundStateFinset_def, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [isingHamiltonian_triangleAntiferroJ, isingMinEnergy_triangleAntiferroJ]
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2
      · exfalso; apply hmono; right; ext i; fin_cases i <;> simp [h0, h1, h2]
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · exfalso; apply hmono; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    simp [hmem, hmono]

private lemma isingSCAPairEnergy_triangleAntiferroJ_eq (q₀ : ℝ) (σ τ : Fin 3 → Bool) :
    isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀) σ τ =
      (1 / 2 : ℝ) * (isingSpin (σ 0) * isingSpin (τ 1) + isingSpin (σ 0) * isingSpin (τ 2) +
        isingSpin (σ 1) * isingSpin (τ 0) + isingSpin (σ 1) * isingSpin (τ 2) +
        isingSpin (σ 2) * isingSpin (τ 0) + isingSpin (σ 2) * isingSpin (τ 1)) +
      (q₀ / 2) * ((1 - isingSpin (σ 0) * isingSpin (τ 0)) +
        (1 - isingSpin (σ 1) * isingSpin (τ 1)) +
        (1 - isingSpin (σ 2) * isingSpin (τ 2))) := by
  rw [isingSCAPairEnergy_def]
  simp [Fin.sum_univ_three]
  ring

private lemma isingSCAPairEnergy_triangleAntiferroJ_bool_gt {q₀ : ℝ}
    (hq₀_lt : q₀ < 1 / 2) (a0 a1 a2 b0 b1 b2 : Bool)
    (hne1 : ¬ (a0 = true ∧ a1 = true ∧ a2 = true ∧ b0 = false ∧ b1 = false ∧ b2 = false))
    (hne2 : ¬ (a0 = false ∧ a1 = false ∧ a2 = false ∧ b0 = true ∧ b1 = true ∧ b2 = true)) :
    -3 + 3 * q₀ <
      (1 / 2 : ℝ) * (isingSpin a0 * isingSpin b1 + isingSpin a0 * isingSpin b2 +
        isingSpin a1 * isingSpin b0 + isingSpin a1 * isingSpin b2 +
        isingSpin a2 * isingSpin b0 + isingSpin a2 * isingSpin b1) +
      (q₀ / 2) * ((1 - isingSpin a0 * isingSpin b0) +
        (1 - isingSpin a1 * isingSpin b1) +
        (1 - isingSpin a2 * isingSpin b2)) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2
  all_goals
    first
    | exact absurd ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hne1
    | exact absurd ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hne2
    | (simp only [isingSpin_true, isingSpin_false]; linarith)

private lemma isingSCAPairEnergy_triangleAntiferroJ_gt {q₀ : ℝ}
    (hq₀_lt : q₀ < 1 / 2) (σ τ : Fin 3 → Bool)
    (hne1 : ¬ (σ = (fun _ ↦ true) ∧ τ = (fun _ ↦ false)))
    (hne2 : ¬ (σ = (fun _ ↦ false) ∧ τ = (fun _ ↦ true))) :
    -3 + 3 * q₀ < isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀) σ τ := by
  rw [isingSCAPairEnergy_triangleAntiferroJ_eq]
  refine isingSCAPairEnergy_triangleAntiferroJ_bool_gt hq₀_lt
    (σ 0) (σ 1) (σ 2) (τ 0) (τ 1) (τ 2) ?_ ?_
  · rintro ⟨h0, h1, h2, g0, g1, g2⟩
    exact hne1 ⟨funext fun i ↦ by fin_cases i <;> assumption,
      funext fun i ↦ by fin_cases i <;> assumption⟩
  · rintro ⟨h0, h1, h2, g0, g1, g2⟩
    exact hne2 ⟨funext fun i ↦ by fin_cases i <;> assumption,
      funext fun i ↦ by fin_cases i <;> assumption⟩

/-- **Pinning-threshold sharpness on antiferromagnetic $K_3$**: for every $q_0 < 1/2 < 1 =
\lambda_{\max}(-J)/2$, as $\beta \to +\infty$ the reversible SCA Gibbs distribution concentrates
mass $1/2$ on each of the two non-ground monochromatic states $(+1, +1, +1)$ and $(-1, -1, -1)$,
driving the total-variation distance to `isingGroundUniformVec` to $1$. -/
theorem tendsto_tvDistVec_isingSCAGibbsVec_triangleAntiferroJ_of_lt_half {q₀ : ℝ}
    (hq₀_lt : q₀ < 1 / 2) :
    Tendsto (fun β : ℝ ↦ tvDistVec (isingSCAGibbsVec β triangleAntiferroJ 0 (fun _ ↦ q₀))
      (isingGroundUniformVec triangleAntiferroJ 0)) atTop (nhds 1) := by
  let E_bad := -3 + 3 * q₀
  have hE1 : isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀)
      (fun _ ↦ true) (fun _ ↦ false) = E_bad := by
    rw [isingSCAPairEnergy_triangleAntiferroJ_eq]; simp [E_bad]; ring
  have hE2 : isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀)
      (fun _ ↦ false) (fun _ ↦ true) = E_bad := by
    rw [isingSCAPairEnergy_triangleAntiferroJ_eq]; simp [E_bad]; ring
  have hexp_lim (σ τ : Fin 3 → Bool) :
      Tendsto (fun β : ℝ ↦ Real.exp (-β *
        (isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀) σ τ - E_bad)))
        atTop (nhds (if (σ = (fun _ ↦ true) ∧ τ = (fun _ ↦ false)) ∨
          (σ = (fun _ ↦ false) ∧ τ = (fun _ ↦ true)) then (1 : ℝ) else 0)) := by
    by_cases hpair : (σ = (fun _ ↦ true) ∧ τ = (fun _ ↦ false)) ∨
        (σ = (fun _ ↦ false) ∧ τ = (fun _ ↦ true))
    · simp only [hpair, ↓reduceIte]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hE1, hE2]
    · simp only [hpair, ↓reduceIte]
      have hpos : 0 < isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀) σ τ - E_bad :=
        sub_pos.mpr (isingSCAPairEnergy_triangleAntiferroJ_gt hq₀_lt σ τ
          (fun h ↦ hpair (Or.inl h)) (fun h ↦ hpair (Or.inr h)))
      have hatBot := tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_mul_const hpos tendsto_id)
      simpa only [Function.comp_def, id_eq, neg_mul] using Real.tendsto_exp_atBot.comp hatBot
  have hrow_lim (σ : Fin 3 → Bool) :
      Tendsto (fun β : ℝ ↦ ∑ τ : Fin 3 → Bool, Real.exp (-β *
        (isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀) σ τ - E_bad)))
        atTop (nhds (if σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false) then (1 : ℝ) else 0)) := by
    have hsum : (∑ τ : Fin 3 → Bool,
        if (σ = (fun _ ↦ true) ∧ τ = (fun _ ↦ false)) ∨
          (σ = (fun _ ↦ false) ∧ τ = (fun _ ↦ true)) then (1 : ℝ) else 0) =
        if σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false) then (1 : ℝ) else 0 := by
      rw [sum_fin_three_bool]
      by_cases h1 : σ = (fun _ ↦ true)
      · subst h1; simp [funext_iff, Fin.forall_fin_succ]
      · by_cases h2 : σ = (fun _ ↦ false)
        · subst h2; simp [funext_iff, Fin.forall_fin_succ]
        · simp [h1, h2]
    rw [← hsum]
    exact tendsto_sum_fin_three_bool (hexp_lim σ)
  have hden_lim : Tendsto (fun β : ℝ ↦ ∑ σ : Fin 3 → Bool, ∑ τ : Fin 3 → Bool,
      Real.exp (-β * (isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀) σ τ - E_bad)))
      atTop (nhds 2) := by
    have h2 : (∑ σ : Fin 3 → Bool,
        if σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false) then (1 : ℝ) else 0) = 2 := by
      rw [sum_fin_three_bool]
      simp [funext_iff, Fin.forall_fin_succ]
      norm_num
    rw [← h2]
    exact tendsto_sum_fin_three_bool hrow_lim
  have hg_lim (σ : Fin 3 → Bool) :
      Tendsto (fun β : ℝ ↦ isingSCAGibbsVec β triangleAntiferroJ 0 (fun _ ↦ q₀) σ)
        atTop (nhds (if σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false) then (1 / 2 : ℝ) else 0)) := by
    have hterm (β : ℝ) (σ' τ : Fin 3 → Bool) :
        Real.exp (β * E_bad) *
          Real.exp (-β * isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀) σ' τ) =
        Real.exp (-β * (isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀) σ' τ - E_bad)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrewrite (β : ℝ) : isingSCAGibbsVec β triangleAntiferroJ 0 (fun _ ↦ q₀) σ =
        (∑ τ : Fin 3 → Bool, Real.exp (-β *
          (isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀) σ τ - E_bad))) /
        ∑ σ' : Fin 3 → Bool, ∑ τ : Fin 3 → Bool, Real.exp (-β *
          (isingSCAPairEnergy triangleAntiferroJ 0 (fun _ ↦ q₀) σ' τ - E_bad)) := by
      rw [isingSCAGibbsVec_def, isingSCAPartition_def, isingSCABoltzmannWeight_def,
        ← mul_div_mul_left _ _ (Real.exp_ne_zero (β * E_bad)), Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun τ _ ↦ hterm β σ τ
      · refine Finset.sum_congr rfl fun σ' _ ↦ ?_
        rw [isingSCABoltzmannWeight_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ ↦ hterm β σ' τ
    simp_rw [hrewrite]
    have hdiv : (if σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false) then (1 : ℝ) else 0) / 2 =
        if σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false) then (1 / 2 : ℝ) else 0 := by
      split_ifs <;> norm_num
    rw [← hdiv]
    exact (hrow_lim σ).div hden_lim two_ne_zero
  simp_rw [tvDistVec_apply]
  have hterm_lim (σ : Fin 3 → Bool) :
      Tendsto (fun β : ℝ ↦ |isingSCAGibbsVec β triangleAntiferroJ 0 (fun _ ↦ q₀) σ -
        isingGroundUniformVec triangleAntiferroJ 0 σ|) atTop
        (nhds |(if σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false) then (1 / 2 : ℝ) else 0) -
          isingGroundUniformVec triangleAntiferroJ 0 σ|) :=
    ((hg_lim σ).sub tendsto_const_nhds).abs
  have h1 : (1 : ℝ) = (1 / 2 : ℝ) * ∑ σ : Fin 3 → Bool,
      |(if σ = (fun _ ↦ true) ∨ σ = (fun _ ↦ false) then (1 / 2 : ℝ) else 0) -
        isingGroundUniformVec triangleAntiferroJ 0 σ| := by
    rw [sum_fin_three_bool]
    simp [isingGroundUniformVec_triangleAntiferroJ, funext_iff, Fin.forall_fin_succ]
    norm_num
  conv_rhs => rw [h1]
  exact (tendsto_sum_fin_three_bool hterm_lim).const_mul (1 / 2 : ℝ)

end PinningSharpness

end Papers.arxiv_2211_06809
