module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
   relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747,
   https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747 (v2),
https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 Yuanyang Hu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2203_08747.ConstraintSolver

import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Variational Existence of Relativistic Non-Abelian CSH Vortices

This module formalizes the second half of Section 4 of Hu (`arXiv:2203.08747v2`):
1. The constrained functional $J(\mathbf{w}) = I(\mathbf{w} + \mathbf{c}(\mathbf{w}))$
   (Eq. (4.35), `main.tex:535-537`) and its reduced representation (Eq. (4.37),
   `main.tex:546-552`).
2. The $L^\tau$–$L^1$–$L^2$ interpolation lemma (Lemma 4.4, `main.tex:557-562`) and coercivity of
   $J$ on $\mathscr{A}$ (Lemma 4.5, Eq. (4.41), `main.tex:584-590`).

## Formalization Notes

- **Absolute value $|\ln \lambda|$ in Lemma 4.5 (`main.tex:584-590`)**: Lemma 4.5 states the
  coercivity lower bound with $-C(\ln \lambda + 1)$ without restricting to $\lambda \ge 1$. For
  small $0 < \lambda < 1$, $\ln \lambda + 1 < 0$, so $-C(\ln \lambda + 1) > 0$ fails on
  admissible configurations of negative energy (even with $N > 0$ on graphs of large volume), as
  witnessed by `coercivity_log_counterexample`. Replacing $\ln \lambda$ by $|\ln \lambda|$ agrees
  with the source expression for $\lambda \ge 1$ and makes `coercivity_constrainedEnergyJ` and
  `coercivity_constrainedEnergyJ_single_const` valid for all $\lambda > 0$.
- **Exponent typo in Eq. (4.45) (`main.tex:610`)**: The intermediate exponential bound in the
  proof of Lemma 4.5 uses the squared exponent $w^2 / (4\varepsilon \|\nabla w\|_2^2)$ via
  `exists_muIntegral_exp_le_mul_exp_grad` (`GraphSobolev.lean`).
-/

public section

namespace Papers.arxiv_2203_08747

open Matrix Filter Topology Set
open scoped Matrix

/-! ### Constrained Energy Functional `J(w)` (Eq. (4.35)) -/

section ConstrainedFunctional

variable {V : Type*} [Fintype V] {n : ℕ}

/-- The reduced energy $I(\mathbf{w} + \ln \mathbf{t})$ evaluated along a positive vector
$\mathbf{t} \in (0, \infty)^n$. -/
@[expose] noncomputable def energyAlongRoot (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) (t : Fin n → ℝ) : ℝ :=
  vortexEnergyI G μ w K S P N p lam (fun i x ↦ w_ i x + Real.log (t i))

/-- The constrained variational functional $J(\mathbf{w}) := I(\mathbf{w} + \mathbf{c}(\mathbf{w}))$
(Eq. (4.35)). -/
@[expose] noncomputable def constrainedEnergyJ (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) : ℝ :=
  vortexEnergyI G μ w K S P N p lam
    (fun i x ↦ w_ i x + constraintConstC G μ w K S P N p lam w_ i)

lemma constrainedEnergyJ_eq_energyAlongRoot (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) :
    constrainedEnergyJ G μ w K S P N p lam w_ =
      energyAlongRoot G μ w K S P N p lam w_
        (constraintRootT G μ w K S P N p lam w_) :=
  rfl

/-- **Reduced representation of $I(\mathbf{w} + \ln \mathbf{t})$ (Eq. (4.37))**: along any
$\mathbf{w} \in H^0(V)$ and positive fixed point $\mathbf{t} = \mathbf{f}(1, \mathbf{t})$,
$$I(\mathbf{w} + \ln \mathbf{t}) = \frac{1}{2}\sum_{j,k=1}^n A_{kj} \int_V \Gamma(w_k, w_j)\,d\mu
+ \frac{\lambda}{2} \sum_{i=1}^n \frac{R_i}{P_i} \int_V (1 - t_i e^{u_i^0 + w_i})\,d\mu
+ \sum_{i=1}^n b_i \ln t_i - \frac{1}{2}\sum_{i=1}^n b_i.$$ -/
theorem energyAlongRoot_eq_reduced [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {t : Fin n → ℝ} (ht_pos : ∀ j : Fin n, 0 < t j)
    (ht_fix : ∀ j : Fin n, t j = constraintMapF G μ w K S P N p lam w_ 1 t j) :
    energyAlongRoot G μ w K S P N p lam w_ t =
      (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
        matrixA P S k j * muIntegral μ (carreDuChamp G μ w (w_ k) (w_ j))) +
      (lam / 2) * ∑ i : Fin n, (rowSumInvKT K i / P i) *
        muIntegral μ (fun x ↦ 1 - t i * Real.exp (bgU0 G μ w N p i x + w_ i x)) +
      (∑ i : Fin n, sourceVecB P S N i * Real.log (t i)) -
      (1 / 2 : ℝ) * ∑ i : Fin n, sourceVecB P S N i := by
  have hvol_ne : graphVolume μ ≠ 0 := (graphVolume_pos hμ).ne'
  let c : Fin n → ℝ := fun j ↦ Real.log (t j)
  let v : Fin n → V → ℝ := fun j x ↦ w_ j x + c j
  have hU : ∀ (j : Fin n) (x : V),
      reducedExpU G μ w N p v j x = t j * Real.exp (bgU0 G μ w N p j x + w_ j x) := fun j x ↦ by
    dsimp only [v, c]
    rw [reducedExpU_def,
      show bgU0 G μ w N p j x + (w_ j x + Real.log (t j)) =
        Real.log (t j) + (bgU0 G μ w N p j x + w_ j x) by ring,
      Real.exp_add, Real.exp_log (ht_pos j)]
  have hgamma : ∀ j k : Fin n,
      muIntegral μ (carreDuChamp G μ w (v k) (v j)) =
        muIntegral μ (carreDuChamp G μ w (w_ k) (w_ j)) := fun j k ↦ by
    congr 1; ext x
    change carreDuChamp G μ w (w_ k + fun _ ↦ c k) (w_ j + fun _ ↦ c j) x = _
    rw [carreDuChamp_add_left, carreDuChamp_add_right, carreDuChamp_add_right,
      carreDuChamp_const_left, carreDuChamp_const_right, carreDuChamp_const_right]
    ring
  have hbal : ∀ i : Fin n,
      (∑ k : Fin n, muIntegral μ (fun x ↦
        reducedExpU G μ w N p v i x * matrixQ K S i k * (reducedExpU G μ w N p v k x - 1))) +
        sourceVecB P S N i / lam = 0 := fun i ↦ by
    refine integral_constraint_of_quad hK i ?_
    simp only [c, Real.exp_log (ht_pos _)]
    exact quad_eq_of_fix_constraintMapF hμ hK hlam hw_ ht_pos ht_fix i
  have hquad_int : (lam / 2) * muIntegral μ (fun x ↦
      ∑ j : Fin n, ∑ k : Fin n,
        (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
          (reducedExpU G μ w N p v k x - 1)) =
      (lam / 2) * (∑ i : Fin n, (rowSumInvKT K i / P i) *
        muIntegral μ (fun x ↦ 1 - t i * Real.exp (bgU0 G μ w N p i x + w_ i x))) -
      (1 / 2 : ℝ) * ∑ i : Fin n, sourceVecB P S N i := by
    have hsplit : muIntegral μ (fun x ↦
        ∑ j : Fin n, ∑ k : Fin n,
          (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
            (reducedExpU G μ w N p v k x - 1)) =
        (∑ j : Fin n, ∑ k : Fin n, muIntegral μ (fun x ↦
          reducedExpU G μ w N p v j x * matrixQ K S j k * (reducedExpU G μ w N p v k x - 1))) +
        ∑ k : Fin n, (∑ j : Fin n, matrixQ K S k j) *
          muIntegral μ (fun x ↦ 1 - reducedExpU G μ w N p v k x) := by
      rw [muIntegral_sum]
      simp_rw [muIntegral_sum]
      have hswap : (∑ k : Fin n, (∑ j : Fin n, matrixQ K S k j) *
          muIntegral μ (fun x ↦ 1 - reducedExpU G μ w N p v k x)) =
          ∑ j : Fin n, ∑ k : Fin n, matrixQ K S k j *
            muIntegral μ (fun x ↦ 1 - reducedExpU G μ w N p v k x) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← muIntegral_const_mul, ← muIntegral_fun_add]
      congr 1; ext x
      rw [hK.isSymm_matrixQ.apply k j]
      ring
    have hsum_j : (∑ j : Fin n, ∑ k : Fin n, muIntegral μ (fun x ↦
        reducedExpU G μ w N p v j x * matrixQ K S j k * (reducedExpU G μ w N p v k x - 1))) =
        -(∑ j : Fin n, sourceVecB P S N j) / lam := by
      have h1 : ∀ j : Fin n, (∑ k : Fin n, muIntegral μ (fun x ↦
          reducedExpU G μ w N p v j x * matrixQ K S j k * (reducedExpU G μ w N p v k x - 1))) =
          -(sourceVecB P S N j / lam) := fun j ↦ by linarith [hbal j]
      simp only [h1, Finset.sum_neg_distrib, ← Finset.sum_div]
      ring
    have hQrow : ∀ k : Fin n, (∑ j : Fin n, matrixQ K S k j) = rowSumInvKT K k / P k := fun k ↦ by
      have h1 := congrFun (matrixQ_mulVec_one hK) k
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one, div_eq_inv_mul] at h1
      linarith [show (P k)⁻¹ * rowSumInvKT K k = rowSumInvKT K k / P k by ring]
    rw [hsplit, hsum_j]
    simp only [hQrow, hU]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp [hlam_ne]
    ring
  have hlin_int : muIntegral μ (fun x ↦
      ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * v j x) =
      ∑ i : Fin n, sourceVecB P S N i * Real.log (t i) := by
    rw [muIntegral_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfn : (fun x ↦ (sourceVecB P S N i / graphVolume μ) * v i x) =
        fun x ↦ (sourceVecB P S N i / graphVolume μ) * w_ i x +
          (sourceVecB P S N i / graphVolume μ) * Real.log (t i) := by
      ext x; dsimp [v, c]; ring
    rw [hfn, muIntegral_fun_add, muIntegral_const_mul, muIntegral_const,
      hw_.1 i, mul_zero, zero_add]
    field_simp [hvol_ne]
  change vortexEnergyI G μ w K S P N p lam v = _
  rw [vortexEnergyI_def]
  simp only [hgamma]
  rw [hquad_int, hlin_int]
  ring

/-- **Coercivity starting bound Eq. (4.42)**:
$$I(\mathbf{w} + \ln \mathbf{t}) \ge \frac{\gamma}{2}\sum_{i=1}^n \int_V |\nabla w_i|^2\,d\mu
+ \sum_{i=1}^n b_i \ln t_i - \frac{1}{2}\sum_{i=1}^n b_i.$$ -/
theorem energyAlongRoot_ge_grad_plus_bc {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {t : Fin n → ℝ} (ht_pos : ∀ j : Fin n, 0 < t j)
    (ht_fix : ∀ j : Fin n, t j = constraintMapF G μ w K S P N p lam w_ 1 t j) :
    (minEigenvalueA hn hK / 2) *
        (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) +
      (lam / 2) * (∑ i : Fin n, (rowSumInvKT K i / P i) *
        muIntegral μ (fun x ↦ 1 - t i * Real.exp (bgU0 G μ w N p i x + w_ i x))) +
      (∑ i : Fin n, sourceVecB P S N i * Real.log (t i)) -
      (1 / 2 : ℝ) * ∑ i : Fin n, sourceVecB P S N i ≤
      energyAlongRoot G μ w K S P N p lam w_ t := by
  have hne : Nonempty V := hG.nonempty
  rw [energyAlongRoot_eq_reduced hμ hK hlam hw_ ht_pos ht_fix]
  have hgrad_bound : (minEigenvalueA hn hK / 2) *
      (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) ≤
      (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
        matrixA P S k j * muIntegral μ (carreDuChamp G μ w (w_ k) (w_ j))) := by
    classical
    let wAdj : V → V → ℝ := fun x y ↦ if G.Adj x y then w x y else 0
    have hwAdj_nonneg : ∀ x y : V, 0 ≤ wAdj x y := fun x y ↦ by
      dsimp only [wAdj]
      split_ifs with hadj
      · exact hw.nonneg hadj
      · exact le_rfl
    have hint_carre : ∀ (k j : Fin n),
        muIntegral μ (carreDuChamp G μ w (w_ k) (w_ j)) =
          (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, wAdj x y * (w_ k y - w_ k x) * (w_ j y - w_ j x) := by
      intro k j
      rw [muIntegral_def]
      conv_lhs =>
        arg 2
        ext x
        rw [carreDuChamp_def]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hμx : μ x ≠ 0 := (hμ x).ne'
      dsimp only [wAdj]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      field_simp [hμx]
      split_ifs <;> ring
    have hpt : ∀ x y : V,
        minEigenvalueA hn hK * ∑ i : Fin n, (w_ i y - w_ i x) ^ 2 ≤
          ∑ j : Fin n, ∑ k : Fin n, matrixA P S k j * (w_ k y - w_ k x) * (w_ j y - w_ j x) := by
      intro x y
      have h1 := minEigenvalueA_mul_sum_sq_le hn hK (fun i ↦ w_ i y - w_ i x)
      refine h1.trans_eq ?_
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_xy : minEigenvalueA hn hK *
        (∑ i : Fin n, (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, wAdj x y * (w_ i y - w_ i x) ^ 2) ≤
        ∑ j : Fin n, ∑ k : Fin n, matrixA P S k j *
          ((1 / 2 : ℝ) * ∑ x : V, ∑ y : V, wAdj x y * (w_ k y - w_ k x) * (w_ j y - w_ j x)) := by
      have hL : minEigenvalueA hn hK *
          (∑ i : Fin n, (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, wAdj x y * (w_ i y - w_ i x) ^ 2) =
          (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, wAdj x y *
            (minEigenvalueA hn hK * ∑ i : Fin n, (w_ i y - w_ i x) ^ 2) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hR : (∑ j : Fin n, ∑ k : Fin n, matrixA P S k j *
          ((1 / 2 : ℝ) * ∑ x : V, ∑ y : V, wAdj x y * (w_ k y - w_ k x) * (w_ j y - w_ j x))) =
          (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, wAdj x y *
            (∑ j : Fin n, ∑ k : Fin n,
              matrixA P S k j * (w_ k y - w_ k x) * (w_ j y - w_ j x)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
        Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hpt x y) (hwAdj_nonneg x y)) (by norm_num)
    have hhalf_eq : (minEigenvalueA hn hK / 2) *
        (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) =
        (1 / 2 : ℝ) * (minEigenvalueA hn hK *
          (∑ i : Fin n, (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, wAdj x y * (w_ i y - w_ i x) ^ 2)) := by
      simp only [hint_carre]; ring
    have hR_eq : (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
        matrixA P S k j * muIntegral μ (carreDuChamp G μ w (w_ k) (w_ j))) =
        (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n, matrixA P S k j *
          ((1 / 2 : ℝ) * ∑ x : V, ∑ y : V, wAdj x y * (w_ k y - w_ k x) * (w_ j y - w_ j x))) := by
      simp only [hint_carre]
    rw [hhalf_eq, hR_eq]
    exact mul_le_mul_of_nonneg_left hsum_xy (by norm_num)
  linarith

/-! ### Interpolation and Coercivity -/

/-- **$L^\tau$–$L^1$–$L^2$ interpolation lemma**: for $\mathbf{w} \in \mathscr{A}$,
$\tau \in (0, 1)$, and $0 < b_i$,
$$\int_V e^{u_i^0 + w_i}\,d\mu \le
\left(\frac{\lambda}{4 P_i^2 b_i \alpha_{ii}}\right)^{\frac{1-\tau}{\tau}}
\left(\int_V e^{\tau(u_i^0 + w_i)}\,d\mu\right)^{\frac{1}{\tau}}.$$ -/
theorem exp_integral_bound_of_mem_admissibleSetA [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    (i : Fin n) (hbi : 0 < sourceVecB P S N i) {tau : ℝ} (htau0 : 0 < tau) (htau1 : tau < 1) :
    momentA1 G μ w N p i (w_ i) ≤
      (lam / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) ^ ((1 - tau) / tau) *
        (muIntegral μ (fun x ↦ Real.exp (tau * (bgU0 G μ w N p i x + w_ i x)))) ^ (1 / tau) := by
  let a : ℝ := tau / (2 - tau)
  have h2tau : 0 < 2 - tau := by linarith
  have ha0 : 0 < a := div_pos htau0 h2tau
  have ha1 : a < 1 := (div_lt_one h2tau).mpr (by linarith)
  have h1a : 1 - a = (2 - 2 * tau) / (2 - tau) := by
    dsimp [a]; field_simp [h2tau.ne']; ring
  let f : V → ℝ := fun x ↦ Real.exp (bgU0 G μ w N p i x + w_ i x)
  have hholder := muLpNorm_le_rpow_mul_rpow hμ (r := 1) (s := tau) (t := 2) ⟨ha0, ha1⟩
    (mul_pos ha0 zero_lt_one)
    (by dsimp [a]; rw [mul_one, div_le_iff₀ h2tau]; nlinarith)
    (mul_pos (sub_pos.mpr ha1) zero_lt_one)
    (by linarith)
    (by dsimp [a]; field_simp [h2tau.ne']; ring) f
  have hL1 : muLpNorm μ 1 f = momentA1 G μ w N p i (w_ i) := by
    rw [muLpNorm_def, momentA1_def]
    dsimp only [f]
    simp only [Real.rpow_one, one_div, inv_one, abs_of_pos (Real.exp_pos _)]
  have hLtau : muLpNorm μ tau f =
      (muIntegral μ (fun x ↦ Real.exp (tau * (bgU0 G μ w N p i x + w_ i x)))) ^ (1 / tau) := by
    rw [muLpNorm_def]
    dsimp only [f]
    rw [muIntegral_def]
    simp only [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2; ring
  have hL2 : muLpNorm μ 2 f = (momentA2 G μ w N p i i (w_ i) (w_ i)) ^ (1 / 2 : ℝ) := by
    rw [muLpNorm_def, momentA2_def]
    dsimp only [f]
    rw [muIntegral_def]
    simp only [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2; ring
  rw [hL1, hLtau, hL2] at hholder
  let C0 : ℝ := lam / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)
  have hC0_pos : 0 < C0 := div_pos hlam (mul_pos (mul_pos (mul_pos (by norm_num)
    (sq_pos_of_pos (hK.P_pos i))) hbi) (hK.sAlpha_diag_pos i))
  have ha2_le : momentA2 G μ w N p i i (w_ i) (w_ i) ≤
      C0 * momentA1 G μ w N p i (w_ i) ^ 2 := by
    have hadm := (div_le_div_iff₀ hlam
      (momentA2_pos hμ G w N p i i (w_ i) (w_ i))).mp (hw_.2 i)
    dsimp [C0]
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num)
      (sq_pos_of_pos (hK.P_pos i))) hbi) (hK.sAlpha_diag_pos i))]
    linarith [show 4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i *
        momentA2 G μ w N p i i (w_ i) (w_ i) =
      momentA2 G μ w N p i i (w_ i) (w_ i) *
        (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i) by ring,
      show lam * momentA1 G μ w N p i (w_ i) ^ 2 =
        momentA1 G μ w N p i (w_ i) ^ 2 * lam by ring]
  let I1 := momentA1 G μ w N p i (w_ i)
  let Itau := muIntegral μ (fun x ↦ Real.exp (tau * (bgU0 G μ w N p i x + w_ i x)))
  have hI1_pos : 0 < I1 := momentA1_pos hμ G w N p i (w_ i)
  have hItau_pos : 0 < Itau := muIntegral_pos_of_forall_pos hμ fun _ ↦ Real.exp_pos _
  have ha2_nonneg : 0 ≤ momentA2 G μ w N p i i (w_ i) (w_ i) :=
    (momentA2_pos hμ G w N p i i (w_ i) (w_ i)).le
  have hstep1 : I1 ≤ (Itau ^ (1 / tau)) ^ a * (C0 * I1 ^ 2) ^ ((1 - a) / 2) := by
    refine hholder.trans (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg (Real.rpow_nonneg hItau_pos.le _) _))
    rw [← Real.rpow_mul ha2_nonneg, one_div_mul_eq_div]
    exact Real.rpow_le_rpow ha2_nonneg ha2_le (div_nonneg (sub_nonneg.mpr ha1.le) zero_lt_two.le)
  have hstep2 : I1 ≤ (C0 ^ ((1 - a) / 2) * Itau ^ (a / tau)) * I1 ^ (1 - a) := by
    rw [← Real.rpow_mul hItau_pos.le, one_div_mul_eq_div,
      Real.mul_rpow hC0_pos.le (sq_nonneg I1), ← Real.rpow_natCast I1 2,
      ← Real.rpow_mul hI1_pos.le] at hstep1
    have hexp : (2 : ℕ) * ((1 - a) / 2) = 1 - a := by push_cast; ring
    rw [hexp] at hstep1
    linarith [show Itau ^ (a / tau) * (C0 ^ ((1 - a) / 2) * I1 ^ (1 - a)) =
      (C0 ^ ((1 - a) / 2) * Itau ^ (a / tau)) * I1 ^ (1 - a) by ring]
  have hstep3 : I1 ^ a ≤ C0 ^ ((1 - a) / 2) * Itau ^ (a / tau) := by
    have hmul := mul_le_mul_of_nonneg_right hstep2 (Real.rpow_nonneg hI1_pos.le (a - 1))
    have hL : I1 * I1 ^ (a - 1) = I1 ^ a := by
      conv_lhs => arg 1; rw [← Real.rpow_one I1]
      rw [← Real.rpow_add hI1_pos]; congr 1; ring
    have hR : (C0 ^ ((1 - a) / 2) * Itau ^ (a / tau)) * I1 ^ (1 - a) * I1 ^ (a - 1) =
        C0 ^ ((1 - a) / 2) * Itau ^ (a / tau) := by
      rw [mul_assoc, ← Real.rpow_add hI1_pos]
      simp
    rwa [hL, hR] at hmul
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hI1_pos.le a) hstep3
    (one_div_nonneg.mpr ha0.le)
  rw [← Real.rpow_mul hI1_pos.le, mul_one_div_cancel ha0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hC0_pos.le _) (Real.rpow_nonneg hItau_pos.le _),
    ← Real.rpow_mul hC0_pos.le, ← Real.rpow_mul hItau_pos.le] at hrpow
  have hexp_C : (1 - a) / 2 * (1 / a) = (1 - tau) / tau := by
    rw [h1a]; dsimp [a]; field_simp [htau0.ne', h2tau.ne']
  have hexp_I : a / tau * (1 / a) = 1 / tau := by
    field_simp [ha0.ne', htau0.ne']
  rwa [hexp_C, hexp_I] at hrpow

/-- Lower bound Eq. (4.44) on $t_i = e^{c_i}$ when $0 < b_i$:
$$t_i \ge \frac{2 P_i b_i}{\lambda R_i a_i(w_i)}.$$ -/
theorem rootT_ge_of_pos_source [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {t : Fin n → ℝ} (ht_pos : ∀ j : Fin n, 0 < t j)
    (ht_fix : ∀ j : Fin n, t j = constraintMapF G μ w K S P N p lam w_ 1 t j)
    (i : Fin n) (hbi : 0 < sourceVecB P S N i) :
    2 * P i * sourceVecB P S N i /
      (lam * rowSumInvKT K i * momentA1 G μ w N p i (w_ i)) ≤ t i := by
  have hn_pos : 0 < n := Fin.pos i
  have hR_pos := rowSumInvKT_pos hn_pos hK i
  have hP_pos := hK.P_pos i
  have hA_pos := hK.sAlpha_diag_pos i
  have ha1_pos := momentA1_pos hμ G w N p i (w_ i)
  have ha2_pos := momentA2_pos hμ G w N p i i (w_ i) (w_ i)
  have hden_pos : 0 < 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) :=
    mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hR_pos)) hA_pos) ha2_pos
  have hti : t i = constraintMapF G μ w K S P N p lam w_ 1 t i := ht_fix i
  rw [constraintMapF_def] at hti
  have hB_ge : rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i ≤
      constraintLinearTerm G μ w K S P N p w_ t i := by
    rw [constraintLinearTerm_def]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht_pos j).le hR_pos.le)
      (rowSumInvKT_pos hn_pos hK j).le)
      (hK.sAlpha_nonneg i j))
      (momentA2_pos hμ G w N p i j (w_ i) (w_ j)).le
  have hti_ge1 : (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) /
      (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i)) ≤ t i := by
    rw [hti]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    linarith [Real.sqrt_nonneg (max (constraintDiscriminant G μ w K S P N p lam w_ 1 t i) 0)]
  have hadm : 4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i *
      momentA2 G μ w N p i i (w_ i) (w_ i) ≤
      lam * momentA1 G μ w N p i (w_ i) ^ 2 := by
    have h0 := (div_le_div_iff₀ hlam ha2_pos).mp (hw_.2 i)
    linarith [show momentA1 G μ w N p i (w_ i) ^ 2 * lam =
      lam * momentA1 G μ w N p i (w_ i) ^ 2 by ring]
  have hstep2 : 2 * P i * sourceVecB P S N i /
      (lam * rowSumInvKT K i * momentA1 G μ w N p i (w_ i)) ≤
      (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) /
        (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i)) := by
    rw [div_le_div_iff₀ (mul_pos (mul_pos hlam hR_pos) ha1_pos) hden_pos]
    have h1 : (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) *
        (lam * rowSumInvKT K i * momentA1 G μ w N p i (w_ i)) =
        rowSumInvKT K i ^ 2 * (lam * momentA1 G μ w N p i (w_ i) ^ 2) / P i := by ring
    have h2 : (2 * P i * sourceVecB P S N i) *
        (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i)) =
        rowSumInvKT K i ^ 2 * (4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i *
          momentA2 G μ w N p i i (w_ i) (w_ i)) / P i := by
      field_simp [hP_pos.ne']; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hadm (sq_nonneg _)) hP_pos.le
  exact hstep2.trans hti_ge1

/-- Lower bound on $t_i$ when $b_i = 0$:
$$t_i \ge \frac{a_i(w_i)}{R_i P_i \alpha_{ii} a_{ii}(w_i)} > 0.$$ -/
theorem rootT_ge_of_zero_source [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} (lam : ℝ)
    {w_ : Fin n → V → ℝ} {t : Fin n → ℝ} (ht_pos : ∀ j : Fin n, 0 < t j)
    (ht_fix : ∀ j : Fin n, t j = constraintMapF G μ w K S P N p lam w_ 1 t j)
    (i : Fin n) (hbi : sourceVecB P S N i = 0) :
    momentA1 G μ w N p i (w_ i) /
      (rowSumInvKT K i * P i * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i)) ≤ t i := by
  have hn_pos : 0 < n := Fin.pos i
  have hR_pos := rowSumInvKT_pos hn_pos hK i
  have hP_pos := hK.P_pos i
  have hA_pos := hK.sAlpha_diag_pos i
  have ha1_pos := momentA1_pos hμ G w N p i (w_ i)
  have ha2_pos := momentA2_pos hμ G w N p i i (w_ i) (w_ i)
  have hden_pos : 0 < 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) :=
    mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hR_pos)) hA_pos) ha2_pos
  have hB_pos := constraintLinearTerm_pos hn_pos hμ G w hK N p w_ (fun j ↦ (ht_pos j).le) i
  have hdisc0 : constraintDiscriminant G μ w K S P N p lam w_ 1 t i =
      constraintLinearTerm G μ w K S P N p w_ t i ^ 2 := by
    rw [constraintDiscriminant_def, hbi]
    ring
  have hti : t i = constraintMapF G μ w K S P N p lam w_ 1 t i := ht_fix i
  rw [constraintMapF_def] at hti
  rw [hdisc0, max_eq_left (sq_nonneg _), Real.sqrt_sq hB_pos.le] at hti
  have hB_ge : rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i ≤
      constraintLinearTerm G μ w K S P N p w_ t i := by
    rw [constraintLinearTerm_def]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht_pos j).le hR_pos.le)
      (rowSumInvKT_pos hn_pos hK j).le)
      (hK.sAlpha_nonneg i j))
      (momentA2_pos hμ G w N p i j (w_ i) (w_ j)).le
  rw [hti]
  have heq : momentA1 G μ w N p i (w_ i) /
      (rowSumInvKT K i * P i * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i)) =
      ((rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) +
        (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i)) /
      (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i)) := by
    field_simp [hR_pos.ne', hP_pos.ne', hA_pos.ne', ha2_pos.ne']; ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) hden_pos.le

/-- **Coercivity of the constrained functional**: there exist constants
$C_1, C_2 \ge 0$ independent of $\lambda$ such that for every $\lambda > 0$,
$\mathbf{w} \in \mathscr{A}$, and positive fixed point $\mathbf{t} = \mathbf{f}(1, \mathbf{t})$,
$$I(\mathbf{w} + \ln \mathbf{t}) \ge \frac{\gamma}{4}\sum_{i=1}^n \int_V |\nabla w_i|^2\,d\mu
- C_1 |\ln \lambda| - C_2.$$ -/
theorem coercivity_energyAlongRoot_with_potential {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    ∃ (C1 C2 : ℝ), 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {lam : ℝ} (_hlam : 0 < lam) {w_ : Fin n → V → ℝ}
        (_hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
        {t : Fin n → ℝ} (_ht_pos : ∀ j : Fin n, 0 < t j)
        (_ht_fix : ∀ j : Fin n, t j = constraintMapF G μ w K S P N p lam w_ 1 t j),
        (minEigenvalueA hn hK / 4) *
            (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) +
          (lam / 2) * (∑ i : Fin n, (rowSumInvKT K i / P i) *
            muIntegral μ (fun x ↦ 1 - t i * Real.exp (bgU0 G μ w N p i x + w_ i x))) -
          C1 * |Real.log lam| - C2 ≤
          energyAlongRoot G μ w K S P N p lam w_ t := by
  have hne : Nonempty V := hG.nonempty
  have hgam_pos := minEigenvalueA_pos hn hK
  let Bmax : ℝ := ∑ i : Fin n, sourceVecB P S N i
  let eps : ℝ := minEigenvalueA hn hK / (2 * (Bmax + 1))
  have hBmax_nonneg : 0 ≤ Bmax := Finset.sum_nonneg fun i _ ↦ sourceVecB_nonneg hK N i
  have heps_pos : 0 < eps := div_pos hgam_pos (mul_pos two_pos (by linarith))
  obtain ⟨Ctm, hCtm_pos, hCtm_bound⟩ := exists_muIntegral_exp_le_mul_exp_grad G hG hw hμ heps_pos
  let u0Max : Fin n → ℝ := fun i ↦
    Finset.univ.sup' Finset.univ_nonempty (fun x : V ↦ |bgU0 G μ w N p i x|)
  have hu0_le : ∀ (i : Fin n) (x : V), bgU0 G μ w N p i x ≤ u0Max i := fun i x ↦
    (le_abs_self _).trans (Finset.le_sup' (fun y : V ↦ |bgU0 G μ w N p i y|) (Finset.mem_univ x))
  let C1 : ℝ := 2 * Bmax
  let C2 : ℝ := (1 / 2 : ℝ) * Bmax + ∑ i : Fin n,
    if hbi : 0 < sourceVecB P S N i then
      sourceVecB P S N i * |Real.log ((2 * P i * sourceVecB P S N i / rowSumInvKT K i) /
        ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
          (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2))|
    else 0
  refine ⟨C1, max C2 0, mul_nonneg zero_lt_two.le hBmax_nonneg, le_max_right C2 0, ?_⟩
  intro lam hlam w_ hw_ t ht_pos ht_fix
  have hbase := energyAlongRoot_ge_grad_plus_bc hG hμ hw hK hn hlam hw_ ht_pos ht_fix
  have hterm_i : ∀ i : Fin n,
      (if hbi : 0 < sourceVecB P S N i then
        -sourceVecB P S N i * (2 * |Real.log lam| +
          (eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)) +
          |Real.log ((2 * P i * sourceVecB P S N i / rowSumInvKT K i) /
            ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
              (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2))|)
      else 0) ≤ sourceVecB P S N i * Real.log (t i) := by
    intro i
    split_ifs with hbi
    · have hR_pos := rowSumInvKT_pos hn hK i
      have hP_pos := hK.P_pos i
      have hA_pos := hK.sAlpha_diag_pos i
      have ha1_pos := momentA1_pos hμ G w N p i (w_ i)
      have hinterp := exp_integral_bound_of_mem_admissibleSetA hμ hK hlam hw_ i hbi
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have hexp_half : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 := by norm_num
      have hexp_two : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      rw [hexp_half, hexp_two, Real.rpow_one, Real.rpow_two] at hinterp
      have hhalf_int :
          muIntegral μ (fun x ↦ Real.exp ((1 / 2 : ℝ) * (bgU0 G μ w N p i x + w_ i x))) ≤
          Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm *
            Real.exp ((eps / 4) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) := by
        have hpt : ∀ x : V, Real.exp ((1 / 2 : ℝ) * (bgU0 G μ w N p i x + w_ i x)) ≤
            Real.exp ((1 / 2 : ℝ) * u0Max i) * Real.exp ((1 / 2 : ℝ) * w_ i x) := fun x ↦ by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [hu0_le i x])
        have hm := muIntegral_mono hμ hpt
        rw [muIntegral_const_mul] at hm
        have hmean_half : muIntegral μ (fun x ↦ (1 / 2 : ℝ) * w_ i x) = 0 := by
          rw [muIntegral_const_mul, hw_.1 i, mul_zero]
        have htm := hCtm_bound (fun x ↦ (1 / 2 : ℝ) * w_ i x) hmean_half
        rw [funext (gradLength_sq G hμ hw _)] at htm
        have hgrad_half : muIntegral μ (carreDuChamp G μ w (fun x ↦ (1 / 2 : ℝ) * w_ i x)
            (fun x ↦ (1 / 2 : ℝ) * w_ i x)) =
            (1 / 4 : ℝ) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)) := by
          rw [← muIntegral_const_mul]
          congr 1; ext x
          change carreDuChamp G μ w ((1 / 2 : ℝ) • w_ i) ((1 / 2 : ℝ) • w_ i) x = _
          rw [carreDuChamp_smul_left, carreDuChamp_smul_right]; ring
        rw [hgrad_half] at htm
        calc muIntegral μ (fun x ↦ Real.exp ((1 / 2 : ℝ) * (bgU0 G μ w N p i x + w_ i x)))
            ≤ Real.exp ((1 / 2 : ℝ) * u0Max i) *
                muIntegral μ (fun x ↦ Real.exp ((1 / 2 : ℝ) * w_ i x)) := hm
          _ ≤ Real.exp ((1 / 2 : ℝ) * u0Max i) *
                (Ctm * Real.exp (eps *
                  ((1 / 4 : ℝ) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))))) :=
              mul_le_mul_of_nonneg_left htm (Real.exp_nonneg _)
          _ = Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm *
                Real.exp ((eps / 4) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) := by
              rw [← mul_assoc]
              congr 2; ring
      let K_i : ℝ := (2 * P i * sourceVecB P S N i / rowSumInvKT K i) /
        ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
          (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2)
      have hKi_pos : 0 < K_i := div_pos
        (div_pos (mul_pos (mul_pos two_pos hP_pos) hbi) hR_pos)
        (mul_pos (one_div_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num)
          (sq_pos_of_pos hP_pos)) hbi) hA_pos))
          (sq_pos_of_pos (mul_pos (Real.exp_pos _) hCtm_pos)))
      have ha1_upper : momentA1 G μ w N p i (w_ i) ≤
          lam * ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
            (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2) *
            Real.exp ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) := by
        have hsq := pow_le_pow_left₀
          (muIntegral_nonneg hμ fun _ ↦ (Real.exp_pos _).le) hhalf_int 2
        have hexp_sq : Real.exp ((eps / 4) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) ^ 2 =
            Real.exp ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [mul_pow, hexp_sq] at hsq
        refine hinterp.trans ?_
        have hconst_nonneg : 0 ≤ lam / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i) :=
          div_nonneg hlam.le (mul_pos (mul_pos (mul_pos (by norm_num)
            (sq_pos_of_pos hP_pos)) hbi) hA_pos).le
        calc (lam / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
              (muIntegral μ (fun x ↦ Real.exp ((1 / 2 : ℝ) * (bgU0 G μ w N p i x + w_ i x)))) ^ 2
            ≤ (lam / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
                ((Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2 *
                  Real.exp ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)))) :=
              mul_le_mul_of_nonneg_left hsq hconst_nonneg
          _ = lam * ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
                (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2) *
                Real.exp ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) := by
              ring
      have hti_low : K_i * lam⁻¹ ^ 2 *
          Real.exp (-((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)))) ≤ t i := by
        refine le_trans ?_ (rootT_ge_of_pos_source hμ hK hlam hw_ ht_pos ht_fix i hbi)
        rw [Real.exp_neg]
        have hfac_pos : 0 < lam * ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
            (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2) :=
          mul_pos hlam (mul_pos (one_div_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num)
            (sq_pos_of_pos hP_pos)) hbi) hA_pos))
            (sq_pos_of_pos (mul_pos (Real.exp_pos _) hCtm_pos)))
        have hdiv := div_le_div_of_nonneg_left
          (div_nonneg (mul_pos (mul_pos two_pos hP_pos) hbi).le hR_pos.le)
          hfac_pos
          (le_mul_of_one_le_right hfac_pos.le
            (Real.one_le_exp (mul_nonneg (half_pos heps_pos).le
              (muIntegral_nonneg hμ (carreDuChamp_self_nonneg G hμ hw (w_ i))))))
        have hdiv2 : (2 * P i * sourceVecB P S N i / rowSumInvKT K i) /
            (lam ^ 2 * ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
              (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2) *
              Real.exp ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)))) ≤
            2 * P i * sourceVecB P S N i /
              (lam * rowSumInvKT K i * momentA1 G μ w N p i (w_ i)) := by
          have heq1 : (2 * P i * sourceVecB P S N i / rowSumInvKT K i) /
              (lam ^ 2 * ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
                (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2) *
                Real.exp ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)))) =
              (2 * P i * sourceVecB P S N i) /
                (rowSumInvKT K i * (lam * (lam *
                  ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
                    (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2) *
                  Real.exp ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)))))) := by
            rw [div_div]
            congr 1
            ring
          have heq2 : 2 * P i * sourceVecB P S N i /
              (lam * rowSumInvKT K i * momentA1 G μ w N p i (w_ i)) =
              (2 * P i * sourceVecB P S N i) /
                (rowSumInvKT K i * (lam * momentA1 G μ w N p i (w_ i))) := by ring_nf
          rw [heq1, heq2]
          exact div_le_div_of_nonneg_left
            (mul_pos (mul_pos two_pos hP_pos) hbi).le
            (mul_pos hR_pos (mul_pos hlam ha1_pos))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ha1_upper hlam.le) hR_pos.le)
        have hcalc : K_i * lam⁻¹ ^ 2 *
            (Real.exp ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))))⁻¹ =
            (2 * P i * sourceVecB P S N i / rowSumInvKT K i) /
              (lam ^ 2 * ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
                (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2) *
                Real.exp ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)))) := by
          dsimp [K_i]
          have hlam_ne := hlam.ne'
          rw [inv_pow]
          field_simp [hlam_ne, (Real.exp_pos _).ne']
        rw [hcalc]
        exact hdiv2
      have hlog := Real.log_le_log (mul_pos (mul_pos hKi_pos (sq_pos_of_pos (inv_pos.mpr hlam)))
        (Real.exp_pos _)) hti_low
      rw [Real.log_mul (mul_pos hKi_pos (sq_pos_of_pos (inv_pos.mpr hlam))).ne'
        (Real.exp_pos _).ne',
        Real.log_mul hKi_pos.ne' (sq_pos_of_pos (inv_pos.mpr hlam)).ne',
        Real.log_pow, Real.log_inv, Real.log_exp] at hlog
      have hlog_ge : -(2 * |Real.log lam| +
          (eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)) + |Real.log K_i|) ≤
          Real.log (t i) := by
        have h1 : -|Real.log K_i| ≤ Real.log K_i := neg_abs_le _
        have h2 : -|Real.log lam| ≤ -Real.log lam := neg_le_neg (le_abs_self _)
        push_cast at hlog
        linarith
      have hmul_b := mul_le_mul_of_nonneg_left hlog_ge hbi.le
      dsimp [K_i] at hmul_b
      linarith
    · have hb0 : sourceVecB P S N i = 0 :=
        le_antisymm (not_lt.mp hbi) (sourceVecB_nonneg hK N i)
      rw [hb0, zero_mul]
  have hsum_bc : -C1 * |Real.log lam| - (C2 - (1 / 2 : ℝ) * Bmax) -
      (eps / 2) * Bmax * (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) ≤
      ∑ i : Fin n, sourceVecB P S N i * Real.log (t i) := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hterm_i i)
    have hsplit : (∑ i : Fin n,
        if hbi : 0 < sourceVecB P S N i then
          -sourceVecB P S N i * (2 * |Real.log lam| +
            (eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)) +
            |Real.log ((2 * P i * sourceVecB P S N i / rowSumInvKT K i) /
              ((1 / (4 * P i ^ 2 * sourceVecB P S N i * sAlpha S i i)) *
                (Real.exp ((1 / 2 : ℝ) * u0Max i) * Ctm) ^ 2))|)
        else 0) =
        -(2 * |Real.log lam| * Bmax) -
        (∑ i : Fin n, sourceVecB P S N i *
          ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)))) -
        (C2 - (1 / 2 : ℝ) * Bmax) := by
      dsimp [C2, Bmax]
      rw [add_sub_cancel_left, sub_eq_add_neg, sub_eq_add_neg, Finset.mul_sum]
      simp only [← Finset.sum_neg_distrib]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hbi
      · ring
      · have hb0 : sourceVecB P S N i = 0 :=
          le_antisymm (not_lt.mp hbi) (sourceVecB_nonneg hK N i)
        rw [hb0]; ring
    rw [hsplit]
    have hgrad_sum : (∑ i : Fin n, sourceVecB P S N i *
        ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)))) ≤
        (eps / 2) * Bmax * (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) := by
      have htot : ∀ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)) ≤
          ∑ j : Fin n, muIntegral μ (carreDuChamp G μ w (w_ j) (w_ j)) := fun i ↦
        Finset.single_le_sum
          (fun j _ ↦ muIntegral_nonneg hμ (carreDuChamp_self_nonneg G hμ hw (w_ j)))
          (Finset.mem_univ i)
      calc (∑ i : Fin n, sourceVecB P S N i *
            ((eps / 2) * muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))))
          ≤ ∑ i : Fin n, sourceVecB P S N i *
              ((eps / 2) * ∑ j : Fin n, muIntegral μ (carreDuChamp G μ w (w_ j) (w_ j))) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (htot i) (half_pos heps_pos).le)
              (sourceVecB_nonneg hK N i)
        _ = (eps / 2) * Bmax * (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) := by
            rw [← Finset.sum_mul]; dsimp [Bmax]; ring
    dsimp [C1]
    linarith
  have heps_B : (eps / 2) * Bmax ≤ minEigenvalueA hn hK / 4 := by
    dsimp [eps]
    have h1 : minEigenvalueA hn hK / (2 * (Bmax + 1)) * Bmax ≤ minEigenvalueA hn hK / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos two_pos (by linarith)) two_pos]
      nlinarith
    linarith
  have hgrad_nonneg : 0 ≤ ∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i)) :=
    Finset.sum_nonneg fun i _ ↦ muIntegral_nonneg hμ (carreDuChamp_self_nonneg G hμ hw (w_ i))
  have hfinal_grad : (minEigenvalueA hn hK / 4) *
      (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) ≤
      (minEigenvalueA hn hK / 2 - (eps / 2) * Bmax) *
        (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) :=
    mul_le_mul_of_nonneg_right (by linarith) hgrad_nonneg
  have hC2_le : C2 ≤ max C2 0 := le_max_left C2 0
  dsimp [Bmax] at hsum_bc
  linarith

theorem coercivity_energyAlongRoot {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    ∃ (C1 C2 : ℝ), 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {lam : ℝ} (_hlam : 0 < lam) {w_ : Fin n → V → ℝ}
        (_hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
        {t : Fin n → ℝ} (_ht_pos : ∀ j : Fin n, 0 < t j)
        (_ht_fix : ∀ j : Fin n, t j = constraintMapF G μ w K S P N p lam w_ 1 t j),
        (minEigenvalueA hn hK / 4) *
            (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) -
          C1 * |Real.log lam| - C2 ≤
          energyAlongRoot G μ w K S P N p lam w_ t := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨C1, C2, hC1, hC2, hbound⟩ :=
    coercivity_energyAlongRoot_with_potential hG hμ hw hK hn N p
  refine ⟨C1, C2, hC1, hC2, fun {lam} hlam {w_} hw_ {t} ht_pos ht_fix ↦ ?_⟩
  obtain ⟨_, hat_le, _⟩ := constraint_apriori_bounds hG hμ hK hlam hw_ zero_le_one le_rfl
    (fun i ↦ (ht_pos i).le) ht_fix
  have hpot_nonneg : 0 ≤ (lam / 2) * ∑ i : Fin n, (rowSumInvKT K i / P i) *
      muIntegral μ (fun x ↦ 1 - t i * Real.exp (bgU0 G μ w N p i x + w_ i x)) := by
    refine mul_nonneg (half_pos hlam).le (Finset.sum_nonneg fun i _ ↦ ?_)
    refine mul_nonneg (div_nonneg (rowSumInvKT_pos hn hK i).le (hK.P_pos i).le) ?_
    have hint_eq : muIntegral μ (fun x ↦ 1 - t i * Real.exp (bgU0 G μ w N p i x + w_ i x)) =
        graphVolume μ - momentA1 G μ w N p i (w_ i) * t i := by
      rw [muIntegral_fun_sub, muIntegral_const, one_mul, muIntegral_const_mul, momentA1_def]
      ring
    rw [hint_eq]
    linarith [hat_le i]
  linarith [hbound hlam hw_ ht_pos ht_fix]

/-- Coercivity specialization to `constrainedEnergyJ`. -/
theorem coercivity_constrainedEnergyJ {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    ∃ (C1 C2 : ℝ), 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {lam : ℝ} (_hlam : 0 < lam) {w_ : Fin n → V → ℝ}
        (_hw_ : w_ ∈ admissibleSetA G μ w S P N p lam),
        (minEigenvalueA hn hK / 4) *
            (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) -
          C1 * |Real.log lam| - C2 ≤
          constrainedEnergyJ G μ w K S P N p lam w_ := by
  obtain ⟨C1, C2, hC1, hC2, hbound⟩ := coercivity_energyAlongRoot hG hμ hw hK hn N p
  refine ⟨C1, C2, hC1, hC2, fun {lam} hlam {w_} hw_ ↦ ?_⟩
  obtain ⟨hpos, hfix⟩ := constraintRootT_spec hG hμ hK hlam hw_
  exact hbound hlam hw_ hpos hfix

/-- Single-constant coercivity of `constrainedEnergyJ` matching Lemma 4.5 (`main.tex:584-590`)
with `|Real.log lam|` in place of `Real.log lam` so the bound holds for all `0 < lam`. -/
theorem coercivity_constrainedEnergyJ_single_const {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ} (_hlam : 0 < lam) {w_ : Fin n → V → ℝ}
        (_hw_ : w_ ∈ admissibleSetA G μ w S P N p lam),
        (minEigenvalueA hn hK / 4) *
            (∑ i : Fin n, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) -
          C * (|Real.log lam| + 1) ≤
          constrainedEnergyJ G μ w K S P N p lam w_ := by
  obtain ⟨C1, C2, _, _, hbound⟩ := coercivity_constrainedEnergyJ hG hμ hw hK hn N p
  let C : ℝ := max (max C1 C2) 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C, hC_pos, fun {lam} hlam {w_} hw_ ↦ ?_⟩
  have hC1 : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hmul : C1 * |Real.log lam| ≤ C * |Real.log lam| :=
    mul_le_mul_of_nonneg_right hC1 (abs_nonneg _)
  have h := hbound hlam hw_
  linarith [show C * (|Real.log lam| + 1) = C * |Real.log lam| + C by ring]

/-- Explicit small-`λ` boundary evaluation on the connected 2-vertex graph `K₂` with
`μ ≡ 1000`, `N = (2)`, `lam = 16π / 1000 < 1`, and `w_ = 0 ∈ ∂A`: used to show that literal
`ln λ` (without `|·|`) fails in Lemmas 4.5 and 4.6 for `0 < λ < 1`. -/
theorem large_volume_boundary_zero_profile_eval :
    let G : SimpleGraph (Fin 2) := ⊤
    let μ : Fin 2 → ℝ := fun _ ↦ 1000
    let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let P : Fin 1 → ℝ := fun _ ↦ 1
    let N : Fin 1 → ℕ := fun _ ↦ 2
    let p : ∀ i : Fin 1, Fin (N i) → Fin 2 := fun _ j ↦ ⟨j.1, j.2⟩
    let lam : ℝ := 16 * Real.pi / 1000
    let w_ : Fin 1 → Fin 2 → ℝ := 0
    G.Connected ∧ IsPosVertexMeasure μ ∧ G.IsPosEdgeWeight w ∧ 0 < lam ∧
      graphVolume μ = 2000 ∧
      w_ ∈ admissibleSetA G μ w cartanA1 P N p lam ∧
      w_ ∉ admissibleInteriorA G μ w cartanA1 P N p lam ∧
      constrainedEnergyJ G μ w cartanA1 cartanA1 P N p lam w_ =
        2 * Real.pi * (1 - 2 * Real.log 2) ∧
      constrainedEnergyJ G μ w cartanA1 cartanA1 P N p lam w_ < 0 ∧
      Real.log lam < -2 ∧ Real.sqrt lam < 1 / 3 := by
  dsimp only
  have hG : (⊤ : SimpleGraph (Fin 2)).Connected :=
    ⟨fun x y ↦ if h : x = y then h ▸ .refl _ else SimpleGraph.Adj.reachable h⟩
  have hμ : IsPosVertexMeasure (fun _ : Fin 2 ↦ (1000 : ℝ)) := fun _ ↦ by norm_num
  have hw : (⊤ : SimpleGraph (Fin 2)).IsPosEdgeWeight (fun _ _ : Fin 2 ↦ (1 : ℝ)) :=
    ⟨fun _ _ _ ↦ one_pos, fun _ _ ↦ rfl⟩
  have hlam : (0 : ℝ) < 16 * Real.pi / 1000 := by positivity
  have hvol : graphVolume (fun _ : Fin 2 ↦ (1000 : ℝ)) = 2000 := by
    simp [graphVolume_def]; norm_num
  let p : ∀ i : Fin 1, Fin 2 → Fin 2 := fun _ j ↦ ⟨j.1, j.2⟩
  have hbg : bgU0 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1) (fun _ ↦ 2) p 0 = 0 := by
    have hzero : ∀ x : Fin 2,
        abelianSource (fun _ ↦ 1000) 2 (p 0) x -
          4 * Real.pi * ((2 : ℕ) : ℝ) / graphVolume (fun _ : Fin 2 ↦ (1000 : ℝ)) = 0 := by
      intro x
      rw [hvol]
      have hsrc : abelianSource (fun _ : Fin 2 ↦ (1000 : ℝ)) 2 (p 0) x =
          4 * Real.pi / 1000 := by
        fin_cases x <;> simp [abelianSource_def, p, Fin.sum_univ_two, muDirac_self,
          muDirac_of_ne] <;> ring
      rw [hsrc]
      norm_num; ring
    have hu0 : (0 : Fin 2 → ℝ) =
        bgU0 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1) (fun _ ↦ 2) p 0 := by
      refine poissonZeroMean_unique (⊤ : SimpleGraph (Fin 2)) hG hw hμ ?_ (muIntegral_zero _)
      intro x
      rw [muLaplacian_zero, hzero x]
    exact hu0.symm
  have ha1 : momentA1 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
      (fun _ ↦ 2) p 0 0 = 2000 := by
    simp [momentA1_def, hbg, muIntegral_def]; norm_num
  have ha2 : momentA2 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
      (fun _ ↦ 2) p 0 0 0 0 = 2000 := by
    simp [momentA2_def, hbg, muIntegral_def]; norm_num
  have hinv : cartanA1⁻¹ = Matrix.of fun _ _ ↦ (2⁻¹ : ℝ) := by
    apply inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; norm_num [cartanA1_def, Matrix.mul_apply]
  have hb0 : sourceVecB (fun _ : Fin 1 ↦ (1 : ℝ)) cartanA1 (fun _ ↦ 2) 0 = 4 * Real.pi := by
    simp [sourceVecB_apply, matrixA_apply, hinv]
  have hR0 : rowSumInvKT cartanA1 0 = 1 / 2 := by
    have hT : cartanA1ᵀ = cartanA1 := by ext i j; simp [cartanA1_def]
    simp [rowSumInvKT_def, hT, hinv]
  have hsat : 4 * sAlpha cartanA1 0 0 * (1 : ℝ) ^ 2 *
      sourceVecB (fun _ : Fin 1 ↦ (1 : ℝ)) cartanA1 (fun _ ↦ 2) 0 / (16 * Real.pi / 1000) =
      momentA1 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1) (fun _ ↦ 2) p 0 0 ^ 2 /
      momentA2 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1) (fun _ ↦ 2) p 0 0 0 0 := by
    rw [ha1, ha2, hb0]
    simp [sAlpha_diag, cartanA1_def]
    field_simp [Real.pi_pos.ne']
    norm_num
  have hw_mem : (0 : Fin 1 → Fin 2 → ℝ) ∈
      admissibleSetA (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
        cartanA1 (fun _ ↦ 1) (fun _ ↦ 2) p (16 * Real.pi / 1000) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases Subsingleton.elim i 0 with rfl; exact muIntegral_zero _
    · rcases Subsingleton.elim i 0 with rfl; exact hsat.le
  have hw_not_int : (0 : Fin 1 → Fin 2 → ℝ) ∉
      admissibleInteriorA (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
        cartanA1 (fun _ ↦ 1) (fun _ ↦ 2) p (16 * Real.pi / 1000) := by
    intro h
    have hlt := h.2 0
    rw [hsat] at hlt
    exact lt_irrefl _ hlt
  have ht0 : constraintRootT (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
      cartanA1 cartanA1 (fun _ ↦ 1) (fun _ ↦ 2) p (16 * Real.pi / 1000) 0 0 = 1 / 2 := by
    obtain ⟨_, hfix⟩ := constraintRootT_spec hG hμ isCartanDecomposition_cartanA1 hlam hw_mem
    have hf := hfix 0
    have hlin : constraintLinearTerm (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
        cartanA1 cartanA1 (fun _ ↦ 1) (fun _ ↦ 2) p 0
        (constraintRootT (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
          cartanA1 cartanA1 (fun _ ↦ 1) (fun _ ↦ 2) p (16 * Real.pi / 1000) 0) 0 = 1000 := by
      simp [constraintLinearTerm_def, hR0, ha1]
      norm_num
    have hdisc : constraintDiscriminant (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
        cartanA1 cartanA1 (fun _ ↦ 1) (fun _ ↦ 2) p (16 * Real.pi / 1000) 0 1
        (constraintRootT (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
          cartanA1 cartanA1 (fun _ ↦ 1) (fun _ ↦ 2) p (16 * Real.pi / 1000) 0) 0 = 0 := by
      rw [constraintDiscriminant_def, hlin, hR0, hb0]
      simp only [Pi.zero_apply]
      rw [ha2]
      simp only [sAlpha_diag, cartanA1_def, of_apply]
      field_simp [Real.pi_pos.ne']
      norm_num
    rw [constraintMapF_def, hlin, hdisc, max_self, Real.sqrt_zero, add_zero, hR0] at hf
    simp only [Pi.zero_apply] at hf
    rw [ha2] at hf
    simp only [sAlpha_diag, cartanA1_def, of_apply] at hf
    rw [cartanA1_def, hf]
    norm_num
  have hJ : constrainedEnergyJ (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
      cartanA1 cartanA1 (fun _ ↦ 1) (fun _ ↦ 2) p (16 * Real.pi / 1000) 0 =
      2 * Real.pi * (1 - 2 * Real.log 2) := by
    rw [constrainedEnergyJ_eq_energyAlongRoot]
    obtain ⟨htpos, htfix⟩ := constraintRootT_spec hG hμ isCartanDecomposition_cartanA1 hlam hw_mem
    have hred := energyAlongRoot_eq_reduced hμ isCartanDecomposition_cartanA1 hlam hw_mem
      htpos htfix
    rw [hred]
    have hc0 : carreDuChamp (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1) 0 0 = 0 :=
      funext fun x ↦ by simp [carreDuChamp_def]
    have hgrad0 : (∑ j : Fin 1, ∑ k : Fin 1,
        matrixA (fun _ : Fin 1 ↦ (1 : ℝ)) cartanA1 k j *
          muIntegral (fun _ : Fin 2 ↦ (1000 : ℝ))
            (carreDuChamp (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
              ((0 : Fin 1 → Fin 2 → ℝ) k) ((0 : Fin 1 → Fin 2 → ℝ) j))) = 0 := by
      simp only [Fin.sum_univ_one, Pi.zero_apply, hc0, muIntegral_zero, mul_zero]
    have hint1 : muIntegral (fun _ : Fin 2 ↦ (1000 : ℝ))
        (fun x ↦ 1 - constraintRootT (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
          cartanA1 cartanA1 (fun _ ↦ 1) (fun _ ↦ 2) p (16 * Real.pi / 1000) 0 0 *
          Real.exp (bgU0 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
            (fun _ ↦ 2) p 0 x + (0 : Fin 1 → Fin 2 → ℝ) 0 x)) = 1000 := by
      rw [ht0, hbg]
      simp [muIntegral_def]
      norm_num
    rw [hgrad0, mul_zero, zero_add]
    simp only [Fin.sum_univ_one]
    rw [hint1, hR0, hb0, ht0, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    ring
  have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have h := Real.add_one_le_exp (-1 / 3 : ℝ)
    have hpos : (0 : ℝ) < 2 / 3 := by norm_num
    have hinv : (Real.exp (-1 / 3 : ℝ))⁻¹ ≤ (2 / 3 : ℝ)⁻¹ :=
      inv_anti₀ hpos (by linarith)
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.exp_neg, inv_inv] at hinv
    linarith
  have hexp1 : Real.exp 1 < 4 := by
    have hpow : Real.exp 1 = Real.exp (1 / 3 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hle : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_third 3
    linarith [hpow, hle, show ((3 / 2 : ℝ) ^ 3) < 4 by norm_num]
  have hlog2_gt : 1 < 2 * Real.log 2 := by
    have hlog4 : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog4]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
  have hJ_neg : constrainedEnergyJ (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
      cartanA1 cartanA1 (fun _ ↦ 1) (fun _ ↦ 2) p (16 * Real.pi / 1000) 0 < 0 := by
    rw [hJ]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h := Real.add_one_le_exp (-1 / 4 : ℝ)
    have hpos : (0 : ℝ) < 3 / 4 := by norm_num
    have hinv : (Real.exp (-1 / 4 : ℝ))⁻¹ ≤ (3 / 4 : ℝ)⁻¹ :=
      inv_anti₀ hpos (by linarith)
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg, inv_inv] at hinv
    linarith
  have hlog_lam : Real.log (16 * Real.pi / 1000) < -2 := by
    have hexp2 : Real.exp 2 ≤ (4 / 3 : ℝ) ^ 8 := by
      have hpow : Real.exp 2 = Real.exp (1 / 4 : ℝ) ^ 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_quarter 8
    have hexp_neg2 : (3 / 4 : ℝ) ^ 8 ≤ Real.exp (-2) := by
      rw [Real.exp_neg]
      calc (3 / 4 : ℝ) ^ 8 = ((4 / 3 : ℝ) ^ 8)⁻¹ := by norm_num
        _ ≤ (Real.exp 2)⁻¹ := inv_anti₀ (Real.exp_pos 2) hexp2
    have hlt_lam : 16 * Real.pi / 1000 < Real.exp (-2) := by
      have hpi : 16 * Real.pi / 1000 < 64 / 1000 := by linarith [Real.pi_lt_four]
      have hnum : (64 / 1000 : ℝ) < (3 / 4 : ℝ) ^ 8 := by norm_num
      linarith
    exact (Real.log_lt_iff_lt_exp hlam).mpr hlt_lam
  have hsqrt_lam : Real.sqrt (16 * Real.pi / 1000) < 1 / 3 := by
    have hlt : 16 * Real.pi / 1000 < (1 / 3 : ℝ) ^ 2 := by
      linarith [Real.pi_lt_four]
    exact (Real.sqrt_lt' (by norm_num)).mpr hlt
  exact ⟨hG, hμ, hw, hlam, hvol, hw_mem, hw_not_int, hJ, hJ_neg, hlog_lam, hsqrt_lam⟩

/-- **Counterexample to Lemma 4.5 (`main.tex:587`) without `|Real.log lam|` for `0 < lam < 1`**:
on the connected 2-vertex graph `K₂` with `μ ≡ 1000`, `N = (2)`, and `lam = 16π / 1000 < 1`,
`0 ∈ admissibleSetA`, yet for every `C > 0`, the unguarded lower bound
`(γ / 4) * ∑ ‖∇w‖² - C * (Real.log lam + 1) ≤ J(0)` fails. -/
theorem coercivity_log_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let μ : Fin 2 → ℝ := fun _ ↦ 1000
    let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let P : Fin 1 → ℝ := fun _ ↦ 1
    let N : Fin 1 → ℕ := fun _ ↦ 2
    let p : ∀ i : Fin 1, Fin (N i) → Fin 2 := fun _ j ↦ ⟨j.1, j.2⟩
    let lam : ℝ := 16 * Real.pi / 1000
    let w_ : Fin 1 → Fin 2 → ℝ := 0
    G.Connected ∧ IsPosVertexMeasure μ ∧ G.IsPosEdgeWeight w ∧ 0 < lam ∧ lam < 1 ∧
      w_ ∈ admissibleSetA G μ w cartanA1 P N p lam ∧
      ∀ C : ℝ, 0 < C →
        constrainedEnergyJ G μ w cartanA1 cartanA1 P N p lam w_ <
          (minEigenvalueA (by norm_num : 0 < 1) isCartanDecomposition_cartanA1 / 4) *
            (∑ i : Fin 1, muIntegral μ (carreDuChamp G μ w (w_ i) (w_ i))) -
          C * (Real.log lam + 1) := by
  dsimp only
  obtain ⟨hG, hμ, hw, hlam, _, hw_mem, _, _, hJ_neg, hlog_lam, _⟩ :=
    large_volume_boundary_zero_profile_eval
  have hlam_lt1 : 16 * Real.pi / 1000 < 1 := by linarith [Real.pi_lt_four]
  refine ⟨hG, hμ, hw, hlam, hlam_lt1, hw_mem, fun C hC ↦ ?_⟩
  have hc0 : carreDuChamp (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1) 0 0 = 0 :=
    funext fun x ↦ by simp [carreDuChamp_def]
  have hgrad0 : (∑ i : Fin 1, muIntegral (fun _ : Fin 2 ↦ (1000 : ℝ))
      (carreDuChamp (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1000) (fun _ _ ↦ 1)
        ((0 : Fin 1 → Fin 2 → ℝ) i) ((0 : Fin 1 → Fin 2 → ℝ) i))) = 0 := by
    simp only [Fin.sum_univ_one, Pi.zero_apply, hc0, muIntegral_zero]
  rw [hgrad0, mul_zero, zero_sub]
  have hneg : C * (Real.log (16 * Real.pi / 1000) + 1) < 0 :=
    mul_neg_of_pos_of_neg hC (by linarith)
  linarith

end ConstrainedFunctional

end arxiv_2203_08747

end Papers

