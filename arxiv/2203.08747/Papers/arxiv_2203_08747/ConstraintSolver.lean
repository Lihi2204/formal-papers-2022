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

public import Papers.arxiv_2203_08747.VortexConstraints

import PaperLib.Dynamics.FixedPoints.EuclideanDegree

/-!
# Admissible Subspace, A Priori Estimates, and Brouwer-Degree Constraint Solver

This module formalizes the nonlinear algebraic constraint analysis of Section 4 of Hu
(`arXiv:2203.08747v2`):
1. The exponential moments $a_i(w_i)$ (Eq. (4.5)) and $a_{ij}(w_i, w_j)$ (Eq. (4.6)),
   Hölder/Jensen bounds (Eq. (4.23)), the admissible set $\mathscr{A}$ (Eq. (4.13),
   Eq. (4.12)), and its strict interior $\mathscr{A}^\circ$.
2. The homotopy map $\mathbf{f}(\epsilon, \mathbf{t})$ (Eq. (4.17)) and the a priori bounds
   $0 < a_i t_i \le |V|$ (Eq. (4.18)) and $0 < t_i \le 1$ (Eq. (4.19)).
3. Existence of a root $\mathbf{t}(\mathbf{w}) \in (0, 1]^n$ of Eq. (4.28) via Euclidean
   Brouwer degree homotopy invariance, uniqueness via monotonicity and strict
   sub-homogeneity, and the resulting Lagrange multiplier map $\mathbf{c}(\mathbf{w})$
   satisfying Eqs. (4.10) and (3.11).

## Formalization Notes

- **Exponent typo inside the radical in Lemma 4.1 (`main.tex:431`, Eq. (4.17))**: The display
  formula omits the square exponent on $\bigl(\frac{R_i a_i}{P_i} + \sum_{j \ne i} t_j R_i R_j
  \alpha_{ij} a_{ij}\bigr)$ inside the square root (compare Eq. (4.14) at `main.tex:410` and
  Eq. (4.11) at `main.tex:396`). `constraintDiscriminant` includes the squared linear term.
-/

public section

namespace Papers.arxiv_2203_08747

open Matrix Filter Topology Set
open scoped Matrix

section MomentsAndAdmissibleSet

variable {V : Type*} [Fintype V] {n : ℕ}

/-- First exponential moment $a_i(w_i) = \int_V e^{u_i^0 + w_i} \, d\mu$ (Eq. (4.5)). -/
@[expose] noncomputable def momentA1 (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (i : Fin n) (wi : V → ℝ) : ℝ :=
  muIntegral μ (fun x ↦ Real.exp (bgU0 G μ w N p i x + wi x))

lemma momentA1_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (i : Fin n) (wi : V → ℝ) :
    momentA1 G μ w N p i wi = muIntegral μ (fun x ↦ Real.exp (bgU0 G μ w N p i x + wi x)) := rfl

/-- Pairwise exponential moment
$a_{ij}(w_i, w_j) = \int_V e^{u_i^0 + u_j^0 + w_i + w_j} \, d\mu$ (Eq. (4.6)). -/
@[expose] noncomputable def momentA2 (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (i j : Fin n) (wi wj : V → ℝ) : ℝ :=
  muIntegral μ (fun x ↦ Real.exp (bgU0 G μ w N p i x + bgU0 G μ w N p j x + wi x + wj x))

lemma momentA2_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (i j : Fin n) (wi wj : V → ℝ) :
    momentA2 G μ w N p i j wi wj =
      muIntegral μ (fun x ↦ Real.exp (bgU0 G μ w N p i x + bgU0 G μ w N p j x + wi x + wj x)) := rfl

lemma momentA1_pos [Nonempty V] {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (G : SimpleGraph V)
    (w : V → V → ℝ) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (i : Fin n) (wi : V → ℝ) :
    0 < momentA1 G μ w N p i wi :=
  Finset.sum_pos (fun x _ ↦ mul_pos (hμ x) (Real.exp_pos _)) Finset.univ_nonempty

lemma momentA2_pos [Nonempty V] {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (G : SimpleGraph V)
    (w : V → V → ℝ) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (i j : Fin n) (wi wj : V → ℝ) :
    0 < momentA2 G μ w N p i j wi wj :=
  Finset.sum_pos (fun x _ ↦ mul_pos (hμ x) (Real.exp_pos _)) Finset.univ_nonempty

lemma momentA2_symm (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (i j : Fin n) (wi wj : V → ℝ) :
    momentA2 G μ w N p i j wi wj = momentA2 G μ w N p j i wj wi := by
  simp only [momentA2]
  congr 1; ext x; congr 1; ring

/-- Cauchy–Schwarz inequality $a_{ij}(w_i, w_j)^2 \le a_{ii}(w_i, w_i) a_{jj}(w_j, w_j)$
(Eq. (4.23)). -/
theorem momentA2_sq_le {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (G : SimpleGraph V) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (i j : Fin n) (wi wj : V → ℝ) :
    momentA2 G μ w N p i j wi wj ^ 2 ≤
      momentA2 G μ w N p i i wi wi * momentA2 G μ w N p j j wj wj := by
  have h := muIntegral_mul_sq_le hμ
    (fun x ↦ Real.exp (bgU0 G μ w N p i x + wi x))
    (fun x ↦ Real.exp (bgU0 G μ w N p j x + wj x))
  convert h using 2
  · simp only [momentA2]; congr 1; ext x; rw [← Real.exp_add]; congr 1; ring
  · simp only [momentA2]; congr 1; ext x; rw [sq, ← Real.exp_add]; congr 1; ring
  · simp only [momentA2]; congr 1; ext x; rw [sq, ← Real.exp_add]; congr 1; ring

/-- Cauchy–Schwarz inequality $a_i(w_i)^2 \le |V| a_{ii}(w_i, w_i)$ (Eq. (4.23)). -/
theorem momentA1_sq_le {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (G : SimpleGraph V) (w : V → V → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (i : Fin n) (wi : V → ℝ) :
    momentA1 G μ w N p i wi ^ 2 ≤ graphVolume μ * momentA2 G μ w N p i i wi wi := by
  have h := muIntegral_mul_sq_le hμ (fun _ ↦ (1 : ℝ))
    (fun x ↦ Real.exp (bgU0 G μ w N p i x + wi x))
  have h1 : muIntegral μ (fun _ : V ↦ (1 : ℝ) ^ 2) = graphVolume μ := by
    simp [muIntegral_const]
  rw [h1] at h
  convert h using 2
  · simp only [momentA1]; congr 1; ext x; ring
  · simp only [momentA2]; congr 1; ext x; rw [sq, ← Real.exp_add]; congr 1; ring

/-- Jensen lower bound $|V| \le a_i(w_i)$ for zero-mean $w_i \in H^0$. -/
theorem graphVolume_le_momentA1 {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (i : Fin n) {wi : V → ℝ} (hwi : wi ∈ zeroMeanSubspace μ) :
    graphVolume μ ≤ momentA1 G μ w N p i wi := by
  have hne : Nonempty V := hG.nonempty
  have hvol : 0 < graphVolume μ := graphVolume_pos hμ
  have hmean : muIntegral μ (fun x ↦ bgU0 G μ w N p i x + wi x) = 0 := by
    rw [muIntegral_fun_add, muIntegral_bgU0_eq_zero G μ w N p i, hwi, add_zero]
  have hj := exp_muIntegral_div_graphVolume_le hμ (fun x ↦ bgU0 G μ w N p i x + wi x)
  rw [hmean, zero_div, Real.exp_zero] at hj
  exact (one_le_div hvol).mp hj

/-- The admissible set $\mathscr{A} \subset (H^0)^n$ from Eqs. (4.13) and (4.12):
$$\mathscr{A} = \left\{ \mathbf{w} \in (H^0)^n \;\middle|\;
\frac{a_i(w_i)^2}{a_{ii}(w_i, w_i)} \ge \frac{4\alpha_{ii} P_i^2 b_i}{\lambda},\ i = 1,\dots,n
\right\}.$$ -/
@[expose] def admissibleSetA (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ) :
    Set (Fin n → V → ℝ) :=
  {w_ | (∀ i : Fin n, w_ i ∈ zeroMeanSubspace μ) ∧
    ∀ i : Fin n, 4 * sAlpha S i i * (P i) ^ 2 * sourceVecB P S N i / lam ≤
      momentA1 G μ w N p i (w_ i) ^ 2 / momentA2 G μ w N p i i (w_ i) (w_ i)}

/-- The strict interior $\mathscr{A}^\circ \subset \mathscr{A}$ where every inequality in
Eq. (4.12) is strict. -/
@[expose] def admissibleInteriorA (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ) :
    Set (Fin n → V → ℝ) :=
  {w_ | (∀ i : Fin n, w_ i ∈ zeroMeanSubspace μ) ∧
    ∀ i : Fin n, 4 * sAlpha S i i * (P i) ^ 2 * sourceVecB P S N i / lam <
      momentA1 G μ w N p i (w_ i) ^ 2 / momentA2 G μ w N p i i (w_ i) (w_ i)}

lemma admissibleInteriorA_subset {G : SimpleGraph V} {μ : V → ℝ} {w : V → V → ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} :
    admissibleInteriorA G μ w S P N p lam ⊆ admissibleSetA G μ w S P N p lam :=
  fun _ hw_ ↦ ⟨hw_.1, fun i ↦ (hw_.2 i).le⟩

/-- Boundary characterization (Eq. (4.51)): any
$\mathbf{w} \in \mathscr{A} \setminus \mathscr{A}^\circ$ saturates Eq. (4.12) for at least one
index $i \in \{1, \dots, n\}$. -/
theorem exists_eq_of_mem_admissibleSetA_diff_interior {G : SimpleGraph V} {μ : V → ℝ}
    {w : V → V → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} {w_ : Fin n → V → ℝ}
    (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    (hnot : w_ ∉ admissibleInteriorA G μ w S P N p lam) :
    ∃ i : Fin n, momentA1 G μ w N p i (w_ i) ^ 2 / momentA2 G μ w N p i i (w_ i) (w_ i) =
      4 * sAlpha S i i * (P i) ^ 2 * sourceVecB P S N i / lam := by
  by_contra hall
  push Not at hall
  exact hnot ⟨hw_.1, fun i ↦ lt_of_le_of_ne (hw_.2 i) (hall i).symm⟩

end MomentsAndAdmissibleSet

/-! ### Constraint Homotopy, A Priori Bounds, and Brouwer Degree Existence -/

section ConstraintHomotopyAndDegree

variable {V : Type*} [Fintype V] {n : ℕ}

private lemma continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linear off-diagonal + source numerator
$B_i(\mathbf{w}, \mathbf{t}) = \frac{R_i a_i}{P_i} + \sum_{j \ne i} t_j R_i R_j \alpha_{ij} a_{ij}$
appearing in Eq. (4.17). -/
@[expose] noncomputable def constraintLinearTerm (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (w_ : Fin n → V → ℝ) (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i +
    ∑ j ∈ Finset.univ.erase i,
      t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
        momentA2 G μ w N p i j (w_ i) (w_ j)

lemma constraintLinearTerm_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (w_ : Fin n → V → ℝ) (t : Fin n → ℝ) (i : Fin n) :
    constraintLinearTerm G μ w K S P N p w_ t i =
      rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i +
        ∑ j ∈ Finset.univ.erase i,
          t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
            momentA2 G μ w N p i j (w_ i) (w_ j) := rfl

lemma constraintLinearTerm_pos [Nonempty V] (hn : 0 < n) {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    (G : SimpleGraph V) (w : V → V → ℝ) {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    (hK : IsCartanDecomposition K P S) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V)
    (w_ : Fin n → V → ℝ) {t : Fin n → ℝ} (ht : ∀ j : Fin n, 0 ≤ t j) (i : Fin n) :
    0 < constraintLinearTerm G μ w K S P N p w_ t i := by
  have h1 : 0 < rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i :=
    div_pos (mul_pos (rowSumInvKT_pos hn hK i) (momentA1_pos hμ G w N p i (w_ i))) (hK.P_pos i)
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase i,
      t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
        momentA2 G μ w N p i j (w_ i) (w_ j) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht j) (rowSumInvKT_pos hn hK i).le)
      (rowSumInvKT_pos hn hK j).le) (hK.sAlpha_nonneg i j))
      (momentA2_pos hμ G w N p i j (w_ i) (w_ j)).le
  dsimp [constraintLinearTerm]
  linarith

/-- Discriminant
$B_i(\mathbf{w}, \mathbf{t})^2 - \frac{4\epsilon b_i R_i^2 \alpha_{ii} a_{ii}}{\lambda}$
under the radical in Eq. (4.17). -/
@[expose] noncomputable def constraintDiscriminant (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) (eps : ℝ) (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  constraintLinearTerm G μ w K S P N p w_ t i ^ 2 -
    4 * eps * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) / lam

lemma constraintDiscriminant_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) (eps : ℝ) (t : Fin n → ℝ) (i : Fin n) :
    constraintDiscriminant G μ w K S P N p lam w_ eps t i =
      constraintLinearTerm G μ w K S P N p w_ t i ^ 2 -
        4 * eps * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w_ i) (w_ i) / lam := rfl

theorem constraintDiscriminant_nonneg [Nonempty V] (hn : 0 < n) {μ : V → ℝ}
    (hμ : IsPosVertexMeasure μ) {G : SimpleGraph V} {w : V → V → ℝ}
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V}
    {lam : ℝ} (hlam : 0 < lam) {w_ : Fin n → V → ℝ}
    (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {eps : ℝ} (_heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    {t : Fin n → ℝ} (ht : ∀ j : Fin n, 0 ≤ t j) (i : Fin n) :
    0 ≤ constraintDiscriminant G μ w K S P N p lam w_ eps t i := by
  have hB_ge : rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i ≤
      constraintLinearTerm G μ w K S P N p w_ t i := by
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase i,
        t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
          momentA2 G μ w N p i j (w_ i) (w_ j) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht j) (rowSumInvKT_pos hn hK i).le)
        (rowSumInvKT_pos hn hK j).le) (hK.sAlpha_nonneg i j))
        (momentA2_pos hμ G w N p i j (w_ i) (w_ j)).le
    dsimp [constraintLinearTerm]; linarith
  have hB0 : 0 ≤ rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i :=
    div_nonneg (mul_nonneg (rowSumInvKT_pos hn hK i).le (momentA1_pos hμ G w N p i (w_ i)).le)
      (hK.P_pos i).le
  have hB_sq : (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) ^ 2 ≤
      constraintLinearTerm G μ w K S P N p w_ t i ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hB0, abs_of_nonneg (hB0.trans hB_ge)]; exact hB_ge)
  have ha2_pos := momentA2_pos hμ G w N p i i (w_ i) (w_ i)
  have hadm := (div_le_div_iff₀ hlam ha2_pos).mp (hw_.2 i)
  have hP_pos := hK.P_pos i
  have h_eps_le : 4 * eps * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) / lam ≤
      4 * 1 * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (w_ i) (w_ i) / lam := by
    refine div_le_div_of_nonneg_right ?_ hlam.le
    have hnonneg : 0 ≤ sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (w_ i) (w_ i) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sourceVecB_nonneg hK N i) (sq_nonneg _))
        (hK.sAlpha_diag_pos i).le) ha2_pos.le
    nlinarith
  have h_one_le : 4 * 1 * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) / lam ≤
      (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) ^ 2 := by
    rw [div_pow, mul_pow, div_le_div_iff₀ hlam (sq_pos_of_pos hP_pos)]
    have hmul := mul_le_mul_of_nonneg_left hadm (sq_nonneg (rowSumInvKT K i))
    linarith [show rowSumInvKT K i ^ 2 * (4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i *
        momentA2 G μ w N p i i (w_ i) (w_ i)) =
      4 * 1 * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (w_ i) (w_ i) * P i ^ 2 by ring,
      show rowSumInvKT K i ^ 2 * (momentA1 G μ w N p i (w_ i) ^ 2 * lam) =
        rowSumInvKT K i ^ 2 * momentA1 G μ w N p i (w_ i) ^ 2 * lam by ring]
  dsimp [constraintDiscriminant]
  linarith

/-- The homotopy fixed-point map $\mathbf{f}(\epsilon, \mathbf{t})$ from Eq. (4.17), with
clamped square-root argument so it is globally continuous on $\mathbb{R} \times \mathbb{R}^n$. -/
@[expose] noncomputable def constraintMapF (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) (eps : ℝ) (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  (constraintLinearTerm G μ w K S P N p w_ t i +
    Real.sqrt (max (constraintDiscriminant G μ w K S P N p lam w_ eps t i) 0)) /
    (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i))

lemma constraintMapF_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) (eps : ℝ) (t : Fin n → ℝ) (i : Fin n) :
    constraintMapF G μ w K S P N p lam w_ eps t i =
      (constraintLinearTerm G μ w K S P N p w_ t i +
        Real.sqrt (max (constraintDiscriminant G μ w K S P N p lam w_ eps t i) 0)) /
        (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i)) := rfl

/-- **A priori bounds (Eqs. (4.18) and (4.19))**: for any $\mathbf{w} \in \mathscr{A}$ and
$\epsilon \in [0, 1]$, every nonnegative fixed point $\mathbf{t} = \mathbf{f}(\epsilon, \mathbf{t})$
satisfies $0 < t_i \le 1$ and $0 < a_i(w_i) t_i \le |V|$. -/
theorem constraint_apriori_bounds {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    {t : Fin n → ℝ} (ht_nonneg : ∀ i : Fin n, 0 ≤ t i)
    (ht_fix : ∀ i : Fin n, t i = constraintMapF G μ w K S P N p lam w_ eps t i) :
    (∀ i : Fin n, 0 < t i) ∧
      (∀ i : Fin n, momentA1 G μ w N p i (w_ i) * t i ≤ graphVolume μ) ∧
      (∀ i : Fin n, t i ≤ 1) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hne : Nonempty V := hG.nonempty
    have hvol : 0 < graphVolume μ := graphVolume_pos hμ
    let aMat : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun j k ↦ momentA2 G μ w N p j k (w_ j) (w_ k)
    have ht_pos : ∀ i : Fin n, 0 < t i := by
      intro i
      rw [ht_fix i, constraintMapF]
      have hnum : 0 < constraintLinearTerm G μ w K S P N p w_ t i +
          Real.sqrt (max (constraintDiscriminant G μ w K S P N p lam w_ eps t i) 0) :=
        add_pos_of_pos_of_nonneg
          (constraintLinearTerm_pos hn_pos hμ G w hK N p w_ ht_nonneg i) (Real.sqrt_nonneg _)
      have hden : 0 < 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w_ i) (w_ i) :=
        mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (rowSumInvKT_pos hn_pos hK i)))
          (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
      exact div_pos hnum hden
    have hQt_le : ∀ i : Fin n,
        (∑ j : Fin n, tildeQMat K S aMat i j * t j) ≤
          rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i := by
      intro i
      have hdisc := constraintDiscriminant_nonneg hn_pos hμ hK hlam hw_ heps0 heps1 ht_nonneg i
      have hsub_le : constraintDiscriminant G μ w K S P N p lam w_ eps t i ≤
          constraintLinearTerm G μ w K S P N p w_ t i ^ 2 := by
        dsimp [constraintDiscriminant]
        have hnonneg : 0 ≤ 4 * eps * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
            momentA2 G μ w N p i i (w_ i) (w_ i) / lam :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
            heps0) (sourceVecB_nonneg hK N i)) (sq_nonneg _)) (hK.sAlpha_diag_pos i).le)
            (momentA2_pos hμ G w N p i i (w_ i) (w_ i)).le) hlam.le
        linarith
      have hsqrt_le : Real.sqrt (max (constraintDiscriminant G μ w K S P N p lam w_ eps t i) 0) ≤
          constraintLinearTerm G μ w K S P N p w_ t i := by
        rw [max_eq_left hdisc]
        exact (Real.sqrt_le_sqrt hsub_le).trans_eq
          (Real.sqrt_sq (constraintLinearTerm_pos hn_pos hμ G w hK N p w_ ht_nonneg i).le)
      have hden : 0 < 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w_ i) (w_ i) :=
        mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (rowSumInvKT_pos hn_pos hK i)))
          (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
      have hti := ht_fix i
      rw [constraintMapF] at hti
      have hle : (constraintLinearTerm G μ w K S P N p w_ t i +
          Real.sqrt (max (constraintDiscriminant G μ w K S P N p lam w_ eps t i) 0)) /
          (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i)) ≤
          (constraintLinearTerm G μ w K S P N p w_ t i +
            constraintLinearTerm G μ w K S P N p w_ t i) /
          (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i)) :=
        div_le_div_of_nonneg_right (add_le_add_right hsqrt_le _) hden.le
      rw [← hti] at hle
      have hmul := (le_div_iff₀ hden).mp hle
      dsimp [constraintLinearTerm] at hmul
      have hsplit : (∑ j : Fin n, tildeQMat K S aMat i j * t j) =
          rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i) * t i -
          ∑ j ∈ Finset.univ.erase i,
            t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
              momentA2 G μ w N p i j (w_ i) (w_ j) := by
        have hdiag : tildeQMat K S aMat i i * t i =
            rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i) * t i := by
          rw [tildeQMat_apply_diag]; dsimp [aMat]
        have hoff : (∑ j ∈ Finset.univ.erase i, tildeQMat K S aMat i j * t j) =
            -(∑ j ∈ Finset.univ.erase i,
              t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
                momentA2 G μ w N p i j (w_ i) (w_ j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          rw [tildeQMat_apply_of_ne K S aMat hij]
          dsimp [aMat]; ring
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag, hoff, sub_eq_add_neg]
      rw [hsplit]
      linarith [show t i * (2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (w_ i) (w_ i)) =
        2 * (rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w_ i) (w_ i) * t i) by ring]
    let d : Fin n → ℝ := fun i ↦ Real.sqrt (momentA2 G μ w N p i i (w_ i) (w_ i))
    have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦
      Real.sqrt_pos.mpr (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
    have hDQD_le : ∀ i : Fin n,
        (∑ j : Fin n, d i * matrixQ K S i j * d j * t j) ≤
          rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i := by
      intro i
      refine le_trans ?_ (hQt_le i)
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        rw [tildeQMat_apply_diag, matrixQ_apply, sAlpha_diag]
        have hsq : d i * d i = momentA2 G μ w N p i i (w_ i) (w_ i) :=
          Real.mul_self_sqrt (momentA2_pos hμ G w N p i i (w_ i) (w_ i)).le
        have hcalc : d i * (rowSumInvKT K i * S i i * rowSumInvKT K i) * d i * t i =
            rowSumInvKT K i ^ 2 * S i i * (d i * d i) * t i := by ring
        rw [hcalc, hsq]
        dsimp [aMat]; exact le_rfl
      · rw [tildeQMat_apply_of_ne K S aMat hij, matrixQ_apply, sAlpha_of_ne S hij]
        have haij_le : momentA2 G μ w N p i j (w_ i) (w_ j) ≤ d i * d j := by
          have hsq := momentA2_sq_le hμ G w N p i j (w_ i) (w_ j)
          calc momentA2 G μ w N p i j (w_ i) (w_ j)
              = Real.sqrt (momentA2 G μ w N p i j (w_ i) (w_ j) ^ 2) :=
                (Real.sqrt_sq (momentA2_pos hμ G w N p i j (w_ i) (w_ j)).le).symm
            _ ≤ Real.sqrt (momentA2 G μ w N p i i (w_ i) (w_ i) *
                  momentA2 G μ w N p j j (w_ j) (w_ j)) := Real.sqrt_le_sqrt hsq
            _ = d i * d j :=
                Real.sqrt_mul (momentA2_pos hμ G w N p i i (w_ i) (w_ i)).le _
        have hfac : 0 ≤ rowSumInvKT K i * rowSumInvKT K j * (-S i j) * t j :=
          mul_nonneg (mul_nonneg (mul_nonneg (rowSumInvKT_pos hn_pos hK i).le
            (rowSumInvKT_pos hn_pos hK j).le)
            (by simpa [sAlpha_of_ne S hij] using hK.sAlpha_nonneg i j)) (ht_pos j).le
        have h1 : d i * (rowSumInvKT K i * S i j * rowSumInvKT K j) * d j * t j =
            -(rowSumInvKT K i * rowSumInvKT K j * (-S i j) * t j * (d i * d j)) := by ring
        have h2 : -(rowSumInvKT K i * rowSumInvKT K j * (-S i j) * aMat i j) * t j =
            -(rowSumInvKT K i * rowSumInvKT K j * (-S i j) * t j *
              momentA2 G μ w N p i j (w_ i) (w_ j)) := by dsimp [aMat]; ring
        rw [h1, h2]
        nlinarith
    have ha1_div_d : ∀ j : Fin n,
        momentA1 G μ w N p j (w_ j) / d j ≤ Real.sqrt (graphVolume μ) := by
      intro j
      rw [div_le_iff₀ (hd_pos j)]
      have hsq := momentA1_sq_le hμ G w N p j (w_ j)
      calc momentA1 G μ w N p j (w_ j)
          = Real.sqrt (momentA1 G μ w N p j (w_ j) ^ 2) :=
            (Real.sqrt_sq (momentA1_pos hμ G w N p j (w_ j)).le).symm
        _ ≤ Real.sqrt (graphVolume μ * momentA2 G μ w N p j j (w_ j) (w_ j)) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (graphVolume μ) * d j := Real.sqrt_mul hvol.le _
    have ht_le_div_d : ∀ i : Fin n, t i ≤ Real.sqrt (graphVolume μ) / d i := by
      intro i
      have hsum_inv : t i = ∑ j : Fin n, (d i)⁻¹ * (matrixQ K S)⁻¹ i j * (d j)⁻¹ *
          (∑ k : Fin n, d j * matrixQ K S j k * d k * t k) := by
        have hQinv : (matrixQ K S)⁻¹ * matrixQ K S = 1 :=
          Matrix.nonsing_inv_mul (matrixQ K S) (hK.isUnit_det_matrixQ)
        calc t i = ∑ k : Fin n, ((d i)⁻¹ * (if i = k then (1 : ℝ) else 0) * d k) * t k := by
              have hterm : ∀ k : Fin n,
                  ((d i)⁻¹ * (if i = k then (1 : ℝ) else 0) * d k) * t k =
                    if i = k then t i else 0 := fun k ↦ by
                split_ifs with hik
                · subst hik; field_simp [(hd_pos i).ne']
                · simp
              simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          _ = ∑ k : Fin n,
                ((d i)⁻¹ * (∑ j : Fin n, (matrixQ K S)⁻¹ i j * matrixQ K S j k) * d k) * t k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have h1 := congrFun (congrFun hQinv i) k
              simp only [Matrix.mul_apply, Matrix.one_apply] at h1
              rw [h1]
          _ = ∑ j : Fin n, (d i)⁻¹ * (matrixQ K S)⁻¹ i j * (d j)⁻¹ *
                (∑ k : Fin n, d j * matrixQ K S j k * d k * t k) := by
              have hexp : ∀ j k : Fin n,
                  ((d i)⁻¹ * ((matrixQ K S)⁻¹ i j * matrixQ K S j k) * d k) * t k =
                    (d i)⁻¹ * (matrixQ K S)⁻¹ i j * (d j)⁻¹ *
                      (d j * matrixQ K S j k * d k * t k) := fun j k ↦ by
                field_simp [(hd_pos i).ne', (hd_pos j).ne']
              simp only [Finset.sum_mul, Finset.mul_sum, hexp]
              rw [Finset.sum_comm]
      have hstep1 : t i ≤ ∑ j : Fin n, (d i)⁻¹ * (matrixQ K S)⁻¹ i j * (d j)⁻¹ *
          (rowSumInvKT K j * momentA1 G μ w N p j (w_ j) / P j) := by
        rw [hsum_inv]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpos : 0 ≤ (d i)⁻¹ * (matrixQ K S)⁻¹ i j * (d j)⁻¹ :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (hd_pos i).le)
            (inv_matrixQ_apply_pos hK i j).le) (inv_nonneg.mpr (hd_pos j).le)
        exact mul_le_mul_of_nonneg_left (hDQD_le j) hpos
      have hstep2 : (∑ j : Fin n, (d i)⁻¹ * (matrixQ K S)⁻¹ i j * (d j)⁻¹ *
          (rowSumInvKT K j * momentA1 G μ w N p j (w_ j) / P j)) ≤
          (Real.sqrt (graphVolume μ) / d i) *
            ∑ j : Fin n, (matrixQ K S)⁻¹ i j * (rowSumInvKT K j / P j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpos : 0 ≤ (d i)⁻¹ * (matrixQ K S)⁻¹ i j * (rowSumInvKT K j / P j) :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (hd_pos i).le)
            (inv_matrixQ_apply_pos hK i j).le)
            (div_nonneg (rowSumInvKT_pos hn_pos hK j).le (hK.P_pos j).le)
        have h1 := mul_le_mul_of_nonneg_left (ha1_div_d j) hpos
        convert h1 using 1 <;> ring
      have hQ1 : (∑ j : Fin n, (matrixQ K S)⁻¹ i j * (rowSumInvKT K j / P j)) = 1 := by
        simpa [mulVec, dotProduct] using congrFun (inv_matrixQ_mulVec_div hK) i
      rw [hQ1, mul_one] at hstep2
      exact hstep1.trans hstep2
    have hat_le : ∀ i : Fin n, momentA1 G μ w N p i (w_ i) * t i ≤ graphVolume μ := by
      intro i
      calc momentA1 G μ w N p i (w_ i) * t i
          ≤ (Real.sqrt (graphVolume μ) * d i) * (Real.sqrt (graphVolume μ) / d i) := by
            refine mul_le_mul ?_ (ht_le_div_d i) (ht_pos i).le (by positivity)
            exact (div_le_iff₀ (hd_pos i)).mp (ha1_div_d i)
        _ = Real.sqrt (graphVolume μ) * Real.sqrt (graphVolume μ) := by
            field_simp [(hd_pos i).ne']
        _ = graphVolume μ := Real.mul_self_sqrt hvol.le
    refine ⟨ht_pos, hat_le, fun i ↦ ?_⟩
    have hvol_le := graphVolume_le_momentA1 (w := w) hG hμ N p i (hw_.1 i)
    have hmul := mul_le_mul_of_nonneg_right hvol_le (ht_pos i).le
    exact (mul_le_mul_iff_right₀ hvol).mp (by simpa using hmul.trans (hat_le i))

/-- Monotonicity of `constraintMapF` in `t ≥ 0`. -/
theorem constraintMapF_mono [Nonempty V] (hn : 0 < n) {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    {G : SimpleGraph V} {w : V → V → ℝ} {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ}
    (hK : IsCartanDecomposition K P S) {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V}
    (lam : ℝ) (w_ : Fin n → V → ℝ) (eps : ℝ) {s t : Fin n → ℝ}
    (hs : ∀ j : Fin n, 0 ≤ s j) (hst : ∀ j : Fin n, s j ≤ t j) (i : Fin n) :
    constraintMapF G μ w K S P N p lam w_ eps s i ≤
      constraintMapF G μ w K S P N p lam w_ eps t i := by
  have hB : constraintLinearTerm G μ w K S P N p w_ s i ≤
      constraintLinearTerm G μ w K S P N p w_ t i := by
    dsimp [constraintLinearTerm]
    refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
    have hfac : 0 ≤ rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
        momentA2 G μ w N p i j (w_ i) (w_ j) :=
      mul_nonneg (mul_nonneg (mul_nonneg (rowSumInvKT_pos hn hK i).le (rowSumInvKT_pos hn hK j).le)
        (hK.sAlpha_nonneg i j)) (momentA2_pos hμ G w N p i j (w_ i) (w_ j)).le
    have h1 : s j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
        momentA2 G μ w N p i j (w_ i) (w_ j) =
        s j * (rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
          momentA2 G μ w N p i j (w_ i) (w_ j)) := by ring
    have h2 : t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
        momentA2 G μ w N p i j (w_ i) (w_ j) =
        t j * (rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
          momentA2 G μ w N p i j (w_ i) (w_ j)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (hst j) hfac
  have hB0 : 0 ≤ constraintLinearTerm G μ w K S P N p w_ s i :=
    (constraintLinearTerm_pos hn hμ G w hK N p w_ hs i).le
  have hD : constraintDiscriminant G μ w K S P N p lam w_ eps s i ≤
      constraintDiscriminant G μ w K S P N p lam w_ eps t i := by
    have hsq : constraintLinearTerm G μ w K S P N p w_ s i ^ 2 ≤
        constraintLinearTerm G μ w K S P N p w_ t i ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hB0, abs_of_nonneg (hB0.trans hB)]; exact hB)
    dsimp [constraintDiscriminant]
    linarith
  have hden : 0 < 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) :=
    mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (rowSumInvKT_pos hn hK i)))
      (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
  dsimp [constraintMapF]
  exact div_le_div_of_nonneg_right (add_le_add hB (Real.sqrt_le_sqrt (max_le_max_right 0 hD)))
    hden.le

private noncomputable def toEucl {n : ℕ} (t : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 t

private lemma continuous_toEucl {n : ℕ} : Continuous (@toEucl n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

private def boxDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, 0 < x i ∧ x i < 2}

private lemma isOpen_boxDomain (n : ℕ) : IsOpen (boxDomain n) := by
  have heq : boxDomain n =
      ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 < x i} ∩ {x | x i < 2} := by
    ext x; simp [boxDomain]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ IsOpen.inter ?_ ?_
  · exact isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
  · exact isOpen_lt (EuclideanSpace.proj i).continuous continuous_const

private lemma isBounded_boxDomain (n : ℕ) : Bornology.IsBounded (boxDomain n) := by
  rw [Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin n))]
  refine ⟨2 * Real.sqrt n + 1, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin n, ‖x i‖ ^ 2) ≤ (n : ℝ) * 4 := by
    calc (∑ i : Fin n, ‖x i‖ ^ 2) ≤ ∑ _i : Fin n, (4 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have hxi := hx i
          nlinarith [hxi.1, hxi.2]
      _ = (n : ℝ) * 4 := by simp
  have hsqrt : Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2) ≤ 2 * Real.sqrt n := by
    calc Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)
        ≤ Real.sqrt ((n : ℝ) * 4) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * Real.sqrt 4 := Real.sqrt_mul (Nat.cast_nonneg n) 4
      _ = 2 * Real.sqrt n := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  linarith

private lemma closure_boxDomain_subset (n : ℕ) :
    closure (boxDomain n) ⊆ {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 2} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 2} := by
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 2} =
        ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} ∩ {x | x i ≤ 2} := by
      ext x; simp
    rw [heq]
    refine isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (EuclideanSpace.proj i).continuous
    · exact isClosed_le (EuclideanSpace.proj i).continuous continuous_const
  exact hclosed.closure_subset_iff.mpr fun x hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

private noncomputable def constraintHomotopyH (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) (eps : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  toEucl fun i ↦ x i - constraintMapF G μ w K S P N p lam w_ eps (fun j ↦ max (x j) 0) i

private lemma continuous_constraintHomotopyH (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) :
    Continuous (Function.uncurry (constraintHomotopyH G μ w K S P N p lam w_)) := by
  refine continuous_toEucl.comp ?_
  rw [continuous_pi_iff]
  intro i
  have hxi : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2 i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  have hmax : ∀ j : Fin n, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ max (q.2 j) 0) :=
    fun j ↦ ((EuclideanSpace.proj j).continuous.comp continuous_snd).max continuous_const
  have hB : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      constraintLinearTerm G μ w K S P N p w_ (fun j ↦ max (q.2 j) 0) i) := by
    dsimp [constraintLinearTerm]
    refine continuous_const.add (continuous_finset_sum_aux _ _ fun j _ ↦ ?_)
    exact (((hmax j).mul continuous_const).mul continuous_const).mul continuous_const |>.mul
      continuous_const
  have hD : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      constraintDiscriminant G μ w K S P N p lam w_ q.1 (fun j ↦ max (q.2 j) 0) i) := by
    dsimp [constraintDiscriminant]
    refine (hB.pow 2).sub ?_
    exact (((((continuous_const.mul continuous_fst).mul continuous_const).mul continuous_const).mul
      continuous_const).mul continuous_const).div_const _
  have hf : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      constraintMapF G μ w K S P N p lam w_ q.1 (fun j ↦ max (q.2 j) 0) i) := by
    dsimp [constraintMapF]
    exact (hB.add (Real.continuous_sqrt.comp (hD.max continuous_const))).div_const _
  exact hxi.sub hf

private lemma exists_linear_constraint_root {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) (hn_pos : 0 < n) :
    let aMat := Matrix.of fun j k ↦ momentA2 G μ w N p j k (w_ j) (w_ k)
    let Qtilde := tildeQMat K S aMat
    let rhs := fun i ↦ rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i
    let tStar := Qtilde⁻¹.mulVec rhs
    Qtilde.PosDef ∧ Qtilde.mulVec tStar = rhs ∧
      (∀ i, 0 < tStar i) ∧ (∀ i, tStar i ≤ 1) := by
  have hne : Nonempty V := hG.nonempty
  let aMat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k ↦ momentA2 G μ w N p j k (w_ j) (w_ k)
  let Qtilde := tildeQMat K S aMat
  have hQtilde_pd : Qtilde.PosDef :=
    posDef_tildeQMat hK (fun x ↦ hμ x)
      (fun i x ↦ Real.exp_pos (bgU0 G μ w N p i x + w_ i x))
      (fun i j ↦ by
        simp only [aMat, of_apply, momentA2, muIntegral_def]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring)
  have hQtilde_unit : IsUnit Qtilde.det := hQtilde_pd.det_pos.ne'.isUnit
  let rhs : Fin n → ℝ := fun i ↦ rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i
  let tStar : Fin n → ℝ := Qtilde⁻¹.mulVec rhs
  have hQtStar : Qtilde.mulVec tStar = rhs := by
    dsimp [tStar]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQtilde_unit, Matrix.one_mulVec]
  have htStar_nonneg : ∀ i : Fin n, 0 ≤ tStar i := by
    let tNeg : Fin n → ℝ := fun i ↦ min (tStar i) 0
    let tPos : Fin n → ℝ := fun i ↦ max (tStar i) 0
    have hdecomp : ∀ j : Fin n, tStar j = tPos j + tNeg j := fun j ↦ by
      have h := max_add_min (tStar j) 0
      dsimp [tPos, tNeg]
      linarith
    have hneg_rhs : (∑ i : Fin n, tNeg i * rhs i) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hrhs_pos : 0 < rhs i :=
        div_pos (mul_pos (rowSumInvKT_pos hn_pos hK i) (momentA1_pos hμ G w N p i (w_ i)))
          (hK.P_pos i)
      exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) hrhs_pos.le
    have hcross_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, tNeg i * Qtilde i j * tPos j := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        have h0 : tNeg i * tPos i = 0 := by
          rcases le_total (tStar i) 0 with hle | hge
          · simp [tPos, max_eq_right hle]
          · simp [tNeg, min_eq_right hge]
        exact le_of_eq (by
          rw [show tNeg i * Qtilde i i * tPos i = Qtilde i i * (tNeg i * tPos i) by ring, h0,
            mul_zero])
      · dsimp [Qtilde]
        rw [tildeQMat_apply_of_ne K S aMat hij]
        have hQnonpos : -(rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j * aMat i j) ≤ 0 := by
          have hnonneg : 0 ≤ rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j * aMat i j :=
            mul_nonneg (mul_nonneg (mul_nonneg (rowSumInvKT_pos hn_pos hK i).le
              (rowSumInvKT_pos hn_pos hK j).le) (hK.sAlpha_nonneg i j))
              (momentA2_pos hμ G w N p i j (w_ i) (w_ j)).le
          linarith
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (min_le_right _ _) hQnonpos)
          (le_max_right _ _)
    have hneg_quad : (∑ i : Fin n, ∑ j : Fin n, tNeg i * Qtilde i j * tNeg j) ≤ 0 := by
      have htot : (∑ i : Fin n, ∑ j : Fin n, tNeg i * Qtilde i j * tNeg j) +
          (∑ i : Fin n, ∑ j : Fin n, tNeg i * Qtilde i j * tPos j) =
          ∑ i : Fin n, tNeg i * rhs i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        have hi := congrFun hQtStar i
        simp only [mulVec, dotProduct] at hi
        calc (∑ j : Fin n, (tNeg i * Qtilde i j * tNeg j + tNeg i * Qtilde i j * tPos j))
            = tNeg i * ∑ j : Fin n, Qtilde i j * (tPos j + tNeg j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = tNeg i * rhs i := by simp only [← hdecomp, hi]
      linarith
    have htNeg_zero : tNeg = 0 := by
      by_contra hnz
      have hnz_fs : Finsupp.equivFunOnFinite.symm tNeg ≠ 0 := fun h0 ↦
        hnz (funext fun m ↦ by simpa using DFunLike.congr_fun h0 m)
      have hpos := hQtilde_pd.2 hnz_fs
      have hform : (∑ i : Fin n, ∑ j : Fin n, tNeg i * Qtilde i j * tNeg j) =
          (Finsupp.equivFunOnFinite.symm tNeg).sum fun i xi ↦
            (Finsupp.equivFunOnFinite.symm tNeg).sum fun j xj ↦
              star xi * Qtilde i j * xj := by
        simp [Finsupp.sum_fintype, mul_assoc]
      rw [← hform] at hpos
      linarith
    intro i
    have hi : min (tStar i) 0 = 0 := congrFun htNeg_zero i
    exact min_eq_right_iff.mp hi
  have htStar_fix : ∀ i : Fin n,
      tStar i = constraintMapF G μ w K S P N p lam w_ 0 tStar i := by
    intro i
    have hi := congrFun hQtStar i
    simp only [mulVec, dotProduct] at hi
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hi
    dsimp [Qtilde] at hi
    rw [tildeQMat_apply_diag] at hi
    have hsub : (∑ j ∈ Finset.univ.erase i, Qtilde i j * tStar j) =
        -(∑ j ∈ Finset.univ.erase i, tStar j * rowSumInvKT K i * rowSumInvKT K j *
          sAlpha S i j * momentA2 G μ w N p i j (w_ i) (w_ j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      dsimp [Qtilde]
      rw [tildeQMat_apply_of_ne K S aMat hij]
      dsimp [aMat]; ring
    rw [hsub] at hi
    have hB_eq : constraintLinearTerm G μ w K S P N p w_ tStar i =
        rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w_ i) (w_ i) * tStar i := by
      dsimp [constraintLinearTerm, rhs, aMat] at hi ⊢
      linarith
    have hB_nonneg : 0 ≤ constraintLinearTerm G μ w K S P N p w_ tStar i :=
      (constraintLinearTerm_pos hn_pos hμ G w hK N p w_ htStar_nonneg i).le
    have hdisc0 : constraintDiscriminant G μ w K S P N p lam w_ 0 tStar i =
        constraintLinearTerm G μ w K S P N p w_ tStar i ^ 2 := by
      simp [constraintDiscriminant]
    have hR_ne := (rowSumInvKT_pos hn_pos hK i).ne'
    have hA_ne := (hK.sAlpha_diag_pos i).ne'
    have ha_ne := (momentA2_pos hμ G w N p i i (w_ i) (w_ i)).ne'
    dsimp [constraintMapF]
    rw [hdisc0, max_eq_left (sq_nonneg _), Real.sqrt_sq hB_nonneg, hB_eq]
    field_simp [hR_ne, hA_ne, ha_ne]
    ring
  obtain ⟨htStar_pos, _, htStar_le1⟩ :=
    constraint_apriori_bounds hG hμ hK hlam hw_ le_rfl zero_le_one htStar_nonneg htStar_fix
  exact ⟨hQtilde_pd, hQtStar, htStar_pos, htStar_le1⟩

private lemma continuous_constraintHomotopyH_at (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) (eps : ℝ) :
    Continuous (constraintHomotopyH G μ w K S P N p lam w_ eps) :=
  (continuous_constraintHomotopyH G μ w K S P N p lam w_).comp
    (continuous_const.prodMk continuous_id')

private lemma brouwerDegreeZero_H0_eq_one {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) (hn_pos : 0 < n) :
    Dynamics.brouwerDegreeZero
      (constraintHomotopyH G μ w K S P N p lam w_ 0) (boxDomain n) = 1 := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨hQtilde_pd, hQtStar, htStar_pos, htStar_le1⟩ :=
    exists_linear_constraint_root hG hμ hK hlam hw_ hn_pos
  let aMat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k ↦ momentA2 G μ w N p j k (w_ j) (w_ k)
  let Qtilde := tildeQMat K S aMat
  let rhs : Fin n → ℝ := fun i ↦ rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i
  let tStar : Fin n → ℝ := Qtilde⁻¹.mulVec rhs
  let xStar : EuclideanSpace ℝ (Fin n) := toEucl tStar
  have hxStar_mem : xStar ∈ boxDomain n := fun i ↦
    ⟨htStar_pos i, lt_of_le_of_lt (htStar_le1 i) one_lt_two⟩
  have hH0_eq : Dynamics.brouwerDegreeZero
      (constraintHomotopyH G μ w K S P N p lam w_ 0) (boxDomain n) =
      Dynamics.brouwerDegreeZero
        (fun x : EuclideanSpace ℝ (Fin n) ↦ x - xStar) (boxDomain n) := by
    refine Dynamics.brouwerDegree_eq_of_straightLine_notMem_frontier
      (isOpen_boxDomain n) (isBounded_boxDomain n)
      (continuous_id'.sub continuous_const).continuousOn
      (continuous_constraintHomotopyH_at G μ w K S P N p lam w_ 0).continuousOn ?_
    rintro s ⟨hs0, hs1⟩ x hx_fr hseg
    have hx_cl := closure_boxDomain_subset n hx_fr.1
    have hmax_eq : (fun j : Fin n ↦ max (x j) 0) = fun j ↦ x j :=
      funext fun j ↦ max_eq_left (hx_cl j).1
    let d : Fin n → ℝ := fun i ↦ x i - tStar i
    have hH0_i : ∀ i : Fin n,
        (constraintHomotopyH G μ w K S P N p lam w_ 0 x) i =
          (∑ j : Fin n, Qtilde i j * d j) / Qtilde i i := by
      intro i
      change x i - constraintMapF G μ w K S P N p lam w_ 0 (fun j ↦ max (x j) 0) i = _
      rw [hmax_eq]
      have hB_nonneg : 0 ≤ constraintLinearTerm G μ w K S P N p w_ (fun j ↦ x j) i :=
        (constraintLinearTerm_pos hn_pos hμ G w hK N p w_ (fun j ↦ (hx_cl j).1) i).le
      have hdisc0 : constraintDiscriminant G μ w K S P N p lam w_ 0 (fun j ↦ x j) i =
          constraintLinearTerm G μ w K S P N p w_ (fun j ↦ x j) i ^ 2 := by
        simp [constraintDiscriminant]
      have hQii_pos : 0 < Qtilde i i := by
        dsimp [Qtilde]; rw [tildeQMat_apply_diag]
        exact mul_pos (mul_pos (sq_pos_of_pos (rowSumInvKT_pos hn_pos hK i))
          (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
      have hQii_eq : Qtilde i i = rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w_ i) (w_ i) := by
        dsimp [Qtilde]; rw [tildeQMat_apply_diag]; rfl
      have hQt_rhs : (∑ j : Fin n, Qtilde i j * d j) =
          Qtilde i i * x i - constraintLinearTerm G μ w K S P N p w_ (fun j ↦ x j) i := by
        have hi_star := congrFun hQtStar i
        simp only [mulVec, dotProduct] at hi_star
        have hsplit : (∑ j : Fin n, Qtilde i j * x j) =
            Qtilde i i * x i -
              ∑ j ∈ Finset.univ.erase i, x j * rowSumInvKT K i * rowSumInvKT K j *
                sAlpha S i j * momentA2 G μ w N p i j (w_ i) (w_ j) := by
          have hoff : (∑ j ∈ Finset.univ.erase i, Qtilde i j * x j) =
              -(∑ j ∈ Finset.univ.erase i, x j * rowSumInvKT K i * rowSumInvKT K j *
                sAlpha S i j * momentA2 G μ w N p i j (w_ i) (w_ j)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            dsimp [Qtilde]; rw [tildeQMat_apply_of_ne K S aMat hij]; dsimp [aMat]; ring
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hoff, sub_eq_add_neg]
        have hd_sum : (∑ j : Fin n, Qtilde i j * d j) =
            (∑ j : Fin n, Qtilde i j * x j) - ∑ j : Fin n, Qtilde i j * tStar j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp [d]; ring
        have hQt_eq : (∑ j : Fin n, Qtilde i j * tStar j) = rhs i := by
          dsimp [Qtilde, tStar]; exact hi_star
        rw [hd_sum, hsplit, hQt_eq]
        dsimp [constraintLinearTerm, rhs]
        ring
      have hden_eq : 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w_ i) (w_ i) = 2 * Qtilde i i := by
        rw [hQii_eq]; ring
      dsimp [constraintMapF]
      rw [hdisc0, max_eq_left (sq_nonneg _), Real.sqrt_sq hB_nonneg, hden_eq, hQt_rhs]
      field_simp [hQii_pos.ne']
      ring
    have hquad0 : (1 - s) * (∑ i : Fin n, Qtilde i i * d i ^ 2) +
        s * (∑ i : Fin n, ∑ j : Fin n, d i * Qtilde i j * d j) = 0 := by
      have hsum_i : (∑ i : Fin n, d i * Qtilde i i *
          ((1 - s) * (x i - xStar i) +
            s * (constraintHomotopyH G μ w K S P N p lam w_ 0 x) i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hseg
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          PiLp.sub_apply] at hi
        rw [hi, mul_zero]
      convert hsum_i using 1
      conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hQii_pos : 0 < Qtilde i i := by
        dsimp [Qtilde]; rw [tildeQMat_apply_diag]
        exact mul_pos (mul_pos (sq_pos_of_pos (rowSumInvKT_pos hn_pos hK i))
          (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
      rw [hH0_i i]
      have h2 : (∑ j : Fin n, d i * Qtilde i j * d j) =
          d i * ∑ j : Fin n, Qtilde i j * d j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h2]
      calc (1 - s) * (Qtilde i i * d i ^ 2) + s * (d i * ∑ j : Fin n, Qtilde i j * d j)
          = d i * Qtilde i i * ((1 - s) * d i +
              s * ((∑ j : Fin n, Qtilde i j * d j) / Qtilde i i)) := by
            field_simp [hQii_pos.ne']
        _ = d i * Qtilde i i * ((1 - s) * (x i - xStar i) +
              s * ((∑ j : Fin n, Qtilde i j * d j) / Qtilde i i)) := rfl
    have hd_zero : d = 0 := by
      by_contra hnz
      have hQ_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, d i * Qtilde i j * d j := by
        have hnz_fs : Finsupp.equivFunOnFinite.symm d ≠ 0 := fun h0 ↦
          hnz (funext fun m ↦ by simpa using DFunLike.congr_fun h0 m)
        have hpos := hQtilde_pd.2 hnz_fs
        have hform : (∑ i : Fin n, ∑ j : Fin n, d i * Qtilde i j * d j) =
            (Finsupp.equivFunOnFinite.symm d).sum fun i xi ↦
              (Finsupp.equivFunOnFinite.symm d).sum fun j xj ↦
                star xi * Qtilde i j * xj := by
          simp [Finsupp.sum_fintype, mul_assoc]
        rwa [hform]
      have hD_nonneg : 0 ≤ ∑ i : Fin n, Qtilde i i * d i ^ 2 := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hQii_pos : 0 < Qtilde i i := by
          dsimp [Qtilde]; rw [tildeQMat_apply_diag]
          exact mul_pos (mul_pos (sq_pos_of_pos (rowSumInvKT_pos hn_pos hK i))
            (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
        exact mul_nonneg hQii_pos.le (sq_nonneg _)
      rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
      · linarith
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hnz
        have hQii_pos : 0 < Qtilde i₀ i₀ := by
          dsimp [Qtilde]; rw [tildeQMat_apply_diag]
          exact mul_pos (mul_pos (sq_pos_of_pos (rowSumInvKT_pos hn_pos hK i₀))
            (hK.sAlpha_diag_pos i₀)) (momentA2_pos hμ G w N p i₀ i₀ (w_ i₀) (w_ i₀))
        have hD_pos : 0 < ∑ i : Fin n, Qtilde i i * d i ^ 2 := by
          refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀,
            mul_pos hQii_pos (sq_pos_of_ne_zero hi₀)⟩
          have hQi_pos : 0 < Qtilde i i := by
            dsimp [Qtilde]; rw [tildeQMat_apply_diag]
            exact mul_pos (mul_pos (sq_pos_of_pos (rowSumInvKT_pos hn_pos hK i))
              (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
          exact mul_nonneg hQi_pos.le (sq_nonneg _)
        have h1_nonneg : 0 ≤ s * (∑ i : Fin n, ∑ j : Fin n, d i * Qtilde i j * d j) :=
          mul_nonneg hs0 hQ_pos.le
        nlinarith
    have hx_eq : x = xStar := by
      ext i
      have hi : x i - tStar i = 0 := congrFun hd_zero i
      change x i = tStar i
      linarith
    exact hx_fr.2 ((isOpen_boxDomain n).interior_eq.symm ▸ (hx_eq ▸ hxStar_mem))
  rw [hH0_eq, Dynamics.brouwerDegreeZero_def]
  exact (Dynamics.brouwerDegree_sub_const (isOpen_boxDomain n) (isBounded_boxDomain n)
      (continuousOn_id' (closure (boxDomain n))) (fun ⟨x, hx_fr, hx_eq⟩ ↦
        hx_fr.2 ((isOpen_boxDomain n).interior_eq.symm ▸
          ((show x = xStar from hx_eq) ▸ hxStar_mem)))).trans
    (Dynamics.brouwerDegree_id (isOpen_boxDomain n) (isBounded_boxDomain n) hxStar_mem)

private lemma constraintHomotopyH_notMem_frontier {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉
      constraintHomotopyH G μ w K S P N p lam w_ eps '' frontier (boxDomain n) := by
  rintro ⟨x, hx_fr, hx0⟩
  have hx_cl := closure_boxDomain_subset n hx_fr.1
  have hmax_eq : (fun j : Fin n ↦ max (x j) 0) = fun j ↦ x j :=
    funext fun j ↦ max_eq_left (hx_cl j).1
  have hfix : ∀ i : Fin n, x i = constraintMapF G μ w K S P N p lam w_ eps (fun j ↦ x j) i := by
    intro i
    have hi0 : (constraintHomotopyH G μ w K S P N p lam w_ eps x) i = 0 := by rw [hx0]; rfl
    change x i - constraintMapF G μ w K S P N p lam w_ eps (fun j ↦ max (x j) 0) i = 0 at hi0
    rw [hmax_eq] at hi0
    linarith
  obtain ⟨hpos, _, hle1⟩ := constraint_apriori_bounds hG hμ hK hlam hw_ heps0 heps1
    (fun j ↦ (hx_cl j).1) hfix
  have hx_in : x ∈ boxDomain n := fun i ↦ ⟨hpos i, lt_of_le_of_lt (hle1 i) one_lt_two⟩
  exact hx_fr.2 ((isOpen_boxDomain n).interior_eq.symm ▸ hx_in)

private lemma brouwerDegreeZero_H1_eq_one {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) (hn_pos : 0 < n) :
    Dynamics.brouwerDegreeZero
      (constraintHomotopyH G μ w K S P N p lam w_ 1) (boxDomain n) = 1 := by
  have hdeg01 : Dynamics.brouwerDegreeZero
      (constraintHomotopyH G μ w K S P N p lam w_ 1) (boxDomain n) =
      Dynamics.brouwerDegreeZero
        (constraintHomotopyH G μ w K S P N p lam w_ 0) (boxDomain n) :=
    Dynamics.brouwerDegree_homotopy_invariant_one
      (H := constraintHomotopyH G μ w K S P N p lam w_) (y := fun _ ↦ 0)
      (isOpen_boxDomain n) (isBounded_boxDomain n)
      (continuous_constraintHomotopyH G μ w K S P N p lam w_).continuousOn
      continuousOn_const
      (fun _ ⟨h0, h1⟩ ↦ constraintHomotopyH_notMem_frontier hG hμ hK hlam hw_ h0 h1)
  exact hdeg01.trans (brouwerDegreeZero_H0_eq_one hG hμ hK hlam hw_ hn_pos)

/-- **Existence of a positive constraint root**: for every
$\mathbf{w} \in \mathscr{A}$, there exists $\mathbf{t} \in (0, \infty)^n$ solving
$\mathbf{t} = \mathbf{f}(1, \mathbf{t})$ (Eqs. (4.28), (4.14)), and every such solution
satisfies $0 < t_i \le 1$ and $a_i(w_i) t_i \le |V|$ (Eqs. (4.18), (4.19)). -/
theorem exists_constraintRoot {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) :
    ∃ t : Fin n → ℝ, (∀ i : Fin n, 0 < t i) ∧
      ∀ i : Fin n, t i = constraintMapF G μ w K S P N p lam w_ 1 t i := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hdeg1 := brouwerDegreeZero_H1_eq_one hG hμ hK hlam hw_ hn_pos
    have hH1_no_fr := constraintHomotopyH_notMem_frontier hG hμ hK hlam hw_ zero_le_one le_rfl
    have hH1_cont : ContinuousOn (constraintHomotopyH G μ w K S P N p lam w_ 1)
        (closure (boxDomain n)) :=
      (continuous_constraintHomotopyH_at G μ w K S P N p lam w_ 1).continuousOn
    obtain ⟨x_sol, hx_sol_mem, hx_sol_zero⟩ :=
      Dynamics.exists_mem_and_eq_zero_of_brouwerDegreeZero_ne_zero
        (isOpen_boxDomain n) (isBounded_boxDomain n) hH1_cont hH1_no_fr
        (by rw [hdeg1]; norm_num)
    let t_sol : Fin n → ℝ := fun i ↦ x_sol i
    have ht_sol_pos : ∀ i : Fin n, 0 < t_sol i := fun i ↦ (hx_sol_mem i).1
    have ht_sol_fix : ∀ i : Fin n,
        t_sol i = constraintMapF G μ w K S P N p lam w_ 1 t_sol i := by
      intro i
      have hmax_eq : (fun j : Fin n ↦ max (x_sol j) 0) = t_sol :=
        funext fun j ↦ max_eq_left (hx_sol_mem j).1.le
      have hi0 : (constraintHomotopyH G μ w K S P N p lam w_ 1 x_sol) i = 0 := by
        rw [hx_sol_zero]; rfl
      change x_sol i -
        constraintMapF G μ w K S P N p lam w_ 1 (fun j ↦ max (x_sol j) 0) i = 0 at hi0
      rw [hmax_eq] at hi0
      dsimp [t_sol]
      linarith
    exact ⟨t_sol, ht_sol_pos, ht_sol_fix⟩

/-- Chosen constraint root $\mathbf{t}(\mathbf{w}) \in (0, 1]^n$ for
$\mathbf{w} \in \mathscr{A}$ (defaulting to $\mathbf{1}$ outside $\mathscr{A}$). -/
@[expose] noncomputable def constraintRootT (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) : Fin n → ℝ :=
  by
    classical
    exact if h : G.Connected ∧ IsPosVertexMeasure μ ∧
        IsCartanDecomposition K P S ∧ 0 < lam ∧ w_ ∈ admissibleSetA G μ w S P N p lam then
      Classical.choose (exists_constraintRoot h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    else fun _ ↦ 1

/-- The Lagrange multiplier vector $\mathbf{c}(\mathbf{w}) = \ln \mathbf{t}(\mathbf{w})
\in (-\infty, 0]^n$ (`c_i(w) = ln t_i(w)`, Lemma 4.3). -/
@[expose] noncomputable def constraintConstC (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) (i : Fin n) : ℝ :=
  Real.log (constraintRootT G μ w K S P N p lam w_ i)

lemma constraintConstC_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w_ : Fin n → V → ℝ) (i : Fin n) :
    constraintConstC G μ w K S P N p lam w_ i =
      Real.log (constraintRootT G μ w K S P N p lam w_ i) := rfl

theorem constraintRootT_spec {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) :
    (∀ i : Fin n, 0 < constraintRootT G μ w K S P N p lam w_ i) ∧
      (∀ i : Fin n, constraintRootT G μ w K S P N p lam w_ i =
        constraintMapF G μ w K S P N p lam w_ 1
          (constraintRootT G μ w K S P N p lam w_) i) := by
  classical
  have hcond : G.Connected ∧ IsPosVertexMeasure μ ∧
      IsCartanDecomposition K P S ∧ 0 < lam ∧ w_ ∈ admissibleSetA G μ w S P N p lam :=
    ⟨hG, hμ, hK, hlam, hw_⟩
  have heq : constraintRootT G μ w K S P N p lam w_ =
      Classical.choose (exists_constraintRoot hG hμ hK hlam hw_) := by
    dsimp only [constraintRootT]
    exact dite_eq_left hcond
  rw [heq]
  exact Classical.choose_spec (exists_constraintRoot hG hμ hK hlam hw_)

theorem constraintRootT_bounds {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) :
    (∀ i : Fin n, 0 < constraintRootT G μ w K S P N p lam w_ i) ∧
      (∀ i : Fin n, momentA1 G μ w N p i (w_ i) *
        constraintRootT G μ w K S P N p lam w_ i ≤ graphVolume μ) ∧
      (∀ i : Fin n, constraintRootT G μ w K S P N p lam w_ i ≤ 1) := by
  obtain ⟨hpos, hfix⟩ := constraintRootT_spec hG hμ hK hlam hw_
  exact constraint_apriori_bounds hG hμ hK hlam hw_ zero_le_one le_rfl
    (fun i ↦ (hpos i).le) hfix

theorem exp_constraintConstC_eq {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) (i : Fin n) :
    Real.exp (constraintConstC G μ w K S P N p lam w_ i) =
      constraintRootT G μ w K S P N p lam w_ i :=
  Real.exp_log ((constraintRootT_bounds hG hμ hK hlam hw_).1 i)

theorem constraintConstC_nonpos {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) (i : Fin n) :
    constraintConstC G μ w K S P N p lam w_ i ≤ 0 := by
  obtain ⟨hpos, _, hle1⟩ := constraintRootT_bounds hG hμ hK hlam hw_
  exact Real.log_nonpos (hpos i).le (hle1 i)

/-- **Quadratic constraint equation (Eq. (4.10)) for any fixed point of $\mathbf{f}(1, \cdot)$**:
if $\mathbf{w} \in \mathscr{A}$ and $\mathbf{t} \in (0, \infty)^n$ satisfies
$\mathbf{t} = \mathbf{f}(1, \mathbf{t})$, then
$$\sum_{j=1}^n \tilde{Q}_{ij}(\mathbf{w}) t_i t_j - \frac{R_i a_i(w_i)}{P_i} t_i
+ \frac{b_i}{\lambda} = 0.$$ -/
theorem quad_eq_of_fix_constraintMapF [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam)
    {t : Fin n → ℝ} (ht_pos : ∀ j : Fin n, 0 < t j)
    (ht_fix : ∀ j : Fin n, t j = constraintMapF G μ w K S P N p lam w_ 1 t j) (i : Fin n) :
    (∑ j : Fin n,
        tildeQMat K S (Matrix.of fun r s ↦ momentA2 G μ w N p r s (w_ r) (w_ s)) i j *
          t i * t j) -
      (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) * t i +
      sourceVecB P S N i / lam = 0 := by
  have hn_pos : 0 < n := Fin.pos i
  have hti : t i = constraintMapF G μ w K S P N p lam w_ 1 t i := ht_fix i
  dsimp [constraintMapF] at hti
  have hden_pos : 0 < 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) :=
    mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (rowSumInvKT_pos hn_pos hK i)))
      (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
  have hdisc := constraintDiscriminant_nonneg hn_pos hμ hK hlam hw_ zero_le_one le_rfl
    (fun j ↦ (ht_pos j).le) i
  have hmul : (2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i)) * t i -
      constraintLinearTerm G μ w K S P N p w_ t i =
      Real.sqrt (constraintDiscriminant G μ w K S P N p lam w_ 1 t i) := by
    have h1 := (eq_div_iff hden_pos.ne').mp hti
    rw [max_eq_left hdisc] at h1
    linarith
  have hsq := congrArg (· ^ 2) hmul
  rw [Real.sq_sqrt hdisc] at hsq
  dsimp [constraintDiscriminant] at hsq
  have hA_ne : rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) ≠ 0 :=
    (mul_pos (mul_pos (sq_pos_of_pos (rowSumInvKT_pos hn_pos hK i)) (hK.sAlpha_diag_pos i))
      (momentA2_pos hμ G w N p i i (w_ i) (w_ i))).ne'
  have hquad_i : rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) * t i ^ 2 -
      constraintLinearTerm G μ w K S P N p w_ t i * t i +
      sourceVecB P S N i / lam = 0 := by
    have hdiff : (4 * (rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (w_ i) (w_ i))) *
        (rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w_ i) (w_ i) * t i ^ 2 -
          constraintLinearTerm G μ w K S P N p w_ t i * t i +
          sourceVecB P S N i / lam) = 0 := by
      linarith [show 4 * (rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w_ i) (w_ i)) *
          (sourceVecB P S N i / lam) =
        4 * 1 * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w_ i) (w_ i) / lam by ring]
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (by norm_num) hA_ne)
  have hsplit : (∑ j : Fin n,
      tildeQMat K S (Matrix.of fun r s ↦ momentA2 G μ w N p r s (w_ r) (w_ s)) i j *
        t i * t j) =
      rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (w_ i) (w_ i) * t i ^ 2 -
      (∑ j ∈ Finset.univ.erase i,
        t j * rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
          momentA2 G μ w N p i j (w_ i) (w_ j)) * t i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), tildeQMat_apply_diag,
      sub_eq_add_neg, ← neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    · simp; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [tildeQMat_apply_of_ne K S _ hij]
      simp; ring
  rw [hsplit]
  dsimp [constraintLinearTerm] at hquad_i
  linarith

/-- **Quadratic constraint equation (Eq. (4.10))**: for every $\mathbf{w} \in \mathscr{A}$,
$t_i = e^{c_i(\mathbf{w})}$ solves Eq. (4.10). -/
theorem constraintRootT_quadratic {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) (i : Fin n) :
    (∑ j : Fin n,
        tildeQMat K S (Matrix.of fun r s ↦ momentA2 G μ w N p r s (w_ r) (w_ s)) i j *
          constraintRootT G μ w K S P N p lam w_ i *
          constraintRootT G μ w K S P N p lam w_ j) -
      (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) *
        constraintRootT G μ w K S P N p lam w_ i +
      sourceVecB P S N i / lam = 0 := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨hpos, hfix⟩ := constraintRootT_spec hG hμ hK hlam hw_
  exact quad_eq_of_fix_constraintMapF hμ hK hlam hw_ hpos hfix i

/-- **Integral balance (Eq. (3.11)) for any solution
$\mathbf{t} = e^{\mathbf{c}} \in (0, \infty)^n$ of the quadratic constraint (Eq. (4.10))**. -/
theorem integral_constraint_of_quad {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ}
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ}
    {w_ : Fin n → V → ℝ} {c : Fin n → ℝ} (i : Fin n)
    (hquad : (∑ j : Fin n,
        tildeQMat K S (Matrix.of fun r s ↦ momentA2 G μ w N p r s (w_ r) (w_ s)) i j *
          Real.exp (c i) * Real.exp (c j)) -
      (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) * Real.exp (c i) +
      sourceVecB P S N i / lam = 0) :
    let v : Fin n → V → ℝ := fun j x ↦ w_ j x + c j
    (∑ k : Fin n, muIntegral μ (fun x ↦
        reducedExpU G μ w N p v i x * matrixQ K S i k * (reducedExpU G μ w N p v k x - 1))) +
      sourceVecB P S N i / lam = 0 := by
  dsimp only
  let t : Fin n → ℝ := fun j ↦ Real.exp (c j)
  have hexp_u : ∀ (j : Fin n) (x : V),
      reducedExpU G μ w N p (fun m y ↦ w_ m y + c m) j x =
        t j * Real.exp (bgU0 G μ w N p j x + w_ j x) := fun j x ↦ by
    rw [reducedExpU_def,
      show bgU0 G μ w N p j x + (w_ j x + c j) = c j + (bgU0 G μ w N p j x + w_ j x) by ring,
      Real.exp_add]
  have hQ_eq : ∀ k : Fin n,
      matrixQ K S i k = rowSumInvKT K i * S i k * rowSumInvKT K k := fun k ↦ by
    rw [matrixQ_apply]
  have hsum_k : (∑ k : Fin n, muIntegral μ (fun x ↦
      reducedExpU G μ w N p (fun m y ↦ w_ m y + c m) i x *
        matrixQ K S i k *
        (reducedExpU G μ w N p (fun m y ↦ w_ m y + c m) k x - 1))) =
      (∑ k : Fin n,
        tildeQMat K S (Matrix.of fun r s ↦ momentA2 G μ w N p r s (w_ r) (w_ s)) i k *
          t i * t k) -
      (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) * t i := by
    have hterm : ∀ k : Fin n,
        muIntegral μ (fun x ↦
          reducedExpU G μ w N p (fun m y ↦ w_ m y + c m) i x *
            matrixQ K S i k *
            (reducedExpU G μ w N p (fun m y ↦ w_ m y + c m) k x - 1)) =
        tildeQMat K S (Matrix.of fun r s ↦ momentA2 G μ w N p r s (w_ r) (w_ s)) i k *
          t i * t k -
        (matrixQ K S i k * momentA1 G μ w N p i (w_ i)) * t i := by
      intro k
      have hfn : (fun x ↦
          reducedExpU G μ w N p (fun m y ↦ w_ m y + c m) i x *
            matrixQ K S i k *
            (reducedExpU G μ w N p (fun m y ↦ w_ m y + c m) k x - 1)) =
          fun x ↦ (rowSumInvKT K i * (S i k *
            Real.exp (bgU0 G μ w N p i x + bgU0 G μ w N p k x + w_ i x + w_ k x)) *
            rowSumInvKT K k * t i * t k) -
          (matrixQ K S i k * t i) * Real.exp (bgU0 G μ w N p i x + w_ i x) := by
        ext x
        rw [hexp_u i x, hexp_u k x, hQ_eq k]
        have hexp_add : Real.exp (bgU0 G μ w N p i x + w_ i x) *
            Real.exp (bgU0 G μ w N p k x + w_ k x) =
            Real.exp (bgU0 G μ w N p i x + bgU0 G μ w N p k x + w_ i x + w_ k x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc t i * Real.exp (bgU0 G μ w N p i x + w_ i x) *
              (rowSumInvKT K i * S i k * rowSumInvKT K k) *
              (t k * Real.exp (bgU0 G μ w N p k x + w_ k x) - 1)
            = rowSumInvKT K i * (S i k *
                (Real.exp (bgU0 G μ w N p i x + w_ i x) *
                  Real.exp (bgU0 G μ w N p k x + w_ k x))) *
                rowSumInvKT K k * t i * t k -
              (rowSumInvKT K i * S i k * rowSumInvKT K k * t i) *
                Real.exp (bgU0 G μ w N p i x + w_ i x) := by ring
          _ = _ := by rw [hexp_add]
      rw [hfn, muIntegral_fun_sub, muIntegral_const_mul]
      congr 1
      · simp only [tildeQMat_apply, of_apply, momentA2, muIntegral_def, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      · simp only [momentA1]; ring
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 2
    have hQ1 := congrFun (matrixQ_mulVec_one hK) i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, div_eq_inv_mul] at hQ1
    rw [hQ1]
    ring
  rw [hsum_k]
  exact hquad

/-- **Integral balance (Eq. (3.11)) along the constraint surface**: for every
$\mathbf{w} \in \mathscr{A}$ and $v_i = w_i + c_i(\mathbf{w})$,
$$\sum_{k=1}^n \int_V U_i Q_{ik} (U_k - 1) \, d\mu + \frac{b_i}{\lambda} = 0.$$ -/
theorem integral_constraint_of_constraintConstC {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w_ : Fin n → V → ℝ} (hw_ : w_ ∈ admissibleSetA G μ w S P N p lam) (i : Fin n) :
    let v : Fin n → V → ℝ := fun j x ↦ w_ j x + constraintConstC G μ w K S P N p lam w_ j
    (∑ k : Fin n, muIntegral μ (fun x ↦
        reducedExpU G μ w N p v i x * matrixQ K S i k * (reducedExpU G μ w N p v k x - 1))) +
      sourceVecB P S N i / lam = 0 := by
  have hne : Nonempty V := hG.nonempty
  refine integral_constraint_of_quad hK i ?_
  simp only [exp_constraintConstC_eq hG hμ hK hlam hw_]
  exact constraintRootT_quadratic hG hμ hK hlam hw_ i

end ConstraintHomotopyAndDegree

end arxiv_2203_08747

end Papers
