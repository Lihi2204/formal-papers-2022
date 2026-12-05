module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Branka
   Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of Multiple Systems
   over Semi-Markov Fading Channels", arXiv:2203.16826 (v1), https://arxiv.org/abs/2203.16826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16826.KernelTailBounds
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-!
# Greedy Frequency Selection, Perron Monotonicity, Lemma 2, and Pre-Cycle Matrix Lemma 3

This module formalizes the greedy channel-frequency optimization, nonnegative spectral-radius
monotonicity, Lemma 2, and Lemma 3 from Section III (`\label{sec:key}`) of Wanchun Liu, Daniel E.
Quevedo, Branka Vucetic, and Yonghui Li, *"Stability Conditions for Remote State Estimation of
Multiple Systems over Semi-Markov Fading Channels"* (`arXiv:2203.16826v1`), proved under standard
Lean axioms:

1. **Diagonal packet drop probability matrix and greedy frequency selection (`\label{eq:V}`,
   `\label{eq:theo_v}`, `\label{eq:lambda_inf1}`, `\label{eq:key1}`)**:
   `packetDropDiag` $\mathbf{V}(\mathbf{v}) = \mathrm{diag}(d_{1,v_1}, \dots,
   d_{\tilde{M},v_{\tilde{M}}})$, minimum packet drop probability `minDropProb`, optimal greedy
   frequency selection `IsGreedyFreqSelection` and `greedyFreqSelection`
   ($v_i^\star = \arg\min_{m \in \mathcal{M}} d_{i,m}$), optimal diagonal failure matrix
   `optimalPacketDropDiag` $\mathbf{V}^\star = \mathbf{V}(\mathbf{v}^\star)$, critical spectral
   radius `criticalLambda` $\lambda = \rho(\mathbf{V}(\mathbf{v}^\star)\tilde{\mathbf{M}})$, and
   maximum process spectral radius `maxProcessSpectralRadius`
   $\rho_{\max} = \max_{n \in \mathcal{N}} \rho(\mathbf{A}_n)$.
2. **Entrywise spectral monotonicity**:
   `mul_le_mul_of_nonneg_of_le`, `pow_le_pow_of_nonneg_of_le`, and entrywise monotonicity of the
   real Perron root `perronRoot_le_perronRoot_of_nonneg_of_le`.
3. **Lemma 2 (`\label{lem:greedy}`, `\label{eq:freq_selec}`, `\label{eq:Ev2}`)**:
   for any AoI-dependent frequency selection rule $\mathbf{v}(\phi) \in \mathcal{M}^{\tilde{M}}$,
   the $k$-step failure transition product `aoiPolicyFailureProd` dominates
   $(\mathbf{V}(\mathbf{v}^\star)\tilde{\mathbf{M}})^k$ entrywise (`lemma2_greedy_optimal`), and
   the AoI-independent greedy policy minimizes the finite-horizon expected cost
   $\mathbb{E}[g(\phi(t))]$ and long-term average cost on the virtual single-sensor current-CSI
   Markov chain (`lemma2_greedy_policy_optimal`).
4. **Lemma 3 (`\label{lem:G}`, `\label{g_fun}`, `\label{eq:Xi}`)**:
   estimation-cycle lower bound function $g(T_k) = \sum_{j=1}^{T_k} \eta (\rho(\mathbf{A}_n))^{2j}
   \ge \eta (\rho(\mathbf{A}_n))^{2 T_k}$, cycle failure matrices $\mathbf{\Xi}(j)$ and
   $\tilde{\mathbf{\Xi}}(j) = \mathbf{\Xi}(j-1)(\mathbf{I} - \mathbf{V}^\star)\tilde{\mathbf{M}}$,
   pre-cycle transition matrix $\mathbf{G} = \sum_{j=1}^\infty \tilde{\mathbf{\Xi}}(j) =
   (\mathbf{I} - \mathbf{V}^\star \tilde{\mathbf{M}})^{-1}(\mathbf{I} - \mathbf{V}^\star)
   \tilde{\mathbf{M}}$, active pre-cycle state set `activePreCycleStates` $\tilde{\mathcal{M}}_1$,
   irreducibility and row-stochasticity of the principal submatrix $\mathbf{G}'$, existence and
   uniqueness of its strictly positive stationary distribution $\bm{\beta}$
   (`lemma3_preCycleSubmatrixG'_stationary`), an explicit 3-state irreducible aperiodic
   counterexample (`lemma3_counterexample_zero_col_and_periodic`) refuting the zero-column and
   aperiodicity claims in `draft_v1.tex:511,515`, and its Section II-B semi-Markov realization
   (`lemma3_counterexample_semiMarkov_realization`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2203_16826

/-! ### 1. Diagonal Packet Drop Matrix, Greedy Selection, and Spectral Radius (`\label{sec:key}`) -/

section PacketDropMatrixAndGreedySelection

variable {M_tilde M_freq : Type*}

/-- Diagonal packet drop probability matrix $\mathbf{V}(\mathbf{v})$ given a channel selection
vector $\mathbf{v} = [v_1, \dots, v_{\tilde{M}}] \in \mathcal{M}^{\tilde{M}}$ (`\label{eq:V}`):
$$[\mathbf{V}(\mathbf{v})]_{m,m} \triangleq d_{m, v_m}, \quad m \in \tilde{\mathcal{M}}.$$ -/
def packetDropDiag [DecidableEq M_tilde] (d : Matrix M_tilde M_freq ℝ)
    (v : M_tilde → M_freq) : Matrix M_tilde M_tilde ℝ :=
  Matrix.diagonal (fun i ↦ d i (v i))

theorem packetDropDiag_def [DecidableEq M_tilde] (d : Matrix M_tilde M_freq ℝ)
    (v : M_tilde → M_freq) :
    packetDropDiag d v = Matrix.diagonal (fun i ↦ d i (v i)) := by rfl

@[simp, grind =]
theorem packetDropDiag_apply_same [DecidableEq M_tilde] (d : Matrix M_tilde M_freq ℝ)
    (v : M_tilde → M_freq) (i : M_tilde) :
    packetDropDiag d v i i = d i (v i) := by
  simp [packetDropDiag]

theorem packetDropDiag_apply_of_ne [DecidableEq M_tilde] (d : Matrix M_tilde M_freq ℝ)
    (v : M_tilde → M_freq) {i j : M_tilde} (hij : i ≠ j) :
    packetDropDiag d v i j = 0 := by
  simp [packetDropDiag, hij]

@[simp, grind =]
theorem packetDropDiag_mul_apply [Fintype M_tilde] [DecidableEq M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (v : M_tilde → M_freq)
    (M_mat : Matrix M_tilde M_tilde ℝ) (i j : M_tilde) :
    (packetDropDiag d v * M_mat) i j = d i (v i) * M_mat i j := by
  simp [packetDropDiag]

@[simp, grind =]
theorem mul_packetDropDiag_apply [Fintype M_tilde] [DecidableEq M_tilde]
    (M_mat : Matrix M_tilde M_tilde ℝ) (d : Matrix M_tilde M_freq ℝ)
    (v : M_tilde → M_freq) (i j : M_tilde) :
    (M_mat * packetDropDiag d v) i j = M_mat i j * d j (v j) := by
  simp [packetDropDiag]

/-- Predicate characterizing an optimal greedy frequency selection vector
$\mathbf{v}^\star = [v_1^\star, \dots, v_{\tilde{M}}^\star]$ satisfying
$v_i^\star \in \arg\min_{m \in \mathcal{M}} d_{i,m}$ for all $i \in \tilde{\mathcal{M}}$
(`\label{eq:theo_v}`, `\label{eq:freq_selec}`). -/
def IsGreedyFreqSelection (d : Matrix M_tilde M_freq ℝ) (v_star : M_tilde → M_freq) : Prop :=
  ∀ (i : M_tilde) (m : M_freq), d i (v_star i) ≤ d i m

theorem isGreedyFreqSelection_def (d : Matrix M_tilde M_freq ℝ)
    (v_star : M_tilde → M_freq) :
    IsGreedyFreqSelection d v_star ↔
      ∀ (i : M_tilde) (m : M_freq), d i (v_star i) ≤ d i m := by rfl

variable [Fintype M_freq] [Nonempty M_freq]

/-- Minimum packet drop probability $\min_{m \in \mathcal{M}} d_{i,m}$ at cascaded channel state
$i \in \tilde{\mathcal{M}}$. -/
def minDropProb (d : Matrix M_tilde M_freq ℝ) (i : M_tilde) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun m : M_freq ↦ d i m)

theorem minDropProb_def (d : Matrix M_tilde M_freq ℝ) (i : M_tilde) :
    minDropProb d i = Finset.univ.inf' Finset.univ_nonempty (fun m : M_freq ↦ d i m) := by rfl

theorem minDropProb_le (d : Matrix M_tilde M_freq ℝ) (i : M_tilde) (m : M_freq) :
    minDropProb d i ≤ d i m :=
  Finset.inf'_le (fun m : M_freq ↦ d i m) (Finset.mem_univ m)

theorem minDropProb_mem_Icc {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    (i : M_tilde) : minDropProb d i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨m₀⟩ := ‹Nonempty M_freq›
  rw [isValidDropProbMatrix_def] at hd
  rw [Set.mem_Icc]
  refine ⟨?_, (minDropProb_le d i m₀).trans (hd i m₀).2⟩
  rw [minDropProb_def, Finset.le_inf'_iff]
  intro m _
  exact (hd i m).1

/-- Canonical greedy frequency selection vector
$v_i^\star = \arg\min_{m \in \mathcal{M}} d_{i,m}$ (`\label{eq:theo_v}`, `\label{eq:freq_selec}`).
-/
noncomputable def greedyFreqSelection (d : Matrix M_tilde M_freq ℝ) : M_tilde → M_freq :=
  fun i ↦ (Finset.exists_min_image Finset.univ (fun m : M_freq ↦ d i m)
    Finset.univ_nonempty).choose

theorem greedyFreqSelection_def (d : Matrix M_tilde M_freq ℝ) :
    greedyFreqSelection d = fun i ↦
      (Finset.exists_min_image Finset.univ (fun m : M_freq ↦ d i m)
        Finset.univ_nonempty).choose := by rfl

/-- `greedyFreqSelection d` satisfies `IsGreedyFreqSelection d`. -/
theorem isGreedyFreqSelection_greedyFreqSelection (d : Matrix M_tilde M_freq ℝ) :
    IsGreedyFreqSelection d (greedyFreqSelection d) := by
  intro i m
  exact (Finset.exists_min_image Finset.univ (fun m' : M_freq ↦ d i m')
    Finset.univ_nonempty).choose_spec.2 m (Finset.mem_univ m)

/-- Any greedy frequency selection vector `v_star` achieves `d i (v_star i) = minDropProb d i` at
every channel state $i \in \tilde{\mathcal{M}}$. -/
theorem dropProb_eq_minDropProb_of_isGreedyFreqSelection {d : Matrix M_tilde M_freq ℝ}
    {v_star : M_tilde → M_freq} (hv : IsGreedyFreqSelection d v_star) (i : M_tilde) :
    d i (v_star i) = minDropProb d i := by
  refine le_antisymm ?_ (minDropProb_le d i (v_star i))
  rw [minDropProb_def, Finset.le_inf'_iff]
  intro m _
  exact hv i m

theorem dropProb_greedyFreqSelection (d : Matrix M_tilde M_freq ℝ) (i : M_tilde) :
    d i (greedyFreqSelection d i) = minDropProb d i :=
  dropProb_eq_minDropProb_of_isGreedyFreqSelection
    (isGreedyFreqSelection_greedyFreqSelection d) i

/-- Optimal diagonal packet drop probability matrix
$\mathbf{V}^\star = \mathbf{V}(\mathbf{v}^\star)$ (`\label{eq:lambda_inf1}`, Lemma 3). -/
noncomputable def optimalPacketDropDiag [DecidableEq M_tilde]
    (d : Matrix M_tilde M_freq ℝ) : Matrix M_tilde M_tilde ℝ :=
  packetDropDiag d (greedyFreqSelection d)

theorem optimalPacketDropDiag_def [DecidableEq M_tilde] (d : Matrix M_tilde M_freq ℝ) :
    optimalPacketDropDiag d = packetDropDiag d (greedyFreqSelection d) := by rfl

/-- `optimalPacketDropDiag d` equals `Matrix.diagonal (minDropProb d)` and is independent of the
tie-breaking choice of $\arg\min_{m \in \mathcal{M}} d_{i,m}$. -/
theorem optimalPacketDropDiag_eq_diagonal_minDropProb [DecidableEq M_tilde]
    (d : Matrix M_tilde M_freq ℝ) :
    optimalPacketDropDiag d = Matrix.diagonal (minDropProb d) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [optimalPacketDropDiag, dropProb_greedyFreqSelection]
  · simp [optimalPacketDropDiag, packetDropDiag, h]

theorem packetDropDiag_eq_optimalPacketDropDiag_of_isGreedyFreqSelection [DecidableEq M_tilde]
    {d : Matrix M_tilde M_freq ℝ} {v_star : M_tilde → M_freq}
    (hv : IsGreedyFreqSelection d v_star) :
    packetDropDiag d v_star = optimalPacketDropDiag d := by
  rw [optimalPacketDropDiag_eq_diagonal_minDropProb, packetDropDiag_def]
  congr 1
  ext i
  exact dropProb_eq_minDropProb_of_isGreedyFreqSelection hv i

@[simp, grind =]
theorem optimalPacketDropDiag_apply_same [DecidableEq M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (i : M_tilde) :
    optimalPacketDropDiag d i i = minDropProb d i := by
  simp [optimalPacketDropDiag_eq_diagonal_minDropProb]

@[simp, grind =]
theorem optimalPacketDropDiag_mul_apply [Fintype M_tilde] [DecidableEq M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ) (i j : M_tilde) :
    (optimalPacketDropDiag d * M_mat) i j = minDropProb d i * M_mat i j := by
  simp [optimalPacketDropDiag_eq_diagonal_minDropProb]

@[simp, grind =]
theorem mul_optimalPacketDropDiag_apply [Fintype M_tilde] [DecidableEq M_tilde]
    (M_mat : Matrix M_tilde M_tilde ℝ) (d : Matrix M_tilde M_freq ℝ) (i j : M_tilde) :
    (M_mat * optimalPacketDropDiag d) i j = M_mat i j * minDropProb d j := by
  simp [optimalPacketDropDiag_eq_diagonal_minDropProb]

/-- Critical channel failure spectral radius
$\lambda \triangleq \rho(\mathbf{V}(\mathbf{v}^\star)\tilde{\mathbf{M}})$
(`\label{eq:lambda_inf1}`). -/
noncomputable def criticalLambda [Fintype M_tilde] [DecidableEq M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ) : ℝ :=
  (optimalPacketDropDiag d * M_mat).perronRoot

theorem criticalLambda_def [Fintype M_tilde] [DecidableEq M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ) :
    criticalLambda d M_mat = (optimalPacketDropDiag d * M_mat).perronRoot := by rfl

theorem criticalLambda_nonneg [Fintype M_tilde] [DecidableEq M_tilde]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ) :
    0 ≤ criticalLambda d M_mat :=
  Matrix.perronRoot_nonneg _

/-- Any greedy frequency selection $\mathbf{v}^\star$ satisfying `IsGreedyFreqSelection d v_star`
yields the same critical spectral radius $\lambda = \rho(\mathbf{V}(\mathbf{v}^\star)
\tilde{\mathbf{M}})$. -/
theorem perronRoot_packetDropDiag_mul_eq_criticalLambda [Fintype M_tilde] [DecidableEq M_tilde]
    {d : Matrix M_tilde M_freq ℝ} {v_star : M_tilde → M_freq}
    (hv : IsGreedyFreqSelection d v_star) (M_mat : Matrix M_tilde M_tilde ℝ) :
    (packetDropDiag d v_star * M_mat).perronRoot = criticalLambda d M_mat := by
  rw [packetDropDiag_eq_optimalPacketDropDiag_of_isGreedyFreqSelection hv, criticalLambda_def]

/-- Largest process spectral radius $\rho_{\max} \triangleq \max_{n \in \mathcal{N}}
\rho(\mathbf{A}_n)$ across all $N$ LTI systems (`\label{eq:key1}`). -/
noncomputable def maxProcessSpectralRadius {N : Type*} [Fintype N] [Nonempty N]
    {l : N → Type*} [∀ n, Fintype (l n)]
    (A : ∀ n : N, Matrix (l n) (l n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun n : N ↦ (A n).perronRoot)

theorem maxProcessSpectralRadius_def {N : Type*} [Fintype N] [Nonempty N]
    {l : N → Type*} [∀ n, Fintype (l n)]
    (A : ∀ n : N, Matrix (l n) (l n) ℝ) :
    maxProcessSpectralRadius A =
      Finset.univ.sup' Finset.univ_nonempty (fun n : N ↦ (A n).perronRoot) := by rfl

theorem perronRoot_le_maxProcessSpectralRadius {N : Type*} [Fintype N] [Nonempty N]
    {l : N → Type*} [∀ n, Fintype (l n)]
    (A : ∀ n : N, Matrix (l n) (l n) ℝ) (n : N) :
    (A n).perronRoot ≤ maxProcessSpectralRadius A :=
  Finset.le_sup' (fun k : N ↦ (A k).perronRoot) (Finset.mem_univ n)

theorem exists_perronRoot_eq_maxProcessSpectralRadius {N : Type*} [Fintype N] [Nonempty N]
    {l : N → Type*} [∀ n, Fintype (l n)]
    (A : ∀ n : N, Matrix (l n) (l n) ℝ) :
    ∃ n : N, (A n).perronRoot = maxProcessSpectralRadius A := by
  obtain ⟨n, _, hn⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : N ↦ (A k).perronRoot)
  exact ⟨n, hn.symm⟩

theorem maxProcessSpectralRadius_nonneg {N : Type*} [Fintype N] [Nonempty N]
    {l : N → Type*} [∀ n, Fintype (l n)]
    (A : ∀ n : N, Matrix (l n) (l n) ℝ) :
    0 ≤ maxProcessSpectralRadius A := by
  obtain ⟨n₀⟩ := ‹Nonempty N›
  exact (Matrix.perronRoot_nonneg (A n₀)).trans (perronRoot_le_maxProcessSpectralRadius A n₀)

end PacketDropMatrixAndGreedySelection

/-! ### 2. Entrywise Monotonicity of Nonnegative Matrix Powers and Spectral Radius -/

section NonnegSpectralMonotonicity

variable {ι : Type*} [Fintype ι]

/-- If $0 \le A \le A'$ and $0 \le B \le B'$ entrywise, then $0 \le A B \le A' B'$ entrywise. -/
theorem mul_le_mul_of_nonneg_of_le {A A' B B' : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hAA' : ∀ i j, A i j ≤ A' i j) (hBB' : ∀ i j, B i j ≤ B' i j) (i j : ι) :
    (A * B) i j ≤ (A' * B') i j := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul (hAA' i k) (hBB' k j) (hB k j) ((hA i k).trans (hAA' i k))

/-- If $0 \le A \le B$ entrywise, then $0 \le A^k \le B^k$ entrywise for all $k \in \mathbb{N}$. -/
theorem pow_le_pow_of_nonneg_of_le [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) (i j : ι) :
    (A ^ k) i j ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul_of_nonneg_of_le (Matrix.pow_apply_nonneg hA k) hA ih hAB i j

private theorem map_ofReal_pow_eq [DecidableEq ι] (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

/-- **Entrywise monotonicity of the real Perron root**: if $0 \le A \le B$ entrywise, then
$\rho(A) \le \rho(B)$. -/
theorem perronRoot_le_perronRoot_of_nonneg_of_le {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    A.perronRoot ≤ B.perronRoot := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
  refine gelfandRadius_le_of_norm_pow_le 1 fun k ↦ ?_
  rw [one_mul, map_ofReal_pow_eq, map_ofReal_pow_eq, Matrix.linfty_opNorm_def,
    Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup (f := fun x : ι ↦
    ∑ j : ι, ‖((B ^ k).map Complex.ofReal) x j‖₊) (Finset.mem_univ i))
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_sum]
  have hB : ∀ a b, 0 ≤ B a b := fun a b ↦ (hA a b).trans (hAB a b)
  have hnnA (j : ι) : 0 ≤ (A ^ k) i j := Matrix.pow_apply_nonneg hA k i j
  have hnnB (j : ι) : 0 ≤ (B ^ k) i j := Matrix.pow_apply_nonneg hB k i j
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [coe_nnNorm, coe_nnNorm, Matrix.map_apply, Matrix.map_apply, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (hnnA j), Real.norm_of_nonneg (hnnB j)]
  exact pow_le_pow_of_nonneg_of_le hA hAB k i j

end NonnegSpectralMonotonicity

/-! ### 3. Lemma 2: Optimality of AoI-Independent Greedy Frequency Selection
(`\label{lem:greedy}`) -/

section Lemma2GreedySelection

variable {M_tilde M_freq : Type*} [Fintype M_tilde] [DecidableEq M_tilde]

/-- $k$-step consecutive transmission-failure matrix product
$\prod_{s=1}^k (\mathbf{V}(\mathbf{v}(s))\tilde{\mathbf{M}})$ under an arbitrary stationary
AoI-dependent frequency selection rule $\phi \mapsto \mathbf{v}(\phi) \in \mathcal{M}^{\tilde{M}}$
(`\label{sec:nec_policy}`, `\label{eq:Ev2}`). -/
def aoiPolicyFailureProd (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (v : ℕ → M_tilde → M_freq) :
    ℕ → Matrix M_tilde M_tilde ℝ
  | 0 => 1
  | k + 1 => aoiPolicyFailureProd d M_mat v k * (packetDropDiag d (v (k + 1)) * M_mat)

@[simp, grind =]
theorem aoiPolicyFailureProd_zero (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (v : ℕ → M_tilde → M_freq) :
    aoiPolicyFailureProd d M_mat v 0 = 1 := by rfl

@[simp, grind =]
theorem aoiPolicyFailureProd_succ (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (v : ℕ → M_tilde → M_freq) (k : ℕ) :
    aoiPolicyFailureProd d M_mat v (k + 1) =
      aoiPolicyFailureProd d M_mat v k * (packetDropDiag d (v (k + 1)) * M_mat) := by rfl

variable [Fintype M_freq] [Nonempty M_freq]

/-- Under any AoI-independent greedy frequency selection $\mathbf{v}(\phi) \equiv \mathbf{v}^\star$,
the $k$-step failure transition product equals $(\mathbf{V}^\star \tilde{\mathbf{M}})^k$. -/
theorem aoiPolicyFailureProd_const_eq_pow {d : Matrix M_tilde M_freq ℝ}
    {v_star : M_tilde → M_freq} (hv : IsGreedyFreqSelection d v_star)
    (M_mat : Matrix M_tilde M_tilde ℝ) (k : ℕ) :
    aoiPolicyFailureProd d M_mat (fun _ ↦ v_star) k =
      (optimalPacketDropDiag d * M_mat) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [aoiPolicyFailureProd_succ, ih,
      packetDropDiag_eq_optimalPacketDropDiag_of_isGreedyFreqSelection hv, pow_succ]

theorem optimalPacketDropDiag_mul_nonneg {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : ∀ i j, 0 ≤ M_mat i j) (i j : M_tilde) :
    0 ≤ (optimalPacketDropDiag d * M_mat) i j := by
  rw [optimalPacketDropDiag_mul_apply]
  exact mul_nonneg (minDropProb_mem_Icc hd i).1 (hM i j)

theorem optimalPacketDropDiag_mul_le_packetDropDiag_mul
    (d : Matrix M_tilde M_freq ℝ) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : ∀ i j, 0 ≤ M_mat i j) (v₀ : M_tilde → M_freq) (i j : M_tilde) :
    (optimalPacketDropDiag d * M_mat) i j ≤ (packetDropDiag d v₀ * M_mat) i j := by
  rw [optimalPacketDropDiag_mul_apply, packetDropDiag_mul_apply]
  exact mul_le_mul_of_nonneg_right (minDropProb_le d i (v₀ i)) (hM i j)

/-- **Lemma 2, Matrix & Spectral Radius Form (`\label{lem:greedy}`, `\label{eq:freq_selec}`)**:
1. The AoI-independent greedy policy $\nu_i^\star = \pi^\star(\tilde{\mathbf{h}}_i) =
   \arg\min_{m \in \mathcal{M}} d_{i,m}$ minimizes the single-step failure matrix
   $\mathbf{V}(\mathbf{v})\tilde{\mathbf{M}}$ entrywise and minimizes the failure spectral radius
   $\rho(\mathbf{V}(\mathbf{v})\tilde{\mathbf{M}})$ across all
   $\mathbf{v} \in \mathcal{M}^{\tilde{M}}$.
2. For any AoI-dependent frequency selection rule $\phi \mapsto \mathbf{v}(\phi)$, the $k$-step
   consecutive failure matrix `aoiPolicyFailureProd d M_mat v k` is bounded below entrywise by
   $(\mathbf{V}(\mathbf{v}^\star)\tilde{\mathbf{M}})^k$ for all $k \in \mathbb{N}$. -/
theorem lemma2_greedy_optimal {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : ∀ i j, 0 ≤ M_mat i j) :
    IsGreedyFreqSelection d (greedyFreqSelection d) ∧
      (∀ (v₀ : M_tilde → M_freq),
        criticalLambda d M_mat ≤ (packetDropDiag d v₀ * M_mat).perronRoot) ∧
      (∀ (v : ℕ → M_tilde → M_freq) (k : ℕ) (i j : M_tilde),
        ((optimalPacketDropDiag d * M_mat) ^ k) i j ≤
          aoiPolicyFailureProd d M_mat v k i j) := by
  refine ⟨isGreedyFreqSelection_greedyFreqSelection d, fun v₀ ↦ ?_, fun v k ↦ ?_⟩
  · exact perronRoot_le_perronRoot_of_nonneg_of_le
      (optimalPacketDropDiag_mul_nonneg hd hM)
      (optimalPacketDropDiag_mul_le_packetDropDiag_mul d hM v₀)
  · induction k with
    | zero => intro i j; exact le_rfl
    | succ k ih =>
      intro i j
      rw [pow_succ, aoiPolicyFailureProd_succ]
      exact mul_le_mul_of_nonneg_of_le
        (Matrix.pow_apply_nonneg (optimalPacketDropDiag_mul_nonneg hd hM) k)
        (optimalPacketDropDiag_mul_nonneg hd hM)
        ih (optimalPacketDropDiag_mul_le_packetDropDiag_mul d hM (v (k + 1))) i j

private theorem ennreal_ofReal_step_greedy_le {p_star p_pi m : ℝ} {A B : ℝ≥0∞}
    (hp_star : 0 ≤ p_star) (hp_le : p_star ≤ p_pi) (hp_pi_le : p_pi ≤ 1)
    (hm : 0 ≤ m) (hAB : A ≤ B) :
    ENNReal.ofReal ((1 - p_star) * m) * A + ENNReal.ofReal (p_star * m) * B ≤
      ENNReal.ofReal ((1 - p_pi) * m) * A + ENNReal.ofReal (p_pi * m) * B := by
  have hδ : 0 ≤ (p_pi - p_star) * m := mul_nonneg (sub_nonneg.mpr hp_le) hm
  have h1 : ENNReal.ofReal ((1 - p_star) * m) =
      ENNReal.ofReal ((1 - p_pi) * m) + ENNReal.ofReal ((p_pi - p_star) * m) := by
    rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hp_pi_le) hm) hδ]
    congr 1
    ring
  have h2 : ENNReal.ofReal (p_pi * m) =
      ENNReal.ofReal (p_star * m) + ENNReal.ofReal ((p_pi - p_star) * m) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hp_star hm) hδ]
    congr 1
    ring
  rw [h1, h2, add_mul, add_mul]
  have hmid : ENNReal.ofReal ((p_pi - p_star) * m) * A ≤
      ENNReal.ofReal ((p_pi - p_star) * m) * B :=
    mul_le_mul_of_nonneg_left hAB (by positivity)
  calc ENNReal.ofReal ((1 - p_pi) * m) * A + ENNReal.ofReal ((p_pi - p_star) * m) * A +
        ENNReal.ofReal (p_star * m) * B
      = (ENNReal.ofReal ((1 - p_pi) * m) * A + ENNReal.ofReal (p_star * m) * B) +
          ENNReal.ofReal ((p_pi - p_star) * m) * A := by ac_rfl
    _ ≤ (ENNReal.ofReal ((1 - p_pi) * m) * A + ENNReal.ofReal (p_star * m) * B) +
          ENNReal.ofReal ((p_pi - p_star) * m) * B := add_le_add le_rfl hmid
    _ = ENNReal.ofReal ((1 - p_pi) * m) * A +
          (ENNReal.ofReal (p_star * m) * B + ENNReal.ofReal ((p_pi - p_star) * m) * B) := by
        ac_rfl

private theorem singleSensorCurrentCSIKernel_pow_lintegral_mono_and_le
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    {g : ℕ → ℝ} (hg_mono : ∀ a b, 1 ≤ a → a ≤ b → g a ≤ g b)
    (π : ℕ → M_tilde → M_freq) :
    let _ : IsMarkovKernel (singleSensorCurrentCSIKernel d M_mat (fun _ ↦ greedyFreqSelection d)) :=
      isMarkovKernel_singleSensorCurrentCSIKernel _ hd hM
    let _ : IsMarkovKernel (singleSensorCurrentCSIKernel d M_mat π) :=
      isMarkovKernel_singleSensorCurrentCSIKernel π hd hM
    ∀ (t : ℕ),
      (∀ {ϕ₁ ϕ₂ : ℕ}, 1 ≤ ϕ₁ → ϕ₁ ≤ ϕ₂ → ∀ h : M_tilde,
        ∫⁻ p, ENNReal.ofReal (g p.1)
          ∂(((singleSensorCurrentCSIKernel d M_mat (fun _ ↦ greedyFreqSelection d)) ^ t) (ϕ₁, h)) ≤
        ∫⁻ p, ENNReal.ofReal (g p.1)
          ∂(((singleSensorCurrentCSIKernel d M_mat (fun _ ↦ greedyFreqSelection d)) ^ t) (ϕ₂, h))) ∧
      (∀ {ϕ : ℕ}, 1 ≤ ϕ → ∀ h : M_tilde,
        ∫⁻ p, ENNReal.ofReal (g p.1)
          ∂(((singleSensorCurrentCSIKernel d M_mat (fun _ ↦ greedyFreqSelection d)) ^ t) (ϕ, h)) ≤
        ∫⁻ p, ENNReal.ofReal (g p.1)
          ∂(((singleSensorCurrentCSIKernel d M_mat π) ^ t) (ϕ, h))) := by
  dsimp only
  let κStar := singleSensorCurrentCSIKernel d M_mat (fun _ ↦ greedyFreqSelection d)
  let κPi := singleSensorCurrentCSIKernel d M_mat π
  have _ : IsMarkovKernel κStar := isMarkovKernel_singleSensorCurrentCSIKernel _ hd hM
  have _ : IsMarkovKernel κPi := isMarkovKernel_singleSensorCurrentCSIKernel π hd hM
  intro t
  induction t with
  | zero =>
    refine ⟨fun {ϕ₁ ϕ₂} h1 h12 h ↦ ?_, fun h1 h ↦ ?_⟩
    · rw [pow_zero]
      change ∫⁻ p, ENNReal.ofReal (g p.1) ∂(Kernel.id (ϕ₁, h)) ≤
        ∫⁻ p, ENNReal.ofReal (g p.1) ∂(Kernel.id (ϕ₂, h))
      simp only [Kernel.id_apply, lintegral_dirac]
      exact ENNReal.ofReal_le_ofReal (hg_mono _ _ h1 h12)
    · rw [pow_zero, pow_zero]
  | succ t ih =>
    have hpowStar : κStar ^ (t + 1) = (κStar ^ t) ∘ₖ κStar := by
      rw [Kernel.pow_add, pow_one]
    have hpowPi : κPi ^ (t + 1) = (κPi ^ t) ∘ₖ κPi := by
      rw [Kernel.pow_add, pow_one]
    have hmeas : Measurable (fun p : ℕ × M_tilde ↦ ENNReal.ofReal (g p.1)) :=
      Measurable.of_discrete
    have hstepStar (ϕ : ℕ) (h : M_tilde) :
        ∫⁻ p, ENNReal.ofReal (g p.1) ∂((κStar ^ (t + 1)) (ϕ, h)) =
          ∑ h' : M_tilde,
            (ENNReal.ofReal ((1 - minDropProb d h) * M_mat h h') *
                (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κStar ^ t) (1, h'))) +
              ENNReal.ofReal (minDropProb d h * M_mat h h') *
                (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κStar ^ t) (ϕ + 1, h')))) := by
      rw [hpowStar, Kernel.lintegral_comp _ _ _ hmeas]
      dsimp only [κStar]
      rw [lintegral_singleSensorCurrentCSIKernel]
      simp_rw [dropProb_greedyFreqSelection]
    have hstepPi (ϕ : ℕ) (h : M_tilde) :
        ∫⁻ p, ENNReal.ofReal (g p.1) ∂((κPi ^ (t + 1)) (ϕ, h)) =
          ∑ h' : M_tilde,
            (ENNReal.ofReal ((1 - d h (π ϕ h)) * M_mat h h') *
                (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κPi ^ t) (1, h'))) +
              ENNReal.ofReal (d h (π ϕ h) * M_mat h h') *
                (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κPi ^ t) (ϕ + 1, h')))) := by
      rw [hpowPi, Kernel.lintegral_comp _ _ _ hmeas]
      dsimp only [κPi]
      rw [lintegral_singleSensorCurrentCSIKernel]
    refine ⟨fun {ϕ₁ ϕ₂} _ h12 h ↦ ?_, fun {ϕ} h1 h ↦ ?_⟩
    · rw [hstepStar ϕ₁ h, hstepStar ϕ₂ h]
      refine Finset.sum_le_sum fun h' _ ↦ add_le_add le_rfl ?_
      exact mul_le_mul_of_nonneg_left (ih.1 (by omega) (by omega) h') (by positivity)
    · rw [hstepStar ϕ h, hstepPi ϕ h]
      refine Finset.sum_le_sum fun h' _ ↦ ?_
      have hmin_mem := minDropProb_mem_Icc hd h
      have hpi_mem := (isValidDropProbMatrix_def d).mp hd h (π ϕ h)
      have hterm1 :
          ENNReal.ofReal ((1 - minDropProb d h) * M_mat h h') *
              (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κStar ^ t) (1, h'))) +
            ENNReal.ofReal (minDropProb d h * M_mat h h') *
              (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κStar ^ t) (ϕ + 1, h'))) ≤
          ENNReal.ofReal ((1 - d h (π ϕ h)) * M_mat h h') *
              (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κStar ^ t) (1, h'))) +
            ENNReal.ofReal (d h (π ϕ h) * M_mat h h') *
              (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κStar ^ t) (ϕ + 1, h'))) :=
        ennreal_ofReal_step_greedy_le hmin_mem.1 (minDropProb_le d h (π ϕ h)) hpi_mem.2
          (hM.1 h h') (ih.1 le_rfl (by omega) h')
      have hterm2 :
          ENNReal.ofReal ((1 - d h (π ϕ h)) * M_mat h h') *
              (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κStar ^ t) (1, h'))) +
            ENNReal.ofReal (d h (π ϕ h) * M_mat h h') *
              (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κStar ^ t) (ϕ + 1, h'))) ≤
          ENNReal.ofReal ((1 - d h (π ϕ h)) * M_mat h h') *
              (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κPi ^ t) (1, h'))) +
            ENNReal.ofReal (d h (π ϕ h) * M_mat h h') *
              (∫⁻ p, ENNReal.ofReal (g p.1) ∂((κPi ^ t) (ϕ + 1, h'))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (ih.2 le_rfl h') (by positivity))
          (mul_le_mul_of_nonneg_left (ih.2 (by omega) h') (by positivity))
      exact hterm1.trans hterm2

/-- **Lemma 2, Stochastic Dynamic Programming Form (`\label{lem:greedy}`, `draft_v1.tex:492-497`)**:
on the single-sensor virtual current-CSI Markov chain `singleSensorCurrentCSILaw`, for any
nonnegative nondecreasing AoI cost function $g : \mathbb{N} \to \mathbb{R}$ ($g(a) \ge 0$ and
$g(a) \le g(b)$ for $1 \le a \le b$), any AoI-dependent frequency selection rule
$\pi : \mathbb{N} \to \tilde{\mathcal{M}} \to \mathcal{M}$, and any initial state
$(\phi_0, h_0)$ with $\phi_0 \ge 1$, the AoI-independent greedy policy
$\nu_i^\star = \arg\min_{m \in \mathcal{M}} d_{i,m}$ minimizes:
1. the expected cost $\mathbb{E}[g(\phi(t))]$ at every time step $t \in \mathbb{N}$, and
2. the long-term average expected cost
   $\limsup_{T \to \infty} \frac{1}{T} \sum_{t=1}^T \mathbb{E}[g(\phi(t))]$. -/
theorem lemma2_greedy_policy_optimal
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    {g : ℕ → ℝ} (hg_nn : ∀ a, 1 ≤ a → 0 ≤ g a)
    (hg_mono : ∀ a b, 1 ≤ a → a ≤ b → g a ≤ g b)
    (π : ℕ → M_tilde → M_freq) {ϕ₀ : ℕ} (hϕ₀ : 1 ≤ ϕ₀) (h₀ : M_tilde) :
    (∀ t : ℕ,
      singleSensorExpectedCost
        (singleSensorCurrentCSILaw d M_mat (fun _ ↦ greedyFreqSelection d) hd hM ϕ₀ h₀) g t ≤
      singleSensorExpectedCost
        (singleSensorCurrentCSILaw d M_mat π hd hM ϕ₀ h₀) g t) ∧
    sensorLongTermCost
      (singleSensorExpectedCost
        (singleSensorCurrentCSILaw d M_mat (fun _ ↦ greedyFreqSelection d) hd hM ϕ₀ h₀) g) ≤
    sensorLongTermCost
      (singleSensorExpectedCost
        (singleSensorCurrentCSILaw d M_mat π hd hM ϕ₀ h₀) g) := by
  let g' : ℕ → ℝ := fun a ↦ if 1 ≤ a then g a else 0
  have hg'_nn : ∀ a : ℕ, 0 ≤ g' a := fun a ↦ by
    dsimp [g']
    split_ifs with ha
    · exact hg_nn a ha
    · exact le_rfl
  have hexp_eq (π' : ℕ → M_tilde → M_freq) (t : ℕ) :
      singleSensorExpectedCost (singleSensorCurrentCSILaw d M_mat π' hd hM ϕ₀ h₀) g t =
        (∫⁻ p, ENNReal.ofReal (g p.1)
          ∂(((singleSensorCurrentCSIKernel d M_mat π') ^ t) (ϕ₀, h₀))).toReal := by
    let μ := singleSensorCurrentCSILaw d M_mat π' hd hM ϕ₀ h₀
    let _ : IsMarkovKernel (singleSensorCurrentCSIKernel d M_mat π') :=
      isMarkovKernel_singleSensorCurrentCSIKernel π' hd hM
    have hae := singleSensorCurrentCSILaw_ae_aoi_bounds d M_mat π' hd hM ϕ₀ h₀ t
    have hcost_eq : singleSensorExpectedCost μ g t = singleSensorExpectedCost μ g' t := by
      rw [singleSensorExpectedCost_def, singleSensorExpectedCost_def]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω ⟨h1, _⟩
      simp [g', h1 hϕ₀]
    rw [hcost_eq, singleSensorExpectedCost_eq_lintegral_toReal d M_mat π' hd hM ϕ₀ h₀ hg'_nn t]
    congr 1
    have hlint_eq :
        ∫⁻ ω, ENNReal.ofReal (g' (ω t).1) ∂μ =
          ∫⁻ ω, ENNReal.ofReal (g (ω t).1) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with ω ⟨h1, _⟩
      simp [g', h1 hϕ₀]
    rw [hlint_eq]
    have hmap : μ.map (fun ω ↦ ω t) =
        ((singleSensorCurrentCSIKernel d M_mat π') ^ t) (ϕ₀, h₀) := by
      dsimp only [μ]
      rw [singleSensorCurrentCSILaw_def, MeasureTheory.Measure.markovChainLaw_map_eval]
      ext A hA
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        lintegral_dirac' _ (Kernel.measurable_coe _ hA)]
    rw [← hmap,
      MeasureTheory.lintegral_map
        (Measurable.of_discrete (f := fun p : ℕ × M_tilde ↦ ENNReal.ofReal (g p.1)))
        (measurable_pi_apply t)]
  have hfinite (π' : ℕ → M_tilde → M_freq) (t : ℕ) :
      (∫⁻ p, ENNReal.ofReal (g p.1)
        ∂(((singleSensorCurrentCSIKernel d M_mat π') ^ t) (ϕ₀, h₀))) ≠ ⊤ := by
    let μ := singleSensorCurrentCSILaw d M_mat π' hd hM ϕ₀ h₀
    let _ : IsMarkovKernel (singleSensorCurrentCSIKernel d M_mat π') :=
      isMarkovKernel_singleSensorCurrentCSIKernel π' hd hM
    have _ : IsProbabilityMeasure μ :=
      isProbabilityMeasure_singleSensorCurrentCSILaw d M_mat π' hd hM ϕ₀ h₀
    have hae := singleSensorCurrentCSILaw_ae_aoi_bounds d M_mat π' hd hM ϕ₀ h₀ t
    have hmap : μ.map (fun ω ↦ ω t) =
        ((singleSensorCurrentCSIKernel d M_mat π') ^ t) (ϕ₀, h₀) := by
      dsimp only [μ]
      rw [singleSensorCurrentCSILaw_def, MeasureTheory.Measure.markovChainLaw_map_eval]
      ext A hA
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        lintegral_dirac' _ (Kernel.measurable_coe _ hA)]
    rw [← hmap,
      MeasureTheory.lintegral_map
        (Measurable.of_discrete (f := fun p : ℕ × M_tilde ↦ ENNReal.ofReal (g p.1)))
        (measurable_pi_apply t)]
    let B : ℝ := ∑ i ∈ Finset.range (ϕ₀ + t + 1), g' i
    have hle : ∫⁻ ω, ENNReal.ofReal (g (ω t).1) ∂μ ≤ ∫⁻ _ω, ENNReal.ofReal B ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with ω ⟨h1, h2⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have heq_g : g (ω t).1 = g' (ω t).1 := by simp [g', h1 hϕ₀]
      rw [heq_g]
      exact Finset.single_le_sum (fun i _ ↦ hg'_nn i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le h2))
    rw [lintegral_const, measure_univ, mul_one] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hpoint : ∀ t : ℕ,
      singleSensorExpectedCost
        (singleSensorCurrentCSILaw d M_mat (fun _ ↦ greedyFreqSelection d) hd hM ϕ₀ h₀) g t ≤
      singleSensorExpectedCost
        (singleSensorCurrentCSILaw d M_mat π hd hM ϕ₀ h₀) g t := by
    intro t
    rw [hexp_eq _ t, hexp_eq π t]
    exact ENNReal.toReal_mono (hfinite π t)
      ((singleSensorCurrentCSIKernel_pow_lintegral_mono_and_le hd hM hg_mono π t).2 hϕ₀ h₀)
  exact ⟨hpoint, sensorLongTermCost_mono hpoint⟩

end Lemma2GreedySelection

/-! ### 4. Lemma 3: Pre-Cycle Channel State Markov Chain
(`\label{lem:G}`, `\label{g_fun}`, `\label{eq:Xi}`) -/

section Lemma3PreCycleMarkovChain

/-- Estimation cycle sum cost lower bound function (`\label{g_fun}`, Eq. (21)):
$$g(T_k) \triangleq \sum_{j=1}^{T_k} \eta (\rho(\mathbf{A}_n))^{2j}.$$ -/
def cycleCostLowerBound (η ρA : ℝ) (T_k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 T_k, η * ρA ^ (2 * j)

theorem cycleCostLowerBound_def (η ρA : ℝ) (T_k : ℕ) :
    cycleCostLowerBound η ρA T_k = ∑ j ∈ Finset.Icc 1 T_k, η * ρA ^ (2 * j) := by rfl

/-- Inequality (`\label{g_fun}`, Eq. (21)): for any positive cycle length $T_k \ge 1$ and
$\eta \ge 0$,
$$g(T_k) = \sum_{j=1}^{T_k} \eta (\rho(\mathbf{A}_n))^{2j} \ge \eta (\rho(\mathbf{A}_n))^{2 T_k}.$$
-/
theorem cycleCostLowerBound_ge_last_term {η : ℝ} (hη : 0 ≤ η) (ρA : ℝ) {T_k : ℕ}
    (hT : 1 ≤ T_k) :
    η * ρA ^ (2 * T_k) ≤ cycleCostLowerBound η ρA T_k := by
  rw [cycleCostLowerBound_def]
  refine Finset.single_le_sum (f := fun j : ℕ ↦ η * ρA ^ (2 * j))
    (fun j _ ↦ ?_) (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)
  rw [mul_comm 2 j, pow_mul]
  exact mul_nonneg hη (sq_nonneg (ρA ^ j))

variable {M_tilde M_freq : Type*} [Fintype M_tilde] [DecidableEq M_tilde]
  [Fintype M_freq] [Nonempty M_freq]

/-- $j$-step consecutive failure transition matrix $\mathbf{\Xi}(j)$ under optimal frequency
selection (`\label{eq:Xi}`, Eq. (23)):
$$\mathbf{\Xi}(j) = \begin{cases} \mathbf{I}, & j = 0, \\
(\mathbf{V}^\star \tilde{\mathbf{M}})^j, & j > 0. \end{cases}$$ -/
noncomputable def cycleXi (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (j : ℕ) : Matrix M_tilde M_tilde ℝ :=
  if j = 0 then 1 else (optimalPacketDropDiag d * M_mat) ^ j

theorem cycleXi_def (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (j : ℕ) :
    cycleXi d M_mat j =
      if j = 0 then 1 else (optimalPacketDropDiag d * M_mat) ^ j := by rfl

@[simp, grind =]
theorem cycleXi_eq_pow (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (j : ℕ) :
    cycleXi d M_mat j = (optimalPacketDropDiag d * M_mat) ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [cycleXi]
  · simp [cycleXi, hj.ne']

/-- Length-$j$ estimation cycle state transition term
$\tilde{\mathbf{\Xi}}(j) = \mathbf{\Xi}(j-1)(\mathbf{I} - \mathbf{V}^\star)\tilde{\mathbf{M}}$ for
$j \ge 1$ (`\label{lem:G}`). -/
noncomputable def cycleXiTilde (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (j : ℕ) : Matrix M_tilde M_tilde ℝ :=
  cycleXi d M_mat (j - 1) * (1 - optimalPacketDropDiag d) * M_mat

theorem cycleXiTilde_def (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (j : ℕ) :
    cycleXiTilde d M_mat j =
      cycleXi d M_mat (j - 1) * (1 - optimalPacketDropDiag d) * M_mat := by rfl

@[simp, grind =]
theorem cycleXiTilde_succ (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (k : ℕ) :
    cycleXiTilde d M_mat (k + 1) =
      (optimalPacketDropDiag d * M_mat) ^ k * ((1 - optimalPacketDropDiag d) * M_mat) := by
  simp [cycleXiTilde, Matrix.mul_assoc]

/-- Infinite-horizon pre-cycle channel state transition series (`\label{lem:G}`, Eq. (22)):
$$\mathbf{G} = \sum_{j=1}^\infty \tilde{\mathbf{\Xi}}(j) =
\sum_{k=0}^\infty \tilde{\mathbf{\Xi}}(k+1).$$ -/
noncomputable def preCycleMatrixG (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) : Matrix M_tilde M_tilde ℝ :=
  ∑' k : ℕ, cycleXiTilde d M_mat (k + 1)

theorem preCycleMatrixG_def (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) :
    preCycleMatrixG d M_mat = ∑' k : ℕ, cycleXiTilde d M_mat (k + 1) := by rfl

/-- Principal submatrix $\mathbf{G}'$ of $\mathbf{G}$ restricted to the active pre-cycle channel
states $\tilde{\mathcal{M}}_1 \subseteq \tilde{\mathcal{M}}$ (`\label{lem:G}`). -/
noncomputable def preCycleSubmatrixG' (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (M1 : Set M_tilde) : Matrix M1 M1 ℝ :=
  Matrix.submatrixClass (preCycleMatrixG d M_mat) M1

theorem preCycleSubmatrixG'_def (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (M1 : Set M_tilde) :
    preCycleSubmatrixG' d M_mat M1 = Matrix.submatrixClass (preCycleMatrixG d M_mat) M1 := by rfl

/-- Active pre-cycle channel state set $\tilde{\mathcal{M}}_1 \subseteq \tilde{\mathcal{M}}$
(`\label{lem:G}`): the set of cascaded channel states reachable immediately after a successful
packet transmission, i.e., states $k \in \tilde{\mathcal{M}}$ admitting some $r \in
\tilde{\mathcal{M}}$
with $\min_{m \in \mathcal{M}} d_{r,m} < 1$ and $\tilde{\mathbf{M}}_{r,k} > 0$. -/
def activePreCycleStates (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) : Set M_tilde :=
  {k : M_tilde | ∃ r : M_tilde, minDropProb d r < 1 ∧ 0 < M_mat r k}

omit [Fintype M_tilde] [DecidableEq M_tilde] in
theorem activePreCycleStates_def (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) :
    activePreCycleStates d M_mat =
      {k : M_tilde | ∃ r : M_tilde, minDropProb d r < 1 ∧ 0 < M_mat r k} := by rfl

omit [Fintype M_tilde] [DecidableEq M_tilde] in
@[simp, grind =]
theorem mem_activePreCycleStates_iff (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (k : M_tilde) :
    k ∈ activePreCycleStates d M_mat ↔
      ∃ r : M_tilde, minDropProb d r < 1 ∧ 0 < M_mat r k := by rfl

noncomputable instance decidablePred_activePreCycleStates (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) :
    DecidablePred (· ∈ activePreCycleStates d M_mat) :=
  Classical.decPred _

/-- Entrywise expansion of $(\mathbf{I} - \mathbf{V}^\star)\tilde{\mathbf{M}}$. -/
theorem one_sub_optimalPacketDropDiag_mul_apply
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ) (i j : M_tilde) :
    ((1 - optimalPacketDropDiag d) * M_mat) i j = (1 - minDropProb d i) * M_mat i j := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, optimalPacketDropDiag_mul_apply]
  ring

/-- Entrywise nonnegativity of $(\mathbf{I} - \mathbf{V}^\star)\tilde{\mathbf{M}}$ when $d$ is a
valid drop probability matrix and $\tilde{\mathbf{M}}$ is nonnegative. -/
theorem one_sub_optimalPacketDropDiag_mul_nonneg {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : ∀ i j, 0 ≤ M_mat i j) (i j : M_tilde) :
    0 ≤ ((1 - optimalPacketDropDiag d) * M_mat) i j := by
  rw [one_sub_optimalPacketDropDiag_mul_apply]
  exact mul_nonneg (sub_nonneg.mpr (minDropProb_mem_Icc hd i).2) (hM i j)

private theorem cycleXiTilde_succ_nonneg {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : ∀ i j, 0 ≤ M_mat i j) (k : ℕ) (i j : M_tilde) :
    0 ≤ cycleXiTilde d M_mat (k + 1) i j := by
  rw [cycleXiTilde_succ, Matrix.mul_apply]
  exact Finset.sum_nonneg fun r _ ↦
    mul_nonneg (Matrix.pow_apply_nonneg (optimalPacketDropDiag_mul_nonneg hd hM) k i r)
      (one_sub_optimalPacketDropDiag_mul_nonneg hd hM r j)

/-- When $\tilde{\mathbf{M}}$ is row-stochastic and $d_{j,m} \in [0, 1]$, the failure transition
matrix $\mathbf{V}^\star \tilde{\mathbf{M}}$ is row-substochastic. -/
theorem optimalPacketDropDiag_mul_isRowSubstochastic
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde) :
    (optimalPacketDropDiag d * M_mat).IsRowSubstochastic := by
  refine ⟨optimalPacketDropDiag_mul_nonneg hd hM.1, fun i ↦ ?_⟩
  simp_rw [optimalPacketDropDiag_mul_apply, ← Finset.mul_sum,
    sum_row_of_mem_rowStochastic hM i, mul_one]
  exact (minDropProb_mem_Icc hd i).2

/-- When $\tilde{\mathbf{M}}$ is row-stochastic and $d_{j,m} \in [0, 1]$, the critical spectral
radius satisfies $\lambda \le 1$. -/
theorem criticalLambda_le_one {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde) :
    criticalLambda d M_mat ≤ 1 := by
  cases isEmpty_or_nonempty M_tilde with
  | inl _ =>
    rw [criticalLambda_def, Matrix.perronRoot_eq_zero_of_isEmpty]
    exact zero_le_one
  | inr _ =>
    rw [criticalLambda_def]
    refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hsub := optimalPacketDropDiag_mul_isRowSubstochastic hd hM
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt hsub.nonneg Nat.one_pos (M := θ) fun i ↦ by
      rw [pow_one]
      exact (hsub.rowSum_le_one i).trans_lt hθ
    simpa using hlt.le

/-- When $\lambda = \rho(\mathbf{V}^\star \tilde{\mathbf{M}}) < 1$, the series
$\sum_{k=0}^\infty \tilde{\mathbf{\Xi}}(k+1)$ converges to the closed-form matrix
$\mathbf{G} = (\mathbf{I} - \mathbf{V}^\star \tilde{\mathbf{M}})^{-1}
(\mathbf{I} - \mathbf{V}^\star)\tilde{\mathbf{M}}$. -/
theorem hasSum_preCycleMatrixG {d : Matrix M_tilde M_freq ℝ}
    {M_mat : Matrix M_tilde M_tilde ℝ} (hlam : criticalLambda d M_mat < 1) :
    HasSum (fun k : ℕ ↦ cycleXiTilde d M_mat (k + 1))
      (((1 : Matrix M_tilde M_tilde ℝ) - optimalPacketDropDiag d * M_mat)⁻¹ *
        ((1 - optimalPacketDropDiag d) * M_mat)) := by
  have hneumann := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hlam
  have hcont : Continuous
      (fun X : Matrix M_tilde M_tilde ℝ ↦ X * ((1 - optimalPacketDropDiag d) * M_mat)) :=
    continuous_id.matrix_mul continuous_const
  simpa [Function.comp_def, cycleXiTilde_succ] using hneumann.map
    (AddMonoidHom.mk'
      (fun X : Matrix M_tilde M_tilde ℝ ↦ X * ((1 - optimalPacketDropDiag d) * M_mat))
      (fun X Y ↦ Matrix.add_mul X Y _))
    hcont

theorem preCycleMatrixG_eq_inv_mul {d : Matrix M_tilde M_freq ℝ}
    {M_mat : Matrix M_tilde M_tilde ℝ} (hlam : criticalLambda d M_mat < 1) :
    preCycleMatrixG d M_mat =
      ((1 : Matrix M_tilde M_tilde ℝ) - optimalPacketDropDiag d * M_mat)⁻¹ *
        ((1 - optimalPacketDropDiag d) * M_mat) :=
  (hasSum_preCycleMatrixG hlam).tsum_eq

private theorem cycleXiTilde_succ_apply_le_preCycleMatrixG
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : ∀ i j, 0 ≤ M_mat i j)
    (hlam : criticalLambda d M_mat < 1) (k : ℕ) (i j : M_tilde) :
    cycleXiTilde d M_mat (k + 1) i j ≤ preCycleMatrixG d M_mat i j := by
  have hsum : HasSum (fun n : ℕ ↦ cycleXiTilde d M_mat (n + 1) i j)
      (preCycleMatrixG d M_mat i j) := by
    rw [preCycleMatrixG_eq_inv_mul hlam]
    exact (hasSum_preCycleMatrixG hlam).map
      (AddMonoidHom.mk' (fun X : Matrix M_tilde M_tilde ℝ ↦ X i j) (fun _ _ ↦ rfl))
      ((continuous_apply j).comp (continuous_apply i))
  rw [← hsum.tsum_eq]
  exact hsum.summable.le_tsum k (fun n _ ↦ cycleXiTilde_succ_nonneg hd hM n i j)

/-- When $\tilde{\mathbf{M}}$ is row-stochastic, $d_{j,m} \in [0, 1]$, and $\lambda < 1$, the
pre-cycle transition matrix $\mathbf{G}$ is row-stochastic (`\label{lem:G}`). -/
theorem preCycleMatrixG_mem_rowStochastic {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : M_mat ∈ rowStochastic ℝ M_tilde) (hlam : criticalLambda d M_mat < 1) :
    preCycleMatrixG d M_mat ∈ rowStochastic ℝ M_tilde := by
  rw [preCycleMatrixG_eq_inv_mul hlam]
  set B : Matrix M_tilde M_tilde ℝ := optimalPacketDropDiag d * M_mat
  set S : Matrix M_tilde M_tilde ℝ := (1 - optimalPacketDropDiag d) * M_mat
  have hinv_nn : ∀ i j, 0 ≤ ((1 : Matrix M_tilde M_tilde ℝ) - B)⁻¹ i j :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
      (optimalPacketDropDiag_mul_nonneg hd hM.1) hlam
  have hS_nn : ∀ i j, 0 ≤ S i j := one_sub_optimalPacketDropDiag_mul_nonneg hd hM.1
  refine ⟨fun i j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hinv_nn i k) (hS_nn k j), ?_⟩
  have hS_eq : S *ᵥ 1 = (1 - B) *ᵥ 1 := by
    dsimp [S, B]
    rw [Matrix.sub_mul, Matrix.one_mul]
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, one_vecMul_of_mem_rowStochastic hM,
      Matrix.one_mulVec]
  have hunit : IsUnit ((1 : Matrix M_tilde M_tilde ℝ) - B) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one hlam
  rw [← Matrix.mulVec_mulVec, hS_eq, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Any column $j \in \tilde{\mathcal{M}}$ of $\mathbf{G}$ that is never entered upon a successful
transmission (i.e., $[(\mathbf{I} - \mathbf{V}^\star)\tilde{\mathbf{M}}]_{k,j} = 0$ for all $k$) is
identically zero, formalizing the remark in Lemma 3 that columns outside the pre-cycle state set
$\tilde{\mathcal{M}}_1$ vanish (`\label{lem:G}`). -/
theorem preCycleMatrixG_col_eq_zero {d : Matrix M_tilde M_freq ℝ}
    {M_mat : Matrix M_tilde M_tilde ℝ} (hlam : criticalLambda d M_mat < 1) {j : M_tilde}
    (hcol : ∀ k : M_tilde, ((1 - optimalPacketDropDiag d) * M_mat) k j = 0) (i : M_tilde) :
    preCycleMatrixG d M_mat i j = 0 := by
  rw [preCycleMatrixG_eq_inv_mul hlam, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hcol k, mul_zero]

/-- Whenever $\tilde{\mathbf{M}}$ is row-stochastic, $d_{j,m} \in [0, 1]$, and $\lambda < 1$, the
active pre-cycle state set $\tilde{\mathcal{M}}_1$ is nonempty. -/
theorem nonempty_activePreCycleStates [Nonempty M_tilde]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hlam : criticalLambda d M_mat < 1) :
    Nonempty (activePreCycleStates d M_mat) := by
  have hex_lt : ∃ r : M_tilde, minDropProb d r < 1 := by
    by_contra hall
    push Not at hall
    have hv_one : optimalPacketDropDiag d = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have heq1 : minDropProb d i = 1 := le_antisymm (minDropProb_mem_Icc hd i).2 (hall i)
        simp [heq1]
      · simp [optimalPacketDropDiag, packetDropDiag, hij]
    have hlam1 : criticalLambda d M_mat = 1 := by
      rw [criticalLambda_def, hv_one, Matrix.one_mul,
        Matrix.perronRoot_eq_one_of_mem_rowStochastic hM]
    linarith
  obtain ⟨r, hr⟩ := hex_lt
  have hex_k : ∃ k : M_tilde, 0 < M_mat r k := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ k : M_tilde, M_mat r k ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ hno k
    have hsum1 := sum_row_of_mem_rowStochastic hM r
    linarith
  obtain ⟨k, hk⟩ := hex_k
  exact ⟨⟨k, ⟨r, hr, hk⟩⟩⟩

/-- Every column $k \notin \tilde{\mathcal{M}}_1$ outside the active pre-cycle state set vanishes
identically in $\mathbf{G}$. -/
theorem preCycleMatrixG_col_eq_zero_of_not_mem {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : M_mat ∈ rowStochastic ℝ M_tilde) (hlam : criticalLambda d M_mat < 1)
    {k : M_tilde} (hk : k ∉ activePreCycleStates d M_mat) (i : M_tilde) :
    preCycleMatrixG d M_mat i k = 0 := by
  refine preCycleMatrixG_col_eq_zero hlam (fun r ↦ ?_) i
  rw [one_sub_optimalPacketDropDiag_mul_apply]
  by_cases hr : minDropProb d r < 1
  · have hM0 : M_mat r k = 0 := by
      refine le_antisymm ?_ (hM.1 r k)
      by_contra hpos
      push Not at hpos
      exact hk ⟨r, hr, hpos⟩
    rw [hM0, mul_zero]
  · push Not at hr
    have hr1 : minDropProb d r = 1 := le_antisymm (minDropProb_mem_Icc hd r).2 hr
    rw [hr1, sub_self, zero_mul]

/-- When $\tilde{\mathbf{M}}$ is irreducible and $\lambda < 1$, the principal submatrix
$\mathbf{G}'$ on the active pre-cycle state set $\tilde{\mathcal{M}}_1$ is irreducible
(`\label{lem:G}`). -/
theorem isIrreducible_preCycleSubmatrixG' {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : M_mat ∈ rowStochastic ℝ M_tilde) (hM_irr : M_mat.IsIrreducible)
    (hlam : criticalLambda d M_mat < 1) :
    (preCycleSubmatrixG' d M_mat (activePreCycleStates d M_mat)).IsIrreducible := by
  let M1 := activePreCycleStates d M_mat
  let G := preCycleMatrixG d M_mat
  let G' := preCycleSubmatrixG' d M_mat M1
  let B := optimalPacketDropDiag d * M_mat
  let S := (1 - optimalPacketDropDiag d) * M_mat
  have hG_nn : ∀ i j, 0 ≤ G i j := (preCycleMatrixG_mem_rowStochastic hd hM hlam).1
  have hG'_nn : ∀ a b : M1, 0 ≤ G' a b := fun a b ↦ hG_nn a.1 b.1
  rw [Matrix.isIrreducible_iff_forall_transGen hG'_nn]
  intro a b
  obtain ⟨r_b, hr_b_lt, hr_b_pos⟩ := b.2
  have hreach : ∀ (L : ℕ) (u : M_tilde), 0 < (M_mat ^ L) u r_b →
      ∃ w : M1, 0 < G u w.1 ∧ (w = b ∨ Relation.TransGen G'.supportDigraph.Adj w b) := by
    intro L
    induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro u hpow
      by_cases hu_lt : minDropProb d u < 1
      · rcases Nat.eq_zero_or_pos L with rfl | hL_pos
        · have hur : u = r_b := by
            by_contra hne
            simp [hne] at hpow
          subst hur
          have hS_pos : 0 < S u b.1 := by
            dsimp [S]
            rw [one_sub_optimalPacketDropDiag_mul_apply]
            exact mul_pos (sub_pos.mpr hr_b_lt) hr_b_pos
          have hG_pos : 0 < G u b.1 := by
            refine lt_of_lt_of_le ?_
              (cycleXiTilde_succ_apply_le_preCycleMatrixG hd hM.1 hlam 0 u b.1)
            simpa [cycleXiTilde_succ, S] using hS_pos
          exact ⟨b, hG_pos, Or.inl rfl⟩
        · obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL_pos.ne'
          rw [pow_succ', Matrix.mul_apply] at hpow
          have hex_y : ∃ y : M_tilde, 0 < M_mat u y * (M_mat ^ L') y r_b := by
            by_contra hno
            push Not at hno
            have hle0 : ∑ y : M_tilde, M_mat u y * (M_mat ^ L') y r_b ≤ 0 :=
              Finset.sum_nonpos fun y _ ↦ hno y
            linarith
          obtain ⟨y, hprod_pos⟩ := hex_y
          have hMy_pos : 0 < M_mat u y := pos_of_mul_pos_left hprod_pos
            (Matrix.pow_apply_nonneg hM.1 L' y r_b)
          have hpow'_pos : 0 < (M_mat ^ L') y r_b := pos_of_mul_pos_right hprod_pos (hM.1 u y)
          have hyM1 : y ∈ M1 := ⟨u, hu_lt, hMy_pos⟩
          have hS_pos : 0 < S u y := by
            dsimp [S]
            rw [one_sub_optimalPacketDropDiag_mul_apply]
            exact mul_pos (sub_pos.mpr hu_lt) hMy_pos
          have hG_pos : 0 < G u y := by
            refine lt_of_lt_of_le ?_
              (cycleXiTilde_succ_apply_le_preCycleMatrixG hd hM.1 hlam 0 u y)
            simpa [cycleXiTilde_succ, S] using hS_pos
          obtain ⟨w₁, hGw₁, hw₁b⟩ := ih L' (Nat.lt_succ_self L') y hpow'_pos
          have hadj₁ : G'.supportDigraph.Adj ⟨y, hyM1⟩ w₁ :=
            (Matrix.supportDigraph_adj G' ⟨y, hyM1⟩ w₁).mpr hGw₁
          refine ⟨⟨y, hyM1⟩, hG_pos, Or.inr ?_⟩
          rcases hw₁b with rfl | htr
          · exact Relation.TransGen.single hadj₁
          · exact Relation.TransGen.head hadj₁ htr
      · push Not at hu_lt
        have hu1 : minDropProb d u = 1 := le_antisymm (minDropProb_mem_Icc hd u).2 hu_lt
        rcases Nat.eq_zero_or_pos L with rfl | hL_pos
        · have hur : u = r_b := by
            by_contra hne
            simp [hne] at hpow
          subst hur
          linarith
        · obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL_pos.ne'
          rw [pow_succ', Matrix.mul_apply] at hpow
          have hex_y : ∃ y : M_tilde, 0 < M_mat u y * (M_mat ^ L') y r_b := by
            by_contra hno
            push Not at hno
            have hle0 : ∑ y : M_tilde, M_mat u y * (M_mat ^ L') y r_b ≤ 0 :=
              Finset.sum_nonpos fun y _ ↦ hno y
            linarith
          obtain ⟨y, hprod_pos⟩ := hex_y
          have hMy_pos : 0 < M_mat u y := pos_of_mul_pos_left hprod_pos
            (Matrix.pow_apply_nonneg hM.1 L' y r_b)
          have hpow'_pos : 0 < (M_mat ^ L') y r_b := pos_of_mul_pos_right hprod_pos (hM.1 u y)
          obtain ⟨w, hGyw, hwb⟩ := ih L' (Nat.lt_succ_self L') y hpow'_pos
          have hex_k : ∃ k : ℕ, 0 < cycleXiTilde d M_mat (k + 1) y w.1 := by
            by_contra hno
            push Not at hno
            have hsum0 : G y w.1 = 0 := by
              have hhas : HasSum (fun k : ℕ ↦ cycleXiTilde d M_mat (k + 1) y w.1) (G y w.1) := by
                dsimp only [G]
                rw [preCycleMatrixG_eq_inv_mul hlam]
                exact (hasSum_preCycleMatrixG hlam).map
                  (AddMonoidHom.mk' (fun X : Matrix M_tilde M_tilde ℝ ↦ X y w.1) (fun _ _ ↦ rfl))
                  ((continuous_apply w.1).comp (continuous_apply y))
              have h0 : (fun k : ℕ ↦ cycleXiTilde d M_mat (k + 1) y w.1) = fun _ ↦ 0 :=
                funext fun k ↦ le_antisymm (hno k) (cycleXiTilde_succ_nonneg hd hM.1 k y w.1)
              have hzero : HasSum (fun k : ℕ ↦ cycleXiTilde d M_mat (k + 1) y w.1) 0 := by
                rw [h0]
                exact hasSum_zero
              exact hhas.unique hzero
            linarith
          obtain ⟨k, hk⟩ := hex_k
          have hBuy_pos : 0 < B u y := by
            dsimp [B]
            rw [optimalPacketDropDiag_mul_apply, hu1, one_mul]
            exact hMy_pos
          have hnext_pos : 0 < cycleXiTilde d M_mat (k + 2) u w.1 := by
            have hdecomp : cycleXiTilde d M_mat (k + 2) =
                B * cycleXiTilde d M_mat (k + 1) := by
              simp [cycleXiTilde_succ, B, pow_succ', Matrix.mul_assoc]
            rw [hdecomp, Matrix.mul_apply]
            refine lt_of_lt_of_le (mul_pos hBuy_pos hk) ?_
            exact Finset.single_le_sum
              (fun z _ ↦ mul_nonneg (optimalPacketDropDiag_mul_nonneg hd hM.1 u z)
                (cycleXiTilde_succ_nonneg hd hM.1 k z w.1))
              (Finset.mem_univ y)
          have hGuw : 0 < G u w.1 :=
            lt_of_lt_of_le hnext_pos
              (cycleXiTilde_succ_apply_le_preCycleMatrixG hd hM.1 hlam (k + 1) u w.1)
          exact ⟨w, hGuw, hwb⟩
  obtain ⟨L, _, hpow_a⟩ := hM_irr.hasAccess a.1 r_b
  obtain ⟨w, hGaw, hwb⟩ := hreach L a.1 hpow_a
  have hadj : G'.supportDigraph.Adj a w :=
    (Matrix.supportDigraph_adj G' a w).mpr hGaw
  rcases hwb with rfl | htr
  · exact Relation.TransGen.single hadj
  · exact Relation.TransGen.head hadj htr

/-- **Lemma 3 (`\label{lem:G}`)**: if $\tilde{\mathbf{M}}$ is irreducible and row-stochastic,
$d_{j,m} \in [0, 1]$, and $\lambda < 1$, then on the active pre-cycle state set
$\tilde{\mathcal{M}}_1 = \mathrm{activePreCycleStates}\,d\,\tilde{\mathbf{M}}$:
1. the principal submatrix $\mathbf{G}' =
   \mathrm{preCycleSubmatrixG'}\,d\,\tilde{\mathbf{M}}\,\tilde{\mathcal{M}}_1$ is a
   row-stochastic transition matrix on $\tilde{\mathcal{M}}_1$, and
2. there exists a unique strictly positive stationary distribution
   $\bm{\beta} : \tilde{\mathcal{M}}_1 \to \mathbb{R}$ satisfying $\beta_i > 0$ for all
   $i \in \tilde{\mathcal{M}}_1$, $\sum_{i \in \tilde{\mathcal{M}}_1} \beta_i = 1$, and
   $\bm{\beta}^\top \mathbf{G}' = \bm{\beta}^\top$. -/
theorem lemma3_preCycleSubmatrixG'_stationary [Nonempty M_tilde]
    {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : M_mat ∈ rowStochastic ℝ M_tilde) (hM_irr : M_mat.IsIrreducible)
    (hlam : criticalLambda d M_mat < 1) :
    let _ : Nonempty (activePreCycleStates d M_mat) :=
      nonempty_activePreCycleStates hd hM hlam
    preCycleSubmatrixG' d M_mat (activePreCycleStates d M_mat) ∈ rowStochastic ℝ _ ∧
      ∃! β : activePreCycleStates d M_mat → ℝ,
        (∀ i, 0 < β i) ∧ (∑ i, β i = 1) ∧
          β ᵥ* preCycleSubmatrixG' d M_mat (activePreCycleStates d M_mat) = β := by
  let _ : Nonempty (activePreCycleStates d M_mat) :=
    nonempty_activePreCycleStates hd hM hlam
  let M1 := activePreCycleStates d M_mat
  have hG := preCycleMatrixG_mem_rowStochastic hd hM hlam
  have hG' : preCycleSubmatrixG' d M_mat M1 ∈ rowStochastic ℝ M1 := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ hG.1 i.1 j.1, fun i ↦ ?_⟩
    have hmap : ∑ j : M1, preCycleSubmatrixG' d M_mat M1 i j =
        ∑ j ∈ (Finset.univ : Finset M1).map ⟨Subtype.val, Subtype.coe_injective⟩,
          preCycleMatrixG d M_mat i.1 j := by
      rw [Finset.sum_map]; rfl
    rw [hmap, ← sum_row_of_mem_rowStochastic hG i.1]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    refine preCycleMatrixG_col_eq_zero_of_not_mem hd hM hlam (fun hjM1 ↦ hj ?_) i.1
    exact Finset.mem_map.mpr ⟨⟨j, hjM1⟩, Finset.mem_univ _, rfl⟩
  have hirr := isIrreducible_preCycleSubmatrixG' hd hM hM_irr hlam
  exact ⟨hG', Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hG' hirr⟩

/-- **Counterexample to the zero-column and aperiodicity claims in Lemma 3
(`draft_v1.tex:511,515`)**: for the 3-state irreducible aperiodic Markov chain
$\tilde{\mathbf{M}} = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1/2 & 0 & 1/2 \end{pmatrix}$ and
drop vector $\mathbf{d} = (0, 0, 1)^\top$ ($\lambda = 1/2 < 1$):
1. state $2$ has $\min_m d_{2,m} = 1$ yet $[\mathbf{G}]_{1,2} = 1 \ne 0$
   (refuting `draft_v1.tex:511`),
2. state $0$ has $\min_m d_{0,m} = 0 < 1$ yet column $0$ of $\mathbf{G}$ is identically zero, and
3. the active pre-cycle submatrix $\mathbf{G}'$ on $\tilde{\mathcal{M}}_1 = \{1, 2\}$ is the
   $2 \times 2$ cyclic swap matrix of period $2$ (refuting aperiodicity in `draft_v1.tex:515`). -/
theorem lemma3_counterexample_zero_col_and_periodic :
    let M_mat : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1 / 2, 0, 1 / 2]]
    let d : Matrix (Fin 3) (Fin 1) ℝ :=
      Matrix.of ![![0], ![0], ![1]]
    IsValidDropProbMatrix d ∧
      M_mat ∈ rowStochastic ℝ (Fin 3) ∧
      M_mat.IsIrreducible ∧
      Matrix.matrixPeriod M_mat = 1 ∧
      criticalLambda d M_mat = 1 / 2 ∧
      criticalLambda d M_mat < 1 ∧
      (minDropProb d 2 = 1 ∧ preCycleMatrixG d M_mat 1 2 = 1) ∧
      (minDropProb d 0 = 0 ∧ ∀ i : Fin 3, preCycleMatrixG d M_mat i 0 = 0) ∧
      Matrix.matrixPeriod (preCycleSubmatrixG' d M_mat (activePreCycleStates d M_mat)) = 2 := by
  let M_mat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1 / 2, 0, 1 / 2]]
  let d : Matrix (Fin 3) (Fin 1) ℝ :=
    Matrix.of ![![0], ![0], ![1]]
  have hd : IsValidDropProbMatrix d := by
    rw [isValidDropProbMatrix_def]
    intro j m
    fin_cases j <;> fin_cases m <;> norm_num [d]
  have hM : M_mat ∈ rowStochastic ℝ (Fin 3) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [M_mat]
    · fin_cases i <;> simp [Fin.sum_univ_three, M_mat]; norm_num
  have hmin0 : minDropProb d 0 = 0 := by
    rw [minDropProb_def]
    simp [d]
  have hmin1 : minDropProb d 1 = 0 := by
    rw [minDropProb_def]
    simp [d]
  have hmin2 : minDropProb d 2 = 1 := by
    rw [minDropProb_def]
    simp [d]
  have hM_irr : M_mat.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_transGen hM.1]
    have h01 : M_mat.supportDigraph.Adj 0 1 := by simp [M_mat]
    have h12 : M_mat.supportDigraph.Adj 1 2 := by simp [M_mat]
    have h20 : M_mat.supportDigraph.Adj 2 0 := by norm_num [M_mat]
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.TransGen.head h01 (Relation.TransGen.head h12 (Relation.TransGen.single h20))
    · exact Relation.TransGen.single h01
    · exact Relation.TransGen.head h01 (Relation.TransGen.single h12)
    · exact Relation.TransGen.head h12 (Relation.TransGen.single h20)
    · exact Relation.TransGen.head h12 (Relation.TransGen.head h20 (Relation.TransGen.single h01))
    · exact Relation.TransGen.single h12
    · exact Relation.TransGen.single h20
    · exact Relation.TransGen.head h20 (Relation.TransGen.single h01)
    · exact Relation.TransGen.head h20 (Relation.TransGen.head h01 (Relation.TransGen.single h12))
  have hM_per : Matrix.matrixPeriod M_mat = 1 :=
    Matrix.matrixPeriod_eq_one_of_pos_diag hM_irr ⟨2, by norm_num [M_mat]⟩
  let B : Matrix (Fin 3) (Fin 3) ℝ := optimalPacketDropDiag d * M_mat
  have hB_eq : B = Matrix.of ![![0, 0, 0], ![0, 0, 0], ![1 / 2, 0, 1 / 2]] := by
    ext i j
    dsimp [B]
    rw [optimalPacketDropDiag_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [hmin0, hmin1, hmin2, M_mat]
  have hB_pow : ∀ k : ℕ, 1 ≤ k →
      B ^ k = Matrix.of ![![0, 0, 0], ![0, 0, 0], ![(1 / 2 : ℝ) ^ k, 0, (1 / 2 : ℝ) ^ k]] := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_one, hB_eq]
    | succ m ih =>
      have hidx : 1 + (m + 1) = (1 + m) + 1 := by omega
      rw [hidx, pow_succ, ih (by omega), hB_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hlam_eq : criticalLambda d M_mat = 1 / 2 := by
    rw [criticalLambda_def]
    change B.perronRoot = 1 / 2
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
      have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ
      have hdiv_lt : (1 / 2 : ℝ) / θ < 1 := (div_lt_one hθ_pos).mpr hθ
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hdiv_lt
      let p : ℕ := N + 1
      have hp_pos : 0 < p := Nat.succ_pos N
      have hlt_pow : (1 / 2 : ℝ) ^ N < θ ^ p := by
        rw [div_pow, div_lt_iff₀ (pow_pos hθ_pos N)] at hN
        have hθ_p : θ ^ p = θ ^ N * θ := pow_succ θ N
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N, pow_pos hθ_pos N]
      have hrow_lt : ∀ i : Fin 3, ∑ j : Fin 3, (B ^ p) i j < θ ^ p := by
        intro i
        rw [hB_pow p hp_pos]
        fin_cases i
        · simp [Fin.sum_univ_three, pow_pos hθ_pos p]
        · simp [Fin.sum_univ_three, pow_pos hθ_pos p]
        · simp [Fin.sum_univ_three]
          have hhalf : (1 / 2 : ℝ) ^ p + (1 / 2 : ℝ) ^ p = (1 / 2) ^ N := by
            dsimp [p]
            rw [pow_succ']
            ring
          have hinv_eq : (2 ^ p : ℝ)⁻¹ = (1 / 2 : ℝ) ^ p := by rw [one_div, inv_pow]
          linarith
      exact le_of_pow_le_pow_left₀ hp_pos.ne' hθ_pos.le
        (Matrix.perronRoot_lt_of_pow_rowSum_lt
          (optimalPacketDropDiag_mul_nonneg hd hM.1) hp_pos hrow_lt).le
    · let u : Fin 3 → ℝ := ![0, 0, 1]
      have hu_nn : 0 ≤ u := fun i ↦ by fin_cases i <;> simp [u]
      have hu_ne : u ≠ 0 := fun h ↦ by
        have := congrFun h 2
        simp [u] at this
      have hBu : B *ᵥ u = (1 / 2 : ℝ) • u := by
        ext i
        rw [hB_eq]
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u]
      have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec
        (optimalPacketDropDiag_mul_nonneg hd hM.1) hu_nn hu_ne (le_of_eq hBu.symm)
      change ENNReal.ofReal (1 / 2) ≤ spectralRadius ℂ (B.map Complex.ofReal) at hspec
      rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot B] at hspec
      exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg B)).mp hspec
  have hlam_lt : criticalLambda d M_mat < 1 := by linarith
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 2]]
  have hC_inv : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - B)⁻¹ = C := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [hB_eq]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, C] <;> norm_num
  have hG_eq : preCycleMatrixG d M_mat =
      Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 1, 0]] := by
    rw [preCycleMatrixG_eq_inv_mul hlam_lt]
    change ((1 : Matrix (Fin 3) (Fin 3) ℝ) - B)⁻¹ * ((1 - optimalPacketDropDiag d) * M_mat) = _
    rw [hC_inv]
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [one_sub_optimalPacketDropDiag_mul_apply]
    simp only [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [C, M_mat, hmin0, hmin1, hmin2]
  have hG12 : preCycleMatrixG d M_mat 1 2 = 1 := by simp [hG_eq]
  have hGi0 : ∀ i : Fin 3, preCycleMatrixG d M_mat i 0 = 0 := by
    intro i
    fin_cases i <;> simp [hG_eq]
  have hM1_mem : (1 : Fin 3) ∈ activePreCycleStates d M_mat :=
    ⟨0, by linarith, by norm_num [M_mat]⟩
  have hM2_mem : (2 : Fin 3) ∈ activePreCycleStates d M_mat :=
    ⟨1, by linarith, by norm_num [M_mat]⟩
  have hM0_not_mem : (0 : Fin 3) ∉ activePreCycleStates d M_mat := by
    rintro ⟨r, hr, hpos⟩
    fin_cases r <;> norm_num [M_mat, hmin2] at hr <;> norm_num [M_mat] at hpos
  let G' := preCycleSubmatrixG' d M_mat (activePreCycleStates d M_mat)
  let x₁ : activePreCycleStates d M_mat := ⟨1, hM1_mem⟩
  let x₂ : activePreCycleStates d M_mat := ⟨2, hM2_mem⟩
  have hx₁₂ : x₁ ≠ x₂ := by
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    exact fun h ↦ h12 (congrArg Subtype.val h)
  have hx₂₁ : x₂ ≠ x₁ := hx₁₂.symm
  have hG'_irr : G'.IsIrreducible :=
    isIrreducible_preCycleSubmatrixG' hd hM hM_irr hlam_lt
  have hG'_elem : G' x₁ x₁ = 0 ∧ G' x₁ x₂ = 1 ∧ G' x₂ x₁ = 1 ∧ G' x₂ x₂ = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [G']; rw [preCycleSubmatrixG'_def, Matrix.submatrixClass_apply]
       simp [hG_eq, x₁, x₂])
  have huniv_M1 : (Finset.univ : Finset (activePreCycleStates d M_mat)) = {x₁, x₂} := by
    ext ⟨y, hy⟩
    fin_cases y
    · exact absurd hy hM0_not_mem
    · simp [x₁]
    · simp [x₂]
  have hG'_sq : G' ^ 2 = 1 := by
    rw [sq]
    ext a b
    rw [Matrix.mul_apply, huniv_M1, Finset.sum_pair hx₁₂]
    rcases a with ⟨ya, hya⟩; rcases b with ⟨yb, hyb⟩
    fin_cases ya <;> fin_cases yb
    · exact absurd hya hM0_not_mem
    · exact absurd hya hM0_not_mem
    · exact absurd hya hM0_not_mem
    · exact absurd hyb hM0_not_mem
    · change G' x₁ x₁ * G' x₁ x₁ + G' x₁ x₂ * G' x₂ x₁ = (1 : Matrix _ _ ℝ) x₁ x₁
      simp [hG'_elem]
    · change G' x₁ x₁ * G' x₁ x₂ + G' x₁ x₂ * G' x₂ x₂ = (1 : Matrix _ _ ℝ) x₁ x₂
      simp [hG'_elem, hx₁₂]
    · exact absurd hyb hM0_not_mem
    · change G' x₂ x₁ * G' x₁ x₁ + G' x₂ x₂ * G' x₂ x₁ = (1 : Matrix _ _ ℝ) x₂ x₁
      simp [hG'_elem, hx₂₁]
    · change G' x₂ x₁ * G' x₁ x₂ + G' x₂ x₂ * G' x₂ x₂ = (1 : Matrix _ _ ℝ) x₂ x₂
      simp [hG'_elem]
  have hG'_per : Matrix.matrixPeriod G' = 2 := by
    rw [Matrix.matrixPeriod_eq_statePeriod hG'_irr x₁]
    refine Nat.dvd_antisymm ?_ ?_
    · exact Matrix.statePeriod_dvd_of_pow_pos (by norm_num)
        (by rw [hG'_sq]; simp)
    · rw [Matrix.dvd_statePeriod_iff]
      intro k _ hk_pos
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm, ← two_mul]
        exact dvd_mul_right 2 m
      · rw [hm, pow_add, pow_mul, hG'_sq, one_pow, one_mul, pow_one, hG'_elem.1] at hk_pos
        exact absurd hk_pos (lt_irrefl 0)
  exact ⟨hd, hM, hM_irr, hM_per, hlam_eq, hlam_lt, ⟨hmin2, hG12⟩, ⟨hmin0, hGi0⟩, hG'_per⟩

/-- **Semi-Markov realization of the Lemma 3 counterexample**: the 3-state transition matrix
`M_mat` in `lemma3_counterexample_zero_col_and_periodic` arises literally as the
$\bar{\varDelta} = 1$ degenerate case of `cascadedTransitionMatrix` on `Fin 3 × Fin 1` with the
deterministic holding distribution $\psi_i(1) = 1$, confirming every Section II-B semi-Markov
standing assumption holds and identifying `cascadedTransitionMatrix M_mat ψ` with `M_mat` under
`finProdFinEquiv : Fin 3 × Fin 1 ≃ Fin 3`. -/
theorem lemma3_counterexample_semiMarkov_realization :
    let M_mat : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1 / 2, 0, 1 / 2]]
    let ψ : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
    M_mat ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ i δ, 0 ≤ ψ i δ) ∧
      (∀ i : Fin 3, ∑ δ : Fin 1, ψ i δ = 1) ∧
      (∀ (i : Fin 3) (δ : Fin 1), δ.val + 1 = 1 → ψ i δ ≠ 0) ∧
      cascadedTransitionMatrix M_mat ψ ∈ rowStochastic ℝ (Fin 3 × Fin 1) ∧
      (∀ i j : Fin 3, cascadedTransitionMatrix M_mat ψ (i, 0) (j, 0) = M_mat i j) ∧
      Matrix.reindex finProdFinEquiv finProdFinEquiv (cascadedTransitionMatrix M_mat ψ) =
        M_mat := by
  let M_mat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1 / 2, 0, 1 / 2]]
  let ψ : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hM : M_mat ∈ rowStochastic ℝ (Fin 3) :=
    lemma3_counterexample_zero_col_and_periodic.2.1
  have hψ_nn : ∀ i δ, 0 ≤ ψ i δ := fun _ _ ↦ zero_le_one
  have hψ_sum : ∀ i : Fin 3, ∑ δ : Fin 1, ψ i δ = 1 := fun _ ↦ by simp [ψ]
  have hψ_max : ∀ (i : Fin 3) (δ : Fin 1), δ.val + 1 = 1 → ψ i δ ≠ 0 :=
    fun _ _ _ ↦ one_ne_zero
  have hcasc_sto : cascadedTransitionMatrix M_mat ψ ∈ rowStochastic ℝ (Fin 3 × Fin 1) :=
    cascadedTransitionMatrix_mem_rowStochastic hM hψ_nn hψ_max
  have hcasc_entry : ∀ i j : Fin 3,
      cascadedTransitionMatrix M_mat ψ (i, 0) (j, 0) = M_mat i j :=
    fun i j ↦ cascadedTransitionMatrix_fin_one M_mat ψ (fun _ ↦ one_ne_zero) i j
  have hreindex : Matrix.reindex finProdFinEquiv finProdFinEquiv
      (cascadedTransitionMatrix M_mat ψ) = M_mat := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hinv : ∀ k : Fin 3,
        (finProdFinEquiv (m := 3) (n := 1)).symm k = (k, 0) := by
      intro k
      apply (finProdFinEquiv (m := 3) (n := 1)).injective
      rw [Equiv.apply_symm_apply]
      fin_cases k <;> decide
    rw [hinv i, hinv j, hcasc_entry i j]
  exact ⟨hM, hψ_nn, hψ_sum, hψ_max, hcasc_sto, hcasc_entry, hreindex⟩

end Lemma3PreCycleMarkovChain

end Papers.arxiv_2203_16826
