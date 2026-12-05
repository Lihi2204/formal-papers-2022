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

public import Papers.arxiv_2203_16826.StabilityDelayedCSI

/-!
# Section IV Numerical Examples and Joint Non-Vacuity Witnesses

This module formalizes the 3-sensor-2-frequency $8 \times 8$ semi-Markov numerical system of
Section IV (`\label{sec:num}`, `draft_v1.tex:622-676`, Fig. 3) of Wanchun Liu, Daniel E. Quevedo,
Branka Vucetic, and Yonghui Li, *"Stability Conditions for Remote State Estimation of Multiple
Systems over Semi-Markov Fading Channels"* (`arXiv:2203.16826v1`):

1. **Process dynamics and steady-state local Kalman filters**:
   `numericalProcessMatrix` ($\rho(\mathbf{A}_1) = 1.5, \rho(\mathbf{A}_2) = 1.2,
   \rho(\mathbf{A}_3) = 1.1$, `numericalProcessMatrix_perronRoots`), `numericalProcessNoise`
   ($\mathbf{W}_n \succ 0$), `numericalMeasurementMatrix` ($\mathbf{C}_n = \mathbf{I}_1$),
   `numericalMeasurementNoise` ($\mathbf{Z}_n \succ 0$), and concrete steady-state local Kalman
   filter error covariances `numericalSteadyStateCov` ($\bar{\mathbf{P}}_n \succ 0$) satisfying the
   steady-state Riccati fixed-point equation `IsSteadyStateLocalKF`
   (`isSteadyStateLocalKF_numericalSystem`).
2. **Base and cascaded semi-Markov channel matrices**:
   `numericalBaseMatrixVerbatim` (row 4 sums to $1.1$, so
   `numericalBaseMatrixVerbatim_not_mem_rowStochastic`), its normalized row-stochastic counterpart
   `numericalBaseMatrix` (`numericalBaseMatrix_mem_rowStochastic`), `numericalHoldingDist`,
   `holdingHazardProb_numericalHoldingDist`, and the $8 \times 8$ cascaded transition matrix
   `numericalCascadedMatrix` (`numericalCascadedMatrix_mem_rowStochastic`,
   `numericalCascadedMatrix_isIrreducible` for $\tilde{\psi}_1 \in (0, 1)$).
3. **Optimal packet drop matrix, Fig. 3 monotonicity, Remark 3 counterexample, and Theorems 1–2**:
   `numericalDropMatrix`, `numerical_optimalPacketDropDiag_entries`,
   `criticalLambda_mono_of_dropProb_le`, `fig3b_stability_region_subset_fig3a`,
   `remark3_left_mul_counterexample_on_sectionIV_system`, and
   `sectionIV_numerical_system_stabilizable` jointly inhabiting `IsSteadyStateLocalKF`,
   `theorem1_main_stability_iff`, and `theorem2_delayedCSI_stability_forall_iff` on genuine
   path-space Markov laws `currentCSILaw` and `delayedCSILaw`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2203_16826

/-! ### 1. Section IV: 3-Sensor-2-Frequency Semi-Markov Numerical System (`\label{sec:num}`) -/

section SectionIVNumericalSystem

/-- State transition matrices $\mathbf{A}_1, \mathbf{A}_2, \mathbf{A}_3$ of the 3 processes in
Section IV (`\label{sec:num}`, `draft_v1.tex:625`) with spectral radii $\rho(\mathbf{A}_1) = 1.5$,
$\rho(\mathbf{A}_2) = 1.2$, and $\rho(\mathbf{A}_3) = 1.1$. -/
noncomputable def numericalProcessMatrix : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ
  | 0 => Matrix.of ![![(3 / 2 : ℝ)]]
  | 1 => Matrix.of ![![(6 / 5 : ℝ)]]
  | 2 => Matrix.of ![![(11 / 10 : ℝ)]]

/-- Process disturbance covariance matrices $\mathbf{W}_n = \mathbf{I}_1 \succ 0$ for the Section IV
3-sensor system. -/
def numericalProcessNoise : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ 1

/-- Sensor measurement matrices $\mathbf{C}_n = \mathbf{I}_1$ for the Section IV 3-sensor system. -/
def numericalMeasurementMatrix : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ 1

/-- Positive-definite measurement noise covariances $\mathbf{Z}_n \succ 0$ matched to each scalar
plant gain $\mathbf{A}_n$ so that $\bar{\mathbf{P}}_n = \mathbf{I}_1$ solves the steady-state
local Kalman filter Riccati equation `IsSteadyStateLocalKF` (`draft_v1.tex:217-220`). -/
noncomputable def numericalMeasurementNoise : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ
  | 0 => Matrix.of ![![(13 / 9 : ℝ)]]
  | 1 => Matrix.of ![![(61 / 36 : ℝ)]]
  | 2 => Matrix.of ![![(221 / 121 : ℝ)]]

/-- Steady-state local Kalman filter error covariance matrices
$\bar{\mathbf{P}}_n = \mathbf{I}_1 \succ 0$ for the Section IV 3-sensor system. -/
def numericalSteadyStateCov : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ 1

theorem posDef_numericalSteadyStateCov (n : Fin 3) :
    (numericalSteadyStateCov n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  simpa [numericalSteadyStateCov, dotProduct] using mul_self_pos.mpr hx0

theorem posDef_numericalProcessNoise (n : Fin 3) :
    (numericalProcessNoise n).PosDef :=
  posDef_numericalSteadyStateCov n

/-- Joint inhabitation of the steady-state local Kalman filter Riccati fixed-point relation
`IsSteadyStateLocalKF` (`\label{sub:1}`, `\label{sec:local}`) for all 3 plants in Section IV. -/
theorem isSteadyStateLocalKF_numericalSystem (n : Fin 3) :
    IsSteadyStateLocalKF (numericalProcessMatrix n) (numericalProcessNoise n)
      (numericalMeasurementMatrix n) (numericalMeasurementNoise n) (numericalSteadyStateCov n) := by
  have hscalar (a z : ℝ) (hden : a ^ 2 + 1 + z ≠ 0)
      (hric : (1 - (a ^ 2 + 1) * (a ^ 2 + 1 + z)⁻¹) * (a ^ 2 + 1) = 1) :
      IsSteadyStateLocalKF (Matrix.of ![![a]]) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of ![![z]]) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [isSteadyStateLocalKF_def]
    dsimp only
    rw [lyapunovStep_def, kfUpdateCov_def, kalmanGain_def]
    have hPpred : Matrix.of ![![a]] * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Matrix.of ![![a]])ᵀ + 1 =
        Matrix.of ![![a ^ 2 + 1]] := by
      rw [Matrix.mul_one]
      ext i j; fin_cases i; fin_cases j
      rw [Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.transpose_apply, Matrix.one_apply_eq]
      change a * a + 1 = a ^ 2 + 1
      ring
    have hdenMat : (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.of ![![a ^ 2 + 1]] *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ + Matrix.of ![![z]] =
        Matrix.of ![![a ^ 2 + 1 + z]] := by
      ext i j; fin_cases i; fin_cases j
      simp [add_assoc]
    have hinv : (Matrix.of ![![a ^ 2 + 1 + z]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
        Matrix.of ![![(a ^ 2 + 1 + z)⁻¹]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, hden]
    rw [hPpred, hdenMat, hinv]
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.mul_apply] using hric
  fin_cases n
  · exact hscalar (3 / 2) (13 / 9) (by norm_num) (by norm_num)
  · exact hscalar (6 / 5) (61 / 36) (by norm_num) (by norm_num)
  · exact hscalar (11 / 10) (221 / 121) (by norm_num) (by norm_num)

private theorem perronRoot_fin_one_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ).perronRoot = c := by
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![c]]
  have hnn : ∀ i j : Fin 1, 0 ≤ A i j := fun i j ↦ by
    fin_cases i; fin_cases j; simpa [A] using hc
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt hnn Nat.one_pos (M := θ) fun i ↦ by
      fin_cases i
      simpa [A] using hθ
    simpa using hlt.le
  · refine Matrix.le_perronRoot_of_le_rowSum hnn hc fun i ↦ ?_
    fin_cases i
    simp [A]

/-- The spectral radii of the three processes in Section IV are $\rho(\mathbf{A}_1) = 1.5$,
$\rho(\mathbf{A}_2) = 1.2$, $\rho(\mathbf{A}_3) = 1.1$, and $\rho_{\max} = 1.5$
(`\label{sec:num}`, `draft_v1.tex:625`). -/
theorem numericalProcessMatrix_perronRoots :
    (numericalProcessMatrix 0).perronRoot = 3 / 2 ∧
      (numericalProcessMatrix 1).perronRoot = 6 / 5 ∧
      (numericalProcessMatrix 2).perronRoot = 11 / 10 ∧
      maxProcessSpectralRadius numericalProcessMatrix = 3 / 2 := by
  have h0 : (numericalProcessMatrix 0).perronRoot = 3 / 2 :=
    perronRoot_fin_one_of_nonneg (by norm_num)
  have h1 : (numericalProcessMatrix 1).perronRoot = 6 / 5 :=
    perronRoot_fin_one_of_nonneg (by norm_num)
  have h2 : (numericalProcessMatrix 2).perronRoot = 11 / 10 :=
    perronRoot_fin_one_of_nonneg (by norm_num)
  refine ⟨h0, h1, h2, le_antisymm ?_ ?_⟩
  · rw [maxProcessSpectralRadius_def, Finset.sup'_le_iff]
    intro n _
    fin_cases n <;> dsimp <;> [rw [h0]; rw [h1]; rw [h2]] <;> norm_num
  · simpa [h0] using perronRoot_le_maxProcessSpectralRadius numericalProcessMatrix 0

/-- Verbatim $4 \times 4$ base channel quality transition matrix $\mathbf{M}$ printed in Section IV
(`\label{sec:num}`, `draft_v1.tex:630`): row 4 has entries `[0.3, 0.1, 0.4, 0.3]`. -/
noncomputable def numericalBaseMatrixVerbatim : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 / 10 : ℝ), 2 / 10, 3 / 10, 4 / 10],
              ![2 / 10, 1 / 10, 4 / 10, 3 / 10],
              ![4 / 10, 2 / 10, 1 / 10, 3 / 10],
              ![3 / 10, 1 / 10, 4 / 10, 3 / 10]]

/-- The verbatim matrix `numericalBaseMatrixVerbatim` printed at `draft_v1.tex:630` fails to be
row-stochastic because row 4 (`3 : Fin 4`) sums to $1.1 \ne 1$. -/
theorem numericalBaseMatrixVerbatim_not_mem_rowStochastic :
    numericalBaseMatrixVerbatim ∉ rowStochastic ℝ (Fin 4) := by
  intro hmem
  have hsum := sum_row_of_mem_rowStochastic hmem 3
  have h11 : ∑ j : Fin 4, numericalBaseMatrixVerbatim 3 j = 11 / 10 := by
    norm_num [numericalBaseMatrixVerbatim, Fin.sum_univ_four]
  linarith

/-- Normalized row-stochastic $4 \times 4$ base channel quality transition matrix $\mathbf{M}$ for
Section IV (`\label{sec:num}`, `draft_v1.tex:630`), setting entry $(4,4)$ to $0.2$. -/
noncomputable def numericalBaseMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 / 10 : ℝ), 2 / 10, 3 / 10, 4 / 10],
              ![2 / 10, 1 / 10, 4 / 10, 3 / 10],
              ![4 / 10, 2 / 10, 1 / 10, 3 / 10],
              ![3 / 10, 1 / 10, 4 / 10, 2 / 10]]

theorem numericalBaseMatrix_mem_rowStochastic :
    numericalBaseMatrix ∈ rowStochastic ℝ (Fin 4) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [numericalBaseMatrix]
  · fin_cases i <;> norm_num [numericalBaseMatrix, Fin.sum_univ_four]

theorem numericalBaseMatrix_pos (i j : Fin 4) : 0 < numericalBaseMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [numericalBaseMatrix]

/-- Holding period probability distribution $\psi_i(\delta)$ for $\bar{\varDelta} = 2$ in Section IV
(`draft_v1.tex:640-648`): $\psi_i(1) = \tilde{\psi}_1$ (`δ = 0`) and
$\psi_i(2) = 1 - \tilde{\psi}_1$ (`δ = 1`) for all $i \in \{1, 2, 3, 4\}$. -/
def numericalHoldingDist (ψ₁ : ℝ) : Fin 4 → Fin 2 → ℝ :=
  fun _ δ ↦ if δ.val = 0 then ψ₁ else 1 - ψ₁

/-- For any $\tilde{\psi}_1 \in [0, 1)$, the holding-period hazard probabilities of
`numericalHoldingDist ψ₁` are $\tilde{\psi}_1$ at $\delta = 1$ (`0 : Fin 2`) and $1$ at
$\delta = 2$ (`1 : Fin 2`). -/
theorem holdingHazardProb_numericalHoldingDist {ψ₁ : ℝ} (hψ₁ : ψ₁ < 1) (i : Fin 4) :
    holdingHazardProb (numericalHoldingDist ψ₁) i 0 = ψ₁ ∧
      holdingHazardProb (numericalHoldingDist ψ₁) i 1 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [holdingHazardProb_def, holdingTailProb_def]
    have hfilt : Finset.univ.filter (fun δ' : Fin 2 ↦ (0 : Fin 2) ≤ δ') = Finset.univ := by
      ext d; simp
    rw [hfilt, Fin.sum_univ_two]
    simp [numericalHoldingDist]
  · exact holdingHazardProb_eq_one_of_isMax rfl (by simp [numericalHoldingDist]; linarith)

/-- The $8 \times 8$ cascaded Markov transition matrix $\tilde{\mathbf{M}}$ of Section IV on the
8 states $(\mathbf{h}_1, 1), (\mathbf{h}_1, 2), \dots, (\mathbf{h}_4, 1), (\mathbf{h}_4, 2)$
(`\label{sec:num}`, `draft_v1.tex:649`). -/
noncomputable def numericalCascadedMatrix (ψ₁ : ℝ) :
    Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  cascadedTransitionMatrix numericalBaseMatrix (numericalHoldingDist ψ₁)

/-- For every $\tilde{\psi}_1 \in [0, 1)$, the $8 \times 8$ cascaded matrix
`numericalCascadedMatrix ψ₁` is row-stochastic. -/
theorem numericalCascadedMatrix_mem_rowStochastic {ψ₁ : ℝ}
    (h0 : 0 ≤ ψ₁) (h1 : ψ₁ < 1) :
    numericalCascadedMatrix ψ₁ ∈ rowStochastic ℝ (Fin 4 × Fin 2) := by
  refine cascadedTransitionMatrix_mem_rowStochastic numericalBaseMatrix_mem_rowStochastic
    (fun i δ ↦ ?_) (fun i δ hmax ↦ ?_)
  · fin_cases δ <;> simp [numericalHoldingDist] <;> linarith
  · have hd1 : δ = 1 := Fin.ext (by omega)
    subst hd1
    simp [numericalHoldingDist]
    linarith

/-- For every $\tilde{\psi}_1 \in (0, 1)$, the $8 \times 8$ cascaded matrix
`numericalCascadedMatrix ψ₁` is irreducible (connecting every pair of states in $\le 3$ steps). -/
theorem numericalCascadedMatrix_isIrreducible {ψ₁ : ℝ} (h0 : 0 < ψ₁) (h1 : ψ₁ < 1) :
    (numericalCascadedMatrix ψ₁).IsIrreducible := by
  have hnn : ∀ p q, 0 ≤ numericalCascadedMatrix ψ₁ p q :=
    (numericalCascadedMatrix_mem_rowStochastic h0.le h1).1
  rw [Matrix.isIrreducible_iff_forall_transGen hnn]
  have hto0 (i j : Fin 4) (δ : Fin 2) :
      (numericalCascadedMatrix ψ₁).supportDigraph.Adj (i, δ) (j, 0) := by
    change 0 < numericalCascadedMatrix ψ₁ (i, δ) (j, 0)
    rw [numericalCascadedMatrix, cascadedTransitionMatrix_apply]
    simp only [Fin.val_zero, ↓reduceIte]
    fin_cases δ
    · change 0 < numericalBaseMatrix i j * holdingHazardProb (numericalHoldingDist ψ₁) i 0
      rw [(holdingHazardProb_numericalHoldingDist h1 i).1]
      exact mul_pos (numericalBaseMatrix_pos i j) h0
    · change 0 < numericalBaseMatrix i j * holdingHazardProb (numericalHoldingDist ψ₁) i 1
      rw [(holdingHazardProb_numericalHoldingDist h1 i).2, mul_one]
      exact numericalBaseMatrix_pos i j
  have hstep1 (i : Fin 4) :
      (numericalCascadedMatrix ψ₁).supportDigraph.Adj (i, 0) (i, 1) := by
    change 0 < numericalCascadedMatrix ψ₁ (i, 0) (i, 1)
    rw [numericalCascadedMatrix, cascadedTransitionMatrix_apply]
    simp only [Fin.val_one, Fin.val_zero, zero_add, and_self, ↓reduceIte]
    have hne : ((1 : ℕ) = 0) = False := by decide
    simp only [hne, ↓reduceIte]
    rw [(holdingHazardProb_numericalHoldingDist h1 i).1]
    linarith
  rintro ⟨i, δ⟩ ⟨j, η⟩
  fin_cases η
  · exact Relation.TransGen.single (hto0 i j δ)
  · exact Relation.TransGen.head (hto0 i j δ) (Relation.TransGen.single (hstep1 j))

/-- Packet drop probability matrix $d \in [0, 1]^{8 \times 2}$ for the Section IV 2-frequency system
with quality states $\mathbf{h}_1 = [h_1^{(1)}, h_1^{(2)}]$,
$\mathbf{h}_2 = [h_1^{(1)}, h_2^{(2)}]$, $\mathbf{h}_3 = [h_2^{(1)}, h_1^{(2)}]$, and
$\mathbf{h}_4 = [h_2^{(1)}, h_2^{(2)}]$ (`\label{sec:num}`, `draft_v1.tex:626-629`). -/
def numericalDropMatrix (d11 d12 d21 d22 : ℝ) : Matrix (Fin 4 × Fin 2) (Fin 2) ℝ :=
  fun p m ↦
    match p.1, m with
    | 0, 0 => d11
    | 0, 1 => d21
    | 1, 0 => d11
    | 1, 1 => d22
    | 2, 0 => d12
    | 2, 1 => d21
    | 3, 0 => d12
    | 3, 1 => d22

theorem isValidDropProbMatrix_numericalDropMatrix {d11 d12 d21 d22 : ℝ}
    (hd11 : d11 ∈ Set.Icc (0 : ℝ) 1) (hd12 : d12 ∈ Set.Icc (0 : ℝ) 1)
    (hd21 : d21 ∈ Set.Icc (0 : ℝ) 1) (hd22 : d22 ∈ Set.Icc (0 : ℝ) 1) :
    IsValidDropProbMatrix (numericalDropMatrix d11 d12 d21 d22) := by
  rw [isValidDropProbMatrix_def]
  intro ⟨i, _⟩ m
  fin_cases i <;> fin_cases m <;>
    simpa [numericalDropMatrix] using
      by first | exact hd11 | exact hd12 | exact hd21 | exact hd22

private theorem minDropProb_fin_two {M_tilde : Type*}
    (d : Matrix M_tilde (Fin 2) ℝ) (i : M_tilde) :
    minDropProb d i = min (d i 0) (d i 1) := by
  rw [minDropProb_def]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by ext m; fin_cases m <;> simp
  simp [huniv]

/-- Exact evaluation of all 8 diagonal entries of $\mathbf{V}(\mathbf{v}^\star)$ in Section IV
(`\label{sec:num}`, `draft_v1.tex:650-656`):
$\min\{\tilde{d}_{1,1}, \tilde{d}_{2,1}\}$, $\min\{\tilde{d}_{1,1}, \tilde{d}_{2,1}\}$,
$\min\{\tilde{d}_{1,1}, \tilde{d}_{2,2}\}$, $\min\{\tilde{d}_{1,1}, \tilde{d}_{2,2}\}$,
$\min\{\tilde{d}_{1,2}, \tilde{d}_{2,1}\}$, $\min\{\tilde{d}_{1,2}, \tilde{d}_{2,1}\}$,
$\min\{\tilde{d}_{1,2}, \tilde{d}_{2,2}\}$, $\min\{\tilde{d}_{1,2}, \tilde{d}_{2,2}\}$. -/
theorem numerical_optimalPacketDropDiag_entries (d11 d12 d21 d22 : ℝ) (δ : Fin 2) :
    let V := optimalPacketDropDiag (numericalDropMatrix d11 d12 d21 d22)
    V (0, δ) (0, δ) = min d11 d21 ∧
      V (1, δ) (1, δ) = min d11 d22 ∧
      V (2, δ) (2, δ) = min d12 d21 ∧
      V (3, δ) (3, δ) = min d12 d22 := by
  dsimp only
  simp only [optimalPacketDropDiag_apply_same, minDropProb_fin_two]
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Monotonicity of the critical spectral radius $\lambda$ and the stability region with respect to
packet drop probabilities (`\label{sec:num}`, Fig. 3(a) vs Fig. 3(b)): increasing any packet drop
probabilities from $d$ to $d'$ increases $\lambda(d) \le \lambda(d')$, so any system configuration
stabilizable under $d'$ is also stabilizable under the more reliable channel $d$. -/
theorem criticalLambda_mono_of_dropProb_le {M_tilde M_freq : Type*}
    [Fintype M_tilde] [DecidableEq M_tilde] [Fintype M_freq] [Nonempty M_freq]
    {d d' : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    (hle : ∀ i m, d i m ≤ d' i m)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : ∀ i j, 0 ≤ M_mat i j) :
    criticalLambda d M_mat ≤ criticalLambda d' M_mat := by
  rw [criticalLambda_def, criticalLambda_def]
  refine perronRoot_le_perronRoot_of_nonneg_of_le
    (optimalPacketDropDiag_mul_nonneg hd hM) fun i j ↦ ?_
  rw [optimalPacketDropDiag_mul_apply, optimalPacketDropDiag_mul_apply]
  refine mul_le_mul_of_nonneg_right ?_ (hM i j)
  rw [minDropProb_def d', Finset.le_inf'_iff]
  intro m _
  exact (minDropProb_le d i m).trans (hle i m)

/-- Application to Fig. 3(a) ($\tilde{d}_{2,1} = 0.2, \tilde{d}_{2,2} = 0.9$) versus Fig. 3(b)
($\tilde{d}_{2,1} = 0.9, \tilde{d}_{2,2} = 0.9$) in Section IV (`\label{sec:num}`,
`draft_v1.tex:659-662`): increasing $\tilde{d}_{2,1}$ from $0.2$ to $0.9$ shrinks the stability
region $\{(\tilde{d}_{1,1}, \tilde{d}_{1,2}) \mid \rho_{\max}^2 \lambda < 1\}$. -/
theorem fig3b_stability_region_subset_fig3a {d11 d12 ψ₁ : ℝ}
    (hd11 : d11 ∈ Set.Icc (0 : ℝ) 1) (hd12 : d12 ∈ Set.Icc (0 : ℝ) 1)
    (hψ0 : 0 ≤ ψ₁) (hψ1 : ψ₁ < 1)
    (hstab_b : maxProcessSpectralRadius numericalProcessMatrix ^ 2 *
      criticalLambda (numericalDropMatrix d11 d12 (9 / 10) (9 / 10))
        (numericalCascadedMatrix ψ₁) < 1) :
    maxProcessSpectralRadius numericalProcessMatrix ^ 2 *
      criticalLambda (numericalDropMatrix d11 d12 (2 / 10) (9 / 10))
        (numericalCascadedMatrix ψ₁) < 1 := by
  have hd_a : IsValidDropProbMatrix (numericalDropMatrix d11 d12 (2 / 10) (9 / 10)) :=
    isValidDropProbMatrix_numericalDropMatrix hd11 hd12
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hM_nn : ∀ p q, 0 ≤ numericalCascadedMatrix ψ₁ p q :=
    (numericalCascadedMatrix_mem_rowStochastic hψ0 hψ1).1
  have hmono : criticalLambda (numericalDropMatrix d11 d12 (2 / 10) (9 / 10))
      (numericalCascadedMatrix ψ₁) ≤
      criticalLambda (numericalDropMatrix d11 d12 (9 / 10) (9 / 10))
        (numericalCascadedMatrix ψ₁) := by
    refine criticalLambda_mono_of_dropProb_le hd_a (fun ⟨i, _⟩ m ↦ ?_) hM_nn
    fin_cases i <;> fin_cases m <;> norm_num [numericalDropMatrix]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hmono (sq_nonneg _))
    hstab_b

/-- Concrete counterexample on the Section IV $8 \times 8$ semi-Markov system demonstrating that the
left-multiplied intermediate display $[\mathbf{V}(\mathbf{v}^\star)\tilde{\mathbf{M}}]_{i,j} \le
[\mathbf{E}(\mathbf{v})]_{i,j}$ in Remark 3 (`\label{coro:compare}`, `draft_v1.tex:608-615`)
fails at $i = (\mathbf{h}_4, 1)$, $j = (\mathbf{h}_1, 1)$ when $\tilde{d}_{1,1} = 0.1$,
$\tilde{d}_{1,2} = 0.8$, $\tilde{d}_{2,1} = 0.2$, $\tilde{d}_{2,2} = 0.9$, and
$\tilde{\psi}_1 = 0.5$, whereas the repaired right-multiplied inequality
$[\tilde{\mathbf{M}}\mathbf{V}(\mathbf{v}^\star)]_{i,j} \le [\mathbf{E}(\mathbf{v})]_{i,j}$ and
Remark 3's conclusions $\lambda \le \lambda_L$ and $\lambda \le \lambda_\infty$ hold everywhere. -/
theorem remark3_left_mul_counterexample_on_sectionIV_system :
    let d := numericalDropMatrix (1 / 10) (8 / 10) (2 / 10) (9 / 10)
    let M_mat := numericalCascadedMatrix (1 / 2)
    let v : Fin 4 × Fin 2 → Fin 2 := fun _ ↦ 0
    let p : Fin 4 × Fin 2 := (3, 0)
    let q : Fin 4 × Fin 2 := (0, 0)
    delayedFailureMatrix d M_mat v p q < (optimalPacketDropDiag d * M_mat) p q ∧
      (M_mat * optimalPacketDropDiag d) p q ≤ delayedFailureMatrix d M_mat v p q ∧
      criticalLambda d M_mat ≤ delayedLambdaInf d M_mat := by
  intro d M_mat v p q
  have hψ : holdingHazardProb (numericalHoldingDist (1 / 2)) 3 0 = 1 / 2 :=
    (holdingHazardProb_numericalHoldingDist (by norm_num) 3).1
  have hMpq : M_mat p q = 3 / 20 := by
    change cascadedTransitionMatrix numericalBaseMatrix (numericalHoldingDist (1 / 2))
      (3, 0) (0, 0) = 3 / 20
    rw [cascadedTransitionMatrix_apply]
    simp only [hψ, numericalBaseMatrix]
    norm_num
  have hmin_p : minDropProb d p = 8 / 10 := by
    rw [minDropProb_fin_two]
    norm_num [d, p, numericalDropMatrix]
  have hleft : (optimalPacketDropDiag d * M_mat) p q = 3 / 25 := by
    rw [optimalPacketDropDiag_mul_apply, hmin_p, hMpq]
    norm_num
  have hE : delayedFailureMatrix d M_mat v p q = 3 / 200 := by
    rw [delayedFailureMatrix_apply, hMpq]
    norm_num [d, q, v, numericalDropMatrix]
  have hd_valid : IsValidDropProbMatrix d :=
    isValidDropProbMatrix_numericalDropMatrix
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hM_nn : ∀ a b, 0 ≤ M_mat a b :=
    (numericalCascadedMatrix_mem_rowStochastic (by norm_num) (by norm_num)).1
  refine ⟨by rw [hE, hleft]; norm_num,
    mul_optimalPacketDropDiag_le_delayedFailureMatrix d hM_nn v p q,
    remark3_criticalLambda_le_delayedLambdaInf hd_valid hM_nn⟩

/-- Concrete non-vacuous joint inhabitation of **Theorem 1** (`theorem1_main_stability_iff`,
`currentCSILaw`) and **Theorem 2** (`theorem2_delayedCSI_stability_forall_iff`, `delayedCSILaw`)
together with the steady-state local Kalman filter fixed-point condition `IsSteadyStateLocalKF` on
the Section IV 3-sensor-2-frequency $8 \times 8$ semi-Markov system (`\label{sec:num}`): with
$\tilde{d}_{1,1} = 0.1$, $\tilde{d}_{1,2} = 0.2$, $\tilde{d}_{2,1} = 0.2$,
$\tilde{d}_{2,2} = 0.9$, and $\tilde{\psi}_1 = 0.5$, we have $\rho_{\max}^2 \lambda_\infty < 1$
and $\rho_{\max}^2 \lambda < 1$, yielding stabilizing stationary policies for both current CSI and
delayed CSI across all initial states $(\bm{\phi}_0, \tilde{\mathbf{h}}_0)$ with
$\phi_{0,n} \ge 1$. -/
theorem sectionIV_numerical_system_stabilizable :
    let d := numericalDropMatrix (1 / 10) (2 / 10) (2 / 10) (9 / 10)
    let M_mat := numericalCascadedMatrix (1 / 2)
    (∀ n : Fin 3, IsSteadyStateLocalKF (numericalProcessMatrix n) (numericalProcessNoise n)
      (numericalMeasurementMatrix n) (numericalMeasurementNoise n) (numericalSteadyStateCov n)) ∧
      M_mat ∈ rowStochastic ℝ (Fin 4 × Fin 2) ∧
      M_mat.IsIrreducible ∧
      maxProcessSpectralRadius numericalProcessMatrix ^ 2 * delayedLambdaInf d M_mat < 1 ∧
      maxProcessSpectralRadius numericalProcessMatrix ^ 2 * criticalLambda d M_mat < 1 ∧
      (∃ π : StationarySchedulingPolicy (Fin 3) (Fin 4 × Fin 2) (Fin 2),
        (∀ ϕ h, IsValidSchedulingAction (π ϕ h)) ∧
        ∀ (ϕ₀ : Fin 3 → ℕ) (h₀ : Fin 4 × Fin 2), (∀ n, 1 ≤ ϕ₀ n) →
          IsAverageMeanSquareStable
            (currentCSIExpectedCost d M_mat π
              (isValidDropProbMatrix_numericalDropMatrix
                ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
                ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
              (numericalCascadedMatrix_mem_rowStochastic (by norm_num) (by norm_num))
              ϕ₀ h₀ numericalProcessMatrix numericalProcessNoise numericalSteadyStateCov)) ∧
      (∃ π : StationarySchedulingPolicy (Fin 3) (Fin 4 × Fin 2) (Fin 2),
        (∀ ϕ h, IsValidSchedulingAction (π ϕ h)) ∧
        ∀ (ϕ₀ : Fin 3 → ℕ), (∀ n, 1 ≤ ϕ₀ n) → ∀ (h₀ : Fin 4 × Fin 2),
          IsAverageMeanSquareStable
            (delayedCSIExpectedCost d M_mat π
              (isValidDropProbMatrix_numericalDropMatrix
                ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
                ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
              (numericalCascadedMatrix_mem_rowStochastic (by norm_num) (by norm_num))
              ϕ₀ h₀ numericalProcessMatrix numericalProcessNoise numericalSteadyStateCov)) := by
  let d := numericalDropMatrix (1 / 10) (2 / 10) (2 / 10) (9 / 10)
  let M_mat := numericalCascadedMatrix (1 / 2)
  have hd : IsValidDropProbMatrix d :=
    isValidDropProbMatrix_numericalDropMatrix
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hM_sto : M_mat ∈ rowStochastic ℝ (Fin 4 × Fin 2) :=
    numericalCascadedMatrix_mem_rowStochastic (by norm_num) (by norm_num)
  have hM_irr : M_mat.IsIrreducible :=
    numericalCascadedMatrix_isIrreducible (by norm_num) (by norm_num)
  let v₀ : Fin 4 × Fin 2 → Fin 2 := fun _ ↦ 0
  have hv₀_le : ∀ p : Fin 4 × Fin 2, d p (v₀ p) ≤ 1 / 5 := by
    rintro ⟨i, _⟩
    fin_cases i <;> norm_num [d, v₀, numericalDropMatrix]
  have hE_row : ∀ p : Fin 4 × Fin 2,
      ∑ q : Fin 4 × Fin 2, (delayedFailureProd d M_mat 1 (fun _ ↦ v₀) ^ 1) p q < 1 / 4 := by
    intro p
    rw [pow_one, delayedFailureProd_succ, delayedFailureProd_zero, Matrix.one_mul]
    calc ∑ q : Fin 4 × Fin 2, delayedFailureMatrix d M_mat v₀ p q
        = ∑ q : Fin 4 × Fin 2, M_mat p q * d q (v₀ p) := rfl
      _ ≤ ∑ q : Fin 4 × Fin 2, M_mat p q * (1 / 5) :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hv₀_le q) (hM_sto.1 p q)
      _ = 1 / 5 := by
          rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hM_sto p, one_mul]
      _ < 1 / 4 := by norm_num
  have hL1_lt : delayedLambdaL d M_mat 1 < 1 / 4 := by
    refine (delayedLambdaL_le_of_ne_zero d M_mat Nat.one_ne_zero (fun _ ↦ v₀)).trans_lt ?_
    rw [Nat.cast_one, one_div, inv_one, Real.rpow_one]
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt
      (delayedFailureProd_nonneg hd hM_sto.1 1 (fun _ ↦ v₀)) Nat.one_pos hE_row
    rw [pow_one] at hlt
    exact hlt
  have hlamInf_lt : delayedLambdaInf d M_mat < 1 / 4 :=
    (delayedLambdaInf_le_delayedLambdaL d M_mat Nat.one_pos).trans_lt hL1_lt
  have hρMax : maxProcessSpectralRadius numericalProcessMatrix = 3 / 2 :=
    numericalProcessMatrix_perronRoots.2.2.2
  have hdelayed_key : maxProcessSpectralRadius numericalProcessMatrix ^ 2 *
      delayedLambdaInf d M_mat < 1 := by
    rw [hρMax]
    nlinarith [delayedLambdaInf_nonneg d M_mat]
  have hcur_key : maxProcessSpectralRadius numericalProcessMatrix ^ 2 *
      criticalLambda d M_mat < 1 :=
    remark3_currentCSI_condition_of_delayedCSI_condition numericalProcessMatrix hd hM_sto.1
      hdelayed_key
  have hcur_stab := (theorem1_main_stability_iff hd hM_sto hM_irr numericalProcessMatrix
    numericalProcessNoise numericalSteadyStateCov posDef_numericalProcessNoise
    posDef_numericalSteadyStateCov).mpr hcur_key
  have hdel_stab := (theorem2_delayedCSI_stability_forall_iff numericalProcessMatrix
    numericalProcessNoise numericalSteadyStateCov posDef_numericalProcessNoise
    posDef_numericalSteadyStateCov hd hM_sto hM_irr).mpr hdelayed_key
  exact ⟨isSteadyStateLocalKF_numericalSystem, hM_sto, hM_irr, hdelayed_key, hcur_key,
    hcur_stab, hdel_stab⟩

end SectionIVNumericalSystem

end Papers.arxiv_2203_16826
