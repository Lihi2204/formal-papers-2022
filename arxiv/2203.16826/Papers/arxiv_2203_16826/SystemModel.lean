module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Branka
   Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of Multiple Systems
   over Semi-Markov Fading Channels", arXiv:2203.16826 (v3), https://arxiv.org/abs/2203.16826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# System Model: Multi-Sensor LTI Processes, Semi-Markov Fading Channels, and AoI Estimation Cost

This module formalizes Section II (`\label{sec:sys}`, `draft_v1.tex:172-405`) of Wanchun Liu,
Daniel E. Quevedo, Branka Vucetic, and Yonghui Li, *"Stability Conditions for Remote State
Estimation of Multiple Systems over Semi-Markov Fading Channels"* (`arXiv:2203.16826v3`):

1. **LTI process and local Kalman filter (`\label{sys}`, `\label{sec:local}`, `\label{sub:1}`,
   `\label{eq:Ps}`, `draft_v1.tex:188-221`)**:
   discrete-time state evolution $\mathbf{x}_n(t+1) = \mathbf{A}_n \mathbf{x}_n(t) +
   \mathbf{w}_n(t)$ and measurement $\mathbf{y}_n(t) = \mathbf{C}_n \mathbf{x}_n(t) +
   \mathbf{z}_n(t)$, local Kalman filter prediction and update maps (`ltiNextState`,
   `ltiMeasurement`, `kfPredictState`, `lyapunovStep`, `kalmanGain`, `kfUpdateState`,
   `kfUpdateCov`), and steady-state local error covariance $\bar{\mathbf{P}}_n$
   (`IsSteadyStateLocalKF`).
2. **Semi-Markov fading channel and cascaded Markov chain (`\label{sec:semi}`,
   `\label{eq:Mij}`, `\label{eq:holding_prob}`, `\label{eq:stoping_con}`,
   `\label{eq:channel_transit}`, `\label{eq:error_rate}`, Assumption 1 `\label{ass:cur-channel}`,
   `draft_v1.tex:223-314`)**:
   base channel quality transition matrix $\mathbf{M}$, holding-period distribution
   $\psi_i(\delta)$, survival tail sum and hazard transition probability
   $\psi_i(\delta) / \sum_{\delta'=\delta}^{\bar{\varDelta}} \psi_i(\delta')$, cascaded Markov
   transition matrix $\tilde{\mathbf{M}}$ on $\tilde{\mathcal{S}} = \mathcal{S} \times \Delta$,
   proof that $\tilde{\mathbf{M}}$ is row-stochastic whenever $\mathbf{M}$ is row-stochastic and
   holding distributions are valid, degradation to a standard Markov chain when
   $\bar{\varDelta} = 1$, and packet drop probabilities $d_{j,m} \in [0, 1]$.
3. **Remote MMSE estimator, AoI update, Lyapunov covariance iterates, and Lemma 1
   (`\label{sec:remote}`, `\label{eq:AoI_update}`, `\label{eq:remote}`,
   `\label{general_estimater}`, `\label{general_form}`, `\label{eq:c}`, `\label{trace}`,
   Definition 1 `\label{longterm}`, Lemma 1 `\label{lem:c}`, `\label{eq:upper}`,
   `\label{eq:lower}`, `\label{eq:schedule_0}`, `draft_v1.tex:316-405`)**:
   Age-of-Information (AoI) update rule $\phi_n(t)$, one-step and closed-form MMSE remote
   estimator $\hat{\mathbf{x}}_n(t) = \mathbf{A}_n^{\phi_n(t)} \mathbf{x}_n^s(t - \phi_n(t))$,
   iterated Lyapunov operator $\theta_n^i(\mathbf{X}) = \mathbf{A}_n \mathbf{X} \mathbf{A}_n^\top
   + \mathbf{W}_n$, estimation cost $c_n(i) = \mathrm{Tr}(\theta_n^i(\bar{\mathbf{P}}_n))$,
   Definition 1 (Average Mean-Square Stability), **Lemma 1** proving the exponential lower
   and upper bounds
   $$\eta (\rho(\mathbf{A}_n))^{2i} \le c_n(i) < \kappa (\rho^2(\mathbf{A}_n) + \epsilon)^i,$$
   linear lower growth for marginally unstable plants ($\rho(\mathbf{A}_n) \ge 1$,
   $\mathbf{W}_n \succ 0$), uniform cost boundedness for stable plants ($\rho(\mathbf{A}_n) < 1$),
   and stationary transmission scheduling policies.
-/

public section

namespace Papers.arxiv_2203_16826

open Filter Matrix
open scoped Matrix NNReal ENNReal Topology

/-! ### 1. LTI Process and Local Kalman Filter (`\label{sys}`, `\label{sec:local}`) -/

section LTIAndLocalKalmanFilter

variable {l r : Type*} [Fintype l]

/-- One-step LTI state evolution
$\mathbf{x}_n(t+1) = \mathbf{A}_n \mathbf{x}_n(t) + \mathbf{w}_n(t)$ (`\label{sys}`). -/
def ltiNextState (A : Matrix l l ℝ) (x w : l → ℝ) : l → ℝ :=
  A *ᵥ x + w

@[simp, grind =]
theorem ltiNextState_apply (A : Matrix l l ℝ) (x w : l → ℝ) (i : l) :
    ltiNextState A x w i = (A *ᵥ x) i + w i := by rfl

/-- LTI sensor measurement $\mathbf{y}_n(t) = \mathbf{C}_n \mathbf{x}_n(t) + \mathbf{z}_n(t)$
(`\label{sys}`). -/
def ltiMeasurement (C : Matrix r l ℝ) (x : l → ℝ) (z : r → ℝ) : r → ℝ :=
  C *ᵥ x + z

@[simp, grind =]
theorem ltiMeasurement_apply (C : Matrix r l ℝ) (x : l → ℝ) (z : r → ℝ) (j : r) :
    ltiMeasurement C x z j = (C *ᵥ x) j + z j := by rfl

/-- Local Kalman filter one-step predicted state estimate
$\mathbf{x}_n^s(t|t-1) = \mathbf{A}_n \mathbf{x}_n^s(t-1)$ (`\label{sub:1}`). -/
def kfPredictState (A : Matrix l l ℝ) (x_prev : l → ℝ) : l → ℝ :=
  A *ᵥ x_prev

@[simp, grind =]
theorem kfPredictState_def (A : Matrix l l ℝ) (x_prev : l → ℝ) :
    kfPredictState A x_prev = A *ᵥ x_prev := by rfl

/-- Affine Lyapunov covariance propagation operator
$\theta_n(\mathbf{X}) = \mathbf{A}_n \mathbf{X} \mathbf{A}_n^\top + \mathbf{W}_n$, which gives both
the local Kalman filter predicted error covariance $\mathbf{P}_n^s(t|t-1)$ (`\label{sub:1}`) and the
remote estimator covariance propagation step (`\label{general_form}`). -/
def lyapunovStep (A W X : Matrix l l ℝ) : Matrix l l ℝ :=
  A * X * Aᵀ + W

@[simp, grind =]
theorem lyapunovStep_def (A W X : Matrix l l ℝ) :
    lyapunovStep A W X = A * X * Aᵀ + W := by rfl

/-- `lyapunovStep A W` preserves matrix symmetry whenever `W` is symmetric. -/
theorem isSymm_lyapunovStep {A W X : Matrix l l ℝ} (hW : W.IsSymm) (hX : X.IsSymm) :
    (lyapunovStep A W X).IsSymm := by
  unfold lyapunovStep
  rw [Matrix.IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
    hX.eq, hW.eq, Matrix.mul_assoc]

/-- `lyapunovStep A W` preserves positive semidefiniteness whenever `W` is positive semidefinite. -/
theorem posSemidef_lyapunovStep {A W X : Matrix l l ℝ} (hW : W.PosSemidef) (hX : X.PosSemidef) :
    (lyapunovStep A W X).PosSemidef := by
  have hconj : (A * X * Aᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hX.mul_mul_conjTranspose_same A
  exact hconj.add hW

/-- Local Kalman gain
$\mathbf{K}_n(t) = \mathbf{P}_n^s(t|t-1)\mathbf{C}_n^\top
(\mathbf{C}_n \mathbf{P}_n^s(t|t-1)\mathbf{C}_n^\top + \mathbf{Z}_n)^{-1}$ (`\label{sub:1}`). -/
noncomputable def kalmanGain [Fintype r] [DecidableEq r] (C : Matrix r l ℝ) (Z : Matrix r r ℝ)
    (P_pred : Matrix l l ℝ) : Matrix l r ℝ :=
  P_pred * Cᵀ * (C * P_pred * Cᵀ + Z)⁻¹

theorem kalmanGain_def [Fintype r] [DecidableEq r] (C : Matrix r l ℝ) (Z : Matrix r r ℝ)
    (P_pred : Matrix l l ℝ) :
    kalmanGain C Z P_pred = P_pred * Cᵀ * (C * P_pred * Cᵀ + Z)⁻¹ := by rfl

/-- Local Kalman filter measurement-updated state estimate
$\mathbf{x}_n^s(t) = \mathbf{x}_n^s(t|t-1) + \mathbf{K}_n(t)(\mathbf{y}_n(t) -
\mathbf{C}_n \mathbf{x}_n^s(t|t-1))$ (`\label{sub:1}`). -/
def kfUpdateState [Fintype r] (C : Matrix r l ℝ) (K : Matrix l r ℝ)
    (x_pred : l → ℝ) (y : r → ℝ) : l → ℝ :=
  x_pred + K *ᵥ (y - C *ᵥ x_pred)

theorem kfUpdateState_def [Fintype r] (C : Matrix r l ℝ) (K : Matrix l r ℝ)
    (x_pred : l → ℝ) (y : r → ℝ) :
    kfUpdateState C K x_pred y = x_pred + K *ᵥ (y - C *ᵥ x_pred) := by rfl

/-- Local Kalman filter measurement-updated error covariance
$\mathbf{P}_n^s(t) = (\mathbf{I}_n - \mathbf{K}_n(t)\mathbf{C}_n)\mathbf{P}_n^s(t|t-1)$
(`\label{sub:1}`). -/
def kfUpdateCov [Fintype r] [DecidableEq l] (C : Matrix r l ℝ) (K : Matrix l r ℝ)
    (P_pred : Matrix l l ℝ) : Matrix l l ℝ :=
  (1 - K * C) * P_pred

@[simp, grind =]
theorem kfUpdateCov_def [Fintype r] [DecidableEq l] (C : Matrix r l ℝ) (K : Matrix l r ℝ)
    (P_pred : Matrix l l ℝ) :
    kfUpdateCov C K P_pred = (1 - K * C) * P_pred := by rfl

/-- Steady-state local Kalman filter Riccati fixed-point relation corresponding to
$\mathbf{P}_n^s(t) = \bar{\mathbf{P}}_n, \forall t \in \mathbb{N}_0$ (`\label{sec:local}`). -/
def IsSteadyStateLocalKF [Fintype r] [DecidableEq l] [DecidableEq r]
    (A W : Matrix l l ℝ) (C : Matrix r l ℝ) (Z : Matrix r r ℝ) (PBar : Matrix l l ℝ) : Prop :=
  let P_pred := lyapunovStep A W PBar
  kfUpdateCov C (kalmanGain C Z P_pred) P_pred = PBar

theorem isSteadyStateLocalKF_def [Fintype r] [DecidableEq l] [DecidableEq r]
    (A W : Matrix l l ℝ) (C : Matrix r l ℝ) (Z : Matrix r r ℝ) (PBar : Matrix l l ℝ) :
    IsSteadyStateLocalKF A W C Z PBar ↔
      let P_pred := lyapunovStep A W PBar
      kfUpdateCov C (kalmanGain C Z P_pred) P_pred = PBar := by rfl

end LTIAndLocalKalmanFilter

/-! ### 2. Semi-Markov Fading Channel and Cascaded Markov Chain (`\label{sec:semi}`) -/

section SemiMarkovChannel

variable {S : Type*} {ΔBar : ℕ}

/-- Joint channel quality transition and holding period probability
$\mathsf{Prob}[\mathbf{h}(t_{l+1}) = \mathbf{h}_j, \varDelta_l = \delta \mid
\mathbf{h}(t_l) = \mathbf{h}_i] = [\mathbf{M}]_{i,j}\psi_i(\delta)$ (Eq. (4)). -/
def jointTransitionHoldingProb (M : Matrix S S ℝ) (ψ : S → Fin ΔBar → ℝ)
    (i j : S) (δ : Fin ΔBar) : ℝ :=
  M i j * ψ i δ

@[simp, grind =]
theorem jointTransitionHoldingProb_def (M : Matrix S S ℝ) (ψ : S → Fin ΔBar → ℝ)
    (i j : S) (δ : Fin ΔBar) :
    jointTransitionHoldingProb M ψ i j δ = M i j * ψ i δ := by rfl

/-- Survival tail sum $\sum_{\delta'=\delta}^{\bar{\varDelta}} \psi_i(\delta')$ of the holding
period distribution in channel quality state $i$ starting from holding time index $\delta$. -/
def holdingTailProb (ψ : S → Fin ΔBar → ℝ) (i : S) (δ : Fin ΔBar) : ℝ :=
  ∑ δ' ∈ Finset.univ.filter (fun δ' : Fin ΔBar ↦ δ ≤ δ'), ψ i δ'

theorem holdingTailProb_def (ψ : S → Fin ΔBar → ℝ) (i : S) (δ : Fin ΔBar) :
    holdingTailProb ψ i δ =
      ∑ δ' ∈ Finset.univ.filter (fun δ' : Fin ΔBar ↦ δ ≤ δ'), ψ i δ' := by rfl

/-- Conditional hazard probability that a channel quality transition occurs in the next time slot
given current holding time $\delta$ and quality state $\mathbf{h}_i$ (`\label{eq:stoping_con}`):
$$\frac{\psi_i(\delta)}{\sum_{\delta'=\delta}^{\bar{\varDelta}} \psi_i(\delta')}.$$ -/
noncomputable def holdingHazardProb (ψ : S → Fin ΔBar → ℝ) (i : S) (δ : Fin ΔBar) : ℝ :=
  ψ i δ / holdingTailProb ψ i δ

theorem holdingHazardProb_def (ψ : S → Fin ΔBar → ℝ) (i : S) (δ : Fin ΔBar) :
    holdingHazardProb ψ i δ = ψ i δ / holdingTailProb ψ i δ := by rfl

/-- Each holding value $\psi_i(\delta)$ is bounded above by the survival tail sum
`holdingTailProb ψ i δ` when $\psi_i \ge 0$. -/
theorem le_holdingTailProb_of_nonneg {ψ : S → Fin ΔBar → ℝ} {i : S} (hψ : ∀ δ, 0 ≤ ψ i δ)
    (δ : Fin ΔBar) : ψ i δ ≤ holdingTailProb ψ i δ := by
  rw [holdingTailProb_def]
  refine Finset.single_le_sum (fun δ' _ ↦ hψ δ') ?_
  simp

/-- The survival tail sum is nonnegative when $\psi_i \ge 0$. -/
theorem holdingTailProb_nonneg {ψ : S → Fin ΔBar → ℝ} {i : S} (hψ : ∀ δ, 0 ≤ ψ i δ)
    (δ : Fin ΔBar) : 0 ≤ holdingTailProb ψ i δ :=
  (hψ δ).trans (le_holdingTailProb_of_nonneg hψ δ)

/-- If a holding time $\delta' \ge \delta$ has strictly positive probability $\psi_i(\delta') > 0$,
then `0 < holdingTailProb ψ i δ`. -/
theorem holdingTailProb_pos_of_exists_ge_pos {ψ : S → Fin ΔBar → ℝ} {i : S}
    (hψ : ∀ d, 0 ≤ ψ i d) (δ : Fin ΔBar)
    (hpos : ∃ δ' : Fin ΔBar, δ ≤ δ' ∧ 0 < ψ i δ') :
    0 < holdingTailProb ψ i δ := by
  obtain ⟨δ', hle, hδ'⟩ := hpos
  rw [holdingTailProb_def]
  exact lt_of_lt_of_le hδ' (Finset.single_le_sum (fun d _ ↦ hψ d) (by simp [hle]))

/-- The hazard probability `holdingHazardProb ψ i δ` lies in $[0, 1]$ whenever $\psi_i \ge 0$. -/
theorem holdingHazardProb_mem_Icc {ψ : S → Fin ΔBar → ℝ} {i : S} (hψ : ∀ d, 0 ≤ ψ i d)
    (δ : Fin ΔBar) : holdingHazardProb ψ i δ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, holdingHazardProb_def]
  refine ⟨div_nonneg (hψ δ) (holdingTailProb_nonneg hψ δ), ?_⟩
  exact div_le_one_of_le₀ (le_holdingTailProb_of_nonneg hψ δ) (holdingTailProb_nonneg hψ δ)

/-- At the maximum holding period ($\delta.\mathrm{val} + 1 = \bar{\varDelta}$), the survival tail
sum equals $\psi_i(\delta)$. -/
theorem holdingTailProb_eq_self_of_isMax (ψ : S → Fin ΔBar → ℝ) (i : S) (δ : Fin ΔBar)
    (hmax : δ.val + 1 = ΔBar) : holdingTailProb ψ i δ = ψ i δ := by
  rw [holdingTailProb_def]
  have hfilter : Finset.univ.filter (fun δ' : Fin ΔBar ↦ δ ≤ δ') = {δ} := by
    ext δ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hle
      ext
      have h1 : δ.val ≤ δ'.val := hle
      have h2 : δ'.val < ΔBar := δ'.isLt
      omega
    · rintro rfl
      exact le_rfl
  rw [hfilter, Finset.sum_singleton]

/-- At the maximum holding period ($\delta.\mathrm{val} + 1 = \bar{\varDelta}$) with
$\psi_i(\delta) \ne 0$, the transition hazard probability equals $1$. -/
theorem holdingHazardProb_eq_one_of_isMax {ψ : S → Fin ΔBar → ℝ} {i : S} {δ : Fin ΔBar}
    (hmax : δ.val + 1 = ΔBar) (hne : ψ i δ ≠ 0) :
    holdingHazardProb ψ i δ = 1 := by
  rw [holdingHazardProb_def, holdingTailProb_eq_self_of_isMax ψ i δ hmax, div_self hne]

/-- Cascaded Markov transition matrix $\tilde{\mathbf{M}}$ on the augmented state space
$\tilde{\mathcal{S}} = \mathcal{S} \times \Delta$ (`\label{eq:channel_transit}`, Eq. (6)). Here
`δ : Fin ΔBar` represents the 1-indexed holding time $\delta = \delta.\mathrm{val} + 1 \in
\{1, \dots, \bar{\varDelta}\}$, so `δj.val = 0` corresponds to $\delta_j = 1$ and
`δj.val = δi.val + 1` corresponds to $\delta_j = \delta_i + 1 \le \bar{\varDelta}$. -/
noncomputable def cascadedTransitionMatrix [DecidableEq S]
    (M : Matrix S S ℝ) (ψ : S → Fin ΔBar → ℝ) :
    Matrix (S × Fin ΔBar) (S × Fin ΔBar) ℝ :=
  fun p q ↦
    if q.2.val = 0 then
      M p.1 q.1 * holdingHazardProb ψ p.1 p.2
    else if q.2.val = p.2.val + 1 ∧ q.1 = p.1 then
      1 - holdingHazardProb ψ p.1 p.2
    else
      0

theorem cascadedTransitionMatrix_apply [DecidableEq S]
    (M : Matrix S S ℝ) (ψ : S → Fin ΔBar → ℝ) (p q : S × Fin ΔBar) :
    cascadedTransitionMatrix M ψ p q =
      if q.2.val = 0 then
        M p.1 q.1 * holdingHazardProb ψ p.1 p.2
      else if q.2.val = p.2.val + 1 ∧ q.1 = p.1 then
        1 - holdingHazardProb ψ p.1 p.2
      else
        0 := by rfl

/-- Every entry of the cascaded transition matrix $\tilde{\mathbf{M}}$ is nonnegative whenever
$\mathbf{M}$ and $\psi$ are entrywise nonnegative. -/
theorem cascadedTransitionMatrix_nonneg [DecidableEq S] {M : Matrix S S ℝ}
    {ψ : S → Fin ΔBar → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hψ : ∀ i δ, 0 ≤ ψ i δ)
    (p q : S × Fin ΔBar) : 0 ≤ cascadedTransitionMatrix M ψ p q := by
  rw [cascadedTransitionMatrix_apply]
  have hmem := holdingHazardProb_mem_Icc (hψ p.1) p.2
  split_ifs with h1 h2
  · exact mul_nonneg (hM p.1 q.1) hmem.1
  · linarith [hmem.2]
  · exact le_rfl

/-- Each row of the cascaded Markov matrix $\tilde{\mathbf{M}}$ sums to $1$ whenever $\mathbf{M}$
has unit row sums and the holding distribution has positive probability at the maximum holding time.
-/
theorem sum_row_cascadedTransitionMatrix [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} {ψ : S → Fin ΔBar → ℝ}
    (hM_sum : ∀ i, ∑ j : S, M i j = 1)
    (hψ_max : ∀ (i : S) (δ : Fin ΔBar), δ.val + 1 = ΔBar → ψ i δ ≠ 0)
    (p : S × Fin ΔBar) :
    ∑ q : S × Fin ΔBar, cascadedTransitionMatrix M ψ p q = 1 := by
  rcases p with ⟨i, δi⟩
  have hpos_Δ : 0 < ΔBar := lt_of_le_of_lt (Nat.zero_le δi.val) δi.isLt
  let δ0 : Fin ΔBar := ⟨0, hpos_Δ⟩
  rw [Fintype.sum_prod_type]
  by_cases hlt : δi.val + 1 < ΔBar
  · let δnext : Fin ΔBar := ⟨δi.val + 1, hlt⟩
    have hne0 : δnext ≠ δ0 := by
      intro hEq
      have : δnext.val = 0 := congrArg Fin.val hEq
      dsimp [δnext] at this
      omega
    have hinner (j : S) :
        ∑ δj : Fin ΔBar, cascadedTransitionMatrix M ψ (i, δi) (j, δj) =
          M i j * holdingHazardProb ψ i δi +
            if j = i then 1 - holdingHazardProb ψ i δi else 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ δ0)]
      have hat0 : cascadedTransitionMatrix M ψ (i, δi) (j, δ0) =
          M i j * holdingHazardProb ψ i δi := by
        simp [cascadedTransitionMatrix_apply, δ0]
      have hrest :
          ∑ δj ∈ Finset.univ.erase δ0, cascadedTransitionMatrix M ψ (i, δi) (j, δj) =
            if j = i then 1 - holdingHazardProb ψ i δi else 0 := by
        rw [Finset.sum_eq_single δnext]
        · simp [cascadedTransitionMatrix_apply, δnext]
        · intro d hd hne
          have hd0 : d.val ≠ 0 := by
            have hd_ne : d ≠ δ0 := (Finset.mem_erase.mp hd).1
            intro hval
            exact hd_ne (Fin.ext hval)
          have hd_next : d.val ≠ δi.val + 1 := fun hval ↦ hne (Fin.ext hval)
          simp [cascadedTransitionMatrix_apply, hd0, hd_next]
        · intro hnot
          exact absurd (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ δnext⟩) hnot
      rw [hat0, hrest, add_comm]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hM_sum i, one_mul, Finset.sum_ite_eq']
    simp
  · have hmax : δi.val + 1 = ΔBar := by
      have := δi.isLt
      omega
    have hinner (j : S) :
        ∑ δj : Fin ΔBar, cascadedTransitionMatrix M ψ (i, δi) (j, δj) =
          M i j * holdingHazardProb ψ i δi := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ δ0)]
      have hat0 : cascadedTransitionMatrix M ψ (i, δi) (j, δ0) =
          M i j * holdingHazardProb ψ i δi := by
        simp [cascadedTransitionMatrix_apply, δ0]
      have hrest :
          ∑ δj ∈ Finset.univ.erase δ0, cascadedTransitionMatrix M ψ (i, δi) (j, δj) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hd0 : d.val ≠ 0 := by
          have hd_ne : d ≠ δ0 := (Finset.mem_erase.mp hd).1
          intro hval
          exact hd_ne (Fin.ext hval)
        have hd_next : d.val ≠ δi.val + 1 := by
          have := d.isLt
          omega
        simp [cascadedTransitionMatrix_apply, hd0, hd_next]
      rw [hat0, hrest, zero_add]
    simp_rw [hinner]
    rw [← Finset.sum_mul, hM_sum i, one_mul]
    exact holdingHazardProb_eq_one_of_isMax hmax (hψ_max i δi hmax)

/-- The cascaded transition matrix $\tilde{\mathbf{M}}$ is row-stochastic whenever $\mathbf{M}$ is
row-stochastic and $\psi$ is nonnegative with $\psi_i(\bar{\varDelta}) > 0$. -/
theorem cascadedTransitionMatrix_mem_rowStochastic [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} {ψ : S → Fin ΔBar → ℝ}
    (hM : M ∈ rowStochastic ℝ S) (hψ : ∀ i δ, 0 ≤ ψ i δ)
    (hψ_max : ∀ (i : S) (δ : Fin ΔBar), δ.val + 1 = ΔBar → ψ i δ ≠ 0) :
    cascadedTransitionMatrix M ψ ∈ rowStochastic ℝ (S × Fin ΔBar) := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨cascadedTransitionMatrix_nonneg hM.1 hψ,
    sum_row_cascadedTransitionMatrix (sum_row_of_mem_rowStochastic hM) hψ_max⟩

/-- When $\bar{\varDelta} = 1$, the semi-Markov chain degrades to a standard Markov chain: the
cascaded transition matrix $\tilde{\mathbf{M}}$ on $S \times \mathrm{Fin}\,1$ agrees entrywise with
$\mathbf{M}$ (`\label{sec:semi}`, p. 2). -/
theorem cascadedTransitionMatrix_fin_one [DecidableEq S]
    (M : Matrix S S ℝ) (ψ : S → Fin 1 → ℝ) (hψ : ∀ i, ψ i 0 ≠ 0) (i j : S) :
    cascadedTransitionMatrix M ψ (i, 0) (j, 0) = M i j := by
  rw [cascadedTransitionMatrix_apply]
  have h1 : holdingHazardProb ψ i 0 = 1 :=
    holdingHazardProb_eq_one_of_isMax rfl (hψ i)
  simp [h1]

/-- Packet drop probability matrix validity predicate $d_{j,m} \in [0, 1]$ for all cascaded channel
states $j \in \tilde{\mathcal{M}}$ and frequency channels $m \in \mathcal{M}$
(`\label{eq:error_rate}`). -/
def IsValidDropProbMatrix {M_tilde M_freq : Type*} (d : Matrix M_tilde M_freq ℝ) : Prop :=
  ∀ j m, d j m ∈ Set.Icc (0 : ℝ) 1

theorem isValidDropProbMatrix_def {M_tilde M_freq : Type*} (d : Matrix M_tilde M_freq ℝ) :
    IsValidDropProbMatrix d ↔ ∀ j m, d j m ∈ Set.Icc (0 : ℝ) 1 := by rfl

end SemiMarkovChannel

/-! ### 3. Remote MMSE Estimator, AoI Evolution, and Per-Step Cost (`\label{sec:remote}`) -/

section RemoteEstimationAndAoI

/-- One-step Age-of-Information (AoI) update rule (`\label{eq:AoI_update}`):
$$\phi_n(t) = \begin{cases} 1 & \text{if } \gamma_n(t-1) = 1, \\
\phi_n(t-1) + 1 & \text{otherwise.} \end{cases}$$ -/
def aoiNext (γ_prev : Bool) (ϕ_prev : ℕ) : ℕ :=
  if γ_prev then 1 else ϕ_prev + 1

@[simp, grind =]
theorem aoiNext_true (ϕ_prev : ℕ) : aoiNext true ϕ_prev = 1 := by rfl

@[simp, grind =]
theorem aoiNext_false (ϕ_prev : ℕ) : aoiNext false ϕ_prev = ϕ_prev + 1 := by rfl

theorem one_le_aoiNext (γ_prev : Bool) (ϕ_prev : ℕ) : 1 ≤ aoiNext γ_prev ϕ_prev := by
  cases γ_prev <;> simp [aoiNext]

/-- AoI trajectory $\phi_n(t)$ induced by a reception indicator sequence $\gamma_n : \mathbb{N} \to
\mathrm{Bool}$ and initial AoI $\phi_n(0) = \phi_0$. -/
def aoiTrajectory (γ : ℕ → Bool) (ϕ₀ : ℕ) : ℕ → ℕ
  | 0 => ϕ₀
  | t + 1 => aoiNext (γ t) (aoiTrajectory γ ϕ₀ t)

@[simp, grind =]
theorem aoiTrajectory_zero (γ : ℕ → Bool) (ϕ₀ : ℕ) :
    aoiTrajectory γ ϕ₀ 0 = ϕ₀ := by rfl

@[simp, grind =]
theorem aoiTrajectory_succ (γ : ℕ → Bool) (ϕ₀ t : ℕ) :
    aoiTrajectory γ ϕ₀ (t + 1) = aoiNext (γ t) (aoiTrajectory γ ϕ₀ t) := by rfl

theorem one_le_aoiTrajectory (γ : ℕ → Bool) {ϕ₀ : ℕ} (hϕ₀ : 1 ≤ ϕ₀) (t : ℕ) :
    1 ≤ aoiTrajectory γ ϕ₀ t := by
  induction t with
  | zero => exact hϕ₀
  | succ t _ => exact one_le_aoiNext (γ t) (aoiTrajectory γ ϕ₀ t)

variable {l : Type*} [Fintype l]

/-- One-step recursive MMSE remote state estimator (`\label{eq:remote}`):
$$\hat{\mathbf{x}}_n(t) = \begin{cases}
\mathbf{A}_n \mathbf{x}_n^s(t-1) & \text{if } \gamma_n(t-1) = 1, \\
\mathbf{A}_n \hat{\mathbf{x}}_n(t-1) & \text{otherwise.}
\end{cases}$$ -/
def remoteEstimateStep (A : Matrix l l ℝ) (γ_prev : Bool)
    (x_local_prev x_hat_prev : l → ℝ) : l → ℝ :=
  if γ_prev then A *ᵥ x_local_prev else A *ᵥ x_hat_prev

@[simp, grind =]
theorem remoteEstimateStep_true (A : Matrix l l ℝ) (x_local_prev x_hat_prev : l → ℝ) :
    remoteEstimateStep A true x_local_prev x_hat_prev = A *ᵥ x_local_prev := by rfl

@[simp, grind =]
theorem remoteEstimateStep_false (A : Matrix l l ℝ) (x_local_prev x_hat_prev : l → ℝ) :
    remoteEstimateStep A false x_local_prev x_hat_prev = A *ᵥ x_hat_prev := by rfl

/-- Closed-form MMSE remote state estimator (`\label{general_estimater}`):
$$\hat{\mathbf{x}}_n(t) = \mathbf{A}_n^{\phi_n(t)} \mathbf{x}_n^s(t - \phi_n(t)).$$ -/
def remoteEstimateClosedForm [DecidableEq l] (A : Matrix l l ℝ) (ϕ : ℕ)
    (x_local_delayed : l → ℝ) : l → ℝ :=
  (A ^ ϕ) *ᵥ x_local_delayed

@[simp, grind =]
theorem remoteEstimateClosedForm_def [DecidableEq l] (A : Matrix l l ℝ) (ϕ : ℕ)
    (x_local_delayed : l → ℝ) :
    remoteEstimateClosedForm A ϕ x_local_delayed = (A ^ ϕ) *ᵥ x_local_delayed := by rfl

/-- Equivalence of the recursive remote estimator (`\label{eq:remote}`) and the closed-form formula
$\hat{\mathbf{x}}_n(t) = \mathbf{A}_n^{\phi_n(t)} \mathbf{x}_n^s(t - \phi_n(t))$
(`\label{general_estimater}`) along any reception trajectory (with pre-horizon offset $\phi_0$). -/
theorem remoteEstimateStep_eq_closedForm [DecidableEq l] (A : Matrix l l ℝ) (γ : ℕ → Bool)
    (x_local : ℕ → l → ℝ) (ϕ₀ : ℕ)
    (x_hat : ℕ → l → ℝ)
    (h0 : x_hat 0 = remoteEstimateClosedForm A ϕ₀ (x_local 0))
    (hstep : ∀ t, x_hat (t + 1) =
      remoteEstimateStep A (γ t) (x_local (t + ϕ₀)) (x_hat t)) :
    ∀ t : ℕ, aoiTrajectory γ ϕ₀ t ≤ t + ϕ₀ ∧
      x_hat t = remoteEstimateClosedForm A (aoiTrajectory γ ϕ₀ t)
        (x_local (t + ϕ₀ - aoiTrajectory γ ϕ₀ t)) := by
  intro t
  induction t with
  | zero =>
    refine ⟨by simp, ?_⟩
    simpa using h0
  | succ t ih =>
    obtain ⟨hle, hEq⟩ := ih
    rw [aoiTrajectory_succ, hstep t]
    cases hγ : γ t
    · simp only [aoiNext_false, remoteEstimateStep_false, hEq, remoteEstimateClosedForm_def]
      refine ⟨by omega, ?_⟩
      have hidx : t + 1 + ϕ₀ - (aoiTrajectory γ ϕ₀ t + 1) =
          t + ϕ₀ - aoiTrajectory γ ϕ₀ t := by omega
      rw [hidx, pow_succ', Matrix.mulVec_mulVec]
    · simp only [aoiNext_true, remoteEstimateStep_true, remoteEstimateClosedForm_def, pow_one]
      refine ⟨by omega, ?_⟩
      have hidx : t + 1 + ϕ₀ - 1 = t + ϕ₀ := by omega
      rw [hidx]

/-- Iterated Lyapunov covariance operator $\theta_n^i(\mathbf{X})$ (`\label{general_form}`),
defined by $\theta_n^0(\mathbf{X}) = \mathbf{X}$ and
$\theta_n^{i+1}(\mathbf{X}) = \theta_n(\theta_n^i(\mathbf{X})) =
\mathbf{A}_n \theta_n^i(\mathbf{X}) \mathbf{A}_n^\top + \mathbf{W}_n$. -/
def lyapunovIter (A W : Matrix l l ℝ) : ℕ → Matrix l l ℝ → Matrix l l ℝ
  | 0, X => X
  | i + 1, X => lyapunovStep A W (lyapunovIter A W i X)

@[simp, grind =]
theorem lyapunovIter_zero (A W X : Matrix l l ℝ) :
    lyapunovIter A W 0 X = X := by rfl

@[grind =]
theorem lyapunovIter_one (A W X : Matrix l l ℝ) :
    lyapunovIter A W 1 X = lyapunovStep A W X := by rfl

@[simp, grind =]
theorem lyapunovIter_succ (A W : Matrix l l ℝ) (i : ℕ) (X : Matrix l l ℝ) :
    lyapunovIter A W (i + 1) X = lyapunovStep A W (lyapunovIter A W i X) := by rfl

/-- `lyapunovIter A W i` coincides with the $i$-fold function iterate `(lyapunovStep A W)^[i]`. -/
theorem lyapunovIter_eq_iterate (A W : Matrix l l ℝ) (i : ℕ) (X : Matrix l l ℝ) :
    lyapunovIter A W i X = (lyapunovStep A W)^[i] X := by
  induction i generalizing X with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', lyapunovIter_succ, ih]

/-- Explicit closed-form expansion of the $i$-step Lyapunov iterate $\theta_n^i(\mathbf{X})$:
$$\theta_n^i(\mathbf{X}) = \mathbf{A}_n^i \mathbf{X} (\mathbf{A}_n^\top)^i +
\sum_{k=0}^{i-1} \mathbf{A}_n^k \mathbf{W}_n (\mathbf{A}_n^\top)^k.$$ -/
theorem lyapunovIter_eq_add_sum [DecidableEq l] (A W X : Matrix l l ℝ) (i : ℕ) :
    lyapunovIter A W i X =
      (A ^ i) * X * (A ^ i)ᵀ +
        ∑ k ∈ Finset.range i, (A ^ k) * W * (A ^ k)ᵀ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [lyapunovIter_succ, lyapunovStep_def, ih, Matrix.mul_add, Matrix.add_mul,
      Finset.mul_sum, Finset.sum_mul]
    have h1 : A * ((A ^ i) * X * (A ^ i)ᵀ) * Aᵀ =
        (A ^ (i + 1)) * X * (A ^ (i + 1))ᵀ := by
      rw [pow_succ', transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h2 : (∑ k ∈ Finset.range i, A * ((A ^ k) * W * (A ^ k)ᵀ) * Aᵀ) + W =
        ∑ k ∈ Finset.range (i + 1), (A ^ k) * W * (A ^ k)ᵀ := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mul, transpose_one, Matrix.mul_one]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [h1, add_assoc, h2]

/-- `lyapunovIter A W i` preserves positive semidefiniteness for all $i \in \mathbb{N}$. -/
theorem posSemidef_lyapunovIter {A W X : Matrix l l ℝ} (hW : W.PosSemidef) (hX : X.PosSemidef)
    (i : ℕ) : (lyapunovIter A W i X).PosSemidef := by
  induction i with
  | zero => exact hX
  | succ i ih => exact posSemidef_lyapunovStep hW ih

/-- Per-step estimation cost function $c_n(i) = \mathrm{Tr}(\theta_n^i(\bar{\mathbf{P}}_n))$
(`\label{eq:c}`, `\label{trace}`). -/
def estimationCost (A W PBar : Matrix l l ℝ) (i : ℕ) : ℝ :=
  (lyapunovIter A W i PBar).trace

@[simp, grind =]
theorem estimationCost_def (A W PBar : Matrix l l ℝ) (i : ℕ) :
    estimationCost A W PBar i = (lyapunovIter A W i PBar).trace := by rfl

/-- Explicit trace decomposition of the per-step estimation cost $c_n(i)$:
$$c_n(i) = \mathrm{Tr}(\mathbf{A}_n^i \bar{\mathbf{P}}_n (\mathbf{A}_n^\top)^i) +
\sum_{k=0}^{i-1} \mathrm{Tr}(\mathbf{A}_n^k \mathbf{W}_n (\mathbf{A}_n^\top)^k).$$ -/
theorem estimationCost_eq_trace_add_sum [DecidableEq l] (A W PBar : Matrix l l ℝ) (i : ℕ) :
    estimationCost A W PBar i =
      ((A ^ i) * PBar * (A ^ i)ᵀ).trace +
        ∑ k ∈ Finset.range i, ((A ^ k) * W * (A ^ k)ᵀ).trace := by
  rw [estimationCost_def, lyapunovIter_eq_add_sum, Matrix.trace_add, Matrix.trace_sum]

/-- When $\bar{\mathbf{P}}_n \succeq 0$ and $\mathbf{W}_n \succeq 0$, the estimation cost $c_n(i)$
is nonnegative for all $i \in \mathbb{N}$. -/
theorem estimationCost_nonneg {A W PBar : Matrix l l ℝ} (hW : W.PosSemidef)
    (hPBar : PBar.PosSemidef) (i : ℕ) : 0 ≤ estimationCost A W PBar i :=
  (posSemidef_lyapunovIter hW hPBar i).trace_nonneg

/-- Furthermore, the noise contribution is nondecreasing in $i$, so
$\mathrm{Tr}(\mathbf{A}_n^i \bar{\mathbf{P}}_n (\mathbf{A}_n^\top)^i) \le c_n(i)$ whenever
$\mathbf{W}_n \succeq 0$. -/
theorem trace_conj_pow_le_estimationCost [DecidableEq l] {A W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (i : ℕ) :
    ((A ^ i) * PBar * (A ^ i)ᵀ).trace ≤ estimationCost A W PBar i := by
  rw [estimationCost_eq_trace_add_sum]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range i, ((A ^ k) * W * (A ^ k)ᵀ).trace :=
    Finset.sum_nonneg fun k _ ↦ by
      have hconj : ((A ^ k) * W * (A ^ k)ᵀ).PosSemidef := by
        rw [← conjTranspose_eq_transpose_of_trivial]
        exact hW.mul_mul_conjTranspose_same (A ^ k)
      exact hconj.trace_nonneg
  linarith

end RemoteEstimationAndAoI

/-! ### 4. Definition 1 (Average Mean-Square Stability) and Lemma 1
(`\label{longterm}`, `\label{lem:c}`) -/

section StabilityAndLemma1

/-- Long-term average estimation cost of process $n$ along an AoI cost trajectory
$t \mapsto c_n(\phi_n(t))$, defined in `ℝ≥0∞` as (`\label{longterm}`):
$$J_n = \limsup_{T \to \infty} \frac{1}{T} \sum_{t=1}^T c_n(\phi_n(t)).$$ -/
noncomputable def sensorLongTermCost (costSeq : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℕ ↦ ENNReal.ofReal ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, costSeq t))
    atTop

theorem sensorLongTermCost_def (costSeq : ℕ → ℝ) :
    sensorLongTermCost costSeq =
      Filter.limsup
        (fun T : ℕ ↦ ENNReal.ofReal ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, costSeq t))
        atTop := by rfl

/-- Total long-term average estimation cost $J = \sum_{n=1}^N J_n$ across all $N$ processes
(`\label{longterm}`). -/
noncomputable def totalLongTermCost {N : Type*} [Fintype N] (costSeq : N → ℕ → ℝ) : ℝ≥0∞ :=
  ∑ n : N, sensorLongTermCost (costSeq n)

theorem totalLongTermCost_def {N : Type*} [Fintype N] (costSeq : N → ℕ → ℝ) :
    totalLongTermCost costSeq = ∑ n : N, sensorLongTermCost (costSeq n) := by rfl

/-- **Definition 1 (Average Mean-Square Stability, `\label{longterm}`)**: the $N$-sensor remote
estimation system is average mean-square stable if the total long-term average estimation cost
$J = \sum_{n=1}^N J_n$ is finite ($J < \infty$). -/
def IsAverageMeanSquareStable {N : Type*} [Fintype N] (costSeq : N → ℕ → ℝ) : Prop :=
  totalLongTermCost costSeq < ⊤

theorem isAverageMeanSquareStable_def {N : Type*} [Fintype N] (costSeq : N → ℕ → ℝ) :
    IsAverageMeanSquareStable costSeq ↔ totalLongTermCost costSeq < ⊤ := by rfl

/-- Total long-term average estimation cost $J = \sum_{n=1}^N J_n$ is finite if and only if each
sensor's long-term average estimation cost $J_n$ is finite. -/
theorem isAverageMeanSquareStable_iff_forall {N : Type*} [Fintype N] (costSeq : N → ℕ → ℝ) :
    IsAverageMeanSquareStable costSeq ↔ ∀ n : N, sensorLongTermCost (costSeq n) < ⊤ := by
  rw [isAverageMeanSquareStable_def, totalLongTermCost_def, ENNReal.sum_lt_top]
  simp

/-- If the finite-horizon Cesàro averages $\frac{1}{T} \sum_{t=1}^T c_n(\phi_n(t))$ are uniformly
bounded above by a real constant $B$, then $J_n \le \mathrm{ENNReal.ofReal}\,B < \infty$. -/
theorem sensorLongTermCost_le_of_forall_cesaro_le {costSeq : ℕ → ℝ} {B : ℝ}
    (hB : ∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, costSeq t ≤ B) :
    sensorLongTermCost costSeq ≤ ENNReal.ofReal B := by
  rw [sensorLongTermCost_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact ENNReal.ofReal_le_ofReal (hB T hT)

/-- Pointwise comparison of cost sequences preserves `sensorLongTermCost`. -/
theorem sensorLongTermCost_mono {f g : ℕ → ℝ} (hfg : ∀ t : ℕ, f t ≤ g t) :
    sensorLongTermCost f ≤ sensorLongTermCost g := by
  rw [sensorLongTermCost_def, sensorLongTermCost_def]
  refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop 1] with T _hT
  refine ENNReal.ofReal_le_ofReal ?_
  have hT_nn : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hfg t) hT_nn

/-- If `costSeq t ≤ B` for all `t ≥ 1`, then `sensorLongTermCost costSeq ≤ ENNReal.ofReal B`. -/
theorem sensorLongTermCost_le_of_forall_le {costSeq : ℕ → ℝ} {B : ℝ}
    (hB : ∀ t : ℕ, 1 ≤ t → costSeq t ≤ B) :
    sensorLongTermCost costSeq ≤ ENNReal.ofReal B := by
  refine sensorLongTermCost_le_of_forall_cesaro_le fun T hT ↦ ?_
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsum : ∑ t ∈ Finset.Icc 1 T, costSeq t ≤ (T : ℝ) * B := by
    calc ∑ t ∈ Finset.Icc 1 T, costSeq t
        ≤ ∑ _t ∈ Finset.Icc 1 T, B :=
          Finset.sum_le_sum fun t ht ↦ hB t (Finset.mem_Icc.mp ht).1
      _ = (T : ℝ) * B := by simp [Nat.card_Icc]
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, costSeq t
      ≤ (1 / (T : ℝ)) * ((T : ℝ) * B) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B := by field_simp [hT_pos.ne']

/-- If the finite-horizon Cesàro averages eventually exceed every real bound $M$, then
`sensorLongTermCost costSeq = ⊤` (in particular, it is not finite). -/
theorem not_sensorLongTermCost_lt_top_of_forall_ge {costSeq : ℕ → ℝ}
    (h : ∀ M : ℝ, ∃ N₀ : ℕ, ∀ T ≥ N₀, M ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, costSeq t) :
    ¬ sensorLongTermCost costSeq < ⊤ := by
  intro hlt
  set M : ℝ := (sensorLongTermCost costSeq).toReal + 1
  obtain ⟨N₀, hN₀⟩ := h M
  have hle : ENNReal.ofReal M ≤ sensorLongTermCost costSeq := by
    rw [sensorLongTermCost_def]
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    exact (Filter.eventually_atTop.mpr ⟨N₀, fun T hT ↦
      ENNReal.ofReal_le_ofReal (hN₀ T hT)⟩).frequently
  have htoReal : M ≤ (sensorLongTermCost costSeq).toReal := by
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    simpa [ENNReal.toReal_ofReal hM_nn] using ENNReal.toReal_mono hlt.ne hle
  dsimp [M] at htoReal
  linarith

variable {l : Type*} [Fintype l]

private theorem trace_mul_mul_transpose_eq_sum_toQuadraticForm' [DecidableEq l]
    (B Q : Matrix l l ℝ) :
    (B * Q * Bᵀ).trace = ∑ a : l, Q.toQuadraticForm' (fun b ↦ B a b) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.toQuadraticForm'_apply, Matrix.mul_apply,
    Matrix.transpose_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private theorem norm_sq_toLp_two (x : l → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ l)‖ ^ 2 = ∑ b : l, (x b) ^ 2 := by
  have hnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ l)‖ = √(x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using EuclideanSpace.norm_eq (WithLp.toLp 2 x)
  have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (x b)
  rw [hnorm, Real.sq_sqrt hnn]
  simp [dotProduct, sq]

private theorem map_ofReal_pow_local [DecidableEq l] (A : Matrix l l ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext a b
    by_cases h : a = b <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext a b
    simp [Matrix.mul_apply]

private theorem perronRoot_pow_two_mul_le_card_sq_mul_sum_sq [DecidableEq l] [Nonempty l]
    (A : Matrix l l ℝ) (i : ℕ) :
    (A.perronRoot) ^ (2 * i) ≤
      (Fintype.card l : ℝ) ^ 2 * ∑ a : l, ∑ b : l, ((A ^ i) a b) ^ 2 := by
  set S : ℝ := ∑ a : l, ∑ b : l, ((A ^ i) a b) ^ 2
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg ((A ^ i) a b)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨a₀⟩ := ‹Nonempty l›
    have h1 : (1 : ℝ) ≤ S := by
      have ha : ((A ^ 0) a₀ a₀) ^ 2 ≤ ∑ b : l, ((A ^ 0) a₀ b) ^ 2 :=
        Finset.single_le_sum (fun b _ ↦ sq_nonneg _) (Finset.mem_univ a₀)
      have hb : ∑ b : l, ((A ^ 0) a₀ b) ^ 2 ≤ S :=
        Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
          (Finset.mem_univ a₀)
      simpa using ha.trans hb
    have hcard : (1 : ℝ) ≤ (Fintype.card l : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (Fintype.card l : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      nlinarith
    simpa using one_le_mul_of_one_le_of_one_le hcard h1
  · let _ : NormedRing (Matrix l l ℂ) := Matrix.linftyOpNormedRing
    have hentry (a b : l) : |(A ^ i) a b| ≤ √S := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have h1 : ((A ^ i) a b) ^ 2 ≤ ∑ b' : l, ((A ^ i) a b') ^ 2 :=
        Finset.single_le_sum (fun b' _ ↦ sq_nonneg _) (Finset.mem_univ b)
      have h2 : ∑ b' : l, ((A ^ i) a b') ^ 2 ≤ S :=
        Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ sq_nonneg _)
          (Finset.mem_univ a)
      exact h1.trans h2
    have hrow (a : l) : ∑ b : l, |(A ^ i) a b| ≤ (Fintype.card l : ℝ) * √S := by
      calc ∑ b : l, |(A ^ i) a b|
          ≤ ∑ _b : l, √S := Finset.sum_le_sum fun b _ ↦ hentry a b
        _ = (Fintype.card l : ℝ) * √S := by simp
    have hnorm_le : ‖(A.map Complex.ofReal) ^ i‖ ≤ (Fintype.card l : ℝ) * √S := by
      rw [map_ofReal_pow_local A i, Matrix.linfty_opNorm_def]
      have hbound_nn : 0 ≤ (Fintype.card l : ℝ) * √S := by positivity
      let Bnn : ℝ≥0 := ⟨(Fintype.card l : ℝ) * √S, hbound_nn⟩
      change ((Finset.univ.sup fun a : l ↦
        ∑ b : l, ‖((A ^ i).map Complex.ofReal) a b‖₊ : ℝ≥0) : ℝ) ≤ (Bnn : ℝ)
      rw [NNReal.coe_le_coe]
      refine Finset.sup_le fun a _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      have heq : ∑ b : l, (‖((A ^ i).map Complex.ofReal) a b‖₊ : ℝ) =
          ∑ b : l, |(A ^ i) a b| :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
      rw [heq]
      exact hrow a
    have hper_le : A.perronRoot ^ i ≤ (Fintype.card l : ℝ) * √S := by
      rw [Matrix.perronRoot_eq_gelfandRadius]
      exact (gelfandRadius_pow_le_norm_pow (A.map Complex.ofReal) hi.ne').trans hnorm_le
    have hper_nn : 0 ≤ A.perronRoot ^ i := pow_nonneg A.perronRoot_nonneg i
    calc A.perronRoot ^ (2 * i)
        = (A.perronRoot ^ i) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ ((Fintype.card l : ℝ) * √S) ^ 2 :=
          pow_le_pow_left₀ hper_nn hper_le 2
      _ = (Fintype.card l : ℝ) ^ 2 * S := by rw [mul_pow, Real.sq_sqrt hS_nn]

/-- **Lemma 1, Lower Bound (`\label{lem:c}`, `\label{eq:lower}`)**: for any positive-definite
steady-state local covariance $\bar{\mathbf{P}}_n \succ 0$ and positive-semidefinite process noise
covariance $\mathbf{W}_n \succeq 0$ on a nonempty state space, there exists $\eta > 0$ such that
$$c_n(i) \ge \eta (\rho(\mathbf{A}_n))^{2i}, \quad \forall i \in \mathbb{N}.$$ -/
theorem lemma1_estimationCost_lower_bound [Nonempty l]
    (A : Matrix l l ℝ) {W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosDef) :
    ∃ η > 0, ∀ i : ℕ, η * (A.perronRoot) ^ (2 * i) ≤ estimationCost A W PBar i := by
  classical
  obtain ⟨a, _, ha_pos, _, hquad⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ PBar) continuous_const
      (fun _ ↦ hPBar)
  have hcard_pos : (0 : ℝ) < (Fintype.card l : ℝ) ^ 2 := by
    have : 0 < Fintype.card l := Fintype.card_pos
    positivity
  refine ⟨a / (Fintype.card l : ℝ) ^ 2, div_pos ha_pos hcard_pos, fun i ↦ ?_⟩
  have htr_ge : a * (∑ r : l, ∑ b : l, ((A ^ i) r b) ^ 2) ≤
      ((A ^ i) * PBar * (A ^ i)ᵀ).trace := by
    rw [trace_mul_mul_transpose_eq_sum_toQuadraticForm', Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hq := (hquad () (WithLp.toLp 2 (fun b ↦ (A ^ i) r b))).1
    rwa [norm_sq_toLp_two] at hq
  have hper := perronRoot_pow_two_mul_le_card_sq_mul_sum_sq A i
  have hdiv : (a / (Fintype.card l : ℝ) ^ 2) * (A.perronRoot) ^ (2 * i) ≤
      a * (∑ r : l, ∑ b : l, ((A ^ i) r b) ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hcard_pos]
    calc a * A.perronRoot ^ (2 * i)
        ≤ a * ((Fintype.card l : ℝ) ^ 2 * ∑ r : l, ∑ b : l, ((A ^ i) r b) ^ 2) :=
          mul_le_mul_of_nonneg_left hper ha_pos.le
      _ = a * (∑ r : l, ∑ b : l, ((A ^ i) r b) ^ 2) * (Fintype.card l : ℝ) ^ 2 := by ring
  exact hdiv.trans (htr_ge.trans (trace_conj_pow_le_estimationCost hW i))

/-- When $\rho(\mathbf{A}_n) \ge 1$, $\mathbf{W}_n \succ 0$, and $\bar{\mathbf{P}}_n \succeq 0$,
the estimation cost $c_n(i)$ grows at least linearly in the AoI $i$: there exists $\eta > 0$ such
that $\eta \cdot i \le c_n(i)$ for all $i \in \mathbb{N}$ (Section II-C, `draft_v1.tex:372`). -/
theorem lemma1_estimationCost_linear_lower_bound_of_one_le [Nonempty l]
    (A : Matrix l l ℝ) {W PBar : Matrix l l ℝ}
    (hW : W.PosDef) (hPBar : PBar.PosSemidef) (hρ : 1 ≤ A.perronRoot) :
    ∃ η > 0, ∀ i : ℕ, η * (i : ℝ) ≤ estimationCost A W PBar i := by
  classical
  obtain ⟨a, _, ha_pos, _, hquad⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ W) continuous_const
      (fun _ ↦ hW)
  have hcard_pos : (0 : ℝ) < (Fintype.card l : ℝ) ^ 2 := by
    have : 0 < Fintype.card l := Fintype.card_pos
    positivity
  refine ⟨a / (Fintype.card l : ℝ) ^ 2, div_pos ha_pos hcard_pos, fun i ↦ ?_⟩
  rw [estimationCost_eq_trace_add_sum]
  have hP_nn : 0 ≤ ((A ^ i) * PBar * (A ^ i)ᵀ).trace := by
    have hconj : ((A ^ i) * PBar * (A ^ i)ᵀ).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hPBar.mul_mul_conjTranspose_same (A ^ i)
    exact hconj.trace_nonneg
  have hterm (k : ℕ) : a / (Fintype.card l : ℝ) ^ 2 ≤ ((A ^ k) * W * (A ^ k)ᵀ).trace := by
    have htr_ge : a * (∑ r : l, ∑ b : l, ((A ^ k) r b) ^ 2) ≤
        ((A ^ k) * W * (A ^ k)ᵀ).trace := by
      rw [trace_mul_mul_transpose_eq_sum_toQuadraticForm', Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hq := (hquad () (WithLp.toLp 2 (fun b ↦ (A ^ k) r b))).1
      rwa [norm_sq_toLp_two] at hq
    have hper := perronRoot_pow_two_mul_le_card_sq_mul_sum_sq A k
    have h1_le : (1 : ℝ) ≤ A.perronRoot ^ (2 * k) := one_le_pow₀ hρ
    have hdiv : a / (Fintype.card l : ℝ) ^ 2 ≤
        a * (∑ r : l, ∑ b : l, ((A ^ k) r b) ^ 2) := by
      rw [div_le_iff₀ hcard_pos]
      calc a = a * 1 := (mul_one a).symm
        _ ≤ a * A.perronRoot ^ (2 * k) := mul_le_mul_of_nonneg_left h1_le ha_pos.le
        _ ≤ a * ((Fintype.card l : ℝ) ^ 2 * ∑ r : l, ∑ b : l, ((A ^ k) r b) ^ 2) :=
            mul_le_mul_of_nonneg_left hper ha_pos.le
        _ = a * (∑ r : l, ∑ b : l, ((A ^ k) r b) ^ 2) * (Fintype.card l : ℝ) ^ 2 := by ring
    exact hdiv.trans htr_ge
  have hsum_ge : a / (Fintype.card l : ℝ) ^ 2 * (i : ℝ) ≤
      ∑ k ∈ Finset.range i, ((A ^ k) * W * (A ^ k)ᵀ).trace := by
    calc a / (Fintype.card l : ℝ) ^ 2 * (i : ℝ)
        = ∑ _k ∈ Finset.range i, a / (Fintype.card l : ℝ) ^ 2 := by
            simp [mul_comm]
      _ ≤ ∑ k ∈ Finset.range i, ((A ^ k) * W * (A ^ k)ᵀ).trace :=
            Finset.sum_le_sum fun k _ ↦ hterm k
  linarith

private theorem trace_conj_le_of_entry_bound (B Q : Matrix l l ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ a b : l, |B a b| ≤ M) :
    |(B * Q * Bᵀ).trace| ≤ (∑ _a : l, ∑ b : l, ∑ c : l, |Q b c|) * M ^ 2 := by
  have hexpand : (B * Q * Bᵀ).trace =
      ∑ a : l, ∑ b : l, ∑ c : l, B a b * Q b c * B a c := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexpand, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have h1 : |B a b| * |B a c| ≤ M * M :=
    mul_le_mul (hB a b) (hB a c) (abs_nonneg _) hM
  calc |B a b| * |Q b c| * |B a c|
      = |Q b c| * (|B a b| * |B a c|) := by ring
    _ ≤ |Q b c| * (M * M) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |Q b c| * M ^ 2 := by ring

private theorem geom_sum_mul_local (r : ℝ) (i : ℕ) :
    (∑ k ∈ Finset.range i, r ^ k) * (r - 1) = r ^ i - 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- **Lemma 1, Upper Bound (`\label{lem:c}`, `\label{eq:upper}`)**: for any matrix $\mathbf{A}_n$,
steady-state covariance $\bar{\mathbf{P}}_n$, noise covariance $\mathbf{W}_n$, and $\epsilon > 0$
with $1 < \rho^2(\mathbf{A}_n) + \epsilon$ (in particular, whenever $\rho(\mathbf{A}_n) \ge 1$ and
$\epsilon > 0$), there exists $\kappa > 0$ such that
$$c_n(i) < \kappa \left(\rho^2(\mathbf{A}_n) + \epsilon\right)^i, \quad \forall i \in \mathbb{N}.$$
-/
theorem lemma1_estimationCost_upper_bound_of_one_lt
    (A W PBar : Matrix l l ℝ) {ε : ℝ} (hε : 0 < ε)
    (h1 : 1 < A.perronRoot ^ 2 + ε) :
    ∃ κ > 0, ∀ i : ℕ, estimationCost A W PBar i < κ * (A.perronRoot ^ 2 + ε) ^ i := by
  classical
  set r : ℝ := A.perronRoot ^ 2 + ε
  have hr_pos : 0 < r := lt_trans zero_lt_one h1
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr h1
  have hθ_gt : A.perronRoot < √r := by
    rw [← Real.sqrt_sq A.perronRoot_nonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [r]; linarith)
  obtain ⟨C, hC_pos, ρ, ⟨hρ_pos, hρ_lt⟩, hpow⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt hθ_gt
  have hbound_entry (k : ℕ) (a b : l) : |(A ^ k) a b| ≤ C * (√r) ^ k :=
    (hpow k a b).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_lt.le k) hC_pos.le)
  have hsqrt_sq (k : ℕ) : (C * (√r) ^ k) ^ 2 = C ^ 2 * r ^ k := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hr_pos.le]
  set SP : ℝ := ∑ _a : l, ∑ b : l, ∑ c : l, |PBar b c|
  set SW : ℝ := ∑ _a : l, ∑ b : l, ∑ c : l, |W b c|
  have hSP_nn : 0 ≤ SP :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      abs_nonneg _
  have hSW_nn : 0 ≤ SW :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      abs_nonneg _
  set κ : ℝ := SP * C ^ 2 + SW * C ^ 2 / (r - 1) + 1
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hκ_pos, fun i ↦ ?_⟩
  rw [estimationCost_eq_trace_add_sum]
  have htermP : ((A ^ i) * PBar * (A ^ i)ᵀ).trace ≤ (SP * C ^ 2) * r ^ i := by
    have habs := trace_conj_le_of_entry_bound (A ^ i) PBar (by positivity) (hbound_entry i)
    rw [hsqrt_sq i, ← mul_assoc] at habs
    exact (le_abs_self _).trans habs
  have htermW (k : ℕ) : ((A ^ k) * W * (A ^ k)ᵀ).trace ≤ (SW * C ^ 2) * r ^ k := by
    have habs := trace_conj_le_of_entry_bound (A ^ k) W (by positivity) (hbound_entry k)
    rw [hsqrt_sq k, ← mul_assoc] at habs
    exact (le_abs_self _).trans habs
  have hgeom : ∑ k ∈ Finset.range i, r ^ k ≤ r ^ i / (r - 1) := by
    rw [le_div_iff₀ hr_sub_pos]
    have hgs := geom_sum_mul_local r i
    linarith
  have hsumW : ∑ k ∈ Finset.range i, ((A ^ k) * W * (A ^ k)ᵀ).trace ≤
      (SW * C ^ 2 / (r - 1)) * r ^ i := by
    calc ∑ k ∈ Finset.range i, ((A ^ k) * W * (A ^ k)ᵀ).trace
        ≤ ∑ k ∈ Finset.range i, (SW * C ^ 2) * r ^ k :=
          Finset.sum_le_sum fun k _ ↦ htermW k
      _ = (SW * C ^ 2) * ∑ k ∈ Finset.range i, r ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (SW * C ^ 2) * (r ^ i / (r - 1)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (SW * C ^ 2 / (r - 1)) * r ^ i := by ring
  have hri_pos : 0 < r ^ i := pow_pos hr_pos i
  calc ((A ^ i) * PBar * (A ^ i)ᵀ).trace +
        ∑ k ∈ Finset.range i, ((A ^ k) * W * (A ^ k)ᵀ).trace
      ≤ (SP * C ^ 2) * r ^ i + (SW * C ^ 2 / (r - 1)) * r ^ i := add_le_add htermP hsumW
    _ = (SP * C ^ 2 + SW * C ^ 2 / (r - 1)) * r ^ i := by ring
    _ < (SP * C ^ 2 + SW * C ^ 2 / (r - 1) + 1) * r ^ i := by linarith
    _ = κ * r ^ i := by rfl

/-- **Lemma 1 (`\label{lem:c}`, `\label{eq:upper}`, `\label{eq:lower}`)**: for any unstable or
marginally unstable process ($\rho(\mathbf{A}_n) \ge 1$) with $\bar{\mathbf{P}}_n \succ 0$ and
$\mathbf{W}_n \succeq 0$, and any $\epsilon > 0$, there exist positive constants $\kappa > 0$ and
$\eta > 0$ such that for all $i \in \mathbb{N}$:
$$c_n(i) < \kappa \left(\rho^2(\mathbf{A}_n) + \epsilon\right)^i \quad \text{and} \quad
c_n(i) \ge \eta (\rho(\mathbf{A}_n))^{2i}.$$ -/
theorem lemma1_estimationCost_bounds [Nonempty l]
    (A : Matrix l l ℝ) {W PBar : Matrix l l ℝ}
    (hW : W.PosSemidef) (hPBar : PBar.PosDef) (hρ : 1 ≤ A.perronRoot)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∃ η > 0, ∀ i : ℕ,
      estimationCost A W PBar i < κ * (A.perronRoot ^ 2 + ε) ^ i ∧
        η * (A.perronRoot) ^ (2 * i) ≤ estimationCost A W PBar i := by
  have h1 : 1 < A.perronRoot ^ 2 + ε := by nlinarith
  obtain ⟨κ, hκ, hup⟩ := lemma1_estimationCost_upper_bound_of_one_lt A W PBar hε h1
  obtain ⟨η, hη, hlo⟩ := lemma1_estimationCost_lower_bound A hW hPBar
  exact ⟨κ, hκ, η, hη, fun i ↦ ⟨hup i, hlo i⟩⟩

/-- When a plant is open-loop stable ($\rho(\mathbf{A}_n) < 1$), its per-step estimation cost
$c_n(i)$ is uniformly bounded across all AoI values $i \in \mathbb{N}$, so its long-term average
estimation cost is always finite under any scheduling policy (`\label{sec:key}`, p. 3). -/
theorem exists_estimationCost_upper_bound_of_perronRoot_lt_one
    (A W PBar : Matrix l l ℝ) (hρ : A.perronRoot < 1) :
    ∃ κ > 0, ∀ i : ℕ, estimationCost A W PBar i ≤ κ := by
  classical
  obtain ⟨C, hC_pos, ρ, ⟨hρ_pos, hρ_lt⟩, hpow⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  set r : ℝ := ρ ^ 2
  have hr_nn : 0 ≤ r := sq_nonneg ρ
  have hr_lt : r < 1 := by dsimp [r]; nlinarith
  have hr_sub_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  set SP : ℝ := ∑ _a : l, ∑ b : l, ∑ c : l, |PBar b c|
  set SW : ℝ := ∑ _a : l, ∑ b : l, ∑ c : l, |W b c|
  have hSP_nn : 0 ≤ SP :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      abs_nonneg _
  have hSW_nn : 0 ≤ SW :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      abs_nonneg _
  set κ : ℝ := SP * C ^ 2 + SW * C ^ 2 / (1 - r) + 1
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hκ_pos, fun i ↦ ?_⟩
  rw [estimationCost_eq_trace_add_sum]
  have hsq (k : ℕ) : (C * ρ ^ k) ^ 2 = C ^ 2 * r ^ k := by
    dsimp [r]; ring
  have hri_le_one : r ^ i ≤ 1 := pow_le_one₀ hr_nn hr_lt.le
  have htermP : ((A ^ i) * PBar * (A ^ i)ᵀ).trace ≤ SP * C ^ 2 := by
    have habs := trace_conj_le_of_entry_bound (A ^ i) PBar (by positivity) (hpow i)
    rw [hsq i, ← mul_assoc] at habs
    calc ((A ^ i) * PBar * (A ^ i)ᵀ).trace
        ≤ (SP * C ^ 2) * r ^ i := (le_abs_self _).trans habs
      _ ≤ (SP * C ^ 2) * 1 := mul_le_mul_of_nonneg_left hri_le_one (by positivity)
      _ = SP * C ^ 2 := mul_one _
  have htermW (k : ℕ) : ((A ^ k) * W * (A ^ k)ᵀ).trace ≤ (SW * C ^ 2) * r ^ k := by
    have habs := trace_conj_le_of_entry_bound (A ^ k) W (by positivity) (hpow k)
    rw [hsq k, ← mul_assoc] at habs
    exact (le_abs_self _).trans habs
  have hgeom : ∑ k ∈ Finset.range i, r ^ k ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ hr_sub_pos]
    have hgs := geom_sum_mul_local r i
    have hrpow_nn : 0 ≤ r ^ i := pow_nonneg hr_nn i
    linarith
  have hsumW : ∑ k ∈ Finset.range i, ((A ^ k) * W * (A ^ k)ᵀ).trace ≤
      SW * C ^ 2 / (1 - r) := by
    calc ∑ k ∈ Finset.range i, ((A ^ k) * W * (A ^ k)ᵀ).trace
        ≤ ∑ k ∈ Finset.range i, (SW * C ^ 2) * r ^ k :=
          Finset.sum_le_sum fun k _ ↦ htermW k
      _ = (SW * C ^ 2) * ∑ k ∈ Finset.range i, r ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (SW * C ^ 2) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = SW * C ^ 2 / (1 - r) := by ring
  dsimp [κ]
  linarith

/-- **Case-1 counterexample to the literal upper bound in Lemma 1 (`\label{lem:c}`,
`\label{eq:upper}`, `draft_v1.tex:389`)**: when $\rho(\mathbf{A}) < 1$ and $\mathbf{W} \ne 0$,
taking $0 < \epsilon \le 1 - \rho^2(\mathbf{A})$ yields $\rho^2(\mathbf{A}) + \epsilon \le 1$ so
$(\rho^2(\mathbf{A}) + \epsilon)^i$ decays or stays $\le 1$ while $c(i) \ge \mathrm{Tr}(\mathbf{W})
>
0$ for all $i \ge 1$. On the 1D steady-state local Kalman filter with $A = 0$, $W = 1$, $C = 1$,
$Z = 1$, $\bar{P} = 1/2$, and $\epsilon = 1/2$, all standing §II assumptions (`W.PosDef`,
`Z.PosDef`, `PBar.PosDef`, `IsSteadyStateLocalKF A W C Z PBar`, $\epsilon > 0$) hold and
`A.perronRoot = 0`, yet `estimationCost A W PBar i = 1` for all $i \ge 1$ while
`(A.perronRoot ^ 2 + ε) ^ i = (1 / 2) ^ i → 0`, so no $\kappa > 0$ satisfies eq. (16).
Repaired in `lemma1_estimationCost_upper_bound_of_one_lt` (`1 < A.perronRoot ^ 2 + ε`) and
`exists_estimationCost_upper_bound_of_perronRoot_lt_one` (`A.perronRoot < 1`). -/
theorem lemma1_upper_bound_counterexample_of_stable :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
    let PBar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
    let ε : ℝ := 1 / 2
    W.PosDef ∧ Z.PosDef ∧ PBar.PosDef ∧ IsSteadyStateLocalKF A W C Z PBar ∧
      A.perronRoot = 0 ∧ 0 < ε ∧
      (∀ i : ℕ, 1 ≤ i → estimationCost A W PBar i = 1) ∧
      ¬ ∃ κ : ℝ, ∀ i : ℕ, 1 ≤ i →
        estimationCost A W PBar i < κ * (A.perronRoot ^ 2 + ε) ^ i := by
  intro A W C Z PBar ε
  have h1posDef : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simpa [dotProduct] using mul_self_pos.mpr hx0
  have hPBar_posDef : PBar.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i; fin_cases j; rfl
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
      have hval : dotProduct (star x) (PBar *ᵥ x) = (1 / 2 : ℝ) * (x 0 * x 0) := by
        simp [PBar, Matrix.mulVec, dotProduct]
        ring
      rw [hval]
      exact mul_pos (by norm_num) (mul_self_pos.mpr hx0)
  have hKF : IsSteadyStateLocalKF A W C Z PBar := by
    rw [isSteadyStateLocalKF_def]
    dsimp only
    rw [lyapunovStep_def, kfUpdateCov_def, kalmanGain_def]
    have hPpred : A * PBar * Aᵀ + W = 1 := by simp [A, W]
    have hden : C * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Cᵀ + Z = Matrix.of ![![(2 : ℝ)]] := by
      ext i j; fin_cases i; fin_cases j
      simp [C, Z]; norm_num
    have hinv : (Matrix.of ![![(2 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
        Matrix.of ![![(1 / 2 : ℝ)]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
    rw [hPpred, hden, hinv]
    ext i j; fin_cases i; fin_cases j
    simp [PBar, C, Matrix.mul_apply]; norm_num
  have hper : A.perronRoot = 0 := by
    change (0 : Matrix (Fin 1) (Fin 1) ℝ).perronRoot = 0
    refine le_antisymm ?_ (Matrix.perronRoot_nonneg _)
    refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt (A := (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun i j ↦ le_rfl) Nat.one_pos (M := θ) fun i ↦ by simp [hθ]
    simpa using hlt.le
  have hcost : ∀ i : ℕ, 1 ≤ i → estimationCost A W PBar i = 1 := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [estimationCost_def, lyapunovIter_succ, lyapunovStep_def]
    simp [A, W]
  have hno : ¬ ∃ κ : ℝ, ∀ i : ℕ, 1 ≤ i →
      estimationCost A W PBar i < κ * (A.perronRoot ^ 2 + ε) ^ i := by
    rintro ⟨κ, hκ⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / max κ 1)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let i : ℕ := max N 1
    have hi_one : 1 ≤ i := le_max_right _ _
    have hcost_i : estimationCost A W PBar i = 1 := hcost i hi_one
    have hbound_i := hκ i hi_one
    rw [hcost_i, hper, zero_pow two_ne_zero, zero_add] at hbound_i
    have hpow_le : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    have hmax_pos : 0 < max κ 1 := lt_of_lt_of_le zero_lt_one (le_max_right κ 1)
    have hκ_le : κ ≤ max κ 1 := le_max_left κ 1
    have hmul_lt : κ * (1 / 2 : ℝ) ^ i < 1 := calc
      κ * (1 / 2 : ℝ) ^ i ≤ max κ 1 * (1 / 2 : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right hκ_le (by positivity)
      _ ≤ max κ 1 * (1 / 2 : ℝ) ^ N := mul_le_mul_of_nonneg_left hpow_le hmax_pos.le
      _ < max κ 1 * (1 / max κ 1) := mul_lt_mul_of_pos_left hN hmax_pos
      _ = 1 := mul_one_div_cancel hmax_pos.ne'
    linarith
  exact ⟨h1posDef, h1posDef, hPBar_posDef, hKF, hper, by norm_num, hcost, hno⟩

end StabilityAndLemma1

/-! ### 5. Stationary Transmission Scheduling Policies (`\label{eq:schedule_0}`) -/

section SchedulingPolicy

/-- A single-step scheduling action $\bm{\nu}(t) = [\nu_1(t), \dots, \nu_N(t)] \in
\{0, 1, \dots, M\}^N$ assigning each sensor $n \in \mathcal{N}$ either `none` ($\nu_n(t) = 0$,
unscheduled) or `some m` ($\nu_n(t) = m \in \mathcal{M}$, scheduled on frequency channel $m$). -/
abbrev SchedulingAction (N M_freq : Type*) : Type _ :=
  N → Option M_freq

/-- Channel contention constraint (Section II-C): each frequency channel can transmit at most one
sensor packet at a time, and each scheduled sensor takes at most one frequency channel. -/
def IsValidSchedulingAction {N M_freq : Type*} (ν : SchedulingAction N M_freq) : Prop :=
  ∀ n₁ n₂ : N, ∀ m : M_freq, ν n₁ = some m → ν n₂ = some m → n₁ = n₂

theorem isValidSchedulingAction_def {N M_freq : Type*} (ν : SchedulingAction N M_freq) :
    IsValidSchedulingAction ν ↔
      ∀ n₁ n₂ : N, ∀ m : M_freq, ν n₁ = some m → ν n₂ = some m → n₁ = n₂ := by rfl

/-- Deterministic stationary transmission scheduling policy
$\bm{\nu}(t) = \pi(\bm{\phi}(t), \tilde{\mathbf{h}}(t))$ (`\label{eq:schedule_0}`). -/
abbrev StationarySchedulingPolicy (N M_tilde M_freq : Type*) : Type _ :=
  (N → ℕ) → M_tilde → SchedulingAction N M_freq

end SchedulingPolicy

end Papers.arxiv_2203_16826
