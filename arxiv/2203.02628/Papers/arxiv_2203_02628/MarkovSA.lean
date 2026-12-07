module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, John Paul Clarke, Siva Theja
   Maguluri, "Target Network and Truncation Overcome The Deadly Triad in $Q$-Learning",
   arXiv:2203.02628 (v2), https://arxiv.org/abs/2203.02628. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Finite-Sample Mean-Square Bounds for Markovian Stochastic Approximation

Finite-sample mean-square error bounds for constant-stepsize Markovian stochastic approximation
$x_{k+1} = x_k + \alpha F(x_k, Y_k)$ on `EuclideanSpace ℝ (Fin d)` driven by a finite-state Markov
chain (*Target Network and Truncation Overcome the Deadly Triad in $Q$-learning*, Zaiwei Chen,
John-Paul Clarke, Siva Theja Maguluri, `arXiv:2203.02628v2`), under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2203_02628.markovSAIter`, `Papers.arxiv_2203_02628.takePrefix`,
  `Papers.arxiv_2203_02628.markovChainExpect`, `Papers.arxiv_2203_02628.markovHistoryExpect`,
  `Papers.arxiv_2203_02628.meanSAOperator`, `Papers.arxiv_2203_02628.kappa_le_lip_of_drift`,
  `Papers.arxiv_2203_02628.exists_maxTvDist_le_of_geometric_mixing`,
  `Papers.arxiv_2203_02628.markovSA_mse_bound_of_mixing_horizon_of_le`,
  `Papers.arxiv_2203_02628.markovSA_mse_bound_of_mixing_horizon`,
  `Papers.arxiv_2203_02628.chen2019_cor_2_1`,
  `Papers.arxiv_2203_02628.chen2019_tau_zero_counterexample`,
  `Papers.arxiv_2203_02628.chen2019_small_lip_counterexample`.

## Source correspondence
* Appendix B.2, Theorem B.1 (, Eq. ) ↔
  `markovSA_mse_bound_of_mixing_horizon_of_le`, `markovSA_mse_bound_of_mixing_horizon`,
  `chen2019_cor_2_1`.

## Formalization Notes
* Theorem B.1 (, `arXiv:2203.02628v2`) defines $\tau_\alpha$ over $k \ge 0$
  and omits $1 \le \max(L_1, L_2)$, permitting $\tau_\alpha = 0$
  (`chen2019_tau_zero_counterexample`) and $\tau_\alpha = 1$ with $\max(L_1, L_2) < 1$
  (`chen2019_small_lip_counterexample`) to violate the bound; repaired via $1 \le \tau_\alpha$
  and $1 \le \max(L_1, L_2)$.
-/
public section
noncomputable section
open Finset Matrix ProbabilityTheory BigOperators

namespace Papers.arxiv_2203_02628
local notation "E" d:max => EuclideanSpace ℝ (Fin d)

section Trajectory
variable {Y : Type*}
/-- Trajectory iterate $x_k$ of Markovian SA $x_{k+1} = x_k + \alpha F(x_k, Y_k)$. -/
def markovSAIter {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ∀ (k : ℕ), (Fin k → Y) → EuclideanSpace ℝ (Fin d)
  | 0, _ => x₀
  | k + 1, h => let xk := markovSAIter F α x₀ k (Fin.init h); xk + α • F xk (h (Fin.last k))
@[simp, grind =] theorem markovSAIter_zero {d : ℕ} (F : E d → Y → E d) (α : ℝ) (x₀ : E d)
    (h : Fin 0 → Y) : markovSAIter F α x₀ 0 h = x₀ := by rfl
theorem markovSAIter_succ {d : ℕ} (F : E d → Y → E d) (α : ℝ) (x₀ : E d) (k : ℕ)
    (h : Fin (k + 1) → Y) : markovSAIter F α x₀ (k + 1) h = markovSAIter F α x₀ k (Fin.init h) +
      α • F (markovSAIter F α x₀ k (Fin.init h)) (h (Fin.last k)) := by rfl
@[simp, grind =] theorem markovSAIter_snoc {d : ℕ} (F : E d → Y → E d) (α : ℝ) (x₀ : E d) (k : ℕ)
    (h : Fin k → Y) (y : Y) : markovSAIter F α x₀ (k + 1) (Fin.snoc h y) =
      markovSAIter F α x₀ k h + α • F (markovSAIter F α x₀ k h) y := by simp [markovSAIter_succ]
/-- Prefix truncation taking the first `n` steps of a history of length `n + τ`. -/
def takePrefix {n τ : ℕ} (h : Fin (n + τ) → Y) : Fin n → Y := fun i ↦ h (Fin.castAdd τ i)
theorem takePrefix_def {n τ : ℕ} (h : Fin (n + τ) → Y) :
    takePrefix h = fun i ↦ h (Fin.castAdd τ i) := by rfl
@[simp, grind =] theorem takePrefix_apply {n τ : ℕ} (h : Fin (n + τ) → Y) (i : Fin n) :
    takePrefix h i = h (Fin.castAdd τ i) := by rfl
theorem takePrefix_zero {n : ℕ} (h : Fin (n + 0) → Y) : takePrefix (τ := 0) h = h := by rfl
@[simp, grind =] theorem takePrefix_snoc {n τ : ℕ} (h : Fin (n + τ) → Y) (y : Y) :
    takePrefix (n := n) (τ := τ + 1) (Fin.snoc h y) = takePrefix (n := n) (τ := τ) h := by
  ext i; have hc : Fin.castAdd (τ + 1) i = (Fin.castAdd τ i).castSucc := rfl; simp [hc]
theorem takePrefix_init {n τ : ℕ} (h : Fin (n + (τ + 1)) → Y) :
    takePrefix (n := n) (τ := τ) (Fin.init h) = takePrefix (n := n) (τ := τ + 1) h := by rfl
end Trajectory

section Expectation
variable {Y : Type*} [Fintype Y]
section ExplicitExpect
variable (P : Matrix Y Y ℝ) (μ₀ : Y → ℝ)
/-- Finite-horizon expectation $\mathbb{E}[g(Y_0, \dots, Y_{k-1}, Y_k)]$ for Markov chain $P$. -/
def markovChainExpect : ∀ (k : ℕ), ((Fin k → Y) → Y → ℝ) → ℝ
  | 0, g => ∑ y₀ : Y, μ₀ y₀ * g Fin.elim0 y₀
  | k + 1, g => markovChainExpect k (fun h yk ↦ ∑ y' : Y, P yk y' * g (Fin.snoc h yk) y')
@[simp, grind =] theorem markovChainExpect_zero (g : (Fin 0 → Y) → Y → ℝ) :
    markovChainExpect P μ₀ 0 g = ∑ y₀ : Y, μ₀ y₀ * g Fin.elim0 y₀ := by rfl
theorem markovChainExpect_succ (k : ℕ) (g : (Fin (k + 1) → Y) → Y → ℝ) :
    markovChainExpect P μ₀ (k + 1) g =
      markovChainExpect P μ₀ k (fun h yk ↦ ∑ y' : Y, P yk y' * g (Fin.snoc h yk) y') := by rfl
/-- Finite-horizon expectation $\mathbb{E}[\varphi(Y_0, \dots, Y_{k-1})]$ on histories. -/
def markovHistoryExpect (k : ℕ) (φ : (Fin k → Y) → ℝ) : ℝ :=
  markovChainExpect P μ₀ k fun h _ ↦ φ h
theorem markovHistoryExpect_def (k : ℕ) :
    markovHistoryExpect P μ₀ k = fun φ ↦ markovChainExpect P μ₀ k fun h _ ↦ φ h := by rfl
@[simp, grind =] theorem markovHistoryExpect_apply (k : ℕ) (φ : (Fin k → Y) → ℝ) :
    markovHistoryExpect P μ₀ k φ = markovChainExpect P μ₀ k (fun h _ ↦ φ h) := by rfl
theorem markovChainExpect_add : ∀ (k : ℕ) (g₁ g₂ : (Fin k → Y) → Y → ℝ),
    markovChainExpect P μ₀ k (fun h y ↦ g₁ h y + g₂ h y) =
      markovChainExpect P μ₀ k g₁ + markovChainExpect P μ₀ k g₂
  | 0, _, _ => by simp only [markovChainExpect_zero, mul_add, Finset.sum_add_distrib]
  | k + 1, _, _ => by simp only [markovChainExpect_succ, mul_add, Finset.sum_add_distrib]; exact
      markovChainExpect_add k _ _
theorem markovChainExpect_const_mul (c : ℝ) : ∀ (k : ℕ) (g : (Fin k → Y) → Y → ℝ),
    markovChainExpect P μ₀ k (fun h y ↦ c * g h y) = c * markovChainExpect P μ₀ k g
  | 0, _ => by simp_rw [markovChainExpect_zero, mul_left_comm _ c, ← Finset.mul_sum]
  | k + 1, _ => by simp_rw [markovChainExpect_succ, mul_left_comm _ c, ← Finset.mul_sum]; exact
      markovChainExpect_const_mul c k _
theorem markovHistoryExpect_add (k : ℕ) (φ₁ φ₂ : (Fin k → Y) → ℝ) :
    markovHistoryExpect P μ₀ k (fun h ↦ φ₁ h + φ₂ h) =
      markovHistoryExpect P μ₀ k φ₁ + markovHistoryExpect P μ₀ k φ₂ :=
  markovChainExpect_add P μ₀ k _ _
theorem markovHistoryExpect_const_mul (c : ℝ) (k : ℕ) (φ : (Fin k → Y) → ℝ) :
    markovHistoryExpect P μ₀ k (fun h ↦ c * φ h) = c * markovHistoryExpect P μ₀ k φ :=
  markovChainExpect_const_mul P μ₀ c k _
end ExplicitExpect

section ImplicitExpect
variable {P : Matrix Y Y ℝ} {μ₀ : Y → ℝ}
theorem markovHistoryExpect_zero (hμ₀ : IsProbDist μ₀) (φ : (Fin 0 → Y) → ℝ) :
    markovHistoryExpect P μ₀ 0 φ = φ Fin.elim0 := by simp [← Finset.sum_mul, hμ₀.sum_eq_one]
theorem markovHistoryExpect_succ (hP : IsStochasticMatrix P) (μ₀ : Y → ℝ) (k : ℕ)
    (φ : (Fin (k + 1) → Y) → ℝ) : markovHistoryExpect P μ₀ (k + 1) φ =
      markovChainExpect P μ₀ k (fun h yk ↦ φ (Fin.snoc h yk)) := by
  simp [markovChainExpect_succ, ← Finset.sum_mul, hP.row_sum]
theorem markovChainExpect_const (hP : IsStochasticMatrix P) (hμ₀ : IsProbDist μ₀) (c : ℝ) :
    ∀ k : ℕ, markovChainExpect P μ₀ k (fun _ _ ↦ c) = c
  | 0 => by simp [← Finset.sum_mul, hμ₀.sum_eq_one]
  | k + 1 => by simp [markovChainExpect_succ, ← Finset.sum_mul, hP.row_sum,
      markovChainExpect_const hP hμ₀ c k]
theorem markovChainExpect_mono (hP : IsStochasticMatrix P) (hμ₀ : IsProbDist μ₀) :
    ∀ {k : ℕ} {g₁ g₂ : (Fin k → Y) → Y → ℝ},
      (∀ h y, g₁ h y ≤ g₂ h y) → markovChainExpect P μ₀ k g₁ ≤ markovChainExpect P μ₀ k g₂
  | 0, _, _, hle =>
      Finset.sum_le_sum fun y₀ _ ↦ mul_le_mul_of_nonneg_left (hle Fin.elim0 y₀) (hμ₀.nonneg y₀)
  | _ + 1, _, _, hle => by
      simp only [markovChainExpect_succ]; exact markovChainExpect_mono hP hμ₀ fun h yk ↦
        Finset.sum_le_sum fun y' _ ↦
          mul_le_mul_of_nonneg_left (hle (Fin.snoc h yk) y') (hP.nonneg yk y')
theorem markovHistoryExpect_const (hP : IsStochasticMatrix P) (hμ₀ : IsProbDist μ₀) (c : ℝ)
    (k : ℕ) : markovHistoryExpect P μ₀ k (fun _ ↦ c) = c := markovChainExpect_const hP hμ₀ c k
theorem markovHistoryExpect_mono (hP : IsStochasticMatrix P) (hμ₀ : IsProbDist μ₀) {k : ℕ}
    {φ₁ φ₂ : (Fin k → Y) → ℝ} (hle : ∀ h, φ₁ h ≤ φ₂ h) :
    markovHistoryExpect P μ₀ k φ₁ ≤ markovHistoryExpect P μ₀ k φ₂ :=
  markovChainExpect_mono hP hμ₀ fun h _ ↦ hle h
theorem markovHistoryExpect_le_of_pointwise (hP : IsStochasticMatrix P) (hμ₀ : IsProbDist μ₀)
    {k : ℕ} {φ : (Fin k → Y) → ℝ} {c : ℝ} (hle : ∀ h, φ h ≤ c) :
    markovHistoryExpect P μ₀ k φ ≤ c :=
  (markovHistoryExpect_mono hP hμ₀ hle).trans_eq (markovHistoryExpect_const hP hμ₀ c k)
end ImplicitExpect

/-- Chapman–Kolmogorov $\tau$-step conditioning identity for `markovChainExpect`. -/
theorem markovChainExpect_takePrefix_pow [DecidableEq Y] (P : Matrix Y Y ℝ) (μ₀ : Y → ℝ) (n : ℕ) :
    ∀ (τ : ℕ) (ψ : (Fin n → Y) → Y → ℝ),
      markovChainExpect P μ₀ (n + τ) (fun h y ↦ ψ (takePrefix h) y) =
        markovChainExpect P μ₀ n (fun h₀ y₀ ↦ ∑ y : Y, (P ^ τ) y₀ y * ψ h₀ y)
  | 0, _ => by simp [takePrefix_zero, Matrix.one_apply]
  | τ + 1, ψ => by
      change markovChainExpect P μ₀ ((n + τ) + 1)
        (fun h y ↦ ψ (takePrefix (n := n) (τ := τ + 1) h) y) = _
      rw [markovChainExpect_succ]; simp only [takePrefix_snoc]
      rw [markovChainExpect_takePrefix_pow P μ₀ n τ (fun h₀ yk ↦ ∑ y' : Y, P yk y' * ψ h₀ y')]
      congr 1; ext h₀ y₀; simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]; exact Finset.sum_comm
theorem markovHistoryExpect_takePrefix {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (μ₀ : Y → ℝ) (n τ : ℕ) (φ : (Fin n → Y) → ℝ) :
    markovHistoryExpect P μ₀ (n + τ) (fun h ↦ φ (takePrefix h)) =
      markovHistoryExpect P μ₀ n φ := by
  classical simp [markovChainExpect_takePrefix_pow P μ₀ n τ (fun h₀ _ ↦ φ h₀), ← Finset.sum_mul,
    (hP.pow τ).row_sum]
/-- Under geometric TV mixing, every threshold $\delta > 0$ is attained at a finite step. -/
theorem exists_maxTvDist_le_of_geometric_mixing [DecidableEq Y] {P : Matrix Y Y ℝ} {ν : Y → ℝ}
    {C ρ δ : ℝ} (hC : 0 < C) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (hGeom : ∀ k : ℕ, P.maxTvDist ν k ≤ C * ρ ^ k) : ∃ k : ℕ, P.maxTvDist ν k ≤ δ := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hC) hρ.2
  exact ⟨k, (hGeom k).trans
    ((mul_lt_mul_of_pos_left hk hC).trans_eq (mul_div_cancel₀ δ hC.ne')).le⟩
/-- Stationary mean operator $\bar{F}(x) = \sum_{y \in \mathcal{Y}} \nu(y) F(x, y)$. -/
def meanSAOperator {d : ℕ} (ν : Y → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := ∑ y : Y, ν y • F x y
theorem meanSAOperator_def {d : ℕ} (ν : Y → ℝ) (F : E d → Y → E d) :
    meanSAOperator ν F = fun x ↦ ∑ y : Y, ν y • F x y := by rfl
@[simp, grind =] theorem meanSAOperator_apply {d : ℕ} (ν : Y → ℝ) (F : E d → Y → E d) (x : E d) :
    meanSAOperator ν F x = ∑ y : Y, ν y • F x y := by rfl

section MSEBounds
variable {d : ℕ} {P : Matrix Y Y ℝ} {ν μ₀ : Y → ℝ}
  {F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d)}
  {xStar x₀ : EuclideanSpace ℝ (Fin d)} {L₁ L₂ κ α : ℝ}
private lemma quad_window_aux (a b : ℝ) :
    ((129 / 128 : ℝ) * a + (1 / 128 : ℝ) * b) ^ 2 ≤ 2 * a ^ 2 + b ^ 2 ∧
      (130 / 128 : ℝ) * (a + b) * (2 * a + b) ≤ 6 * a ^ 2 + 4 * b ^ 2 ∧
      4 * (a * (a + b)) ≤ 6 * a ^ 2 + 2 * b ^ 2 :=
  ⟨by nlinarith [sq_nonneg (a - b)], by nlinarith [sq_nonneg (a - b)],
    by nlinarith [sq_nonneg (a - b)]⟩
omit [Fintype Y] in
private lemma norm_F_le_of_sub_xStar (xStar : E d)
    (hLip : ∀ x₁ x₂ y, ‖F x₁ y - F x₂ y‖ ≤ L₁ * ‖x₁ - x₂‖) (hZero : ∀ y, ‖F 0 y‖ ≤ L₂)
    (x : E d) (y : Y) : ‖F x y‖ ≤ L₁ * ‖x - xStar‖ + (L₁ * ‖xStar‖ + L₂) := by
  have h0 := norm_add_le (F xStar y - F 0 y) (F 0 y); have hl := hLip xStar 0 y
  have ht := norm_add_le (F x y - F xStar y) (F xStar y)
  rw [sub_add_cancel] at h0 ht; rw [sub_zero] at hl; linarith [hLip x xStar y, hZero y]
private lemma norm_meanSAOperator_sub_le (hν : IsProbDist ν)
    (hLip : ∀ x₁ x₂ y, ‖F x₁ y - F x₂ y‖ ≤ L₁ * ‖x₁ - x₂‖) (x₁ x₂ : E d) :
    ‖meanSAOperator ν F x₁ - meanSAOperator ν F x₂‖ ≤ L₁ * ‖x₁ - x₂‖ := by
  rw [show meanSAOperator ν F x₁ - meanSAOperator ν F x₂ = ∑ y : Y, ν y • (F x₁ y - F x₂ y) by
    simp only [meanSAOperator_apply, ← Finset.sum_sub_distrib, smul_sub]]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun y ↦ ν y * (L₁ * ‖x₁ - x₂‖))
    fun y _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hν.nonneg y)]
  exact mul_le_mul_of_nonneg_left (hLip x₁ x₂ y) (hν.nonneg y)
private lemma one_add_pow_sub_one_le {τ : ℕ} {u : ℝ} (hu : 0 ≤ u) (hτu : (τ : ℝ) * u ≤ 1 / 130) :
    ∀ n ≤ τ, (1 + u) ^ n - 1 ≤ (130 / 129 : ℝ) * (n : ℝ) * u
  | 0, _ => by simp
  | n + 1, hn => by
      have hn_le := Nat.le_of_succ_le hn; have ih := one_add_pow_sub_one_le hu hτu n hn_le
      have hnu := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_le) hu).trans hτu
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (1 + u) ^ n - 1 ≤ 1 / 129) hu]
omit [Fintype Y] in
private lemma window_increment_of_linear_growth (z x₀ : E d) {M C : ℝ} (hα : 0 < α) (hM : 0 < M)
    (hF : ∀ x y, ‖F x y‖ ≤ M * (‖x - z‖ + C)) (n : ℕ) : ∀ (j : ℕ) (h : Fin (n + j) → Y),
      ‖markovSAIter F α x₀ (n + j) h - markovSAIter F α x₀ n (takePrefix h)‖ ≤
        ((1 + α * M) ^ j - 1) * (‖markovSAIter F α x₀ n (takePrefix h) - z‖ + C)
  | 0, _ => by simp [takePrefix_zero]
  | j + 1, h => by
      let xnj := markovSAIter F α x₀ (n + j) (Fin.init h); let ynj := h (Fin.last (n + j))
      let xn := markovSAIter F α x₀ n (takePrefix h); let W := ‖xn - z‖ + C
      have ih := window_increment_of_linear_growth z x₀ hα hM hF n j (Fin.init h)
      rw [takePrefix_init] at ih; change ‖xnj - xn‖ ≤ ((1 + α * M) ^ j - 1) * W at ih
      have htz := norm_add_le (xnj - xn) (xn - z); rw [sub_add_sub_cancel] at htz
      have hW_le : ‖xnj - z‖ + C ≤ (1 + α * M) ^ j * W := by
        have h0 : ‖xn - z‖ + C = W := rfl; ring_nf at ih ⊢; linarith
      have hFs := mul_le_mul_of_nonneg_left
        ((hF xnj ynj).trans (mul_le_mul_of_nonneg_left hW_le hM.le)) hα.le
      have htri := norm_add_le (xnj - xn) (α • F xnj ynj)
      rw [show (xnj - xn) + α • F xnj ynj = (xnj + α • F xnj ynj) - xn by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hα] at htri
      change ‖(xnj + α • F xnj ynj) - xn‖ ≤ ((1 + α * M) ^ (j + 1) - 1) * W
      rw [pow_succ']; ring_nf at ih hFs ⊢; linarith
omit [Fintype Y] in
private lemma window_bounds_at_tau (xStar x₀ : E d) {n τ : ℕ} (hα : 0 < α) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (hLip : ∀ x₁ x₂ y, ‖F x₁ y - F x₂ y‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hZero : ∀ y, ‖F 0 y‖ ≤ L₂) (hτL : (τ : ℝ) * (α * max L₁ L₂) ≤ 1 / 130)
    (h : Fin (n + τ) → Y) :
    let xn := markovSAIter F α x₀ n (takePrefix h); let xm := markovSAIter F α x₀ (n + τ) h
    let S := ‖xn - xStar‖; let R := ‖xm - xStar‖; let L := max L₁ L₂; let B := L₁ * ‖xStar‖ + L₂
    ‖xm - xn‖ ≤ (130 / 128 : ℝ) * α * (τ : ℝ) * (L * R + B) ∧ L * S ≤ 2 * (L * R) + B ∧
      (L * S) ^ 2 ≤ 2 * (L * R) ^ 2 + B ^ 2 := by
  intro xn xm S R L B; have hL_pos : 0 < L := lt_of_lt_of_le hL₁ (le_max_left L₁ L₂)
  have hS0 : 0 ≤ S := norm_nonneg _; have hR0 : 0 ≤ R := norm_nonneg _
  have hB_pos : 0 < B := by have := norm_nonneg xStar; positivity
  have hpow := one_add_pow_sub_one_le (by positivity) hτL τ le_rfl
  have hB_div : L * (B / L) = B := mul_div_cancel₀ B hL_pos.ne'
  have hF (x : E d) (y : Y) : ‖F x y‖ ≤ L * (‖x - xStar‖ + B / L) := by
    linarith [norm_F_le_of_sub_xStar xStar hLip hZero x y,
      mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (norm_nonneg (x - xStar)),
      show L * (‖x - xStar‖ + B / L) = L * ‖x - xStar‖ + B by rw [mul_add, hB_div]]
  have hinc1 : ‖xm - xn‖ ≤ (130 / 129 : ℝ) * α * (τ : ℝ) * (L * S + B) := by
    have h0 := (window_increment_of_linear_growth xStar x₀ hα hL_pos hF n τ h).trans
      (mul_le_mul_of_nonneg_right hpow (by positivity))
    change ‖xm - xn‖ ≤ (130 / 129 : ℝ) * (τ : ℝ) * (α * L) * (S + B / L) at h0
    rwa [show (130 / 129 : ℝ) * (τ : ℝ) * (α * L) * (S + B / L) =
      (130 / 129 : ℝ) * α * (τ : ℝ) * (L * S + L * (B / L)) by ring, hB_div] at h0
  have hS_le := norm_sub_le (xm - xStar) (xm - xn)
  rw [show (xm - xStar) - (xm - xn) = xn - xStar by abel] at hS_le
  have hLS_B : L * S + B ≤ (129 / 128 : ℝ) * (L * R + B) := by
    have h1 := mul_le_mul_of_nonneg_left hinc1 hL_pos.le
    have h2 := mul_le_mul_of_nonneg_left hS_le hL_pos.le
    have h3 := mul_le_mul_of_nonneg_right hτL (by positivity : 0 ≤ L * S + B)
    ring_nf at h1 h2 h3 ⊢; linarith
  have hLS_le : L * S ≤ (129 / 128 : ℝ) * (L * R) + (1 / 128 : ℝ) * B := by linarith
  exact ⟨by linarith [hinc1.trans (mul_le_mul_of_nonneg_left hLS_B (by positivity))],
    by linarith [mul_nonneg hL_pos.le hR0],
    (pow_le_pow_left₀ (by positivity) hLS_le 2).trans (quad_window_aux (L * R) B).1⟩
private lemma conditional_mixing_inner_le [DecidableEq Y] (hP : IsStochasticMatrix P) {τ : ℕ}
    (hMix : P.maxTvDist ν τ ≤ α) (hLip : ∀ x₁ x₂ y, ‖F x₁ y - F x₂ y‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hZero : ∀ y, ‖F 0 y‖ ≤ L₂) (xn : E d) (y₀ : Y) :
    (∑ y : Y, (P ^ τ) y₀ y * inner ℝ (xn - xStar) (F xn y - meanSAOperator ν F xn)) ≤
      2 * α * (‖xn - xStar‖ * (L₁ * ‖xn - xStar‖ + (L₁ * ‖xStar‖ + L₂))) := by
  let u := xn - xStar; let S := ‖u‖; let B := L₁ * ‖xStar‖ + L₂
  let g (y : Y) := inner ℝ u (F xn y)
  have hmean : inner ℝ u (meanSAOperator ν F xn) = ∑ y : Y, ν y * g y := by
    simp [meanSAOperator_apply, inner_sum, real_inner_smul_right, g]
  rw [show (∑ y : Y, (P ^ τ) y₀ y * inner ℝ u (F xn y - meanSAOperator ν F xn)) =
      ∑ y : Y, ((P ^ τ) y₀ y - ν y) * g y by
    simp only [inner_sub_right, mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      (hP.pow τ).row_sum y₀, one_mul, hmean, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hb (y : Y) : |g y| ≤ S * (L₁ * S + B) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_F_le_of_sub_xStar xStar hLip hZero xn y) (norm_nonneg _))
  have h1 : |∑ y : Y, ((P ^ τ) y₀ y - ν y) * g y| ≤
      (∑ y : Y, |(P ^ τ) y₀ y - ν y|) * (S * (L₁ * S + B)) := by
    rw [Finset.sum_mul]; exact (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun y _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _))
  have hs : Pi.single y₀ (1 : ℝ) ᵥ* P ^ τ = (P ^ τ) y₀ := by
    ext y'; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have htv_le := (hs ▸ Matrix.tvDistVec_vecMul_pow_le_maxTvDist P ν τ
    (isProbDist_pi_single y₀)).trans hMix
  rw [show (∑ y : Y, |(P ^ τ) y₀ y - ν y|) = 2 * tvDistVec ((P ^ τ) y₀) ν by
    rw [tvDistVec_apply]; ring] at h1
  exact ((le_abs_self _).trans h1).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htv_le (by positivity)) ((abs_nonneg _).trans (hb y₀)))
private lemma step_and_window_le_of_hStep {L : ℝ} {τ : ℕ} (hL_pos : 0 < L) (hκL : κ ≤ L)
    (hStep : α * (τ : ℝ) ≤ κ / (130 * L ^ 2)) :
    α * (τ : ℝ) * L ^ 2 ≤ κ / 130 ∧ (τ : ℝ) * (α * L) ≤ 1 / 130 := by
  have h0 := mul_le_mul_of_nonneg_right hStep (sq_nonneg L); have hne := pow_ne_zero 2 hL_pos.ne'
  rw [show κ / (130 * L ^ 2) * L ^ 2 = κ / 130 by field_simp] at h0
  exact ⟨h0, le_of_mul_le_mul_right (by nlinarith) hL_pos⟩
private lemma pointwise_step_mse_le (hν : IsProbDist ν) {n τ : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hLip : ∀ x₁ x₂ y, ‖F x₁ y - F x₂ y‖ ≤ L₁ * ‖x₁ - x₂‖) (hZero : ∀ y, ‖F 0 y‖ ≤ L₂)
    (hRoot : meanSAOperator ν F xStar = 0)
    (hDrift : ∀ x, inner ℝ (x - xStar) (meanSAOperator ν F x) ≤ -κ * ‖x - xStar‖ ^ 2)
    (hτ_pos : 1 ≤ τ) (hα : 0 < α) (hτL : (τ : ℝ) * (α * max L₁ L₂) ≤ 1 / 130)
    (h : Fin (n + τ + 1) → Y) :
    let hm := Fin.init h; let xn := markovSAIter F α x₀ n (takePrefix hm)
    let R := ‖markovSAIter F α x₀ (n + τ) hm - xStar‖
    ‖markovSAIter F α x₀ (n + τ + 1) h - xStar‖ ^ 2 ≤
      ((1 - 2 * κ * α + 38 * α ^ 2 * (τ : ℝ) * max L₁ L₂ ^ 2) * R ^ 2 +
        26 * α ^ 2 * (τ : ℝ) * (L₁ * ‖xStar‖ + L₂) ^ 2) +
        2 * α * inner ℝ (xn - xStar) (F xn (h (Fin.last (n + τ))) - meanSAOperator ν F xn) := by
  intro hm xn R; let L := max L₁ L₂; let B := L₁ * ‖xStar‖ + L₂
  let ym := h (Fin.last (n + τ)); let xm := markovSAIter F α x₀ (n + τ) hm
  let eF := F xm ym - meanSAOperator ν F xm; let eFn := F xn ym - meanSAOperator ν F xn
  let δF := (F xm ym - F xn ym) - (meanSAOperator ν F xm - meanSAOperator ν F xn)
  let um := xm - xStar; have hL₁_le : L₁ ≤ L := le_max_left L₁ L₂
  have hL_pos : 0 < L := lt_of_lt_of_le hL₁ hL₁_le; have hR0 : 0 ≤ R := norm_nonneg _
  have hB_pos : 0 ≤ B := by have := norm_nonneg xStar; positivity
  rcases window_bounds_at_tau xStar x₀ hα hL₁ hL₂ hLip hZero hτL hm with ⟨hinc_R, hLS2, _⟩
  change ‖xm - xn‖ ≤ (130 / 128 : ℝ) * α * (τ : ℝ) * (L * R + B) at hinc_R
  change L * ‖xn - xStar‖ ≤ 2 * (L * R) + B at hLS2
  rw [show markovSAIter F α x₀ (n + τ + 1) h - xStar = (xm - xStar) + α • F xm ym by
    change (xm + α • F xm ym) - xStar = _; abel, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    show R ^ 2 + 2 * (α * inner ℝ (xm - xStar) (F xm ym)) + α ^ 2 * ‖F xm ym‖ ^ 2 =
      R ^ 2 + 2 * α * (inner ℝ um (meanSAOperator ν F xm) + inner ℝ (xn - xStar) eFn +
        inner ℝ (xm - xn) eF + inner ℝ (xn - xStar) δF) + α ^ 2 * ‖F xm ym‖ ^ 2 by
      simp only [um, eF, eFn, δF, inner_sub_left, inner_sub_right]; ring]
  have hLR := mul_le_mul_of_nonneg_right hL₁_le hR0
  have hFm : ‖F xm ym‖ ≤ L * R + B := by linarith [norm_F_le_of_sub_xStar xStar hLip hZero xm ym]
  have hFm_sq : ‖F xm ym‖ ^ 2 ≤ 2 * (L * R) ^ 2 + 2 * B ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hFm 2).trans (by
      have := sq_nonneg (L * R - B); ring_nf at this ⊢; linarith)
  have hm0 := norm_meanSAOperator_sub_le hν hLip xm xStar; rw [hRoot, sub_zero] at hm0
  have hq : ((130 / 128 : ℝ) * α * (τ : ℝ) * (L * R + B)) * (2 * (L * R) + B) ≤
      α * (τ : ℝ) * (6 * (L * R) ^ 2 + 4 * B ^ 2) := by
    have h0 := mul_le_mul_of_nonneg_left (quad_window_aux (L * R) B).2.1
      (mul_nonneg hα.le (Nat.cast_nonneg τ)); ring_nf at h0 ⊢; linarith
  have hT₂ : inner ℝ (xm - xn) eF ≤ α * (τ : ℝ) * (6 * (L * R) ^ 2 + 4 * B ^ 2) :=
    ((real_inner_le_norm _ _).trans (mul_le_mul hinc_R
      (by linarith [norm_sub_le (F xm ym) (meanSAOperator ν F xm)] : ‖eF‖ ≤ 2 * (L * R) + B)
      (norm_nonneg _) (by positivity))).trans hq
  have hd : ‖δF‖ ≤ 2 * L * ‖xm - xn‖ := by
    linarith [norm_sub_le (F xm ym - F xn ym) (meanSAOperator ν F xm - meanSAOperator ν F xn),
      hLip xm xn ym, norm_meanSAOperator_sub_le hν hLip xm xn,
      mul_le_mul_of_nonneg_right hL₁_le (norm_nonneg (xm - xn))]
  have hT₃ : inner ℝ (xn - xStar) δF ≤ α * (τ : ℝ) * (12 * (L * R) ^ 2 + 8 * B ^ 2) := by
    have hprod := mul_le_mul hLS2 hinc_R (norm_nonneg _) (by positivity)
    have h1 := (real_inner_le_norm (xn - xStar) δF).trans
      (mul_le_mul_of_nonneg_left hd (norm_nonneg (xn - xStar)))
    ring_nf at hprod hq h1 ⊢; linarith
  have hqτ : α ^ 2 * ‖F xm ym‖ ^ 2 ≤ α ^ 2 * (τ : ℝ) * (2 * (L * R) ^ 2 + 2 * B ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hFm_sq (sq_nonneg α)
    have h2 := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hτ_pos)
      (by positivity : 0 ≤ α ^ 2 * (2 * (L * R) ^ 2 + 2 * B ^ 2)); ring_nf at h1 h2 ⊢; linarith
  have hd0 : inner ℝ um (meanSAOperator ν F xm) ≤ -κ * R ^ 2 := hDrift xm
  have hsum_sc := mul_le_mul_of_nonneg_left (by linarith [hd0, hT₂, hT₃] :
      inner ℝ um (meanSAOperator ν F xm) + inner ℝ (xm - xn) eF + inner ℝ (xn - xStar) δF ≤
        -κ * R ^ 2 + 18 * (α * (τ : ℝ) * (L * R) ^ 2) + 12 * (α * (τ : ℝ) * B ^ 2))
    (by positivity : 0 ≤ 2 * α)
  dsimp only [L, B, eFn, ym] at hsum_sc hqτ ⊢; ring_nf at hsum_sc hqτ ⊢; linarith

/-- On `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), negative drift implies `κ ≤ L₁`. -/
theorem kappa_le_lip_of_drift [NeZero d] (hν : IsProbDist ν)
    (hLip : ∀ x₁ x₂ y, ‖F x₁ y - F x₂ y‖ ≤ L₁ * ‖x₁ - x₂‖) (hRoot : meanSAOperator ν F xStar = 0)
    (hDrift : ∀ x, inner ℝ (x - xStar) (meanSAOperator ν F x) ≤ -κ * ‖x - xStar‖ ^ 2) :
    κ ≤ L₁ := by
  let u : E d := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ); have hu : ‖u‖ = 1 := by simp [u]
  have hsub : (xStar + u) - xStar = u := add_sub_cancel_left xStar u
  have hd := hDrift (xStar + u); rw [hsub, hu, one_pow, mul_one] at hd
  have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm u (meanSAOperator ν F (xStar + u)))
  have hm := norm_meanSAOperator_sub_le hν hLip (xStar + u) xStar
  rw [hRoot, sub_zero, hsub, hu, mul_one] at hm; rw [hu, one_mul] at hcs; linarith

/-- Finite-sample MSE bound for Markovian SA at mixing horizon $\tau \ge 1$ (`κ ≤ max L₁ L₂`). -/
theorem markovSA_mse_bound_of_mixing_horizon_of_le [DecidableEq Y] (hP : IsStochasticMatrix P)
    (hν : IsProbDist ν) (hμ₀ : IsProbDist μ₀) (x₀ : EuclideanSpace ℝ (Fin d)) {τ : ℕ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hLip : ∀ x₁ x₂ y, ‖F x₁ y - F x₂ y‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hZero : ∀ y, ‖F 0 y‖ ≤ L₂) (hκ : 0 < κ) (hRoot : meanSAOperator ν F xStar = 0)
    (hDrift : ∀ x, inner ℝ (x - xStar) (meanSAOperator ν F x) ≤ -κ * ‖x - xStar‖ ^ 2)
    (hτ_pos : 1 ≤ τ) (hMix : P.maxTvDist ν τ ≤ α) (hα : 0 < α) (hL_ge_one : 1 ≤ max L₁ L₂)
    (hκL : κ ≤ max L₁ L₂) (hStep : α * (τ : ℝ) ≤ κ / (130 * max L₁ L₂ ^ 2)) {k : ℕ} (hk : τ ≤ k) :
    markovHistoryExpect P μ₀ k (fun h ↦ ‖markovSAIter F α x₀ k h - xStar‖ ^ 2) ≤
      (‖x₀‖ + ‖x₀ - xStar‖ + 1) ^ 2 * (1 - κ * α) ^ (k - τ) +
        130 * (L₁ * ‖xStar‖ + L₂) ^ 2 * (α * (τ : ℝ) / κ) := by
  let L := max L₁ L₂; let B := L₁ * ‖xStar‖ + L₂
  let A := (‖x₀‖ + ‖x₀ - xStar‖ + 1) ^ 2; let D := 130 * B ^ 2 * (α * (τ : ℝ) / κ)
  let rSq {n} (h : Fin n → Y) : ℝ := ‖markovSAIter F α x₀ n h - xStar‖ ^ 2
  let M (n : ℕ) : ℝ := markovHistoryExpect P μ₀ n rSq
  have hL₁_le : L₁ ≤ L := le_max_left L₁ L₂; have hL_pos : 0 < L := lt_of_lt_of_le hL₁ hL₁_le
  have hτ_one : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ_pos
  have hB_pos : 0 ≤ B := by have := norm_nonneg xStar; positivity
  rcases step_and_window_le_of_hStep hL_pos hκL hStep with ⟨hStepL2, hτL⟩
  have h1mκα : 0 ≤ 1 - κ * α := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ_one hα.le) hκ.le
    have h2 := mul_le_mul_of_nonneg_right hκL (by positivity : 0 ≤ α * (τ : ℝ))
    ring_nf at h1 h2 hτL ⊢; linarith
  have hind (j : ℕ) : M (τ + j) ≤ A * (1 - κ * α) ^ j + D := by
    induction j with
    | zero =>
        dsimp only [M, rSq]; simp only [Nat.add_zero, pow_zero, mul_one]
        have hD : 0 ≤ D := by positivity
        have hpow : (1 + α * L) ^ τ - 1 ≤ 1 / 129 := by
          linarith [one_add_pow_sub_one_le (by positivity) hτL τ le_rfl]
        have hF (x : E d) (y : Y) : ‖F x y‖ ≤ L * (‖x - 0‖ + 1) := by
          have h0 := norm_F_le_of_sub_xStar 0 hLip hZero x y
          simp only [sub_zero, norm_zero, mul_zero, zero_add] at h0 ⊢
          linarith [mul_le_mul_of_nonneg_right hL₁_le (norm_nonneg x), le_max_right L₁ L₂]
        have hcast {m₁ m₂} (hm : m₁ = m₂) (h₂ : Fin m₂ → Y) :
            markovSAIter F α x₀ m₁ (h₂ ∘ Fin.cast hm) = markovSAIter F α x₀ m₂ h₂ := by
          subst hm; rfl
        refine (markovHistoryExpect_le_of_pointwise (c := A) hP hμ₀ fun h ↦ ?_).trans
          (by linarith)
        have hinc := window_increment_of_linear_growth 0 x₀ hα hL_pos hF 0 τ
          (h ∘ Fin.cast (Nat.zero_add τ))
        rw [hcast (Nat.zero_add τ) h, show markovSAIter F α x₀ 0 _ = x₀ from rfl,
          sub_zero] at hinc
        have h1 := norm_add_le (markovSAIter F α x₀ τ h - x₀) (x₀ - xStar)
        rw [sub_add_sub_cancel] at h1; exact pow_le_pow_left₀ (norm_nonneg _)
          (by linarith [hinc.trans (mul_le_mul_of_nonneg_right hpow (by positivity)),
            norm_nonneg x₀]) 2
    | succ j ih =>
        let m := j + τ; let T₁ (h : Fin (m + 1) → Y) : ℝ :=
          let xj := markovSAIter F α x₀ j (takePrefix (Fin.init h))
          inner ℝ (xj - xStar) (F xj (h (Fin.last m)) - meanSAOperator ν F xj)
        let G (hm : Fin m → Y) : ℝ :=
          (1 - 2 * κ * α + 38 * α ^ 2 * (τ : ℝ) * L ^ 2) * rSq hm + 26 * α ^ 2 * (τ : ℝ) * B ^ 2
        have hexpect := markovHistoryExpect_mono hP hμ₀ (pointwise_step_mse_le hν hL₁ hL₂ hLip
          hZero hRoot hDrift hτ_pos hα hτL (x₀ := x₀) (n := j))
        rw [markovHistoryExpect_add, markovHistoryExpect_const_mul,
          show markovHistoryExpect P μ₀ (m + 1) (fun h ↦ G (Fin.init h)) =
            markovHistoryExpect P μ₀ m G by rw [markovHistoryExpect_succ hP]; simp] at hexpect
        change M (m + 1) ≤
          markovHistoryExpect P μ₀ m G + 2 * α * markovHistoryExpect P μ₀ (m + 1) T₁ at hexpect
        have hT₁_expect : 2 * α * markovHistoryExpect P μ₀ (m + 1) T₁ ≤ markovHistoryExpect P μ₀ m
            (fun hm ↦ 12 * α ^ 2 * (τ : ℝ) * L ^ 2 * rSq hm + 8 * α ^ 2 * (τ : ℝ) * B ^ 2) := by
          rw [markovHistoryExpect_succ hP]; simp only [T₁, Fin.init_snoc, Fin.snoc_last]
          let ψ (h₀ : Fin j → Y) (y : Y) : ℝ := let xj := markovSAIter F α x₀ j h₀
            inner ℝ (xj - xStar) (F xj y - meanSAOperator ν F xj)
          let φj (h₀ : Fin j → Y) : ℝ :=
            let S := ‖markovSAIter F α x₀ j h₀ - xStar‖; 4 * α ^ 2 * (S * (L₁ * S + B))
          change 2 * α * markovChainExpect P μ₀ (j + τ) (fun hm y ↦ ψ (takePrefix hm) y) ≤ _
          rw [markovChainExpect_takePrefix_pow P μ₀ j τ ψ, ← markovChainExpect_const_mul]
          refine ((markovChainExpect_mono hP hμ₀ fun h₀ y₀ ↦ ?_).trans_eq
            (markovHistoryExpect_takePrefix hP μ₀ j τ φj).symm).trans
            (markovHistoryExpect_mono hP hμ₀ fun hm ↦ ?_)
          · exact (mul_le_mul_of_nonneg_left (conditional_mixing_inner_le hP hMix hLip hZero
              (markovSAIter F α x₀ j h₀) y₀) (by positivity)).trans_eq (by dsimp [φj]; ring)
          · let S := ‖markovSAIter F α x₀ j (takePrefix hm) - xStar‖
            let R := ‖markovSAIter F α x₀ m hm - xStar‖; have hS0 : 0 ≤ S := norm_nonneg _
            have hwin := (window_bounds_at_tau xStar x₀ hα hL₁ hL₂ hLip hZero hτL hm).2.2
            change (L * S) ^ 2 ≤ 2 * (L * R) ^ 2 + B ^ 2 at hwin
            have hm1 := mul_le_mul
              (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL_ge_one hS0)
              (add_le_add_left (mul_le_mul_of_nonneg_right hL₁_le hS0) B) (by positivity)
              (by positivity)
            have hq2 : 4 * (S * (L₁ * S + B)) ≤ 12 * (L * R) ^ 2 + 8 * B ^ 2 := by
              linarith [(quad_window_aux (L * S) B).2.2]
            have hq3 := mul_le_mul hτ_one (mul_le_mul_of_nonneg_left hq2 (sq_nonneg α))
              (by positivity) (by positivity)
            dsimp only [φj, rSq]; ring_nf at hq3 ⊢; linarith
        have hc : M (m + 1) ≤ markovHistoryExpect P μ₀ m
            (fun hm ↦ (1 - κ * α) * rSq hm + 130 * B ^ 2 * α ^ 2 * (τ : ℝ)) := by
          refine ((hexpect.trans (add_le_add_right hT₁_expect _)).trans_eq
            (markovHistoryExpect_add P μ₀ m G _).symm).trans
            (markovHistoryExpect_mono hP hμ₀ fun hm ↦ ?_)
          have h1 := mul_le_mul_of_nonneg_left hStepL2 (by positivity : 0 ≤ 50 * α)
          have h2 := mul_le_mul_of_nonneg_right (by norm_num : (50 / 130 : ℝ) ≤ 1)
            (mul_nonneg hκ.le hα.le)
          have hcoeff : 50 * α ^ 2 * (τ : ℝ) * L ^ 2 ≤ κ * α := by ring_nf at h1 h2 ⊢; linarith
          have hR_c := mul_le_mul_of_nonneg_right hcoeff
            (by dsimp [rSq]; positivity : 0 ≤ rSq hm)
          have hB0 : 0 ≤ α ^ 2 * (τ : ℝ) * B ^ 2 := by positivity
          dsimp only [G]; ring_nf at hR_c hB0 ⊢; linarith
        rw [markovHistoryExpect_add, markovHistoryExpect_const_mul,
          markovHistoryExpect_const hP hμ₀] at hc; change M (m + 1) ≤ (1 - κ * α) * M m + _ at hc
        dsimp only [m] at hc; rw [Nat.add_comm j τ] at hc
        have hfixed : (1 - κ * α) * D + 130 * B ^ 2 * α ^ 2 * (τ : ℝ) = D := by
          dsimp [D]; have := hκ.ne'; field_simp; ring
        have hm_ih := mul_le_mul_of_nonneg_left ih h1mκα
        rw [pow_succ']; ring_nf at hc hfixed hm_ih ⊢; linarith
  have hmain := hind (k - τ); rwa [Nat.add_sub_of_le hk] at hmain

/-- Finite-sample MSE bound for Markovian SA on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$). -/
theorem markovSA_mse_bound_of_mixing_horizon [DecidableEq Y] [NeZero d]
    (hP : IsStochasticMatrix P) (hν : IsProbDist ν) (hμ₀ : IsProbDist μ₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) {τ : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hLip : ∀ x₁ x₂ y, ‖F x₁ y - F x₂ y‖ ≤ L₁ * ‖x₁ - x₂‖) (hZero : ∀ y, ‖F 0 y‖ ≤ L₂)
    (hκ : 0 < κ) (hRoot : meanSAOperator ν F xStar = 0)
    (hDrift : ∀ x, inner ℝ (x - xStar) (meanSAOperator ν F x) ≤ -κ * ‖x - xStar‖ ^ 2)
    (hτ_pos : 1 ≤ τ) (hMix : P.maxTvDist ν τ ≤ α) (hα : 0 < α) (hL_ge_one : 1 ≤ max L₁ L₂)
    (hStep : α * (τ : ℝ) ≤ κ / (130 * max L₁ L₂ ^ 2)) {k : ℕ} (hk : τ ≤ k) :
    markovHistoryExpect P μ₀ k (fun h ↦ ‖markovSAIter F α x₀ k h - xStar‖ ^ 2) ≤
      (‖x₀‖ + ‖x₀ - xStar‖ + 1) ^ 2 * (1 - κ * α) ^ (k - τ) +
        130 * (L₁ * ‖xStar‖ + L₂) ^ 2 * (α * (τ : ℝ) / κ) :=
  markovSA_mse_bound_of_mixing_horizon_of_le hP hν hμ₀ x₀ hL₁ hL₂ hLip hZero hκ hRoot hDrift
    hτ_pos hMix hα hL_ge_one
    ((kappa_le_lip_of_drift hν hLip hRoot hDrift).trans (le_max_left L₁ L₂)) hStep hk

/-- Finite-sample MSE bound for Markovian SA specialized to `P.mixingTime ν α` under geometric TV
mixing with $1 \le \tau_\alpha$ and $1 \le \max(L_1, L_2)$. -/
theorem chen2019_cor_2_1 [DecidableEq Y] [NeZero d] (hP : IsStochasticMatrix P)
    (hν : IsProbDist ν) (hμ₀ : IsProbDist μ₀) {C ρ : ℝ} (hC : 0 < C) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hGeom : ∀ k : ℕ, P.maxTvDist ν k ≤ C * ρ ^ k) (x₀ : EuclideanSpace ℝ (Fin d))
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hLip : ∀ x₁ x₂ y, ‖F x₁ y - F x₂ y‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hZero : ∀ y, ‖F 0 y‖ ≤ L₂) (hκ : 0 < κ) (hRoot : meanSAOperator ν F xStar = 0)
    (hDrift : ∀ x, inner ℝ (x - xStar) (meanSAOperator ν F x) ≤ -κ * ‖x - xStar‖ ^ 2)
    (hα : 0 < α) (hL_ge_one : 1 ≤ max L₁ L₂) (hτ_pos : 1 ≤ P.mixingTime ν α)
    (hStep : α * (P.mixingTime ν α : ℝ) ≤ κ / (130 * max L₁ L₂ ^ 2))
    {k : ℕ} (hk : P.mixingTime ν α ≤ k) :
    markovHistoryExpect P μ₀ k (fun h ↦ ‖markovSAIter F α x₀ k h - xStar‖ ^ 2) ≤
      (‖x₀‖ + ‖x₀ - xStar‖ + 1) ^ 2 * (1 - κ * α) ^ (k - P.mixingTime ν α) +
        130 * (L₁ * ‖xStar‖ + L₂) ^ 2 * (α * (P.mixingTime ν α : ℝ) / κ) :=
  markovSA_mse_bound_of_mixing_horizon hP hν hμ₀ x₀ hL₁ hL₂ hLip hZero hκ hRoot hDrift hτ_pos
    (Matrix.maxTvDist_mixingTime_le (exists_maxTvDist_le_of_geometric_mixing hC hρ hα hGeom))
    hα hL_ge_one hStep hk
end MSEBounds
end Expectation

/-- Two-state uniform transition matrix $P(y, y') = 1/2$ on `Fin 2`. -/
def errataUniformChain : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
theorem errataUniformChain_def : errataUniformChain = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by rfl
@[simp, grind =] theorem errataUniformChain_apply (y y' : Fin 2) :
    errataUniformChain y y' = (1 / 2 : ℝ) := by rfl
/-- Uniform stationary distribution $\nu = (1/2, 1/2)$ on `Fin 2`. -/
def errataUniformDist : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
theorem errataUniformDist_def : errataUniformDist = fun _ ↦ (1 / 2 : ℝ) := by rfl
@[simp, grind =] theorem errataUniformDist_apply (y : Fin 2) :
    errataUniformDist y = (1 / 2 : ℝ) := by rfl
/-- 1D operator $F(x, y) = (\pm 1) - x_0$ on `EuclideanSpace ℝ (Fin 1)`. -/
def errataSAOperator (x : EuclideanSpace ℝ (Fin 1)) (y : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (if y = 0 then (1 : ℝ) else -1) - x.ofLp 0
theorem errataSAOperator_def : errataSAOperator = fun (x : E 1) (y : Fin 2) ↦
    WithLp.toLp 2 fun _ ↦ (if y = 0 then (1 : ℝ) else -1) - x.ofLp 0 := by rfl
@[simp, grind =] theorem errataSAOperator_ofLp_apply (x : E 1) (y : Fin 2) (i : Fin 1) :
    (errataSAOperator x y).ofLp i = (if y = 0 then (1 : ℝ) else -1) - x.ofLp 0 := by rfl
/-- Symmetric two-state Markov chain on `Fin 2` with flip probability $1/10000$. -/
def errataSlowChain : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun y y' ↦ if y = y' then (9999 / 10000 : ℝ) else (1 / 10000 : ℝ)
theorem errataSlowChain_def : errataSlowChain =
    Matrix.of fun y y' ↦ if y = y' then (9999 / 10000 : ℝ) else (1 / 10000 : ℝ) := by rfl
@[simp, grind =] theorem errataSlowChain_apply (y y' : Fin 2) :
    errataSlowChain y y' = if y = y' then (9999 / 10000 : ℝ) else (1 / 10000 : ℝ) := by rfl
/-- Small-Lipschitz 1D operator $F = (1/1000) \cdot F_0$ on `EuclideanSpace ℝ (Fin 1)`. -/
def errataSmallLipOperator (x : EuclideanSpace ℝ (Fin 1)) (y : Fin 2) :
    EuclideanSpace ℝ (Fin 1) := (1 / 1000 : ℝ) • errataSAOperator x y
theorem errataSmallLipOperator_def :
    errataSmallLipOperator = fun x y ↦ (1 / 1000 : ℝ) • errataSAOperator x y := by rfl
@[simp, grind =] theorem errataSmallLipOperator_apply (x : E 1) (y : Fin 2) :
    errataSmallLipOperator x y = (1 / 1000 : ℝ) • errataSAOperator x y := by rfl

private lemma norm_fin_one_eq_abs (v : E 1) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
private lemma isProbDist_errataUniformDist : IsProbDist errataUniformDist :=
  isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
private lemma symChain_props {P : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1)
    (hP : ∀ y y', P y y' = (1 / 2 : ℝ) + (if y = y' then 1 / 2 else -(1 / 2)) * lam) :
    IsStochasticMatrix P ∧ IsStationaryMeasure P errataUniformDist ∧
      (∀ ν', IsProbDist ν' → IsStationaryMeasure P ν' → ν' = errataUniformDist) ∧
      (∀ k : ℕ, P.maxTvDist errataUniformDist k = (1 / 2 : ℝ) * lam ^ k) := by
  have hpow (k : ℕ) (y y' : Fin 2) :
      (P ^ k) y y' = (1 / 2 : ℝ) + (if y = y' then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * lam ^ k := by
    induction k generalizing y y' with
    | zero => fin_cases y <;> fin_cases y' <;> norm_num [Matrix.one_apply]
    | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih y 0, ih y 1, hP 0 y', hP 1 y']
        fin_cases y <;> fin_cases y' <;> simp <;> ring
  refine ⟨(isStochasticMatrix_iff _).mpr ⟨fun y y' ↦ by rw [hP]; split_ifs <;> linarith,
      fun y ↦ by fin_cases y <;> simp [Fin.sum_univ_two, hP] <;> ring⟩,
    by rw [isStationaryMeasure_iff]; ext y; fin_cases y <;>
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hP] <;> ring,
    fun ν' hν'p hν's ↦ ?_, fun k ↦ ?_⟩
  · have hs := hν'p.sum_eq_one; rw [Fin.sum_univ_two] at hs; rw [isStationaryMeasure_iff] at hν's
    have h0 := congr_fun hν's 0; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hP] at h0
    norm_num at h0; have heq : ν' 0 - ν' 1 = 0 :=
      (mul_eq_zero.mp (by linarith : (ν' 0 - ν' 1) * (1 - lam) = 0)).resolve_right (by linarith)
    ext y; fin_cases y <;> simp <;> linarith
  · have hrow (y : Fin 2) : tvDistVec ((P ^ k) y) errataUniformDist = (1 / 2 : ℝ) * lam ^ k := by
      rw [tvDistVec_apply, Fin.sum_univ_two, hpow k y 0, hpow k y 1]
      fin_cases y <;> simp [abs_mul, abs_of_nonneg (pow_nonneg hlam0 k)] <;> ring
    simp [Matrix.maxTvDist_eq_sup', hrow]
private lemma symLinearOp_props {F : E 1 → Fin 2 → E 1} {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ x y i, (F x y).ofLp i = ε * ((if y = 0 then (1 : ℝ) else -1) - x.ofLp 0)) :
    (∀ x₁ x₂ y, ‖F x₁ y - F x₂ y‖ ≤ ε * ‖x₁ - x₂‖) ∧ (∀ y, ‖F 0 y‖ ≤ ε) ∧
      meanSAOperator errataUniformDist F 0 = 0 ∧
      (∀ x, meanSAOperator errataUniformDist F x = 0 → x = 0) ∧
      (∀ x, inner ℝ (x - 0) (meanSAOperator errataUniformDist F x) ≤ -ε * ‖x - 0‖ ^ 2) := by
  have hmean (x : E 1) : meanSAOperator errataUniformDist F x = (-ε) • x := by
    ext i; fin_cases i; simp [Fin.sum_univ_two, hF]; ring
  refine ⟨fun x₁ x₂ y ↦ ?_, fun y ↦ ?_, by rw [hmean 0, smul_zero],
    fun x hx ↦ (smul_eq_zero.mp (hmean x ▸ hx)).resolve_left (neg_ne_zero.mpr hε.ne'),
    fun x ↦ by rw [sub_zero, hmean x, real_inner_smul_right, real_inner_self_eq_norm_sq]⟩
  · rw [show F x₁ y - F x₂ y = (-ε) • (x₁ - x₂) by ext i; fin_cases i; simp [hF]; ring,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε]
  · rw [norm_fin_one_eq_abs, hF]; fin_cases y <;> simp [abs_of_pos hε]

/-- Counterexample showing that when $\tau_\alpha = 0$ is permitted in $\tau_\alpha \ge 0$, all
standing assumptions hold with $L_1 = L_2 = \kappa = \alpha = 1$, $x^* = x_0 = 0$, and
$\tau_\alpha = 0$, yet at $k = 1$ the MSE is $1$ while the literal RHS bound evaluates to $0$. -/
theorem chen2019_tau_zero_counterexample :
    IsStochasticMatrix errataUniformChain ∧ IsProbDist errataUniformDist ∧
      IsStationaryMeasure errataUniformChain errataUniformDist ∧
      (∀ ν', IsProbDist ν' → IsStationaryMeasure errataUniformChain ν' → ν' = errataUniformDist) ∧
      (∀ k, errataUniformChain.maxTvDist errataUniformDist k ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) ∧
      (∀ x₁ x₂ y, ‖errataSAOperator x₁ y - errataSAOperator x₂ y‖ ≤ 1 * ‖x₁ - x₂‖) ∧
      (∀ y, ‖errataSAOperator 0 y‖ ≤ 1) ∧
      meanSAOperator errataUniformDist errataSAOperator 0 = 0 ∧
      (∀ x, meanSAOperator errataUniformDist errataSAOperator x = 0 → x = 0) ∧
      (∀ x, inner ℝ (x - 0) (meanSAOperator errataUniformDist errataSAOperator x) ≤
        -1 * ‖x - 0‖ ^ 2) ∧ errataUniformChain.mixingTime errataUniformDist 1 = 0 ∧
      (1 : ℝ) * (errataUniformChain.mixingTime errataUniformDist 1 : ℝ) ≤
        1 / (130 * max (1 : ℝ) 1 ^ 2) ∧
      markovHistoryExpect errataUniformChain errataUniformDist 1
        (fun h ↦ ‖markovSAIter errataSAOperator 1 0 1 h - 0‖ ^ 2) = 1 ∧
      (‖(0 : EuclideanSpace ℝ (Fin 1))‖ + ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ + 1) ^ 2 *
          (1 - (1 : ℝ) * 1) ^ (1 - errataUniformChain.mixingTime errataUniformDist 1) +
        130 * (1 * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ + 1) ^ 2 *
          ((1 : ℝ) * (errataUniformChain.mixingTime errataUniformDist 1 : ℝ) / 1) = 0 := by
  rcases symChain_props (P := errataUniformChain) (lam := 0) le_rfl zero_lt_one
    (fun y y' ↦ by fin_cases y <;> fin_cases y' <;> norm_num) with ⟨hsP, hsν, huniq, htv⟩
  rcases symLinearOp_props (F := errataSAOperator) zero_lt_one (fun _ _ _ ↦ by simp) with
    ⟨hLip, hZ, hR, hU, hD⟩
  have hτ0 : errataUniformChain.mixingTime errataUniformDist 1 = 0 :=
    Nat.eq_zero_of_le_zero (Matrix.mixingTime_le_of_le (by rw [htv 0]; norm_num))
  refine ⟨hsP, isProbDist_errataUniformDist, hsν, huniq, fun k ↦ (htv k).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ le_rfl (by norm_num) k) (by norm_num)),
    hLip, hZ, hR, hU, hD, hτ0, by rw [hτ0]; norm_num, ?_, by rw [hτ0]; simp⟩
  rw [markovHistoryExpect_succ hsP]; simp [markovChainExpect, norm_fin_one_eq_abs, sq_abs]
private lemma errataSlowChain_exists_violation (hsP : IsStochasticMatrix errataSlowChain) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 - (1 / 1000 : ℝ) * (4999 / 10000)) ^ (k - 1) +
        130 * (1 / 1000 : ℝ) ^ 2 * ((4999 / 10000 : ℝ) * 1 / (1 / 1000)) <
      markovHistoryExpect errataSlowChain errataUniformDist k
        (fun h ↦ ‖markovSAIter errataSmallLipOperator (4999 / 10000) 0 k h - 0‖ ^ 2) := by
  set α : ℝ := 4999 / 10000; set ε : ℝ := 1 / 1000; set lam : ℝ := 9998 / 10000
  set c : ℝ := 1 - α * ε; set βInf : ℝ := lam * α * ε / (1 - lam * c)
  let s (y : Fin 2) : ℝ := if y = 0 then (1 : ℝ) else -1
  let xk (k : ℕ) (h : Fin k → Fin 2) : ℝ := (markovSAIter errataSmallLipOperator α 0 k h).ofLp 0
  let β (k : ℕ) : ℝ :=
    markovChainExpect errataSlowChain errataUniformDist k (fun h y ↦ xk k h * s y)
  let μ (k : ℕ) : ℝ :=
    markovHistoryExpect errataSlowChain errataUniformDist k (fun h ↦ (xk k h) ^ 2)
  have hν := isProbDist_errataUniformDist
  have hs_sq (y : Fin 2) : s y * s y = 1 := by fin_cases y <;> norm_num [s]
  have hs_eig (y : Fin 2) : (∑ y' : Fin 2, errataSlowChain y y' * s y') = lam * s y := by
    fin_cases y <;> simp [Fin.sum_univ_two, s, lam] <;> norm_num
  have hstep_x (n : ℕ) (h : Fin n → Fin 2) (y : Fin 2) :
      xk (n + 1) (Fin.snoc h y) = c * xk n h + α * ε * s y := by
    fin_cases y <;> simp [xk, markovSAIter_snoc, s, c, ε] <;> ring
  have hβ_rel : (1 - lam * c) * βInf = lam * α * ε :=
    mul_div_cancel₀ _ (by norm_num [lam, c, α, ε])
  have hmom (k : ℕ) : β k = βInf * (1 - (lam * c) ^ k) ∧ 7 / 10 - 3 * (lam * c) ^ k ≤ μ k := by
    induction k with
    | zero => exact ⟨by simp [β, xk], by simp [μ, xk]; norm_num⟩
    | succ k ih =>
        rcases ih with ⟨ihβ, ihμ⟩; refine ⟨?_, ?_⟩
        · have hβ_in (h : Fin k → Fin 2) (yk : Fin 2) :
              (∑ y' : Fin 2, errataSlowChain yk y' * (xk (k + 1) (Fin.snoc h yk) * s y')) =
                (lam * c) * (xk k h * s yk) + lam * α * ε := by
            simp_rw [mul_left_comm _ (xk (k + 1) (Fin.snoc h yk)), ← Finset.mul_sum, hstep_x,
              hs_eig]; linear_combination lam * α * ε * hs_sq yk
          dsimp only [β]; simp_rw [markovChainExpect_succ, hβ_in, markovChainExpect_add,
            markovChainExpect_const_mul, markovChainExpect_const hsP hν]
          change (lam * c) * β k + lam * α * ε = _; rw [ihβ, pow_succ]; linear_combination -hβ_rel
        · have hμ_in (h : Fin k → Fin 2) (yk : Fin 2) : (xk (k + 1) (Fin.snoc h yk)) ^ 2 =
              (c ^ 2 * (xk k h) ^ 2 + 2 * c * α * ε * (xk k h * s yk)) + α ^ 2 * ε ^ 2 := by
            rw [hstep_x]; linear_combination α ^ 2 * ε ^ 2 * hs_sq yk
          have hμ_step : μ (k + 1) = c ^ 2 * μ k + 2 * c * α * ε * β k + α ^ 2 * ε ^ 2 := by
            simp_rw [μ, markovHistoryExpect_succ hsP, hμ_in, markovChainExpect_add,
              markovChainExpect_const_mul, markovChainExpect_const hsP hν]; rfl
          have hpk : 0 ≤ (lam * c) ^ k := pow_nonneg (by norm_num [lam, c, α, ε]) k
          rw [pow_succ', hμ_step, ihβ]; generalize (lam * c) ^ k = pk at ihμ hpk ⊢
          dsimp only [βInf, lam, c, α, ε] at ihμ ⊢; linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num [c, α, ε] : c < 1)
  refine ⟨m + 1, by omega, ?_⟩
  simp_rw [sub_zero, norm_fin_one_eq_abs, sq_abs]; change _ < μ (m + 1); rw [Nat.add_sub_cancel]
  have hpow_le : (lam * c) ^ (m + 1) ≤ c ^ m := by
    rw [pow_succ']; exact (mul_le_mul (by norm_num [lam, c, α, ε])
      (pow_le_pow_left₀ (by norm_num [lam, c, α, ε]) (by norm_num [lam, c, α, ε]) m)
      (by positivity) zero_le_one).trans_eq (one_mul _)
  rw [show 1 - (1 / 1000 : ℝ) * (4999 / 10000) = c by norm_num [c, α, ε],
    show 130 * (1 / 1000 : ℝ) ^ 2 * ((4999 / 10000 : ℝ) * 1 / (1 / 1000)) = 64987 / 1000000 by
      norm_num]
  linarith [(hmom (m + 1)).2, hpow_le.trans_lt hm]
/-- Counterexample showing that even when $\tau_\alpha = 1 \ge 1$, omitting $1 \le \max(L_1, L_2)$
violates the bound (`errataSlowChain`, `errataSmallLipOperator`, $L_1 = L_2 = \kappa = 0.001$). -/
theorem chen2019_small_lip_counterexample :
    IsStochasticMatrix errataSlowChain ∧ IsProbDist errataUniformDist ∧
      IsStationaryMeasure errataSlowChain errataUniformDist ∧
      (∀ ν', IsProbDist ν' → IsStationaryMeasure errataSlowChain ν' → ν' = errataUniformDist) ∧
      (∀ k, errataSlowChain.maxTvDist errataUniformDist k ≤
        (1 / 2 : ℝ) * (9998 / 10000 : ℝ) ^ k) ∧
      (∀ x₁ x₂ y, ‖errataSmallLipOperator x₁ y - errataSmallLipOperator x₂ y‖ ≤
        (1 / 1000 : ℝ) * ‖x₁ - x₂‖) ∧
      (∀ y, ‖errataSmallLipOperator 0 y‖ ≤ (1 / 1000 : ℝ)) ∧
      meanSAOperator errataUniformDist errataSmallLipOperator 0 = 0 ∧
      (∀ x, meanSAOperator errataUniformDist errataSmallLipOperator x = 0 → x = 0) ∧
      (∀ x, inner ℝ (x - 0) (meanSAOperator errataUniformDist errataSmallLipOperator x) ≤
        -(1 / 1000 : ℝ) * ‖x - 0‖ ^ 2) ∧
      errataSlowChain.mixingTime errataUniformDist (4999 / 10000) = 1 ∧
      (4999 / 10000 : ℝ) * (errataSlowChain.mixingTime errataUniformDist (4999 / 10000) : ℝ) ≤
        (1 / 1000 : ℝ) / (130 * max (1 / 1000 : ℝ) (1 / 1000) ^ 2) ∧
      ∃ k : ℕ, errataSlowChain.mixingTime errataUniformDist (4999 / 10000) ≤ k ∧
        (‖(0 : EuclideanSpace ℝ (Fin 1))‖ + ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ + 1) ^ 2 *
            (1 - (1 / 1000 : ℝ) * (4999 / 10000)) ^
              (k - errataSlowChain.mixingTime errataUniformDist (4999 / 10000)) +
          130 * ((1 / 1000 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ + 1 / 1000) ^ 2 *
            ((4999 / 10000 : ℝ) *
              (errataSlowChain.mixingTime errataUniformDist (4999 / 10000) : ℝ) / (1 / 1000)) <
          markovHistoryExpect errataSlowChain errataUniformDist k
            (fun h ↦ ‖markovSAIter errataSmallLipOperator (4999 / 10000) 0 k h - 0‖ ^ 2) := by
  rcases symChain_props (P := errataSlowChain) (lam := 9998 / 10000) (by norm_num) (by norm_num)
    (fun y y' ↦ by fin_cases y <;> fin_cases y' <;> norm_num) with ⟨hsP, hsν, huniq, htv⟩
  rcases symLinearOp_props (F := errataSmallLipOperator) (ε := 1 / 1000) (by norm_num)
    (fun _ _ _ ↦ by simp) with ⟨hLip, hZ, hR, hU, hD⟩
  have h1 : errataSlowChain.maxTvDist errataUniformDist 1 ≤ 4999 / 10000 := by
    rw [htv 1]; norm_num
  have hle1 := Matrix.mixingTime_le_of_le h1; have hatt := Matrix.maxTvDist_mixingTime_le ⟨1, h1⟩
  have hτ1 : errataSlowChain.mixingTime errataUniformDist (4999 / 10000) = 1 := by
    have hne0 : errataSlowChain.mixingTime errataUniformDist (4999 / 10000) ≠ 0 := fun h0 ↦ by
      rw [h0, htv 0] at hatt; norm_num at hatt
    omega
  refine ⟨hsP, isProbDist_errataUniformDist, hsν, huniq, fun k ↦ (htv k).le,
    hLip, hZ, hR, hU, hD, hτ1, by rw [hτ1]; norm_num, ?_⟩
  obtain ⟨k, hk, hlt⟩ := errataSlowChain_exists_violation hsP
  refine ⟨k, by rw [hτ1]; exact hk, ?_⟩; rw [hτ1]
  simpa only [norm_zero, sub_zero, add_zero, zero_add, one_pow, one_mul, mul_zero,
    Nat.cast_one] using hlt

end Papers.arxiv_2203_02628
end
