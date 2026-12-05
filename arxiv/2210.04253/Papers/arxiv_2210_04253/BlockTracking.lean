module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Dolhare, Vivek Borkar, "A
   Concentration Bound for Distributed Stochastic Approximation", arXiv:2210.04253 (v1),
   https://arxiv.org/abs/2210.04253. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04253.LinearGrowthAndConsensus

/-!
# Repaired Block Tracking Error Bound

Formalizes the consensus-replicated averaged ODE reference trajectory `blockODETraj`, the block
tracking error `blockTrackingError` (`ρ_k`), and the discrete-Gronwall block tracking error bound
`blockTrackingError_le` (`Allerton-paper.tex`, Section 3, Lemma `\ref{bound-lemma}`).

Following equations `(3.9)`–`(3.11)` of `Allerton-paper.tex`, `blockTrackingError_le` assumes only
the deterministic ODE drift bound `C_T` along `blockODETraj` (with zero a priori bound on the noisy
discrete iterates `X j`), folding the Lipschitz deviation
`matHNorm H (distributedDrift h (X (n₀ + i)) - distributedDrift h (blockODETraj ...))` directly into
the discrete Gronwall exponent `(stationaryAmplification + matHOpNorm H Π) * √(lyapunovCondRatio) *
L * T_max` and accompanied by `tendsto_blockStepCoeff_mul_sqrt_tailStepSqSum` (`K_{T,n}^* → 0` as
`n → ∞`).

## Main declarations

* `blockODETraj`, `blockODETraj_def`, `blockTrackingError`, `blockTrackingError_def`,
  `blockTrackingError_nonneg`, `matHNorm_interpolatedPath_sub_blockODETraj_le`
* `blockGronwallFactor`, `blockGronwallFactor_def`, `blockStepCoeff`, `blockStepCoeff_def`,
  `tendsto_blockStepCoeff_mul_sqrt_tailStepSqSum`, `blockTrackingError_le`

## Source correspondence

* `Allerton-paper.tex` (`arXiv:2210.04253v1`), Section 3 (lines 169–275):
  - Equation `\eqref{def-rho}`: `blockODETraj`, `blockTrackingError`.
  - Lemma `\ref{bound-lemma}` (`\eqref{bound}`): `blockTrackingError_le`,
    `tendsto_blockStepCoeff_mul_sqrt_tailStepSqSum`.

## Formalization Notes

* `blockTrackingError_le` retains the explicit initial consensus error term
  `blockGronwallFactor * (1 + gossipContractionFactor) * matHNorm H ((1 - stationaryProj) * X n₀)`
  omitted in the step from `\eqref{term-1}` to `K_{T,k}` (see
  `README.md#formalization-notes`, Discrepancy 3a).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_04253

open Filter Finset Matrix ProbabilityTheory Set
open scoped BigOperators Matrix NNReal Topology

section BlockTrackingBound

/-- Consensus-replicated averaged ODE reference trajectory `X^{T_k}(t) = 1 * x^{T_k}(t)ᵀ` starting
at `x^{T_k}(T_k) = π ᵥ* X(n_k)`. -/
def blockODETraj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (X_init : Matrix ι κ ℝ) (T_start t : ℝ) : Matrix ι κ ℝ :=
  replicateRow ι (autonomousFlow (averagedDrift (stationaryDist hStoch hPrim) h)
    (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X_init)) T_start t)

theorem blockODETraj_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (X_init : Matrix ι κ ℝ) (T_start t : ℝ) :
    blockODETraj hStoch hPrim h X_init T_start t =
      replicateRow ι (autonomousFlow (averagedDrift (stationaryDist hStoch hPrim) h)
        (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X_init)) T_start t) := rfl

/-- Block tracking error `ρ_k = sup_{t ∈ [T_k, T_{k+1}]} ‖interpolatedPath a X t - X^{T_k}(t)‖_H`
over `[stepClock a n₀, stepClock a n₁]`. -/
def blockTrackingError {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (a : ℕ → ℝ) (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (X : ℕ → Matrix ι κ ℝ) (n₀ n₁ : ℕ) : ℝ :=
  sSup ((fun t : ℝ ↦ matHNorm (lyapunovH hStoch hPrim)
    (interpolatedPath a X t - blockODETraj hStoch hPrim h (X n₀) (stepClock a n₀) t)) ''
    Icc (stepClock a n₀) (stepClock a n₁))

theorem blockTrackingError_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (a : ℕ → ℝ) (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (X : ℕ → Matrix ι κ ℝ) (n₀ n₁ : ℕ) :
    blockTrackingError hStoch hPrim a h X n₀ n₁ =
      sSup ((fun t : ℝ ↦ matHNorm (lyapunovH hStoch hPrim)
        (interpolatedPath a X t - blockODETraj hStoch hPrim h (X n₀) (stepClock a n₀) t)) ''
        Icc (stepClock a n₀) (stepClock a n₁)) := rfl

private lemma continuous_matHNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (H : Matrix ι ι ℝ) :
    Continuous (matHNorm H : Matrix ι κ ℝ → ℝ) := by
  have heq : (matHNorm H : Matrix ι κ ℝ → ℝ) =
      fun G ↦ √(∑ j : κ, (fun i ↦ G i j) ⬝ᵥ (H *ᵥ fun i ↦ G i j)) := by
    ext G; exact matHNorm_def H G
  rw [heq]
  exact Continuous.sqrt (by fun_prop)

private lemma continuous_replicateRow (ι : Type*) {κ : Type*} :
    Continuous (replicateRow ι : EuclideanSpace ℝ κ → Matrix ι κ ℝ) :=
  continuous_matrix fun _ j ↦ PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j

theorem replicateRow_sum (ι : Type*) {κ α : Type*} (s : Finset α) (f : α → EuclideanSpace ℝ κ) :
    replicateRow ι (∑ i ∈ s, f i) = ∑ i ∈ s, replicateRow ι (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext; simp
  | insert a s has ih => rw [Finset.sum_insert has, replicateRow_add, ih, Finset.sum_insert has]

/-- `blockTrackingError` is nonnegative whenever `n₀ ≤ n₁`, `0 ≤ a n`, and `h i` is
`L`-Lipschitz. -/
theorem blockTrackingError_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖)
    (X : ℕ → Matrix ι κ ℝ) {n₀ n₁ : ℕ} (hn₀₁ : n₀ ≤ n₁)
    (hcont : ContinuousOn (interpolatedPath a X) (Icc (stepClock a n₀) (stepClock a n₁))) :
    0 ≤ blockTrackingError hStoch hPrim a h X n₀ n₁ := by
  have hLip_avg := lipschitzWith_averagedDrift (isProbDist_stationaryDist hStoch hPrim) hL hLip
  have hmem : stepClock a n₀ ∈ Icc (stepClock a n₀) (stepClock a n₁) :=
    ⟨le_rfl, stepClock_mono ha_nn hn₀₁⟩
  let φ : ℝ → ℝ := fun t ↦ matHNorm (lyapunovH hStoch hPrim)
    (interpolatedPath a X t - blockODETraj hStoch hPrim h (X n₀) (stepClock a n₀) t)
  have hφ_cont : ContinuousOn φ (Icc (stepClock a n₀) (stepClock a n₁)) :=
    (continuous_matHNorm _).comp_continuousOn (hcont.sub
      ((continuous_replicateRow ι).comp (continuous_autonomousFlow hLip_avg _ _)).continuousOn)
  have hbdd : BddAbove (φ '' Icc (stepClock a n₀) (stepClock a n₁)) :=
    (isCompact_Icc.image_of_continuousOn hφ_cont).bddAbove
  exact (matHNorm_nonneg _ _).trans (le_csSup hbdd ⟨stepClock a n₀, hmem, rfl⟩)

/-- Pointwise bound on `[stepClock a n₀, stepClock a n₁]` from `blockTrackingError`. -/
theorem matHNorm_interpolatedPath_sub_blockODETraj_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖)
    (X : ℕ → Matrix ι κ ℝ) {n₀ n₁ : ℕ} {t : ℝ}
    (ht : t ∈ Icc (stepClock a n₀) (stepClock a n₁)) :
    matHNorm (lyapunovH hStoch hPrim)
      (interpolatedPath a X t - blockODETraj hStoch hPrim h (X n₀) (stepClock a n₀) t) ≤
      blockTrackingError hStoch hPrim a h X n₀ n₁ := by
  have hLip_avg := lipschitzWith_averagedDrift (isProbDist_stationaryDist hStoch hPrim) hL hLip
  open scoped Matrix.Norms.Frobenius in
  let φ : ℝ → ℝ := fun s ↦ matHNorm (lyapunovH hStoch hPrim)
    (interpolatedPath a X s - blockODETraj hStoch hPrim h (X n₀) (stepClock a n₀) s)
  open scoped Matrix.Norms.Frobenius in
  have hφ_cont : Continuous φ :=
    (continuous_matHNorm _).comp ((continuous_interpolatedPath ha_pos ha_div X).sub
      ((continuous_replicateRow ι).comp (continuous_autonomousFlow hLip_avg _ _)))
  have hbdd : BddAbove (φ '' Icc (stepClock a n₀) (stepClock a n₁)) :=
    (isCompact_Icc.image hφ_cont).bddAbove
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Gronwall amplification factor
`exp ((stationaryAmplification + matHOpNorm H Π) * √(condRatio H) * L * T_max)` over a block of
duration `≤ T_max`, folding both the consensus-projected drift Lipschitz term and the centered
residual drift Lipschitz term from `(3.9)`–`(3.11)`. -/
def blockGronwallFactor {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (L T_max : ℝ) : ℝ :=
  Real.exp ((stationaryAmplification hStoch hPrim +
      matHOpNorm (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim)) *
    √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) * L * T_max)

theorem blockGronwallFactor_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (L T_max : ℝ) :
    blockGronwallFactor hStoch hPrim L T_max =
      Real.exp ((stationaryAmplification hStoch hPrim +
          matHOpNorm (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim)) *
        √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) * L * T_max) := rfl

/-- Discretization coefficient multiplying `√(tailStepSqSum a n₀)` in `blockTrackingError_le`,
expressed solely in terms of the ODE reference drift bound `C_T`. -/
def blockStepCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (L T_max C_T : ℝ) : ℝ :=
  stationaryAmplification hStoch hPrim * C_T /
      √(1 - gossipContractionFactor hStoch hPrim ^ 2) +
    √(Fintype.card ι : ℝ) * (L * C_T * T_max + C_T)

theorem blockStepCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (L T_max C_T : ℝ) :
    blockStepCoeff hStoch hPrim L T_max C_T =
      stationaryAmplification hStoch hPrim * C_T /
          √(1 - gossipContractionFactor hStoch hPrim ^ 2) +
        √(Fintype.card ι : ℝ) * (L * C_T * T_max + C_T) := rfl

theorem one_le_blockGronwallFactor {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {L T_max : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T_max) :
    1 ≤ blockGronwallFactor hStoch hPrim L T_max := by
  rw [blockGronwallFactor_def]
  refine Real.one_le_exp ?_
  have hc1 := one_le_stationaryAmplification hStoch hPrim
  have hc2 := matHOpNorm_nonneg (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim)
  positivity

/-- The deterministic discretization error
`K_{T,n}^* := G_exp * blockStepCoeff * √(tailStepSqSum a n)` in `blockTrackingError_le` tends to
`0` as `n → ∞` for every Robbins–Monro step-size sequence `a`. -/
theorem tendsto_blockStepCoeff_mul_sqrt_tailStepSqSum
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (a : ℕ → ℝ) (L T_max C_T : ℝ) :
    Tendsto (fun n : ℕ ↦ blockGronwallFactor hStoch hPrim L T_max *
      blockStepCoeff hStoch hPrim L T_max C_T * √(tailStepSqSum a n)) atTop (𝓝 0) := by
  simpa using (tendsto_sqrt_tailStepSqSum a).const_mul
    (blockGronwallFactor hStoch hPrim L T_max * blockStepCoeff hStoch hPrim L T_max C_T)

/-- Abstract core of `blockTrackingError_le` parameterized by an opaque seminorm `normN` and
constants so kernel elaboration never unfolds `Matrix.steinSeries`. -/
private lemma blockTrackingError_le_aux {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] {P P_stat Q : Matrix ι ι ℝ}
    (normN : Matrix ι κ ℝ → ℝ)
    (hN_nn : ∀ G, 0 ≤ normN G)
    (hN_add : ∀ G₁ G₂, normN (G₁ + G₂) ≤ normN G₁ + normN G₂)
    (hN_smul : ∀ (c : ℝ) G, 0 ≤ c → normN (c • G) = c * normN G)
    (hN_neg : ∀ G, normN (-G) = normN G)
    (hN_sum : ∀ (s : Finset ℕ) (F : ℕ → Matrix ι κ ℝ), normN (∑ i ∈ s, F i) ≤ ∑ i ∈ s, normN (F i))
    (hQP : Q * P_stat = 0)
    (hQ_succ : ∀ r : ℕ, Q ^ (r + 1) = P ^ (r + 1) - P_stat)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hQ_pow : ∀ r : ℕ, ∀ G : Matrix ι κ ℝ, normN (Q ^ r * G) ≤ α ^ r * normN G)
    {C_amp : ℝ} (hCamp_ge1 : 1 ≤ C_amp)
    (h1P_norm : ∀ G : Matrix ι κ ℝ, normN ((1 - P_stat) * G) ≤ C_amp * normN G)
    (hrep_norm : ∀ v : EuclideanSpace ℝ κ, normN (replicateRow ι v) = √(Fintype.card ι : ℝ) * ‖v‖)
    {π : ι → ℝ}
    (hP_rep : ∀ G : Matrix ι κ ℝ, P_stat * G = replicateRow ι (WithLp.toLp 2 (π ᵥ* G)))
    (hπ_norm : ∀ G : Matrix ι κ ℝ, ‖WithLp.toLp 2 (π ᵥ* G)‖ ≤ normN G)
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    (hP_drift : ∀ x : EuclideanSpace ℝ κ,
      P_stat * distributedDrift h (replicateRow ι x) = replicateRow ι (averagedDrift π h x))
    {L_H L_P L : ℝ} (hLH_nn : 0 ≤ L_H) (hLP_nn : 0 ≤ L_P) (hL : 0 ≤ L)
    (h_lip_H : ∀ X Y : Matrix ι κ ℝ,
      normN (distributedDrift h X - distributedDrift h Y) ≤ L_H * normN (X - Y))
    (hP_lip : ∀ X Y : Matrix ι κ ℝ,
      normN (P_stat * (distributedDrift h X - distributedDrift h Y)) ≤ L_P * normN (X - Y))
    {K : ℝ≥0} (hK_eq : (K : ℝ) = L) (hLip_avg : LipschitzWith K (averagedDrift π h))
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha : IsRobbinsMonroStepSize a)
    {X M : ℕ → Matrix ι κ ℝ} (hSA : IsDistributedSA P a h X M)
    {n₀ n₁ : ℕ} (hn₀₁ : n₀ ≤ n₁) {T_max C_T : ℝ}
    (hT : 0 ≤ T_max) (hCT_nn : 0 ≤ C_T)
    (hclock : stepClock a n₁ - stepClock a n₀ ≤ T_max)
    (hCT : ∀ t ∈ Icc (stepClock a n₀) (stepClock a n₁),
      normN (distributedDrift h (replicateRow ι
        (autonomousFlow (averagedDrift π h) (WithLp.toLp 2 (π ᵥ* X n₀)) (stepClock a n₀) t))) ≤
        C_T) :
    let L_eff := C_amp * L_H + L_P
    sSup ((fun t : ℝ ↦ normN
      (interpolatedPath a X t -
        replicateRow ι (autonomousFlow (averagedDrift π h) (WithLp.toLp 2 (π ᵥ* X n₀))
          (stepClock a n₀) t))) '' Icc (stepClock a n₀) (stepClock a n₁)) ≤
      Real.exp (L_eff * T_max) * (1 + α) * normN ((1 - P_stat) * X n₀) +
        Real.exp (L_eff * T_max) *
          (C_amp * C_T / √(1 - α ^ 2) + √(Fintype.card ι : ℝ) * (L * C_T * T_max + C_T)) *
          √(tailStepSqSum a n₀) +
        Real.exp (L_eff * T_max) * (Finset.Icc 0 (n₁ - n₀)).sup' ⟨0, by simp⟩
          (fun m ↦ normN (noiseConv P a M n₀ m)) := by
  intro L_eff
  have hCamp_nn : 0 ≤ C_amp := zero_le_one.trans hCamp_ge1
  have hLeff_nn : 0 ≤ L_eff := add_nonneg (mul_nonneg hCamp_nn hLH_nn) hLP_nn
  let G_exp := Real.exp (L_eff * T_max)
  let K_step := C_amp * C_T / √(1 - α ^ 2) + √(Fintype.card ι : ℝ) * (L * C_T * T_max + C_T)
  let x_ode : ℝ → EuclideanSpace ℝ κ :=
    autonomousFlow (averagedDrift π h) (WithLp.toLp 2 (π ᵥ* X n₀)) (stepClock a n₀)
  let X_ode : ℝ → Matrix ι κ ℝ := fun t ↦ replicateRow ι (x_ode t)
  have hGexp_ge1 : 1 ≤ G_exp := Real.one_le_exp (mul_nonneg hLeff_nn hT)
  have ha_nn : ∀ n, 0 ≤ a n := ha.nonneg
  have hBode : ∀ t ∈ Icc (stepClock a n₀) (stepClock a n₁),
      ‖averagedDrift π h (x_ode t)‖ ≤ C_T := fun t ht ↦ by
    have hid : averagedDrift π h (x_ode t) =
        WithLp.toLp 2 (π ᵥ* distributedDrift h (X_ode t)) := by
      have h1 := hP_drift (x_ode t)
      rw [hP_rep] at h1
      ext j
      exact (congrFun (congrFun h1 (Classical.arbitrary ι)) j).symm
    rw [hid]
    exact (hπ_norm _).trans (hCT t ht)
  set D_max := (Finset.Icc 0 (n₁ - n₀)).sup' ⟨0, by simp⟩
    (fun m ↦ normN (noiseConv P a M n₀ m))
  have hDmax_nn : 0 ≤ D_max :=
    (hN_nn (noiseConv P a M n₀ 0)).trans
      (Finset.le_sup' (fun m ↦ normN (noiseConv P a M n₀ m)) (by simp))
  let z (m : ℕ) : ℝ := normN (X (n₀ + m) - X_ode (stepClock a (n₀ + m)))
  let A_base : ℝ := (1 + α) * normN ((1 - P_stat) * X n₀) +
    (C_amp * C_T / √(1 - α ^ 2) +
      √(Fintype.card ι : ℝ) * L * C_T * T_max) * √(tailStepSqSum a n₀) + D_max
  have hA_base_nn : 0 ≤ A_base := by
    dsimp [A_base]
    have h1 : 0 ≤ 1 - α ^ 2 := by nlinarith
    have hn0 : 0 ≤ normN ((1 - P_stat) * X n₀) := hN_nn _
    positivity
  have hsum_stepClock : ∀ r : ℕ,
      ∑ i ∈ Finset.range r, a (n₀ + i) = stepClock a (n₀ + r) - stepClock a n₀ := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ, ihr, ← Nat.add_assoc, stepClock_succ]; ring
  -- Step 1: Integral linear-Gronwall inequality on `0 ≤ m ≤ n₁ - n₀`.
  have hz_ineq : ∀ m ≤ n₁ - n₀,
      z m ≤ A_base + ∑ i ∈ Finset.range m, (L_eff * a (n₀ + i)) * z i := by
    intro m hm
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero, z]
      have hinit_eq : X n₀ - X_ode (stepClock a n₀) = (1 - P_stat) * X n₀ := by
        dsimp [X_ode, x_ode]
        rw [autonomousFlow_init, ← hP_rep (X n₀), Matrix.sub_mul, Matrix.one_mul]
      rw [hinit_eq]
      dsimp [A_base]
      have h1 : 0 ≤ 1 - α ^ 2 := by nlinarith
      have hterm2 : 0 ≤ (C_amp * C_T / √(1 - α ^ 2) +
          √(Fintype.card ι : ℝ) * L * C_T * T_max) * √(tailStepSqSum a n₀) := by positivity
      linarith [hN_nn ((1 - P_stat) * X n₀), mul_nonneg hα0 (hN_nn ((1 - P_stat) * X n₀))]
    · have hPm : P ^ m * X n₀ = P_stat * X n₀ + Q ^ m * ((1 - P_stat) * X n₀) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have h1 : Q ^ (r + 1) * ((1 - P_stat) * X n₀) = Q ^ (r + 1) * X n₀ := by
          rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, pow_succ, Matrix.mul_assoc,
            hQP, Matrix.mul_zero, sub_zero]
        rw [h1, hQ_succ r, Matrix.sub_mul]; abel
      have hode_sum : X_ode (stepClock a (n₀ + m)) = P_stat * X n₀ +
          ∑ i ∈ Finset.range m, replicateRow ι
            (∫ s in stepClock a (n₀ + i)..stepClock a (n₀ + i + 1),
              averagedDrift π h (x_ode s)) := by
        have hftc : ∀ k : ℕ, x_ode (stepClock a (n₀ + k)) =
            x_ode (stepClock a n₀) +
              ∑ i ∈ Finset.range k, ∫ s in stepClock a (n₀ + i)..stepClock a (n₀ + i + 1),
                averagedDrift π h (x_ode s) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ← add_assoc (x_ode (stepClock a n₀)), ← ih]
            have hshift : x_ode (stepClock a (n₀ + (k + 1))) =
                autonomousFlow (averagedDrift π h) (x_ode (stepClock a (n₀ + k)))
                  (stepClock a (n₀ + k)) (stepClock a (n₀ + k) + a (n₀ + k)) := by
              dsimp [x_ode]
              rw [autonomousFlow_shift hLip_avg, ← Nat.add_assoc, ← stepClock_succ]
            rw [hshift, autonomousFlow_eq_add_intervalIntegral hLip_avg]
            congr 1
            have hcomp := intervalIntegral.integral_comp_add_right
              (fun s ↦ averagedDrift π h (x_ode s))
              (stepClock a (n₀ + k)) (a := 0) (b := a (n₀ + k))
            rw [zero_add, add_comm (a (n₀ + k)), ← stepClock_succ] at hcomp
            exact (intervalIntegral.integral_congr fun s _ ↦ by
              dsimp [x_ode]; rw [add_comm _ s, autonomousFlow_shift hLip_avg]).trans hcomp
        dsimp [X_ode]
        rw [hftc m, replicateRow_add, replicateRow_sum]
        congr 1
        dsimp [x_ode]; rw [autonomousFlow_init, hP_rep]
      have hdiff : X (n₀ + m) - X_ode (stepClock a (n₀ + m)) =
          Q ^ m * ((1 - P_stat) * X n₀) +
          (∑ i ∈ Finset.range m, a (n₀ + i) •
            ((P ^ (m - 1 - i) - P_stat) * distributedDrift h (X (n₀ + i)))) +
          (∑ i ∈ Finset.range m,
            (a (n₀ + i) • (P_stat * distributedDrift h (X (n₀ + i))) -
              replicateRow ι (∫ s in stepClock a (n₀ + i)..stepClock a (n₀ + i + 1),
                averagedDrift π h (x_ode s)))) +
          noiseConv P a M n₀ m := by
        rw [hSA.unroll n₀ m, hPm, hode_sum]
        have hsplit : ∑ i ∈ Finset.range m,
              a (n₀ + i) • (P ^ (m - 1 - i) * distributedDrift h (X (n₀ + i))) =
            (∑ i ∈ Finset.range m, a (n₀ + i) •
              ((P ^ (m - 1 - i) - P_stat) * distributedDrift h (X (n₀ + i)))) +
            (∑ i ∈ Finset.range m, a (n₀ + i) • (P_stat * distributedDrift h (X (n₀ + i)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← smul_add, Matrix.sub_mul, sub_add_cancel]
        rw [hsplit, Finset.sum_sub_distrib]; abel
      have hT1 : normN (Q ^ m * ((1 - P_stat) * X n₀)) ≤
          α * normN ((1 - P_stat) * X n₀) := by
        have hpow_le : α ^ m ≤ α ^ 1 := pow_le_pow_of_le_one hα0 hα1.le hm_pos
        rw [pow_one] at hpow_le
        exact (hQ_pow m _).trans (mul_le_mul_of_nonneg_right hpow_le (hN_nn _))
      -- Equation (3.9): bound `normN (distributedDrift h (X (n₀ + i))) ≤ C_T + L_H * z i`
      -- and fold `C_amp * L_H * a (n₀ + i) * z i` into Gronwall!
      have hT2 : normN (∑ i ∈ Finset.range m, a (n₀ + i) •
            ((P ^ (m - 1 - i) - P_stat) * distributedDrift h (X (n₀ + i)))) ≤
          C_amp * C_T / √(1 - α ^ 2) * √(tailStepSqSum a n₀) +
            ∑ i ∈ Finset.range m, (C_amp * L_H * a (n₀ + i)) * z i := by
        have hterm2 : ∀ i ∈ Finset.range m,
            normN (a (n₀ + i) •
              ((P ^ (m - 1 - i) - P_stat) * distributedDrift h (X (n₀ + i)))) ≤
            a (n₀ + i) * α ^ (m - 1 - i) * (C_amp * C_T) +
              (C_amp * L_H * a (n₀ + i)) * z i := fun i hi ↦ by
          have him : i < m := Finset.mem_range.mp hi
          have ht_mem : stepClock a (n₀ + i) ∈ Icc (stepClock a n₀) (stepClock a n₁) :=
            ⟨stepClock_mono ha_nn (Nat.le_add_right n₀ i),
              stepClock_mono ha_nn (by omega : n₀ + i ≤ n₁)⟩
          have hdr_bound : normN (distributedDrift h (X (n₀ + i))) ≤ C_T + L_H * z i := by
            have heq : distributedDrift h (X (n₀ + i)) =
                distributedDrift h (X_ode (stepClock a (n₀ + i))) +
                  (distributedDrift h (X (n₀ + i)) -
                    distributedDrift h (X_ode (stepClock a (n₀ + i)))) := by abel
            calc
              normN (distributedDrift h (X (n₀ + i)))
                  ≤ normN (distributedDrift h (X_ode (stepClock a (n₀ + i)))) +
                      normN (distributedDrift h (X (n₀ + i)) -
                        distributedDrift h (X_ode (stepClock a (n₀ + i)))) := by
                    conv_lhs => rw [heq]
                    exact hN_add _ _
              _ ≤ C_T + L_H * z i :=
                    add_le_add (hCT _ ht_mem) (h_lip_H _ _)
          have hpow_op : normN ((P ^ (m - 1 - i) - P_stat) * distributedDrift h (X (n₀ + i))) ≤
              α ^ (m - 1 - i) * C_amp * normN (distributedDrift h (X (n₀ + i))) := by
            rcases eq_or_lt_of_le (Nat.zero_le (m - 1 - i)) with hr0 | hr_pos
            · rw [← hr0, pow_zero, pow_zero, one_mul]
              exact h1P_norm _
            · obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
              rw [hr_eq, ← hQ_succ r]
              exact ((hQ_pow (r + 1) _).trans
                (mul_le_mul_of_nonneg_left
                  (le_mul_of_one_le_left (hN_nn _) hCamp_ge1) (pow_nonneg hα0 _))).trans_eq
                (mul_assoc _ _ _).symm
          have hα_le1 : α ^ (m - 1 - i) ≤ 1 := pow_le_one₀ hα0 hα1.le
          rw [hN_smul _ _ (ha_nn _)]
          calc
            a (n₀ + i) * normN ((P ^ (m - 1 - i) - P_stat) * distributedDrift h (X (n₀ + i)))
                ≤ a (n₀ + i) * (α ^ (m - 1 - i) * C_amp * (C_T + L_H * z i)) :=
                  mul_le_mul_of_nonneg_left
                    (hpow_op.trans (mul_le_mul_of_nonneg_left hdr_bound
                      (mul_nonneg (pow_nonneg hα0 _) hCamp_nn))) (ha_nn _)
            _ = a (n₀ + i) * α ^ (m - 1 - i) * (C_amp * C_T) +
                  α ^ (m - 1 - i) * ((C_amp * L_H * a (n₀ + i)) * z i) := by ring
            _ ≤ a (n₀ + i) * α ^ (m - 1 - i) * (C_amp * C_T) +
                  1 * ((C_amp * L_H * a (n₀ + i)) * z i) :=
                  add_le_add_right
                    (mul_le_mul_of_nonneg_right hα_le1
                      (mul_nonneg (mul_nonneg (mul_nonneg hCamp_nn hLH_nn) (ha_nn _))
                        (hN_nn _))) _
            _ = a (n₀ + i) * α ^ (m - 1 - i) * (C_amp * C_T) +
                  (C_amp * L_H * a (n₀ + i)) * z i := by ring
        calc
          normN (∑ i ∈ Finset.range m, a (n₀ + i) •
              ((P ^ (m - 1 - i) - P_stat) * distributedDrift h (X (n₀ + i))))
              ≤ ∑ i ∈ Finset.range m,
                  (a (n₀ + i) * α ^ (m - 1 - i) * (C_amp * C_T) +
                    (C_amp * L_H * a (n₀ + i)) * z i) :=
                (hN_sum _ _).trans (Finset.sum_le_sum hterm2)
          _ = (∑ i ∈ Finset.range m, a (n₀ + i) * α ^ (m - 1 - i)) * (C_amp * C_T) +
                ∑ i ∈ Finset.range m, (C_amp * L_H * a (n₀ + i)) * z i := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ ≤ (√(tailStepSqSum a n₀) / √(1 - α ^ 2)) * (C_amp * C_T) +
                ∑ i ∈ Finset.range m, (C_amp * L_H * a (n₀ + i)) * z i :=
                add_le_add_left
                  (mul_le_mul_of_nonneg_right (sum_step_mul_pow_le ha.summable_sq hα0 hα1 n₀ m)
                    (mul_nonneg hCamp_nn hCT_nn)) _
          _ = C_amp * C_T / √(1 - α ^ 2) * √(tailStepSqSum a n₀) +
                ∑ i ∈ Finset.range m, (C_amp * L_H * a (n₀ + i)) * z i := by ring
      have hT3 : normN (∑ i ∈ Finset.range m,
            (a (n₀ + i) • (P_stat * distributedDrift h (X (n₀ + i))) -
              replicateRow ι (∫ s in stepClock a (n₀ + i)..stepClock a (n₀ + i + 1),
                averagedDrift π h (x_ode s)))) ≤
          (∑ i ∈ Finset.range m, (L_P * a (n₀ + i)) * z i) +
            √(Fintype.card ι : ℝ) * L * C_T * T_max * √(tailStepSqSum a n₀) := by
        have hterm3 : ∀ i ∈ Finset.range m,
            normN (a (n₀ + i) • (P_stat * distributedDrift h (X (n₀ + i))) -
              replicateRow ι (∫ s in stepClock a (n₀ + i)..stepClock a (n₀ + i + 1),
                averagedDrift π h (x_ode s))) ≤
            (L_P * a (n₀ + i)) * z i +
              √(Fintype.card ι : ℝ) * L * C_T * √(tailStepSqSum a n₀) * a (n₀ + i) :=
            fun i hi ↦ by
          have him : i < m := Finset.mem_range.mp hi
          let t_i := stepClock a (n₀ + i)
          let t_next := stepClock a (n₀ + i + 1)
          have ht_le : t_i ≤ t_next := stepClock_mono ha_nn (Nat.le_succ _)
          have ht_sub : t_next - t_i = a (n₀ + i) := by
            dsimp [t_next, t_i]; rw [stepClock_succ]; ring
          have hmid_eq : a (n₀ + i) • (P_stat * distributedDrift h (X (n₀ + i))) -
                replicateRow ι (∫ s in t_i..t_next, averagedDrift π h (x_ode s)) =
              a (n₀ + i) • (P_stat * (distributedDrift h (X (n₀ + i)) -
                distributedDrift h (X_ode t_i))) +
              replicateRow ι (a (n₀ + i) • averagedDrift π h (x_ode t_i) -
                ∫ s in t_i..t_next, averagedDrift π h (x_ode s)) := by
            dsimp [X_ode]
            rw [Matrix.mul_sub, smul_sub, hP_drift, replicateRow_sub, replicateRow_smul]; abel
          have hp1 : normN (a (n₀ + i) • (P_stat * (distributedDrift h (X (n₀ + i)) -
              distributedDrift h (X_ode t_i)))) ≤ (L_P * a (n₀ + i)) * z i := by
            rw [hN_smul _ _ (ha_nn _)]
            exact (mul_le_mul_of_nonneg_left (hP_lip _ _) (ha_nn _)).trans_eq (by dsimp [z]; ring)
          have hconst_int : a (n₀ + i) • averagedDrift π h (x_ode t_i) =
              ∫ _s in t_i..t_next, averagedDrift π h (x_ode t_i) := by
            rw [intervalIntegral.integral_const, ht_sub]
          have hf_cont : Continuous (fun s ↦ averagedDrift π h (x_ode s)) :=
            hLip_avg.continuous.comp (continuous_autonomousFlow hLip_avg _ _)
          have hint_sub : (∫ _s in t_i..t_next, averagedDrift π h (x_ode t_i)) -
              (∫ s in t_i..t_next, averagedDrift π h (x_ode s)) =
              ∫ s in t_i..t_next,
                (averagedDrift π h (x_ode t_i) - averagedDrift π h (x_ode s)) :=
            (intervalIntegral.integral_sub intervalIntegrable_const
              (hf_cont.intervalIntegrable _ _)).symm
          have hquad_norm : ‖∫ s in t_i..t_next,
                (averagedDrift π h (x_ode t_i) - averagedDrift π h (x_ode s))‖ ≤
              L * C_T * √(tailStepSqSum a n₀) * a (n₀ + i) := by
            have hintegrand : ∀ s ∈ uIoc t_i t_next,
                ‖averagedDrift π h (x_ode t_i) - averagedDrift π h (x_ode s)‖ ≤
                  L * C_T * a (n₀ + i) := fun s hs ↦ by
              rw [uIoc_of_le ht_le] at hs
              have hlip_s : ‖averagedDrift π h (x_ode t_i) - averagedDrift π h (x_ode s)‖ ≤
                  L * ‖x_ode s - x_ode t_i‖ := by
                have hd := hLip_avg.dist_le_mul (x_ode t_i) (x_ode s)
                rw [dist_eq_norm, dist_eq_norm, hK_eq, norm_sub_rev (x_ode t_i)] at hd
                exact hd
              have hx_sub : x_ode s - x_ode t_i =
                  ∫ u in t_i..s, averagedDrift π h (x_ode u) :=
                (intervalIntegral.integral_eq_sub_of_hasDerivAt
                  (fun u _ ↦ hasDerivAt_autonomousFlow hLip_avg _ _ u)
                  (hf_cont.intervalIntegrable _ _)).symm
              have hx_norm : ‖x_ode s - x_ode t_i‖ ≤ C_T * a (n₀ + i) := by
                rw [hx_sub]
                have hnext_le : t_next ≤ stepClock a n₁ :=
                  stepClock_mono ha_nn (by omega : n₀ + i + 1 ≤ n₁)
                have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const
                  (C := C_T) (a := t_i) (b := s) fun u hu ↦ by
                  rw [uIoc_of_le hs.1.le] at hu
                  exact hBode u ⟨(stepClock_mono ha_nn (Nat.le_add_right n₀ i)).trans hu.1.le,
                    hu.2.trans (hs.2.trans hnext_le)⟩
                rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at hle_int
                exact hle_int.trans (mul_le_mul_of_nonneg_left
                  (by linarith [hs.2, ht_sub] : s - t_i ≤ a (n₀ + i)) hCT_nn)
              exact hlip_s.trans ((mul_le_mul_of_nonneg_left hx_norm hL).trans_eq (by ring))
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hintegrand
            rw [abs_of_nonneg (sub_nonneg.mpr ht_le), ht_sub] at h1
            have ha_le : a (n₀ + i) ≤ √(tailStepSqSum a n₀) :=
              step_le_sqrt_tailStepSqSum ha_nn ha.summable_sq (Nat.le_add_right n₀ i)
            have h2 : L * C_T * a (n₀ + i) * a (n₀ + i) ≤
                L * C_T * √(tailStepSqSum a n₀) * a (n₀ + i) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ha_le (mul_nonneg hL hCT_nn)) (ha_nn _)
            exact h1.trans h2
          have hp2 : normN (replicateRow ι (a (n₀ + i) • averagedDrift π h (x_ode t_i) -
                ∫ s in t_i..t_next, averagedDrift π h (x_ode s))) ≤
              √(Fintype.card ι : ℝ) * L * C_T * √(tailStepSqSum a n₀) * a (n₀ + i) := by
            rw [hconst_int, hint_sub, hrep_norm]
            exact (mul_le_mul_of_nonneg_left hquad_norm (Real.sqrt_nonneg _)).trans_eq (by ring)
          rw [hmid_eq]
          exact (hN_add _ _).trans (add_le_add hp1 hp2)
        have hsum_a : ∑ i ∈ Finset.range m, a (n₀ + i) ≤ T_max := by
          rw [hsum_stepClock m]
          have hle := stepClock_mono ha_nn (by omega : n₀ + m ≤ n₁)
          linarith
        calc
          normN (∑ i ∈ Finset.range m,
              (a (n₀ + i) • (P_stat * distributedDrift h (X (n₀ + i))) -
                replicateRow ι (∫ s in stepClock a (n₀ + i)..stepClock a (n₀ + i + 1),
                  averagedDrift π h (x_ode s))))
              ≤ ∑ i ∈ Finset.range m, ((L_P * a (n₀ + i)) * z i +
                  √(Fintype.card ι : ℝ) * L * C_T * √(tailStepSqSum a n₀) * a (n₀ + i)) :=
                (hN_sum _ _).trans (Finset.sum_le_sum hterm3)
          _ = (∑ i ∈ Finset.range m, (L_P * a (n₀ + i)) * z i) +
                (√(Fintype.card ι : ℝ) * L * C_T * √(tailStepSqSum a n₀)) *
                  ∑ i ∈ Finset.range m, a (n₀ + i) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ (∑ i ∈ Finset.range m, (L_P * a (n₀ + i)) * z i) +
                (√(Fintype.card ι : ℝ) * L * C_T * √(tailStepSqSum a n₀)) * T_max :=
                add_le_add_right
                  (mul_le_mul_of_nonneg_left hsum_a
                    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hL) hCT_nn)
                      (Real.sqrt_nonneg _))) _
          _ = (∑ i ∈ Finset.range m, (L_P * a (n₀ + i)) * z i) +
                √(Fintype.card ι : ℝ) * L * C_T * T_max * √(tailStepSqSum a n₀) := by ring
      have hT4 : normN (noiseConv P a M n₀ m) ≤ D_max :=
        Finset.le_sup' (fun k ↦ normN (noiseConv P a M n₀ k))
          (Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩)
      dsimp [z]
      rw [hdiff]
      have htri4 : normN (Q ^ m * ((1 - P_stat) * X n₀) +
          (∑ i ∈ Finset.range m, a (n₀ + i) •
            ((P ^ (m - 1 - i) - P_stat) * distributedDrift h (X (n₀ + i)))) +
          (∑ i ∈ Finset.range m,
            (a (n₀ + i) • (P_stat * distributedDrift h (X (n₀ + i))) -
              replicateRow ι (∫ s in stepClock a (n₀ + i)..stepClock a (n₀ + i + 1),
                averagedDrift π h (x_ode s)))) +
          noiseConv P a M n₀ m) ≤
          normN (Q ^ m * ((1 - P_stat) * X n₀)) +
          normN (∑ i ∈ Finset.range m, a (n₀ + i) •
            ((P ^ (m - 1 - i) - P_stat) * distributedDrift h (X (n₀ + i)))) +
          normN (∑ i ∈ Finset.range m,
            (a (n₀ + i) • (P_stat * distributedDrift h (X (n₀ + i))) -
              replicateRow ι (∫ s in stepClock a (n₀ + i)..stepClock a (n₀ + i + 1),
                averagedDrift π h (x_ode s)))) +
          normN (noiseConv P a M n₀ m) :=
        (hN_add _ _).trans
          (add_le_add_left ((hN_add _ _).trans (add_le_add_left (hN_add _ _) _)) _)
      have hcomb := htri4.trans (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4)
      have hsum_merge : (∑ i ∈ Finset.range m, (C_amp * L_H * a (n₀ + i)) * z i) +
            (∑ i ∈ Finset.range m, (L_P * a (n₀ + i)) * z i) =
          ∑ i ∈ Finset.range m, (L_eff * a (n₀ + i)) * z i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [L_eff]; ring
      dsimp [A_base]
      linarith [hN_nn ((1 - P_stat) * X n₀), hsum_merge]
  -- Step 2: Apply discrete Gronwall to `hz_ineq`.
  have hz_bound : ∀ m ≤ n₁ - n₀, z m ≤ G_exp * A_base := by
    intro m hm
    have hprod_gron : ∀ k ≤ m,
        z k ≤ A_base * ∏ i ∈ Finset.range k, (1 + L_eff * a (n₀ + i)) := by
      intro k hk
      induction k using Nat.strongRecOn with
      | ind k ih =>
        have hk_m : k ≤ n₁ - n₀ := hk.trans hm
        have hstep := hz_ineq k hk_m
        have hsum_le : ∑ i ∈ Finset.range k, (L_eff * a (n₀ + i)) * z i ≤
            ∑ i ∈ Finset.range k, (L_eff * a (n₀ + i)) *
              (A_base * ∏ j ∈ Finset.range i, (1 + L_eff * a (n₀ + j))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          exact mul_le_mul_of_nonneg_left (ih i hik (hik.le.trans hk))
            (mul_nonneg hLeff_nn (ha_nn _))
        have htele : ∀ r : ℕ, A_base + ∑ i ∈ Finset.range r, (L_eff * a (n₀ + i)) *
            (A_base * ∏ j ∈ Finset.range i, (1 + L_eff * a (n₀ + j))) =
            A_base * ∏ j ∈ Finset.range r, (1 + L_eff * a (n₀ + j)) := by
          intro r
          induction r with
          | zero => simp
          | succ r ihr => rw [Finset.sum_range_succ, ← add_assoc, ihr, Finset.prod_range_succ]; ring
        exact (hstep.trans (add_le_add_right hsum_le A_base)).trans_eq (htele k)
    have hexp_le : ∏ i ∈ Finset.range m, (1 + L_eff * a (n₀ + i)) ≤ G_exp := by
      have h1 : ∏ i ∈ Finset.range m, (1 + L_eff * a (n₀ + i)) ≤
          Real.exp (L_eff * ∑ i ∈ Finset.range m, a (n₀ + i)) := by
        rw [Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_le_prod₀
          (fun i _ ↦ add_nonneg zero_le_one (mul_nonneg hLeff_nn (ha_nn _)))
          fun i _ ↦ by simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp (L_eff * a (n₀ + i))
      have hsum_a : ∑ i ∈ Finset.range m, a (n₀ + i) ≤ T_max := by
        rw [hsum_stepClock m]
        have hle := stepClock_mono ha_nn (by omega : n₀ + m ≤ n₁)
        linarith
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_a hLeff_nn))
    exact ((hprod_gron m le_rfl).trans (mul_le_mul_of_nonneg_left hexp_le hA_base_nn)).trans_eq
      (mul_comm _ _)
  -- Step 3: Sub-step linear interpolation on `[stepClock a n₀, stepClock a n₁]`.
  let target_rhs := G_exp * (1 + α) * normN ((1 - P_stat) * X n₀) +
    G_exp * K_step * √(tailStepSqSum a n₀) + G_exp * D_max
  refine csSup_le (Nonempty.image _ ⟨stepClock a n₀, le_rfl, stepClock_mono ha_nn hn₀₁⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  change normN (interpolatedPath a X t - X_ode t) ≤ target_rhs
  rcases eq_or_lt_of_le ht.2 with rfl | hlt_top
  · rw [interpolatedPath_stepClock ha_pos]
    have hm_eq : n₁ = n₀ + (n₁ - n₀) := (Nat.add_sub_of_le hn₀₁).symm
    have hz_end : normN (X n₁ - X_ode (stepClock a n₁)) ≤ G_exp * A_base := by
      rw [hm_eq]; exact hz_bound (n₁ - n₀) le_rfl
    refine hz_end.trans ?_
    dsimp [A_base, target_rhs, K_step]
    have hextra : 0 ≤ G_exp * (√(Fintype.card ι : ℝ) * C_T) * √(tailStepSqSum a n₀) := by
      positivity
    linarith
  · have hex : ∃ m : ℕ, m < n₁ - n₀ ∧
        t ∈ Icc (stepClock a (n₀ + m)) (stepClock a (n₀ + m + 1)) := by
      classical
      have hexP : ∃ j, t < stepClock a (j + 1) :=
        ⟨n₁, hlt_top.trans (stepClock_strictMono ha_pos (Nat.lt_succ_self n₁))⟩
      set j := Nat.find hexP with hj_def
      have hj_spec : t < stepClock a (j + 1) := Nat.find_spec hexP
      have hj_ge : n₀ ≤ j := by
        by_contra! hlt_n₀
        have hle := stepClock_mono ha_nn (Nat.succ_le_of_lt hlt_n₀)
        linarith [ht.1]
      have hj_lt : j < n₁ := by
        by_contra! hge
        have hj_pos : 0 < j := by
          rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hpos
          · exfalso
            have hn1_zero : n₁ = 0 := by omega
            subst hn1_zero
            have hn0_zero : n₀ = 0 := by omega
            subst hn0_zero
            linarith [ht.1]
          · exact hpos
        have hlt_sub : j - 1 < Nat.find hexP := hj_def ▸ Nat.sub_lt hj_pos zero_lt_one
        have hmin : ¬ t < stepClock a (j - 1 + 1) := Nat.find_min hexP hlt_sub
        rw [Nat.sub_add_cancel hj_pos] at hmin
        have hle := stepClock_mono ha_nn hge
        linarith
      have ht_ge : stepClock a j ≤ t := by
        rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hj_pos
        · rw [← hj0]; exact (stepClock_mono ha_nn (Nat.zero_le n₀)).trans ht.1
        · have hlt_sub : j - 1 < Nat.find hexP := hj_def ▸ Nat.sub_lt hj_pos zero_lt_one
          have hmin : ¬ t < stepClock a (j - 1 + 1) := Nat.find_min hexP hlt_sub
          rw [Nat.sub_add_cancel hj_pos] at hmin
          exact not_lt.mp hmin
      refine ⟨j - n₀, by omega, ?_⟩
      rw [Nat.add_sub_of_le hj_ge]
      exact ⟨ht_ge, hj_spec.le⟩
    obtain ⟨m, hm_lt, htm⟩ := hex
    let j := n₀ + m
    rw [interpolatedPath_eq_on_Icc ha_pos X htm]
    set θ := (t - stepClock a j) / a j
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr htm.1) (ha_pos j).le
    have hθ1 : θ ≤ 1 := (div_le_one (ha_pos j)).mpr (by
      have := stepClock_succ a j; linarith [htm.2])
    have hconv_id : (X j + θ • (X (j + 1) - X j)) - X_ode t =
        ((1 - θ) • (X j - X_ode (stepClock a j)) +
          θ • (X (j + 1) - X_ode (stepClock a (j + 1)))) +
        ((1 - θ) • (X_ode (stepClock a j) - X_ode t) +
          θ • (X_ode (stepClock a (j + 1)) - X_ode t)) := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [hconv_id]
    have hgrid_conv : normN ((1 - θ) • (X j - X_ode (stepClock a j)) +
        θ • (X (j + 1) - X_ode (stepClock a (j + 1)))) ≤ G_exp * A_base := by
      calc
        normN ((1 - θ) • (X j - X_ode (stepClock a j)) +
            θ • (X (j + 1) - X_ode (stepClock a (j + 1))))
            ≤ (1 - θ) * z m + θ * z (m + 1) := by
              refine (hN_add _ _).trans (add_le_add ?_ ?_)
              · rw [hN_smul _ _ (sub_nonneg.mpr hθ1)]
              · rw [hN_smul _ _ hθ0]; dsimp [j, z]; rw [Nat.add_assoc]
        _ ≤ (1 - θ) * (G_exp * A_base) + θ * (G_exp * A_base) :=
              add_le_add (mul_le_mul_of_nonneg_left (hz_bound m hm_lt.le) (sub_nonneg.mpr hθ1))
                (mul_le_mul_of_nonneg_left (hz_bound (m + 1) hm_lt) hθ0)
        _ = G_exp * A_base := by ring
    have hf_cont : Continuous (fun s ↦ averagedDrift π h (x_ode s)) :=
      hLip_avg.continuous.comp (continuous_autonomousFlow hLip_avg _ _)
    have hode_step : ∀ u v : ℝ, stepClock a n₀ ≤ u → u ≤ v → v ≤ stepClock a n₁ →
        v - u ≤ a j → normN (X_ode u - X_ode v) ≤
          √(Fintype.card ι : ℝ) * C_T * √(tailStepSqSum a n₀) := by
      intro u v hu huv hv hv_sub
      dsimp [X_ode]
      rw [← replicateRow_sub, hrep_norm, norm_sub_rev]
      have hx_sub : x_ode v - x_ode u = ∫ s in u..v, averagedDrift π h (x_ode s) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hasDerivAt_autonomousFlow hLip_avg _ _ s)
          (hf_cont.intervalIntegrable _ _)).symm
      rw [hx_sub]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_T) (a := u) (b := v)
        fun s hs ↦ by
          rw [uIoc_of_le huv] at hs
          exact hBode s ⟨hu.trans hs.1.le, hs.2.trans hv⟩
      rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h1
      have ha_le : a j ≤ √(tailStepSqSum a n₀) :=
        step_le_sqrt_tailStepSqSum ha_nn ha.summable_sq (Nat.le_add_right n₀ m)
      have h2 : ‖∫ s in u..v, averagedDrift π h (x_ode s)‖ ≤ C_T * √(tailStepSqSum a n₀) :=
        h1.trans ((mul_le_mul_of_nonneg_left hv_sub hCT_nn).trans
          (mul_le_mul_of_nonneg_left ha_le hCT_nn))
      exact (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hode_conv : normN ((1 - θ) • (X_ode (stepClock a j) - X_ode t) +
        θ • (X_ode (stepClock a (j + 1)) - X_ode t)) ≤
        √(Fintype.card ι : ℝ) * C_T * √(tailStepSqSum a n₀) := by
      have hb1 : normN (X_ode (stepClock a j) - X_ode t) ≤
          √(Fintype.card ι : ℝ) * C_T * √(tailStepSqSum a n₀) :=
        hode_step (stepClock a j) t (stepClock_mono ha_nn (Nat.le_add_right n₀ m)) htm.1 ht.2
          (by have := stepClock_succ a j; linarith [htm.2])
      have hb2 : normN (X_ode (stepClock a (j + 1)) - X_ode t) ≤
          √(Fintype.card ι : ℝ) * C_T * √(tailStepSqSum a n₀) := by
        have hsymm : normN (X_ode (stepClock a (j + 1)) - X_ode t) =
            normN (X_ode t - X_ode (stepClock a (j + 1))) := by
          rw [← neg_sub, hN_neg]
        rw [hsymm]
        exact hode_step t (stepClock a (j + 1)) ht.1 htm.2
          (stepClock_mono ha_nn (by omega : j + 1 ≤ n₁))
          (by have := stepClock_succ a j; linarith [htm.1])
      calc
        normN ((1 - θ) • (X_ode (stepClock a j) - X_ode t) +
            θ • (X_ode (stepClock a (j + 1)) - X_ode t))
            ≤ (1 - θ) * normN (X_ode (stepClock a j) - X_ode t) +
                θ * normN (X_ode (stepClock a (j + 1)) - X_ode t) := by
              refine (hN_add _ _).trans (add_le_add ?_ ?_)
              · rw [hN_smul _ _ (sub_nonneg.mpr hθ1)]
              · rw [hN_smul _ _ hθ0]
        _ ≤ (1 - θ) * (√(Fintype.card ι : ℝ) * C_T * √(tailStepSqSum a n₀)) +
              θ * (√(Fintype.card ι : ℝ) * C_T * √(tailStepSqSum a n₀)) :=
              add_le_add (mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr hθ1))
                (mul_le_mul_of_nonneg_left hb2 hθ0)
        _ = √(Fintype.card ι : ℝ) * C_T * √(tailStepSqSum a n₀) := by ring
    calc
      normN (((1 - θ) • (X j - X_ode (stepClock a j)) +
          θ • (X (j + 1) - X_ode (stepClock a (j + 1)))) +
        ((1 - θ) • (X_ode (stepClock a j) - X_ode t) +
          θ • (X_ode (stepClock a (j + 1)) - X_ode t)))
          ≤ G_exp * A_base + √(Fintype.card ι : ℝ) * C_T * √(tailStepSqSum a n₀) :=
            (hN_add _ _).trans (add_le_add hgrid_conv hode_conv)
      _ ≤ target_rhs := by
            dsimp [A_base, target_rhs, K_step]
            have h1 : √(Fintype.card ι : ℝ) * C_T * √(tailStepSqSum a n₀) ≤
                G_exp * (√(Fintype.card ι : ℝ) * C_T) * √(tailStepSqSum a n₀) := by
              have hcard_nn : 0 ≤ √(Fintype.card ι : ℝ) * C_T * √(tailStepSqSum a n₀) := by
                positivity
              nlinarith [hGexp_ge1]
            linarith

/-- **Repaired Block Tracking Error Bound**: for a primitive stochastic matrix `P` (with canonical
contraction factor `α = gossipContractionFactor hStoch hPrim ∈ (0, 1)`), Robbins–Monro step sizes
`a n > 0`, `L`-Lipschitz local drifts `h i`, and horizon bound
`stepClock a n₁ - stepClock a n₀ ≤ T_max` on `n₀ ≤ n₁`, if along `[stepClock a n₀, stepClock a n₁]`
the reference ODE trajectory `blockODETraj` satisfies
`matHNorm H (distributedDrift h (blockODETraj hStoch hPrim h (X n₀) (stepClock a n₀) t)) ≤ C_T`,
then (with zero a priori bound on the discrete iterates `X j`):
`blockTrackingError ≤ G_exp * (1 + α) * matHNorm H ((1 - stationaryProj) * X n₀) +
G_exp * blockStepCoeff * √(tailStepSqSum a n₀) +
G_exp * sup_{0 ≤ m ≤ n₁ - n₀} matHNorm H (noiseConv P a M n₀ m)`. -/
theorem blockTrackingError_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha : IsRobbinsMonroStepSize a)
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖)
    {X M : ℕ → Matrix ι κ ℝ} (hSA : IsDistributedSA P a h X M)
    {n₀ n₁ : ℕ} (hn₀₁ : n₀ ≤ n₁) {T_max C_T : ℝ}
    (hT : 0 ≤ T_max) (hCT_nn : 0 ≤ C_T)
    (hclock : stepClock a n₁ - stepClock a n₀ ≤ T_max)
    (hCT : ∀ t ∈ Icc (stepClock a n₀) (stepClock a n₁),
      matHNorm (lyapunovH hStoch hPrim)
        (distributedDrift h (blockODETraj hStoch hPrim h (X n₀) (stepClock a n₀) t)) ≤ C_T) :
    blockTrackingError hStoch hPrim a h X n₀ n₁ ≤
      blockGronwallFactor hStoch hPrim L T_max * (1 + gossipContractionFactor hStoch hPrim) *
        matHNorm (lyapunovH hStoch hPrim) ((1 - stationaryProj hStoch hPrim) * X n₀) +
        blockGronwallFactor hStoch hPrim L T_max *
          blockStepCoeff hStoch hPrim L T_max C_T * √(tailStepSqSum a n₀) +
        blockGronwallFactor hStoch hPrim L T_max *
          (Finset.Icc 0 (n₁ - n₀)).sup' ⟨0, by simp⟩
            (fun m ↦ matHNorm (lyapunovH hStoch hPrim) (noiseConv P a M n₀ m)) := by
  have hH := lyapunovH_posDef hStoch hPrim
  have hα_mem := gossipContractionFactor_mem_Ioo hStoch hPrim
  have hα_op := (matHOpNorm_gossipResidual_le_gossipContractionFactor hStoch hPrim).2.2
  have hLip_avg := lipschitzWith_averagedDrift (isProbDist_stationaryDist hStoch hPrim) hL hLip
  have hCstat_nn := matHOpNorm_nonneg (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim)
  have hPlip : ∀ X Y : Matrix ι κ ℝ,
      matHNorm (lyapunovH hStoch hPrim)
        (stationaryProj hStoch hPrim * (distributedDrift h X - distributedDrift h Y)) ≤
      (matHOpNorm (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim) *
        √(lyapunovCondRatio hH.isHermitian) * L) *
        matHNorm (lyapunovH hStoch hPrim) (X - Y) := fun X Y ↦
    (matHNorm_mul_le hH _ _).trans
      ((mul_le_mul_of_nonneg_left
        (matHNorm_distributedDrift_sub_le hStoch hPrim hL hLip X Y) hCstat_nn).trans_eq (by ring))
  have haux := blockTrackingError_le_aux (matHNorm (lyapunovH hStoch hPrim))
    (matHNorm_nonneg _)
    (matHNorm_add_le hH.posSemidef)
    (fun c G hc ↦ by rw [matHNorm_smul hH.posSemidef, abs_of_nonneg hc])
    (fun G ↦ by rw [← neg_one_smul ℝ G, matHNorm_smul hH.posSemidef]; simp)
    (matHNorm_sum_le hH.posSemidef)
    (gossipResidual_mul_stationaryProj hStoch hPrim)
    (gossipResidual_pow_succ hStoch hPrim) hα_mem.1.le hα_mem.2
    (matHNorm_gossipResidual_pow_mul_le hStoch hPrim hα_mem.1.le hα_op)
    (one_le_stationaryAmplification hStoch hPrim)
    (matHNorm_one_sub_stationaryProj_mul_le hStoch hPrim)
    (matHNorm_replicateRow hStoch hPrim)
    (stationaryProj_mul_eq_replicateRow hStoch hPrim)
    (norm_toLp_stationary_vecMul_le_matHNorm hStoch hPrim)
    (stationaryProj_mul_distributedDrift_replicateRow hStoch hPrim h)
    (mul_nonneg (Real.sqrt_nonneg _) hL)
    (mul_nonneg (mul_nonneg hCstat_nn (Real.sqrt_nonneg _)) hL) hL
    (matHNorm_distributedDrift_sub_le hStoch hPrim hL hLip)
    hPlip rfl hLip_avg ha_pos ha hSA hn₀₁ hT hCT_nn hclock hCT
  have hG_eq : Real.exp ((stationaryAmplification hStoch hPrim *
        (√(lyapunovCondRatio hH.isHermitian) * L) +
        matHOpNorm (lyapunovH hStoch hPrim) (stationaryProj hStoch hPrim) *
          √(lyapunovCondRatio hH.isHermitian) * L) * T_max) =
      blockGronwallFactor hStoch hPrim L T_max := by
    rw [blockGronwallFactor_def]; congr 1; ring
  simpa only [blockTrackingError_def, blockODETraj_def, blockStepCoeff_def, hG_eq] using haux

end BlockTrackingBound

end Papers.arxiv_2210_04253
end
