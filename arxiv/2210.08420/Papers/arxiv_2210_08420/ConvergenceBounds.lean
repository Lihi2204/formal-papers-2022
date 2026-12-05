module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, "A convergence time of Grover walk on regular graph
to stationary state", arXiv:2210.08420 (v1, 2022), https://arxiv.org/abs/2210.08420.
Original paper copyright (c) 2022 Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2210_08420.StationaryVariance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence Time Bounds and Degree Monotonicity

This module formalizes Section 3 (`Theorem \ref{thm:main}`) and Section 4 (`Remark 1`) of
Ishikawa, Kubota, and Segawa (`arXiv:2210.08420v1`):
1. The quantum total variance distance `d_t = ‖\mu_t - \mu_\infty‖_{QTV}` (`totalVarDist`) and
   convergence time `t_*(\theta) = \min \{t \in \mathbb{N} \mid d_t < e^{-\theta}\}`
   (`convergenceTime`) for `\theta \ge 0`.
2. **Theorem `\ref{thm:main}`** (`main_theorem` on `TauCeti.SerreGraph` and
   `main_theorem_ofSimpleGraph` on `SimpleGraph`, with sharp ceiling upper bound): for any finite
   connected `\kappa`-regular graph on `N = |V|` vertices (`\kappa \ge 2`) and `\theta \ge 0`,
   `\frac{\log(\kappa N) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}} \le t_*(\theta)
   \le \left\lceil \frac{\log(2 \kappa N) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}}
   \right\rceil`.
3. **Remark 1** (`convergenceLowerBound_strictMono_kappa`, `convergenceUpperReal_strictMono_kappa`):
   strict monotonicity of both convergence-time bounds with respect to the regularity degree
   `\kappa \ge 2`.

## Main declarations

- `Papers.arxiv_2210_08420.totalVarDist`,
  `Papers.arxiv_2210_08420.convergenceTime`: quantum total variance distance `d_t` and
  convergence time `t_*(\theta)`.
- `Papers.arxiv_2210_08420.convergenceLowerBound`,
  `Papers.arxiv_2210_08420.convergenceUpperReal`: lower and upper convergence-time expressions.
- `Papers.arxiv_2210_08420.main_theorem`,
  `Papers.arxiv_2210_08420.main_theorem_ofSimpleGraph`: Theorem `\ref{thm:main}`.
- `Papers.arxiv_2210_08420.convergenceLowerBound_strictMono_kappa`,
  `Papers.arxiv_2210_08420.convergenceUpperReal_strictMono_kappa`: Remark 1 degree monotonicity.
-/

@[expose] public section

namespace Papers.arxiv_2210_08420

section ConvergenceTime

/-- Quantum total variance distance `d_t = ‖\mu_t - \mu_\infty‖_{QTV}` at time step `t`. -/
noncomputable def totalVarDist (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (t : ℕ) : ℝ :=
  quantumTotalVar (relMeasure Γ (internalState Γ t)) (stationaryMeasure Γ)

theorem totalVarDist_def (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (t : ℕ) :
    totalVarDist Γ t =
      quantumTotalVar (relMeasure Γ (internalState Γ t)) (stationaryMeasure Γ) :=
  rfl

/-- Closed-form formula for `d_t` on a `\kappa`-regular graph. -/
theorem totalVarDist_eq (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ) (t : ℕ) :
    totalVarDist Γ t =
      (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t *
        (2 - (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t) * (κ : ℝ) * (Fintype.card Γ.V : ℝ) :=
  quantumTotalVar_internalState Γ hreg t

/-- At `t = 0`, `d_0 = \kappa |V|`. -/
theorem totalVarDist_zero (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ) :
    totalVarDist Γ 0 = (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by
  rw [totalVarDist_eq Γ hreg 0]
  ring

/-- Strict lower bound `\left(\frac{\kappa - 1}{\kappa + 1}\right)^t \kappa |V| < d_t` for
`\kappa \ge 2` and `t \ge 1`. -/
theorem lt_totalVarDist (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected)
    (hκ : 2 ≤ κ) {t : ℕ} (ht : 1 ≤ t) :
    (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t * (κ : ℝ) * (Fintype.card Γ.V : ℝ) <
      totalVarDist Γ t :=
  lt_quantumTotalVar_internalState Γ hreg hconn hκ ht

/-- Universal upper bound `d_t < \left(\frac{\kappa - 1}{\kappa + 1}\right)^t 2 \kappa |V|` for
every `t \in \mathbb{N}` and `\kappa \ge 2`. -/
theorem totalVarDist_lt_all (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected)
    (hκ : 2 ≤ κ) (t : ℕ) :
    totalVarDist Γ t <
      (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t * 2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [totalVarDist_zero Γ hreg]
    have hV_pos : (0 : ℝ) < (Fintype.card Γ.V : ℝ) :=
      Nat.cast_pos.mpr (card_pos_of_connected hconn)
    have hκ_pos : (0 : ℝ) < (κ : ℝ) := by positivity
    simp only [pow_zero, one_mul]
    linarith [mul_pos hκ_pos hV_pos]
  · exact quantumTotalVar_internalState_lt Γ hreg hconn hκ ht

/-- For every `\kappa \ge 1` and `\theta \in \mathbb{R}`, `d_t < e^{-\theta}` holds for some
`t \in \mathbb{N}`. -/
theorem exists_totalVarDist_lt (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected)
    (hκ : 1 ≤ κ) (θ : ℝ) :
    ∃ t : ℕ, totalVarDist Γ t < Real.exp (-θ) := by
  rcases eq_or_lt_of_le hκ with rfl | hκ2
  · refine ⟨1, ?_⟩
    rw [totalVarDist_eq Γ hreg 1]
    simp [Real.exp_pos]
  · have hV_pos : (0 : ℝ) < (Fintype.card Γ.V : ℝ) :=
      Nat.cast_pos.mpr (card_pos_of_connected hconn)
    have h2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ2
    let r : ℝ := ((κ : ℝ) - 1) / ((κ : ℝ) + 1)
    have hr1 : r < 1 := by
      dsimp only [r]
      rw [div_lt_one (by linarith)]
      linarith
    have hC_pos : 0 < 2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by positivity
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos (Real.exp_pos (-θ)) hC_pos) hr1
    refine ⟨t, ?_⟩
    have hbound := totalVarDist_lt_all Γ hreg hconn hκ2 t
    have hmul : r ^ t * (2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ)) < Real.exp (-θ) :=
      (lt_div_iff₀ hC_pos).mp ht
    have hrew : (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t * 2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ) =
        r ^ t * (2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ)) := by
      dsimp only [r]
      ring
    linarith

/-- Convergence time `t_*(\theta) = \min \{t \in \mathbb{N} \mid d_t < e^{-\theta}\}`. -/
noncomputable def convergenceTime (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (θ : ℝ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, totalVarDist Γ t < Real.exp (-θ) then Nat.find h else 0

theorem totalVarDist_convergenceTime_lt (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected)
    (hκ : 1 ≤ κ) (θ : ℝ) :
    totalVarDist Γ (convergenceTime Γ θ) < Real.exp (-θ) := by
  classical
  have hex := exists_totalVarDist_lt Γ hreg hconn hκ θ
  simp only [convergenceTime, hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem convergenceTime_le_of_totalVarDist_lt (Γ : TauCeti.SerreGraph) [Fintype Γ.V]
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] {θ : ℝ} {t : ℕ}
    (ht : totalVarDist Γ t < Real.exp (-θ)) :
    convergenceTime Γ θ ≤ t := by
  classical
  have hex : ∃ n : ℕ, totalVarDist Γ n < Real.exp (-θ) := ⟨t, ht⟩
  simp only [convergenceTime, hex, ↓reduceDIte]
  exact Nat.find_min' hex ht

theorem le_totalVarDist_of_lt_convergenceTime (Γ : TauCeti.SerreGraph) [Fintype Γ.V]
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] {θ : ℝ} {t : ℕ}
    (ht : t < convergenceTime Γ θ) :
    Real.exp (-θ) ≤ totalVarDist Γ t := by
  classical
  by_cases hex : ∃ n : ℕ, totalVarDist Γ n < Real.exp (-θ)
  · simp only [convergenceTime, hex, ↓reduceDIte] at ht
    exact le_of_not_gt (Nat.find_min hex ht)
  · simp only [convergenceTime, hex, ↓reduceDIte] at ht
    omega

/-- For any connected `\kappa`-regular graph (`\kappa \ge 1`) and `\theta \ge 0`, we have
`1 \le t_*(\theta)` because `d_0 = \kappa |V| \ge 1 \ge e^{-\theta}`. -/
theorem one_le_convergenceTime (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected)
    (hκ : 1 ≤ κ) {θ : ℝ} (hθ : 0 ≤ θ) :
    1 ≤ convergenceTime Γ θ := by
  by_contra! hlt
  have hz : convergenceTime Γ θ = 0 := by omega
  have hlt0 := totalVarDist_convergenceTime_lt Γ hreg hconn hκ θ
  rw [hz, totalVarDist_zero Γ hreg] at hlt0
  have hexp : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : (1 : ℝ) ≤ (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by
    have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr hκ
    have hV1 : (1 : ℝ) ≤ (Fintype.card Γ.V : ℝ) :=
      Nat.one_le_cast.mpr (card_pos_of_connected hconn)
    nlinarith
  linarith

/-- For a connected `1`-regular graph (`K_2`) and `\theta \ge 0`, `t_*(\theta) = 1`. -/
theorem convergenceTime_eq_one_of_deg_one (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (hreg : IsRegular Γ 1) (hconn : Γ.Connected)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    convergenceTime Γ θ = 1 := by
  have hge : 1 ≤ convergenceTime Γ θ := one_le_convergenceTime Γ hreg hconn le_rfl hθ
  have hle : convergenceTime Γ θ ≤ 1 := by
    refine convergenceTime_le_of_totalVarDist_lt Γ ?_
    rw [totalVarDist_eq Γ hreg 1]
    simp [Real.exp_pos]
  omega

end ConvergenceTime

section MainTheorem

/-- Logarithm of the contraction factor ratio `\log\frac{\kappa + 1}{\kappa - 1} > 0` for
`\kappa \ge 2`. -/
theorem log_ratio_pos {κ : ℕ} (hκ : 2 ≤ κ) :
    0 < Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ
  refine Real.log_pos ?_
  rw [one_lt_div (by linarith)]
  linarith

/-- Lower-bound expression `\frac{\log(\kappa N) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}}`
appearing in Theorem `\ref{thm:main}`. -/
noncomputable def convergenceLowerBound (κ N : ℕ) (θ : ℝ) : ℝ :=
  (Real.log ((κ : ℝ) * (N : ℝ)) + θ) / Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1))

theorem convergenceLowerBound_def (κ N : ℕ) (θ : ℝ) :
    convergenceLowerBound κ N θ =
      (Real.log ((κ : ℝ) * (N : ℝ)) + θ) / Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1)) :=
  rfl

/-- Upper-bound expression `\frac{\log(2\kappa N) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}}`
inside the ceiling in Theorem `\ref{thm:main}`. -/
noncomputable def convergenceUpperReal (κ N : ℕ) (θ : ℝ) : ℝ :=
  (Real.log (2 * (κ : ℝ) * (N : ℝ)) + θ) / Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1))

theorem convergenceUpperReal_def (κ N : ℕ) (θ : ℝ) :
    convergenceUpperReal κ N θ =
      (Real.log (2 * (κ : ℝ) * (N : ℝ)) + θ) / Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1)) :=
  rfl

theorem convergenceLowerBound_pos {κ N : ℕ} (hκ : 2 ≤ κ) (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < convergenceLowerBound κ N θ := by
  have h2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ
  have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hlog : 0 < Real.log ((κ : ℝ) * (N : ℝ)) := Real.log_pos (by nlinarith)
  exact div_pos (by linarith) (log_ratio_pos hκ)

theorem convergenceUpperReal_pos {κ N : ℕ} (hκ : 2 ≤ κ) (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < convergenceUpperReal κ N θ := by
  have h2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ
  have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hlog : 0 < Real.log (2 * (κ : ℝ) * (N : ℝ)) := Real.log_pos (by nlinarith)
  exact div_pos (by linarith) (log_ratio_pos hκ)

/-- Strict lower bound in **Theorem `\ref{thm:main}`**:
`\frac{\log(\kappa |V|) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}} < t_*(\theta)`. -/
theorem convergenceLowerBound_lt_convergenceTime (Γ : TauCeti.SerreGraph) [Fintype Γ.V]
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ)
    (hconn : Γ.Connected) (hκ : 2 ≤ κ) {θ : ℝ} (hθ : 0 ≤ θ) :
    convergenceLowerBound κ (Fintype.card Γ.V) θ < (convergenceTime Γ θ : ℝ) := by
  have h2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ
  have hV_pos : (0 : ℝ) < (Fintype.card Γ.V : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_connected hconn)
  have ht1 : 1 ≤ convergenceTime Γ θ :=
    one_le_convergenceTime Γ hreg hconn (by omega) hθ
  have hlow := lt_totalVarDist Γ hreg hconn hκ ht1
  have hup := totalVarDist_convergenceTime_lt Γ hreg hconn (by omega) θ
  have hlt : (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ convergenceTime Γ θ *
      ((κ : ℝ) * (Fintype.card Γ.V : ℝ)) < Real.exp (-θ) := by
    linarith
  have hpos_lhs : 0 < (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ convergenceTime Γ θ *
      ((κ : ℝ) * (Fintype.card Γ.V : ℝ)) := by
    have hr : 0 < ((κ : ℝ) - 1) / ((κ : ℝ) + 1) := div_pos (by linarith) (by linarith)
    positivity
  have hlog_lt : Real.log ((((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ convergenceTime Γ θ *
      ((κ : ℝ) * (Fintype.card Γ.V : ℝ))) < -θ :=
    (Real.log_lt_iff_lt_exp hpos_lhs).mpr hlt
  have hr_pos : 0 < ((κ : ℝ) - 1) / ((κ : ℝ) + 1) := div_pos (by linarith) (by linarith)
  have hκV_pos : 0 < (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by positivity
  rw [Real.log_mul (pow_ne_zero _ hr_pos.ne') hκV_pos.ne', Real.log_pow] at hlog_lt
  have hinv : Real.log (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) =
      -Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv] at hlog_lt
  rw [convergenceLowerBound_def, div_lt_iff₀ (log_ratio_pos hκ)]
  linarith

/-- Non-strict lower bound in **Theorem `\ref{thm:main}`**:
`\frac{\log(\kappa |V|) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}} \le t_*(\theta)`. -/
theorem convergenceLowerBound_le_convergenceTime (Γ : TauCeti.SerreGraph) [Fintype Γ.V]
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ)
    (hconn : Γ.Connected) (hκ : 2 ≤ κ) {θ : ℝ} (hθ : 0 ≤ θ) :
    convergenceLowerBound κ (Fintype.card Γ.V) θ ≤ (convergenceTime Γ θ : ℝ) :=
  (convergenceLowerBound_lt_convergenceTime Γ hreg hconn hκ hθ).le

/-- Sharp ceiling upper bound in **Theorem `\ref{thm:main}`**:
`t_*(\theta) \le \left\lceil \frac{\log(2\kappa |V|) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}}
\right\rceil`. -/
theorem convergenceTime_le_ceil (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ)
    (hconn : Γ.Connected) (hκ : 2 ≤ κ) (θ : ℝ) :
    convergenceTime Γ θ ≤ Nat.ceil (convergenceUpperReal κ (Fintype.card Γ.V) θ) := by
  have h2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ
  have hV_pos : (0 : ℝ) < (Fintype.card Γ.V : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_connected hconn)
  set t : ℕ := Nat.ceil (convergenceUpperReal κ (Fintype.card Γ.V) θ)
  have ht_ge : convergenceUpperReal κ (Fintype.card Γ.V) θ ≤ (t : ℝ) := Nat.le_ceil _
  have hden_pos : 0 < Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1)) := log_ratio_pos hκ
  have hmul : Real.log (2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ)) + θ ≤
      (t : ℝ) * Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1)) :=
    (div_le_iff₀ hden_pos).mp ht_ge
  have hinv : Real.log (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) =
      -Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1)) := by
    rw [← Real.log_inv, inv_div]
  have hr_pos : 0 < ((κ : ℝ) - 1) / ((κ : ℝ) + 1) := div_pos (by linarith) (by linarith)
  have h2κV_pos : 0 < 2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by positivity
  have hlog_le : Real.log ((((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t *
      (2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ))) ≤ -θ := by
    rw [Real.log_mul (pow_ne_zero _ hr_pos.ne') h2κV_pos.ne', Real.log_pow, hinv]
    linarith
  have hexp_le : (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t *
      (2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ)) ≤ Real.exp (-θ) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog_le
  have hdt : totalVarDist Γ t < Real.exp (-θ) := by
    have hstrict := totalVarDist_lt_all Γ hreg hconn hκ t
    have hrew : (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t * 2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ) =
        (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t * (2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ)) := by
      ring
    linarith
  exact convergenceTime_le_of_totalVarDist_lt Γ hdt

/-- Strict `+ 1` real upper bound in **Theorem `\ref{thm:main}`**:
`t_*(\theta) < \frac{\log(2\kappa |V|) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}} + 1` for
`\theta \ge 0`. -/
theorem convergenceTime_lt_add_one (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ)
    (hconn : Γ.Connected) (hκ : 2 ≤ κ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (convergenceTime Γ θ : ℝ) < convergenceUpperReal κ (Fintype.card Γ.V) θ + 1 := by
  have hceil : (convergenceTime Γ θ : ℝ) ≤
      (Nat.ceil (convergenceUpperReal κ (Fintype.card Γ.V) θ) : ℝ) :=
    Nat.cast_le.mpr (convergenceTime_le_ceil Γ hreg hconn hκ θ)
  have hpos := convergenceUpperReal_pos hκ (card_pos_of_connected hconn) hθ
  linarith [Nat.ceil_lt_add_one hpos.le]

/-- **Theorem `\ref{thm:main}`** (complete two-sided estimate): for any finite connected
`\kappa`-regular symmetric digraph `Γ` (`\kappa \ge 2`) and any `\theta \ge 0`,
`\frac{\log(\kappa |V|) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}} \le t_*(\theta)
\le \left\lceil \frac{\log(2\kappa |V|) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}}
\right\rceil`. -/
theorem main_theorem (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ)
    (hconn : Γ.Connected) (hκ : 2 ≤ κ) {θ : ℝ} (hθ : 0 ≤ θ) :
    convergenceLowerBound κ (Fintype.card Γ.V) θ ≤ (convergenceTime Γ θ : ℝ) ∧
      convergenceTime Γ θ ≤ Nat.ceil (convergenceUpperReal κ (Fintype.card Γ.V) θ) :=
  ⟨convergenceLowerBound_le_convergenceTime Γ hreg hconn hκ hθ,
    convergenceTime_le_ceil Γ hreg hconn hκ θ⟩

/-- Version of **Theorem `\ref{thm:main}`** directly on a connected `\kappa`-regular `SimpleGraph`
`H` (`\kappa \ge 2`). -/
theorem main_theorem_ofSimpleGraph {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Fintype H.Dart] [DecidableEq H.Dart]
    {κ : ℕ} (hreg : H.IsRegularOfDegree κ) (hconn : H.Connected) (hκ : 2 ≤ κ)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    convergenceLowerBound κ (Fintype.card W) θ ≤
        (convergenceTime H.toSerreGraph θ : ℝ) ∧
      convergenceTime H.toSerreGraph θ ≤
        Nat.ceil (convergenceUpperReal κ (Fintype.card W) θ) := by
  have hreg' : IsRegular H.toSerreGraph κ := (isRegular_toSerreGraph_iff H κ).mpr hreg
  have hconn' : H.toSerreGraph.Connected := (connected_toSerreGraph_iff H).mpr hconn
  exact main_theorem H.toSerreGraph hreg' hconn' hκ hθ

end MainTheorem

section RemarkMonotonicity

/-- Denominator `\log\frac{\kappa + 1}{\kappa - 1}` is strictly decreasing on `\kappa \ge 2`
(`Remark 1`, line 408). -/
theorem log_ratio_strictAnti {κ₁ κ₂ : ℕ} (hκ₁ : 2 ≤ κ₁) (hlt : κ₁ < κ₂) :
    Real.log (((κ₂ : ℝ) + 1) / ((κ₂ : ℝ) - 1)) <
      Real.log (((κ₁ : ℝ) + 1) / ((κ₁ : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ (κ₁ : ℝ) := Nat.ofNat_le_cast.mpr hκ₁
  have hlt_r : (κ₁ : ℝ) < (κ₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hpos2 : 0 < ((κ₂ : ℝ) + 1) / ((κ₂ : ℝ) - 1) := div_pos (by linarith) (by linarith)
  refine Real.log_lt_log hpos2 ?_
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Remark 1** (`main.tex` line 408): for fixed `N \ge 1` and `\theta \ge 0`, the convergence
lower bound `\frac{\log(\kappa N) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}}` is strictly
increasing with respect to `\kappa \ge 2` (so higher regularity degree yields slower convergence
bounds). -/
theorem convergenceLowerBound_strictMono_kappa {κ₁ κ₂ N : ℕ}
    (hκ₁ : 2 ≤ κ₁) (hlt : κ₁ < κ₂) (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ) :
    convergenceLowerBound κ₁ N θ < convergenceLowerBound κ₂ N θ := by
  have h2 : (2 : ℝ) ≤ (κ₁ : ℝ) := Nat.ofNat_le_cast.mpr hκ₁
  have hlt_r : (κ₁ : ℝ) < (κ₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hnum_lt : Real.log ((κ₁ : ℝ) * (N : ℝ)) + θ <
      Real.log ((κ₂ : ℝ) * (N : ℝ)) + θ := by
    have hlog : Real.log ((κ₁ : ℝ) * (N : ℝ)) < Real.log ((κ₂ : ℝ) * (N : ℝ)) :=
      Real.log_lt_log (by positivity) (by nlinarith)
    linarith
  have hnum_pos : 0 < Real.log ((κ₁ : ℝ) * (N : ℝ)) + θ := by
    have hlog : 0 < Real.log ((κ₁ : ℝ) * (N : ℝ)) := Real.log_pos (by nlinarith)
    linarith
  have hden_lt := log_ratio_strictAnti hκ₁ hlt
  have hden2_pos := log_ratio_pos (by omega : 2 ≤ κ₂)
  rw [convergenceLowerBound_def, convergenceLowerBound_def]
  calc (Real.log ((κ₁ : ℝ) * (N : ℝ)) + θ) / Real.log (((κ₁ : ℝ) + 1) / ((κ₁ : ℝ) - 1))
      < (Real.log ((κ₁ : ℝ) * (N : ℝ)) + θ) / Real.log (((κ₂ : ℝ) + 1) / ((κ₂ : ℝ) - 1)) :=
        div_lt_div_of_pos_left hnum_pos hden2_pos hden_lt
    _ < (Real.log ((κ₂ : ℝ) * (N : ℝ)) + θ) / Real.log (((κ₂ : ℝ) + 1) / ((κ₂ : ℝ) - 1)) :=
        div_lt_div_of_pos_right hnum_lt hden2_pos

/-- **Remark 1** (`main.tex` line 408): the convergence upper bound expression
`\frac{\log(2\kappa N) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}}` is also strictly
increasing with respect to `\kappa \ge 2`. -/
theorem convergenceUpperReal_strictMono_kappa {κ₁ κ₂ N : ℕ}
    (hκ₁ : 2 ≤ κ₁) (hlt : κ₁ < κ₂) (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ) :
    convergenceUpperReal κ₁ N θ < convergenceUpperReal κ₂ N θ := by
  have h2 : (2 : ℝ) ≤ (κ₁ : ℝ) := Nat.ofNat_le_cast.mpr hκ₁
  have hlt_r : (κ₁ : ℝ) < (κ₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hnum_lt : Real.log (2 * (κ₁ : ℝ) * (N : ℝ)) + θ <
      Real.log (2 * (κ₂ : ℝ) * (N : ℝ)) + θ := by
    have hlog : Real.log (2 * (κ₁ : ℝ) * (N : ℝ)) < Real.log (2 * (κ₂ : ℝ) * (N : ℝ)) :=
      Real.log_lt_log (by positivity) (by nlinarith)
    linarith
  have hnum_pos : 0 < Real.log (2 * (κ₁ : ℝ) * (N : ℝ)) + θ := by
    have hlog : 0 < Real.log (2 * (κ₁ : ℝ) * (N : ℝ)) := Real.log_pos (by nlinarith)
    linarith
  have hden_lt := log_ratio_strictAnti hκ₁ hlt
  have hden2_pos := log_ratio_pos (by omega : 2 ≤ κ₂)
  rw [convergenceUpperReal_def, convergenceUpperReal_def]
  calc (Real.log (2 * (κ₁ : ℝ) * (N : ℝ)) + θ) / Real.log (((κ₁ : ℝ) + 1) / ((κ₁ : ℝ) - 1))
      < (Real.log (2 * (κ₁ : ℝ) * (N : ℝ)) + θ) / Real.log (((κ₂ : ℝ) + 1) / ((κ₂ : ℝ) - 1)) :=
        div_lt_div_of_pos_left hnum_pos hden2_pos hden_lt
    _ < (Real.log (2 * (κ₂ : ℝ) * (N : ℝ)) + θ) / Real.log (((κ₂ : ℝ) + 1) / ((κ₂ : ℝ) - 1)) :=
        div_lt_div_of_pos_right hnum_lt hden2_pos

end RemarkMonotonicity

end Papers.arxiv_2210_08420
