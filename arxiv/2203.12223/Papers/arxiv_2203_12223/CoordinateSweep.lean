module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinsong Hu, Xiaoqiang Shi, Youjia Chen,
   Tiesong Zhao, Feng Shu, "Hybrid Relay-Reflecting Intelligent Surface-Aided Covert
   Communications", arXiv:2203.12223 (v2), https://arxiv.org/abs/2203.12223, DOI:
   https://doi.org/10.1051/sands/2023015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12223.AlternatingOptimization
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Coordinate Sweep, Alternating Optimization Round, and Problem-Formulation Notes

This file formalizes the multi-coordinate sequential sweep over HR-RIS elements (Section III-C2,
Problem `(P2)`/`(P3)`), one combined outer alternating-optimization round updating $(\beta, \mu,
P_a)$ under both covertness and the active relay power budget, and four formal counterexamples for
statement discrepancies in Problems `(P1)`–`(P3)` and Section III-D (line 390) of Jinsong Hu,
Xiaoqiang Shi, Youjia Chen, Tiesong Zhao, and Feng Shu, *"Hybrid Relay-Reflecting Intelligent
Surface-Aided Covert Communications"*, arXiv:2203.12223 (v2), under standard Lean axioms.

## Main declarations

* `updateBlockAt`, `coordinateSweepList`, and `coordinateSweep`: sequential coordinatewise
  update of $(\beta, \mu)$ across HR-RIS indices using `optimalThetaCoeff` and
  `optimalPhaseNormalized`.
* `covertRateUpperBound_le_updateBlockAt`, `covertRateUpperBound_le_coordinateSweepList`, and
  `covertRateUpperBound_le_coordinateSweep`: unconditional preservation of `HasUnitPassiveModulus`,
  phase normalization in $[0, 2\pi)$, and the relay power budget $P_r \le P_r^{\mathrm{max}}$,
  together with monotonicity of the upper bound $f_0(\mathbf{\Theta}, P_a)$ across the full sweep.
* `isFeasibleP1WithRelayBudget_optimalTransmitPower_uncond`, `aoRound`, and `aoRound_feasible`:
  one full alternating-optimization round pairing a coordinate sweep over $(\beta, \mu)$ with the
  exact budget-constrained transmit power update `optimalTransmitPowerWithRelayBudget`, preserving
  `IsFeasibleP1WithRelayBudget` and phase normalization unconditionally.
* `errata_p1_p2_omits_relay_budget` and `errata_p1_p2_omits_relay_budget_disproof`: counterexample
  and negated-universal refutation showing that Problem `(P1)` (Eq. (11)) and Problem `(P2)`
  (Eq. (13)) omit line 157's $P_r \le P_r^{\mathrm{max}}$ constraint under all Section II
  standing hypotheses ($L \in \mathbb{N}_+$, $\sigma_b^2 = \sigma_w^2$, $[0, 2\pi)$ phases,
  nonzero channels, $P_a > 0$, positive Willie signal determinant), allowing unbounded relay
  power and unbounded `(P2)` surrogate rate $f_0$ inside `IsFeasibleP1`.
* `errata_line390_Pa_affects_theta_counterexample` and `errata_line390_Pa_affects_theta_disproof`:
  multi-antenna witness and negated-universal refutation of line 390's claim that $P_a$ does not
  affect $\mathbf{\Theta}$ under all Section II/III/IV standing hypotheses ($L = 100 \in
  \mathbb{N}$, $\epsilon = 1/100$, $\sigma_b^2 = \sigma_w^2$, $[0, 2\pi)$ phases, nonzero
  channels, positive Willie signal determinant, and joint feasibility
  `IsFeasibleP1WithRelayBudget` at both $P_{a,1} < P_{a,2}$: both active amplitude and passive
  optimal phase strictly depend on $P_a$).
* `errata_line390_not_global_optimal_counterexample` and
  `errata_line390_not_global_optimal_disproof`: multi-channel witness and negated-universal
  refutation of line 390's claim that optimizing $P_a$ for fixed $\mathbf{\Theta}$ yields the
  global optimum, even under all Section II/III/IV standing hypotheses ($L = 100 \in \mathbb{N}$,
  $\epsilon = 1/100$, $\sigma_b^2 = \sigma_w^2$, $[0, 2\pi)$ phases,
  $0 < P_a^* < P_a^{\mathrm{max}}$, positive Willie signal determinant) and exact fixed-point
  stationarity of both `coordinateSweep` and `aoRound`.
* `errata_p3_omits_covertness_constraint` and `errata_p3_omits_covertness_constraint_disproof`:
  counterexample and negated-universal refutation showing that Problem `(P3)` omits the
  covertness constraint $\mathcal{D}_{01} \le 2\epsilon^2$ under all Section II standing
  hypotheses and arbitrary modulus parameter $w \in \mathbb{C}$, so an optimal `(P3)` coordinate
  update from a feasible `(P1)` point can violate covertness.

## Source correspondence

* Section III-C2, lines 345–372, Algorithm / coordinate updates: `updateBlockAt`,
  `coordinateSweepList`, `coordinateSweep`, `covertRateUpperBound_le_updateBlockAt`,
  `covertRateUpperBound_le_coordinateSweep`.
* Sections III-C2 & III-D, outer alternation: `aoRound`, `aoRound_feasible`.

## Formalization notes

* Section II-D, Eq. (11) (lines 201–208) and Section III-A, Eq. (13) omit line 157's active relay
  power budget $P_r \le P_r^{\mathrm{max}}$, rendering `relayTransmitPower` and $f_0$ unbounded on
  `IsFeasibleP1` (`errata_p1_p2_omits_relay_budget`, `errata_p1_p2_omits_relay_budget_disproof`).
* Section III-C1, Eqs. (18)–(20) drop the covertness constraint $\mathcal{D}_{01} \le
  2\epsilon^2$, so solving `(P3)` from a feasible configuration can break covertness for every
  $w \in \mathbb{C}$ (`errata_p3_omits_covertness_constraint`,
  `errata_p3_omits_covertness_constraint_disproof`).
* Section III-D, line 390 falsely asserts that $P_a$ does not affect $\mathbf{\Theta}$ and that
  $P_a^*$ for a given $\mathbf{\Theta}$ is the global optimal solution, even under all Section
  II/III/IV standing hypotheses, joint feasibility, and exact `coordinateSweep`/`aoRound`
  stationarity (`errata_line390_Pa_affects_theta_disproof`,
  `errata_line390_not_global_optimal_disproof`,
  `errata_line390_Pa_affects_theta_counterexample`,
  `errata_line390_not_global_optimal_counterexample`).
-/

public section

namespace Papers.arxiv_2203_12223

open Matrix Complex
open scoped Matrix ComplexOrder

variable {N N_a N_b N_w : ℕ}

/-! ### Sequential Coordinate Sweep over HR-RIS Elements -/

/-- Single-coordinate `(P2)`/`(P3)` block update of `(β, μ)` at index `n : Fin N` using
`optimalThetaCoeff` and the $[0, 2\pi)$-normalized phase `optimalPhaseNormalized`. -/
@[expose] noncomputable def updateBlockAt (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ) (n : Fin N)
    (state : (Fin N → ℂ) × (Fin N → ℝ)) : (Fin N → ℂ) × (Fin N → ℝ) :=
  let β := state.1
  let μ := state.2
  let ρ := transmitSNR P_a σ_b_sq
  let θ := thetaCoeff Q β μ
  let A_n := matrixA Q ρ H_rb H_ar H_ab θ n
  let B_n := matrixB Q ρ H_rb H_ar n
  let E_n := matrixE A_n B_n w
  let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
  let z_opt := optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam
  (if n ∈ Q then Function.update β n z_opt else β,
    Function.update μ n (optimalPhaseNormalized lam))

theorem updateBlockAt_def (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ) (n : Fin N)
    (state : (Fin N → ℂ) × (Fin N → ℝ)) :
    updateBlockAt Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w n state =
      (let β := state.1; let μ := state.2
      let ρ := transmitSNR P_a σ_b_sq; let θ := thetaCoeff Q β μ
      let A_n := matrixA Q ρ H_rb H_ar H_ab θ n; let B_n := matrixB Q ρ H_rb H_ar n
      let E_n := matrixE A_n B_n w
      let lam := eigenLambda E_n (bobVec H_rb n) (matrixCVec ρ H_rb H_ar H_ab θ n)
      let z_opt := optimalThetaCoeff Q P_a σ_b_sq P_r_max H_rb β n lam
      (if n ∈ Q then Function.update β n z_opt else β,
        Function.update μ n (optimalPhaseNormalized lam))) := rfl

/-- `updateBlockAt` preserves passive unit-modulus constraints, $[0, 2\pi)$ phase normalization,
and the active relay power budget, while monotonically increasing `covertRateUpperBound`. -/
theorem covertRateUpperBound_le_updateBlockAt (Q : Finset (Fin N)) {P_a σ_b_sq P_r_max : ℝ}
    (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (w : ℂ) (n : Fin N) {state : (Fin N → ℂ) × (Fin N → ℝ)}
    (hβ : HasUnitPassiveModulus Q state.1)
    (hPr : relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q state.1 state.2) ≤ P_r_max) :
    let s' := updateBlockAt Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w n state
    HasUnitPassiveModulus Q s'.1 ∧
      (∀ i, state.2 i ∈ Set.Ico 0 (2 * Real.pi) → s'.2 i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q s'.1 s'.2) ≤ P_r_max ∧
      covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q state.1 state.2)
          (psiMatrix Q state.1 state.2) H_ar H_ab ≤
        covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q s'.1 s'.2)
          (psiMatrix Q s'.1 s'.2) H_ar H_ab := by
  rcases covertRateUpperBound_update_le_optimalThetaCoeff_of_relayBudget Q hPa hσ H_rb H_ar H_ab
    hβ state.2 n hPr w with ⟨hβ', hμ', hPr', _, hrate⟩
  exact ⟨hβ', hμ', hPr', hrate⟩

/-- Sequential coordinate sweep over an arbitrary list `xs : List (Fin N)` of HR-RIS indices. -/
@[expose] noncomputable def coordinateSweepList (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ) (xs : List (Fin N))
    (state : (Fin N → ℂ) × (Fin N → ℝ)) : (Fin N → ℂ) × (Fin N → ℝ) :=
  xs.foldl (fun s n ↦ updateBlockAt Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w n s) state

theorem coordinateSweepList_def (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ) (xs : List (Fin N))
    (state : (Fin N → ℂ) × (Fin N → ℝ)) :
    coordinateSweepList Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w xs state =
      xs.foldl (fun s n ↦ updateBlockAt Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w n s) state := rfl

@[simp] theorem coordinateSweepList_nil (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ) (state : (Fin N → ℂ) × (Fin N → ℝ)) :
    coordinateSweepList Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w [] state = state := rfl

@[simp] theorem coordinateSweepList_cons (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ) (n : Fin N) (xs : List (Fin N))
    (state : (Fin N → ℂ) × (Fin N → ℝ)) :
    coordinateSweepList Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w (n :: xs) state =
      coordinateSweepList Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w xs
        (updateBlockAt Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w n state) := rfl

/-- Full sequential coordinate sweep across all HR-RIS elements $0, \dots, N-1$. -/
@[expose] noncomputable def coordinateSweep (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ)
    (state : (Fin N → ℂ) × (Fin N → ℝ)) : (Fin N → ℂ) × (Fin N → ℝ) :=
  coordinateSweepList Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w (List.finRange N) state

theorem coordinateSweep_def (Q : Finset (Fin N)) (P_a σ_b_sq P_r_max : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ) (state : (Fin N → ℂ) × (Fin N → ℝ)) :
    coordinateSweep Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w state =
      coordinateSweepList Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w (List.finRange N) state := rfl

/-- Any list sweep `coordinateSweepList` preserves `HasUnitPassiveModulus`, phase membership in
$[0, 2\pi)$, and the active relay power budget $P_r \le P_r^{\mathrm{max}}$. -/
theorem coordinateSweepList_feasible (Q : Finset (Fin N)) {P_a σ_b_sq P_r_max : ℝ}
    (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ)
    (xs : List (Fin N)) {state : (Fin N → ℂ) × (Fin N → ℝ)}
    (hβ : HasUnitPassiveModulus Q state.1)
    (hPr : relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q state.1 state.2) ≤ P_r_max) :
    let s' := coordinateSweepList Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w xs state
    HasUnitPassiveModulus Q s'.1 ∧
      (∀ i, state.2 i ∈ Set.Ico 0 (2 * Real.pi) → s'.2 i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q s'.1 s'.2) ≤ P_r_max := by
  induction xs generalizing state with
  | nil => exact ⟨hβ, fun _ hi ↦ hi, hPr⟩
  | cons n rest ih =>
      obtain ⟨hβ₁, hμ₁, hPr₁, _⟩ :=
        covertRateUpperBound_le_updateBlockAt Q hPa hσ H_rb H_ar H_ab w n hβ hPr
      obtain ⟨hβ₂, hμ₂, hPr₂⟩ := ih hβ₁ hPr₁
      exact ⟨hβ₂, fun i hi ↦ hμ₂ i (hμ₁ i hi), hPr₂⟩

/-- Any list sweep `coordinateSweepList` monotonically increases the upper bound
$f_0(\mathbf{\Theta}, P_a)$. -/
theorem covertRateUpperBound_le_coordinateSweepList (Q : Finset (Fin N))
    {P_a σ_b_sq P_r_max : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ) (xs : List (Fin N))
    {state : (Fin N → ℂ) × (Fin N → ℝ)} (hβ : HasUnitPassiveModulus Q state.1)
    (hPr : relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q state.1 state.2) ≤ P_r_max) :
    let s' := coordinateSweepList Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w xs state
    covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q state.1 state.2)
        (psiMatrix Q state.1 state.2) H_ar H_ab ≤
      covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q s'.1 s'.2)
        (psiMatrix Q s'.1 s'.2) H_ar H_ab := by
  induction xs generalizing state with
  | nil => exact le_rfl
  | cons n rest ih =>
      obtain ⟨hβ₁, _, hPr₁, hrate₁⟩ :=
        covertRateUpperBound_le_updateBlockAt Q hPa hσ H_rb H_ar H_ab w n hβ hPr
      exact hrate₁.trans (ih hβ₁ hPr₁)

/-- Full sequential coordinate sweep across `List.finRange N` preserves `HasUnitPassiveModulus`,
$[0, 2\pi)$ phase normalization, and $P_r \le P_r^{\mathrm{max}}$, and increases
$f_0(\mathbf{\Theta}, P_a)$ monotonically. -/
theorem covertRateUpperBound_le_coordinateSweep (Q : Finset (Fin N))
    {P_a σ_b_sq P_r_max : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (w : ℂ) {state : (Fin N → ℂ) × (Fin N → ℝ)}
    (hβ : HasUnitPassiveModulus Q state.1)
    (hPr : relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q state.1 state.2) ≤ P_r_max) :
    let s' := coordinateSweep Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w state
    HasUnitPassiveModulus Q s'.1 ∧
      (∀ i, state.2 i ∈ Set.Ico 0 (2 * Real.pi) → s'.2 i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q s'.1 s'.2) ≤ P_r_max ∧
      covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q state.1 state.2)
          (psiMatrix Q state.1 state.2) H_ar H_ab ≤
        covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q s'.1 s'.2)
          (psiMatrix Q s'.1 s'.2) H_ar H_ab := by
  obtain ⟨hβ', hμ', hPr'⟩ :=
    coordinateSweepList_feasible Q hPa hσ H_rb H_ar H_ab w (List.finRange N) hβ hPr
  exact ⟨hβ', hμ', hPr',
    covertRateUpperBound_le_coordinateSweepList Q hPa hσ H_rb H_ar H_ab w (List.finRange N)
      hβ hPr⟩

/-! ### Outer Alternating Optimization Round (`aoRound`) -/

/-- Unconditional feasibility of `optimalTransmitPowerWithRelayBudget` under `HasUnitPassiveModulus`
and idle relay noise within budget $\sigma_b^2 \sum_{n \in \mathbb{Q}} |\beta_n|^2 \le
P_r^{\mathrm{max}}$, including the degenerate singular-channel regime $|\mathbf{U}_w| = 0$ where
`covertPowerThreshold = 0`. -/
theorem isFeasibleP1WithRelayBudget_optimalTransmitPower_uncond (Q : Finset (Fin N)) (ε : ℝ)
    {P_a_max P_r_max L σ_b_sq σ_w_sq : ℝ} (hPmax : 0 ≤ P_a_max) (hL : 0 < L) (hσw : 0 < σ_w_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    {β : Fin N → ℂ} (hβ : HasUnitPassiveModulus Q β)
    (hidle : σ_b_sq * ∑ n ∈ Q, ‖β n‖ ^ 2 ≤ P_r_max) (μ : Fin N → ℝ) :
    IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw β μ
      (optimalTransmitPowerWithRelayBudget Q P_a_max P_r_max L ε σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β μ) := by
  by_cases hU : 0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re
  · exact isFeasibleP1WithRelayBudget_optimalTransmitPower Q ε hPmax hL hσw H_rb H_rw H_ar H_aw
      hβ hidle μ hU
  · have hcov0 : covertPowerThreshold L ε σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ)
        H_ar H_aw = 0 := by
      rw [covertPowerThreshold_def]
      split_ifs with h
      · exact absurd h.2.2 hU
      · rfl
    have hrmax_nonneg : 0 ≤ relayPowerMaxTransmitPower Q P_a_max P_r_max σ_b_sq H_rb β := by
      rw [relayPowerMaxTransmitPower_def]
      split_ifs with hg
      · exact le_min hPmax (div_nonneg (sub_nonneg.mpr hidle) hg.le)
      · exact hPmax
    have hopt0 : optimalTransmitPowerWithRelayBudget Q P_a_max P_r_max L ε σ_b_sq σ_w_sq H_rb H_rw
        H_ar H_aw β μ = 0 := by
      rw [optimalTransmitPowerWithRelayBudget_def, hcov0, min_eq_left hrmax_nonneg]
    rw [hopt0, isFeasibleP1WithRelayBudget_iff]
    refine ⟨isFeasibleP1_zero_power Q ε hPmax L σ_w_sq H_rw H_ar H_aw hβ μ, ?_⟩
    rw [relayTransmitPower_psiMatrix_eq_linear, zero_mul, zero_add]
    exact hidle

/-- One full alternating-optimization round on `(β, μ, P_a)`: executes a sequential coordinate
sweep over all $N$ HR-RIS elements at fixed $P_a$ and then updates Alice's transmit power to the
budget-constrained optimum `optimalTransmitPowerWithRelayBudget`. -/
@[expose] noncomputable def aoRound (Q : Finset (Fin N)) (P_a_max P_r_max L ε σ_b_sq σ_w_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (w : ℂ)
    (state : (Fin N → ℂ) × (Fin N → ℝ) × ℝ) : (Fin N → ℂ) × (Fin N → ℝ) × ℝ :=
  let sweep := coordinateSweep Q state.2.2 σ_b_sq P_r_max H_rb H_ar H_ab w (state.1, state.2.1)
  let P_a' := optimalTransmitPowerWithRelayBudget Q P_a_max P_r_max L ε σ_b_sq σ_w_sq
    H_rb H_rw H_ar H_aw sweep.1 sweep.2
  (sweep.1, sweep.2, P_a')

theorem aoRound_def (Q : Finset (Fin N)) (P_a_max P_r_max L ε σ_b_sq σ_w_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (w : ℂ)
    (state : (Fin N → ℂ) × (Fin N → ℝ) × ℝ) :
    aoRound Q P_a_max P_r_max L ε σ_b_sq σ_w_sq H_rb H_rw H_ar H_ab H_aw w state =
      (let sweep := coordinateSweep Q state.2.2 σ_b_sq P_r_max H_rb H_ar H_ab w (state.1, state.2.1)
      let P_a' := optimalTransmitPowerWithRelayBudget Q P_a_max P_r_max L ε σ_b_sq σ_w_sq
        H_rb H_rw H_ar H_aw sweep.1 sweep.2
      (sweep.1, sweep.2, P_a')) := rfl

/-- `aoRound` preserves `HasUnitPassiveModulus`, $[0, 2\pi)$ phase normalization, and full
combined feasibility `IsFeasibleP1WithRelayBudget` unconditionally, while monotonically increasing
$f_0$ across the inner coordinate sweep at fixed input power `state.2.2`. -/
theorem aoRound_feasible (Q : Finset (Fin N)) {P_a_max P_r_max L ε σ_b_sq σ_w_sq : ℝ}
    (hPmax : 0 ≤ P_a_max) (hL : 0 < L) (hσb : 0 < σ_b_sq) (hσw : 0 < σ_w_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (w : ℂ) {state : (Fin N → ℂ) × (Fin N → ℝ) × ℝ}
    (hPa0 : 0 ≤ state.2.2) (hβ : HasUnitPassiveModulus Q state.1)
    (hPr : relayTransmitPower state.2.2 σ_b_sq H_rb (psiMatrix Q state.1 state.2.1) ≤ P_r_max) :
    let next := aoRound Q P_a_max P_r_max L ε σ_b_sq σ_w_sq H_rb H_rw H_ar H_ab H_aw w state
    IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        next.1 next.2.1 next.2.2 ∧
      (∀ i, state.2.1 i ∈ Set.Ico 0 (2 * Real.pi) → next.2.1 i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      covertRateUpperBound state.2.2 σ_b_sq H_rb (thetaMatrix Q state.1 state.2.1)
          (psiMatrix Q state.1 state.2.1) H_ar H_ab ≤
        covertRateUpperBound state.2.2 σ_b_sq H_rb (thetaMatrix Q next.1 next.2.1)
          (psiMatrix Q next.1 next.2.1) H_ar H_ab := by
  let sweep := coordinateSweep Q state.2.2 σ_b_sq P_r_max H_rb H_ar H_ab w (state.1, state.2.1)
  obtain ⟨hβ', hμ', hPr', hrate⟩ :=
    covertRateUpperBound_le_coordinateSweep Q hPa0 hσb H_rb H_ar H_ab w
      (state := (state.1, state.2.1)) hβ hPr
  have hgain_nonneg : 0 ≤ state.2.2 * ∑ n ∈ Q, ‖sweep.1 n‖ ^ 2 * bobVecNormSq H_rb n :=
    mul_nonneg hPa0 (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (sq_nonneg _) (bobVecNormSq_nonneg H_rb n))
  have hidle : σ_b_sq * ∑ n ∈ Q, ‖sweep.1 n‖ ^ 2 ≤ P_r_max := by
    rw [relayTransmitPower_psiMatrix_eq_linear] at hPr'
    linarith
  have hfeas := isFeasibleP1WithRelayBudget_optimalTransmitPower_uncond Q ε hPmax hL hσw
    H_rb H_rw H_ar H_aw hβ' hidle sweep.2
  exact ⟨hfeas, hμ', hrate⟩

/-! ### Formalization Note Counterexamples for `(P1)`, `(P2)`, `(P3)`, and Line 390 -/

private theorem nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
      have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        _ ≤ (2 : ℝ) ^ k + (2 : ℝ) ^ k := add_le_add ih hk1
        _ = (2 : ℝ) ^ (k + 1) := by ring

private theorem klDivergenceD01_one_two_lt_half : klDivergenceD01 1 2 < (1 / 2 : ℝ) := by
  rw [klDivergenceD01_def, one_mul]
  have hexp1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp6 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6) := by linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
  have h3_lt : (3 : ℝ) < Real.exp (7 / 6) := by
    calc (3 : ℝ) < (2718 / 1000 : ℝ) * (7 / 6) := by norm_num
      _ < Real.exp 1 * Real.exp (1 / 6) := by nlinarith
      _ = Real.exp (7 / 6) := by rw [← Real.exp_add]; norm_num
  have hlog3 : Real.log 3 < 7 / 6 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h3_lt
  linarith

/-- Counterexample showing that literal Problem $\mathrm{(P1)}$ (Eq. (11)) and Problem
$\mathrm{(P2)}$ (Eq. (13)) omit the active relay power budget $P_r \le P_r^{\mathrm{max}}$ from
line 157: under all Section II standing hypotheses ($L \in \mathbb{N}_+$, $\sigma_b^2 =
\sigma_w^2$, normalized $[0, 2\pi)$ phases, all five channels nonzero, $P_a > 0$, positive
Willie signal determinant), keeping $P_a = 1 \le P_a^{\mathrm{max}}$ fixed while taking
arbitrarily large active relay gain $|\beta_0| = 2^n$ remains feasible in `IsFeasibleP1` while
making both `relayTransmitPower` and the Problem $\mathrm{(P2)}$ surrogate objective
`covertRateUpperBound` exceed any finite bound $M$ and strictly violate
`IsFeasibleP1WithRelayBudget`. -/
theorem errata_p1_p2_omits_relay_budget :
    ∃ (Q : Finset (Fin 1)) (ε P_a_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
      (H_rb H_rw H_ar H_ab H_aw : Matrix (Fin 1) (Fin 1) ℂ),
      activeCount Q = 1 ∧ 0 < ε ∧ 0 < P_a_max ∧ 0 < (L : ℝ) ∧ 0 < σ_b_sq ∧ 0 < σ_w_sq ∧
      σ_b_sq = σ_w_sq ∧ H_rb ≠ 0 ∧ H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_ab ≠ 0 ∧ H_aw ≠ 0 ∧
      ∀ P_r_max M : ℝ, 0 < P_r_max →
        ∃ (β : Fin 1 → ℂ) (μ : Fin 1 → ℝ) (P_a : ℝ),
          0 < P_a ∧ (∀ i : Fin 1, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
          0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re ∧
          IsFeasibleP1 Q ε P_a_max (L : ℝ) σ_w_sq H_rw H_ar H_aw β μ P_a ∧
          M < relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ∧
          M < covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β μ)
            (psiMatrix Q β μ) H_ar H_ab ∧
          ¬ IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw
            H_ar H_aw β μ P_a := by
  let H1 : Matrix (Fin 1) (Fin 1) ℂ := 1
  refine ⟨Finset.univ, 1 / 2, 1, 1, 1, (1 : ℕ), H1, H1, H1, H1, H1,
    by simp [activeCount_def], by norm_num, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one,
    rfl, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, ?_⟩
  intro P_r_max M hPr_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (max M P_r_max)
  let x : ℝ := (2 : ℝ) ^ n
  let β : Fin 1 → ℂ := fun _ ↦ (x : ℂ)
  let μ0 : Fin 1 → ℝ := fun _ ↦ 0
  have hx_ge1 : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hnx : (n : ℝ) ≤ x := nat_le_two_pow n
  have hnorm_β : ∀ i : Fin 1, ‖β i‖ = x := fun _ ↦ by
    simp [β, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have hμ0 : ∀ i : Fin 1, μ0 i ∈ Set.Ico 0 (2 * Real.pi) :=
    fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩
  have hΘ : thetaMatrix Finset.univ β μ0 = (x : ℂ) • H1 := by
    rw [thetaMatrix_def]
    ext i j; fin_cases i; fin_cases j; simp [H1, β, μ0, Real.norm_of_nonneg hx_pos.le]
  have hΨ : psiMatrix Finset.univ β μ0 = (x : ℂ) • H1 := by
    rw [psiMatrix_def]
    ext i j; fin_cases i; fin_cases j; simp [H1, β, μ0, Real.norm_of_nonneg hx_pos.le]
  have hUw_det : (willieSignalCov H1 (thetaMatrix Finset.univ β μ0) H1 H1).det.re =
      (x + 1) ^ 2 := by
    rw [willieSignalCov_def, effectiveWillieChannel_def, hΘ]
    have heff : H1 * ((x : ℂ) • H1) * H1 + H1 = ((x + 1 : ℝ) : ℂ) • H1 := by
      ext i j; fin_cases i; fin_cases j; simp [H1]
    rw [heff, Matrix.det_fin_one, Matrix.mul_apply, Fin.sum_univ_one]
    simp [H1, Complex.conj_ofReal]
    ring
  have hUw_pos : 0 < (willieSignalCov H1 (thetaMatrix Finset.univ β μ0) H1 H1).det.re := by
    rw [hUw_det]; positivity
  have hM_det : (willieNoiseCov H1 (psiMatrix Finset.univ β μ0)).det.re = 1 + x ^ 2 := by
    rw [willieNoiseCov_def, hΨ, Matrix.det_fin_one]
    simp [H1]
    ring
  have hSINR_le : willieSINR 1 1 H1 (thetaMatrix Finset.univ β μ0)
      (psiMatrix Finset.univ β μ0) H1 H1 ≤ 2 := by
    rw [willieSINR_def, hUw_det, hM_det, mul_one, mul_one]
    have hden : 0 < 1 + x ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (x - 1)]
  have hKL_le : willieKLDivergence ((1 : ℕ) : ℝ) 1 1 H1 (thetaMatrix Finset.univ β μ0)
      (psiMatrix Finset.univ β μ0) H1 H1 ≤ 2 * (1 / 2 : ℝ) ^ 2 := by
    rw [willieKLDivergence_def, Nat.cast_one]
    have hsinr_nonneg := willieSINR_nonneg zero_le_one zero_lt_one H1
      (thetaMatrix Finset.univ β μ0) (psiMatrix Finset.univ β μ0) H1 H1
    have hmono := monotoneOn_klDivergenceD01 zero_le_one hsinr_nonneg (by norm_num) hSINR_le
    linarith [klDivergenceD01_one_two_lt_half]
  have hfeas : IsFeasibleP1 Finset.univ (1 / 2) 1 ((1 : ℕ) : ℝ) 1 H1 H1 H1 β μ0 1 :=
    ⟨hKL_le, hasUnitPassiveModulus_univ β, zero_le_one, le_rfl⟩
  have hPr_eq : relayTransmitPower 1 1 H1 (psiMatrix Finset.univ β μ0) = 2 * x ^ 2 := by
    rw [relayTransmitPower_psiMatrix_eq_sum]
    simp [bobVecNormSq_def, H1, hnorm_β]; ring
  have hPr_gt_M : M < relayTransmitPower 1 1 H1 (psiMatrix Finset.univ β μ0) := by
    rw [hPr_eq]
    have h1 : M < (n : ℝ) := lt_of_le_of_lt (le_max_left M P_r_max) hn
    have h2 : x ≤ 2 * x ^ 2 := by nlinarith
    linarith
  have hPr_gt_max : P_r_max < relayTransmitPower 1 1 H1 (psiMatrix Finset.univ β μ0) := by
    rw [hPr_eq]
    have h1 : P_r_max < (n : ℝ) := lt_of_le_of_lt (le_max_right M P_r_max) hn
    have h2 : x ≤ 2 * x ^ 2 := by nlinarith
    linarith
  have hUb_eq : bobSignalCov H1 (thetaMatrix Finset.univ β μ0) H1 H1 =
      (((x + 1) ^ 2 : ℝ) : ℂ) • H1 := by
    rw [bobSignalCov_def, effectiveBobChannel_def, hΘ]
    ext i j; fin_cases i; fin_cases j
    simp [H1, Matrix.mul_apply]; ring
  have hR_eq : bobNoiseCov H1 (psiMatrix Finset.univ β μ0) = ((1 + x ^ 2 : ℝ) : ℂ) • H1 := by
    rw [bobNoiseCov_def, hΨ]
    ext i j; fin_cases i; fin_cases j
    simp [H1]; ring
  have hrate_eq : covertRateUpperBound 1 1 H1 (thetaMatrix Finset.univ β μ0)
      (psiMatrix Finset.univ β μ0) H1 H1 = Real.logb 2 (2 + 2 * x + 2 * x ^ 2) := by
    rw [covertRateUpperBound_def, upperBoundMatrix_def, hR_eq, hUb_eq, transmitSNR_def, div_one,
      Matrix.det_fin_one]
    simp [H1, -Complex.ofReal_pow, Complex.ofReal_re]; congr 1; ring
  have hrate_gt : M < covertRateUpperBound 1 1 H1 (thetaMatrix Finset.univ β μ0)
      (psiMatrix Finset.univ β μ0) H1 H1 := by
    rw [hrate_eq]
    have hpow_le : (2 : ℝ) ^ (2 * n) ≤ 2 + 2 * x + 2 * x ^ 2 := by
      have hsq : (2 : ℝ) ^ (2 * n) = x ^ 2 := by
        dsimp only [x]; rw [← pow_mul, mul_comm 2 n, pow_mul]
      nlinarith [sq_nonneg x]
    have hlog_pow : Real.logb 2 ((2 : ℝ) ^ (2 * n)) = 2 * (n : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; push_cast; ring
    have hlog_le : 2 * (n : ℝ) ≤ Real.logb 2 (2 + 2 * x + 2 * x ^ 2) := by
      rw [← hlog_pow]
      exact Real.logb_le_logb_of_le one_lt_two (pow_pos (by norm_num) (2 * n)) hpow_le
    have hM_lt_n : M < (n : ℝ) := lt_of_le_of_lt (le_max_left M P_r_max) hn
    linarith
  refine ⟨β, μ0, 1, zero_lt_one, hμ0, hUw_pos, hfeas, hPr_gt_M, hrate_gt, fun hrb ↦ ?_⟩
  rw [isFeasibleP1WithRelayBudget_iff] at hrb
  linarith [hrb.2]

private theorem klDivergenceD01_le_mul {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) :
    klDivergenceD01 L γ ≤ L * γ := by
  rw [klDivergenceD01_def]
  have h1 : 0 < 1 + γ := by linarith
  have hlog : Real.log (1 + γ) ≤ γ := by linarith [Real.log_le_sub_one_of_pos h1]
  have hdiv : 0 ≤ γ / (1 + γ) := div_nonneg hγ h1.le
  exact mul_le_mul_of_nonneg_left (by linarith) hL

private theorem optimalPhaseNormalized_eigenLambda_fin_one_of_pos
    {E_n : Matrix (Fin 1) (Fin 1) ℂ} (hE : E_n.PosDef) {b_n c_n : Fin 1 → ℂ}
    {r : ℝ} (hr : 0 < r) (hbc : star (c_n 0) * b_n 0 = (r : ℂ)) :
    optimalPhaseNormalized (eigenLambda E_n b_n c_n) = 0 := by
  have hHerm : E_n⁻¹.IsHermitian := hE.inv.isHermitian
  set e0 : ℝ := (E_n⁻¹ 0 0).re
  have hEinv_pos : 0 < e0 := by
    have hdet := re_det_posDef_pos hE.inv
    rwa [Matrix.det_fin_one] at hdet
  have him : (E_n⁻¹ 0 0).im = 0 := by
    have h0 := congrArg (fun M ↦ (M 0 0).im) hHerm.eq
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h0
    linarith
  have hE0 : E_n⁻¹ 0 0 = (e0 : ℂ) := Complex.ext rfl him
  have hL : eigenLambda E_n b_n c_n = ((e0 * r : ℝ) : ℂ) := by
    simp only [eigenLambda_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply]
    rw [hE0]
    calc star (c_n 0) * ((e0 : ℂ) * b_n 0)
        = (e0 : ℂ) * (star (c_n 0) * b_n 0) := by ring
      _ = (e0 : ℂ) * (r : ℂ) := by rw [hbc]
      _ = ((e0 * r : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
  rw [hL, optimalPhaseNormalized_def, Complex.arg_ofReal_of_nonneg (mul_pos hEinv_pos hr).le,
    neg_zero, normalizePhaseTwoPi_def, zero_div, Int.floor_zero, Int.cast_zero, zero_mul, sub_zero]

/-- Multi-antenna counterexample refuting Section III-D (line 390)'s assertion that Alice's
transmit power $P_a$ does not affect the optimization of $\mathbf{\Theta}$: under all Section
II–IV standing hypotheses and joint feasibility `IsFeasibleP1WithRelayBudget`, both the optimal
active relay amplitude (`optimalActiveAmplitude`) at $0 \in \mathbb{Q}$ and the optimal passive
reflection phase (`optimalPhaseNormalized` / `optimalThetaCoeff`) at $1 \notin \mathbb{Q}$ strictly
depend on $P_a$ through $\rho = P_a / \sigma_b^2$ and $P_a \|\mathbf{b}_n\|^2$, and the full
sequential sweep `coordinateSweep` yields distinct outputs at $P_{a,1} < P_{a,2}$ for every
modulus parameter $w \in \mathbb{C}$. -/
theorem errata_line390_Pa_affects_theta_counterexample :
    ∃ (Q : Finset (Fin 2)) (ε P_a1 P_a2 P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
      (H_rb H_rw H_ar H_ab H_aw : Matrix (Fin 2) (Fin 2) ℂ) (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ),
      activeCount Q = 1 ∧ 0 < ε ∧ 0 < P_a1 ∧ P_a1 < P_a2 ∧ P_a2 ≤ P_a_max ∧ 0 < P_r_max ∧
      0 < (L : ℝ) ∧ 0 < σ_b_sq ∧ 0 < σ_w_sq ∧ σ_b_sq = σ_w_sq ∧
      HasUnitPassiveModulus Q β ∧ (∀ i : Fin 2, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      H_rb ≠ 0 ∧ H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_ab ≠ 0 ∧ H_aw ≠ 0 ∧
      0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re ∧
      IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β μ P_a1 ∧
      IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β μ P_a2 ∧
      optimalActiveAmplitude Q P_a2 σ_b_sq P_r_max H_rb β 0 <
        optimalActiveAmplitude Q P_a1 σ_b_sq P_r_max H_rb β 0 ∧
      ∀ w : ℂ,
        let θ := thetaCoeff Q β μ
        let A1 := matrixA Q (transmitSNR P_a1 σ_b_sq) H_rb H_ar H_ab θ 1
        let B1 := matrixB Q (transmitSNR P_a1 σ_b_sq) H_rb H_ar 1
        let A2 := matrixA Q (transmitSNR P_a2 σ_b_sq) H_rb H_ar H_ab θ 1
        let B2 := matrixB Q (transmitSNR P_a2 σ_b_sq) H_rb H_ar 1
        let lam1 := eigenLambda (matrixE A1 B1 w) (bobVec H_rb 1)
          (matrixCVec (transmitSNR P_a1 σ_b_sq) H_rb H_ar H_ab θ 1)
        let lam2 := eigenLambda (matrixE A2 B2 w) (bobVec H_rb 1)
          (matrixCVec (transmitSNR P_a2 σ_b_sq) H_rb H_ar H_ab θ 1)
        optimalPhaseNormalized lam1 ≠ optimalPhaseNormalized lam2 ∧
        optimalThetaCoeff Q P_a1 σ_b_sq P_r_max H_rb β 0 lam1 ≠
          optimalThetaCoeff Q P_a2 σ_b_sq P_r_max H_rb β 0 lam2 ∧
        optimalThetaCoeff Q P_a1 σ_b_sq P_r_max H_rb β 1 lam1 ≠
          optimalThetaCoeff Q P_a2 σ_b_sq P_r_max H_rb β 1 lam2 ∧
        (coordinateSweep Q P_a1 σ_b_sq P_r_max H_rb H_ar H_ab w (β, μ)).1 ≠
          (coordinateSweep Q P_a2 σ_b_sq P_r_max H_rb H_ar H_ab w (β, μ)).1 := by
  let Q : Finset (Fin 2) := {0}
  let H_rb : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else Complex.I
  let H_rw : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / 100 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let H_ar : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
  let H_ab : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let H_aw : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / 100 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let β0 : Fin 2 → ℂ := fun _ ↦ 1
  let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  have hH_rb : H_rb ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_rb] at this
  have hH_rw : H_rw ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_rw] at this
  have hH_ar : H_ar ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_ar] at this
  have hH_ab : H_ab ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 1 1) h; simp [H_ab] at this
  have hH_aw : H_aw ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_aw] at this
  have hβ0 : HasUnitPassiveModulus Q β0 :=
    hasUnitPassiveModulus_of_norm_eq_one Q (fun _ ↦ norm_one)
  have hμ0 : ∀ i : Fin 2, μ0 i ∈ Set.Ico 0 (2 * Real.pi) :=
    fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩
  have hΘ0 : thetaMatrix Q β0 μ0 = 1 := by
    rw [thetaMatrix_def, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i <;> simp [Q, β0, μ0])
  have hUw_det : (willieSignalCov H_rw (thetaMatrix Q β0 μ0) H_ar H_aw).det.re =
      (4 / 10000 : ℝ) ^ 2 := by
    rw [willieSignalCov_def, effectiveWillieChannel_def, hΘ0]
    have hE_det : (H_rw * 1 * H_ar + H_aw).det = ((4 / 10000 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two]
      simp [H_rw, H_ar, H_aw]
      norm_num
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hE_det, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hUw_pos : 0 < (willieSignalCov H_rw (thetaMatrix Q β0 μ0) H_ar H_aw).det.re := by
    rw [hUw_det]; positivity
  have hbv0 : bobVecNormSq H_rb 0 = 1 := by
    simp [bobVecNormSq_def, H_rb, Fin.sum_univ_two]
  have hfeas_of : ∀ P_a : ℝ, 0 ≤ P_a → P_a ≤ 4 →
      IsFeasibleP1WithRelayBudget Q (1 / 100) 10 10 ((100 : ℕ) : ℝ) 1 1
        H_rb H_rw H_ar H_aw β0 μ0 P_a := by
    intro P_a hPa0 hPa4
    have hSINR : willieSINR P_a 1 H_rw (thetaMatrix Q β0 μ0) (psiMatrix Q β0 μ0) H_ar H_aw ≤
        (4 / 10000 : ℝ) ^ 2 * P_a := by
      rw [willieSINR_def, hUw_det, mul_one]
      exact div_le_self (mul_nonneg (sq_nonneg _) hPa0) (one_le_re_det_willieNoiseCov H_rw _)
    have hKL : willieKLDivergence ((100 : ℕ) : ℝ) P_a 1 H_rw (thetaMatrix Q β0 μ0)
        (psiMatrix Q β0 μ0) H_ar H_aw ≤ 2 * (1 / 100 : ℝ) ^ 2 := by
      rw [willieKLDivergence_def, Nat.cast_ofNat]
      have h1 := klDivergenceD01_le_mul (by norm_num : (0 : ℝ) ≤ 100)
        (willieSINR_nonneg hPa0 zero_lt_one H_rw (thetaMatrix Q β0 μ0)
          (psiMatrix Q β0 μ0) H_ar H_aw)
      nlinarith
    have hPr : relayTransmitPower P_a 1 H_rb (psiMatrix Q β0 μ0) ≤ 10 := by
      rw [relayTransmitPower_psiMatrix_eq_sum]
      simp only [Q, Finset.sum_singleton, β0, norm_one, one_pow, one_mul, hbv0, mul_one]
      linarith
    exact ⟨⟨hKL, hβ0, hPa0, by linarith⟩, hPr⟩
  have hother0 : ∀ P_a : ℝ, otherRelayPower Q P_a 1 H_rb β0 0 = 0 := fun P_a ↦ by
    simp [otherRelayPower_def, Q]
  have hamp_lt : optimalActiveAmplitude Q 4 1 10 H_rb β0 0 <
      optimalActiveAmplitude Q 1 1 10 H_rb β0 0 := by
    rw [optimalActiveAmplitude_def, optimalActiveAmplitude_def, hother0 4, hother0 1, hbv0]
    norm_num
  refine ⟨Q, 1 / 100, 1, 4, 10, 10, 1, 1, (100 : ℕ), H_rb, H_rw, H_ar, H_ab, H_aw, β0, μ0,
    by simp [activeCount_def, Q], by norm_num, zero_lt_one, by norm_num, by norm_num,
    by norm_num, by norm_num, zero_lt_one, zero_lt_one, rfl, hβ0, hμ0,
    hH_rb, hH_rw, hH_ar, hH_ab, hH_aw, hUw_pos,
    hfeas_of 1 zero_le_one (by norm_num), hfeas_of 4 (by norm_num) le_rfl, hamp_lt, ?_⟩
  intro w
  dsimp only
  set θ := thetaCoeff Q β0 μ0
  have hθ_eq : θ = fun _ ↦ 1 := funext fun i ↦ by
    fin_cases i <;> simp [θ, Q, β0, μ0]
  have hR1 : remChannel H_rb H_ar H_ab θ 1 = 1 := by
    rw [remChannel_def, hθ_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H_rb, H_ar, H_ab, outerProd_apply, bobVec_apply, aliceVec_apply]
  have hA_eq : ∀ ρ : ℝ, matrixA Q ρ H_rb H_ar H_ab θ 1 =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ((2 + ρ : ℝ) : ℂ) else ((1 + ρ : ℝ) : ℂ)) :=
    fun ρ ↦ by
      rw [matrixA_def, hR1]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q, H_rb, hθ_eq, outerProd_apply, bobVec_apply]; ring
  have hAinv_eq : ∀ {ρ : ℝ}, 0 ≤ ρ → (matrixA Q ρ H_rb H_ar H_ab θ 1)⁻¹ =
      Matrix.diagonal
        (fun i : Fin 2 ↦ if i = 0 then (((2 + ρ)⁻¹ : ℝ) : ℂ) else (((1 + ρ)⁻¹ : ℝ) : ℂ)) := by
    intro ρ hρ
    rw [hA_eq ρ]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    have h2ρ : (2 : ℂ) + (ρ : ℂ) ≠ 0 := by norm_cast; linarith
    have h1ρ : (1 : ℂ) + (ρ : ℂ) ≠ 0 := by norm_cast; linarith
    fin_cases i <;> fin_cases j
    · suffices ((2 : ℂ) + (ρ : ℂ))⁻¹ * ((2 : ℂ) + (ρ : ℂ)) = 1 by simpa
      exact inv_mul_cancel₀ h2ρ
    · simp
    · simp
    · suffices ((1 : ℂ) + (ρ : ℂ))⁻¹ * ((1 : ℂ) + (ρ : ℂ)) = 1 by simpa
      exact inv_mul_cancel₀ h1ρ
  have hlam0_eq : ∀ {ρ : ℝ}, 0 ≤ ρ →
      eigenLambda (matrixA Q ρ H_rb H_ar H_ab θ 1) (bobVec H_rb 1)
        (matrixCVec ρ H_rb H_ar H_ab θ 1) =
      (((ρ / (2 + ρ) : ℝ) : ℂ) + ((ρ / (1 + ρ) : ℝ) : ℂ) * Complex.I) := by
    intro ρ hρ
    rw [eigenLambda_def, hAinv_eq hρ, matrixCVec_def, hR1, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, bobVec_apply, aliceVec_apply, H_rb, H_ar, Matrix.of_apply,
      Matrix.diagonal_apply]
    norm_num [Complex.star_def, Complex.conj_I]
    ring
  set A1 := matrixA Q (transmitSNR 1 1) H_rb H_ar H_ab θ 1
  set B1 := matrixB Q (transmitSNR 1 1) H_rb H_ar 1
  set A2 := matrixA Q (transmitSNR 4 1) H_rb H_ar H_ab θ 1
  set B2 := matrixB Q (transmitSNR 4 1) H_rb H_ar 1
  set lam1 := eigenLambda (matrixE A1 B1 w) (bobVec H_rb 1)
    (matrixCVec (transmitSNR 1 1) H_rb H_ar H_ab θ 1)
  set lam2 := eigenLambda (matrixE A2 B2 w) (bobVec H_rb 1)
    (matrixCVec (transmitSNR 4 1) H_rb H_ar H_ab θ 1)
  set lam0_1 := eigenLambda A1 (bobVec H_rb 1) (matrixCVec (transmitSNR 1 1) H_rb H_ar H_ab θ 1)
  set lam0_2 := eigenLambda A2 (bobVec H_rb 1) (matrixCVec (transmitSNR 4 1) H_rb H_ar H_ab θ 1)
  have hlam0_1_val : lam0_1 = ((1 / 3 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [lam0_1, A1]
    rw [transmitSNR_def, div_one, hlam0_eq zero_le_one]; norm_num
  have hlam0_2_val : lam0_2 = ((2 / 3 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I := by
    dsimp only [lam0_2, A2]
    rw [transmitSNR_def, div_one, hlam0_eq (by norm_num)]; norm_num
  have hlam0_1_ne : lam0_1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [hlam0_1_val] at this; norm_num at this
  have harg1 : Complex.arg lam1 = Complex.arg lam0_1 :=
    arg_eigenLambda_matrixE Q (transmitSNR_nonneg zero_le_one zero_lt_one) H_rb H_ar H_ab θ 1 w
  have harg2 : Complex.arg lam2 = Complex.arg lam0_2 :=
    arg_eigenLambda_matrixE Q (transmitSNR_nonneg (by norm_num) zero_lt_one) H_rb H_ar H_ab θ 1 w
  have hpf_ne : phaseFactor (-Complex.arg lam1) ≠ phaseFactor (-Complex.arg lam2) := by
    intro heq
    rw [harg1, harg2] at heq
    have hmul1 : phaseFactor (-Complex.arg lam0_1) * lam0_1 = (‖lam0_1‖ : ℂ) := by
      simpa [optimalPhase_def] using phaseFactor_optimalPhase_mul lam0_1
    have hmul2 : phaseFactor (-Complex.arg lam0_2) * lam0_2 = (‖lam0_2‖ : ℂ) := by
      simpa [optimalPhase_def] using phaseFactor_optimalPhase_mul lam0_2
    have hnorm_pos : (0 : ℝ) < ‖lam0_1‖ := norm_pos_iff.mpr hlam0_1_ne
    have hpf1 : phaseFactor (-Complex.arg lam0_1) = star lam0_1 / (‖lam0_1‖ : ℂ) := by
      have hstar : lam0_1 * star lam0_1 = ((‖lam0_1‖ : ℂ) * (‖lam0_1‖ : ℂ)) := by
        rw [RCLike.star_def, Complex.mul_conj', sq]
      have h1' := congrArg (· * star lam0_1) hmul1
      rw [mul_assoc, hstar] at h1'
      have hne : (‖lam0_1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      have h2' : phaseFactor (-Complex.arg lam0_1) * (‖lam0_1‖ : ℂ) = star lam0_1 := by
        apply mul_left_cancel₀ hne
        calc (‖lam0_1‖ : ℂ) * (phaseFactor (-Complex.arg lam0_1) * (‖lam0_1‖ : ℂ))
            = phaseFactor (-Complex.arg lam0_1) * ((‖lam0_1‖ : ℂ) * (‖lam0_1‖ : ℂ)) := by ring
          _ = (‖lam0_1‖ : ℂ) * star lam0_1 := h1'
      exact eq_div_of_mul_eq hne h2'
    have him0 : (star lam0_1 * lam0_2).im = 0 := by
      have hmul_im : (phaseFactor (-Complex.arg lam0_1) * lam0_2).im = 0 := by
        rw [heq, hmul2, Complex.ofReal_im]
      rw [hpf1, div_mul_eq_mul_div, Complex.div_ofReal_im] at hmul_im
      exact (div_eq_zero_iff.mp hmul_im).resolve_right hnorm_pos.ne'
    rw [hlam0_1_val, hlam0_2_val] at him0
    simp at him0; norm_num at him0
  have hsweep0 : ∀ P_a : ℝ,
      ‖(coordinateSweep Q P_a 1 10 H_rb H_ar H_ab w (β0, μ0)).1 0‖ =
        optimalActiveAmplitude Q P_a 1 10 H_rb β0 0 := fun P_a ↦ by
    have hfr : (List.finRange 2) = [0, 1] := rfl
    rw [coordinateSweep_def, hfr, coordinateSweepList_cons, coordinateSweepList_cons,
      coordinateSweepList_nil]
    set s0 := updateBlockAt Q P_a 1 10 H_rb H_ar H_ab w 0 (β0, μ0)
    have hs1 : (updateBlockAt Q P_a 1 10 H_rb H_ar H_ab w 1 s0).1 = s0.1 := by
      rw [updateBlockAt_def]; dsimp only; simp [Q]
    rw [hs1]
    change ‖(updateBlockAt Q P_a 1 10 H_rb H_ar H_ab w 0 (β0, μ0)).1 0‖ = _
    rw [updateBlockAt_def]; dsimp only
    have h0Q : (0 : Fin 2) ∈ Q := by simp [Q]
    simp only [h0Q, ↓reduceIte, Function.update_self]
    exact norm_optimalThetaCoeff_of_mem P_a 1 10 H_rb β0 h0Q _
  refine ⟨fun hnorm_eq ↦ hpf_ne ?_, fun hθ0 ↦ ?_, fun hθ1 ↦ hpf_ne ?_, fun hsweep_eq ↦ ?_⟩
  · have h1 := phaseFactor_optimalPhaseNormalized lam1
    have h2 := phaseFactor_optimalPhaseNormalized lam2
    rw [hnorm_eq] at h1
    exact h1.symm.trans h2
  · have hnorm_eq := congrArg norm hθ0
    rw [norm_optimalThetaCoeff_of_mem 1 1 10 H_rb β0 (by simp [Q]),
      norm_optimalThetaCoeff_of_mem 4 1 10 H_rb β0 (by simp [Q])] at hnorm_eq
    linarith
  · simpa [optimalThetaCoeff_of_notMem 1 1 10 H_rb β0 (by simp [Q] : (1 : Fin 2) ∉ Q),
      optimalThetaCoeff_of_notMem 4 1 10 H_rb β0 (by simp [Q] : (1 : Fin 2) ∉ Q)] using hθ1
  · have hnorm_eq := congrArg (fun f : Fin 2 → ℂ ↦ ‖f 0‖) hsweep_eq
    rw [hsweep0 1, hsweep0 4] at hnorm_eq
    linarith

/-- Counterexample refuting Section III-D (line 390)'s assertion that $P_a^*$ for a fixed
$\mathbf{\Theta}$ is the global optimal solution: in the Section IV regime ($L = 100$,
$\epsilon = 1 / 100$, $\sigma_b^2 = \sigma_w^2$), even when $(\beta_0, \mu_0, P_a^*)$ is an
exact fixed point of both `coordinateSweep` and `aoRound` across every modulus parameter $w \in
\mathbb{C}$ with $0 < P_a^* < P_a^{\mathrm{max}}$, normalized phases in $[0, 2\pi)$, and all five
channel matrices nonzero, jointly updating $(\beta, \mu, P_a)$ within
`IsFeasibleP1WithRelayBudget` achieves a strictly higher Bob covert rate. -/
theorem errata_line390_not_global_optimal_counterexample :
    ∃ (Q : Finset (Fin 2)) (ε P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
      (H_rb H_rw : Matrix (Fin 1) (Fin 2) ℂ) (H_ar : Matrix (Fin 2) (Fin 1) ℂ)
      (H_ab H_aw : Matrix (Fin 1) (Fin 1) ℂ) (β₀ : Fin 2 → ℂ) (μ₀ : Fin 2 → ℝ)
      (β₁ : Fin 2 → ℂ) (μ₁ : Fin 2 → ℝ) (P_a₁ : ℝ),
      activeCount Q = 1 ∧ 0 < ε ∧ 0 < P_a_max ∧ 0 < P_r_max ∧ 0 < (L : ℝ) ∧ 0 < σ_b_sq ∧
      0 < σ_w_sq ∧ σ_b_sq = σ_w_sq ∧
      HasUnitPassiveModulus Q β₀ ∧ HasUnitPassiveModulus Q β₁ ∧
      (∀ i : Fin 2, μ₀ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ i : Fin 2, μ₁ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      H_rb ≠ 0 ∧ H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_ab ≠ 0 ∧ H_aw ≠ 0 ∧
      let Θ₀ := thetaMatrix Q β₀ μ₀; let Ψ₀ := psiMatrix Q β₀ μ₀
      let P_a_star := covertPowerThreshold (L : ℝ) ε σ_w_sq H_rw Θ₀ Ψ₀ H_ar H_aw
      0 < (willieSignalCov H_rw Θ₀ H_ar H_aw).det.re ∧
      0 < P_a_star ∧ P_a_star < P_a_max ∧
      P_a_star = optimalTransmitPower P_a_max (L : ℝ) ε σ_w_sq H_rw Θ₀ Ψ₀ H_ar H_aw ∧
      P_a_star = optimalTransmitPowerWithRelayBudget Q P_a_max P_r_max (L : ℝ) ε σ_b_sq σ_w_sq
        H_rb H_rw H_ar H_aw β₀ μ₀ ∧
      (∀ w : ℂ, coordinateSweep Q P_a_star σ_b_sq P_r_max H_rb H_ar H_ab w (β₀, μ₀) = (β₀, μ₀)) ∧
      (∀ w : ℂ, aoRound Q P_a_max P_r_max (L : ℝ) ε σ_b_sq σ_w_sq H_rb H_rw H_ar H_ab H_aw w
        (β₀, μ₀, P_a_star) = (β₀, μ₀, P_a_star)) ∧
      IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β₀ μ₀ P_a_star ∧
      IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β₁ μ₁ P_a₁ ∧
      bobCovertRate P_a_star σ_b_sq H_rb Θ₀ Ψ₀ H_ar H_ab <
        bobCovertRate P_a₁ σ_b_sq H_rb (thetaMatrix Q β₁ μ₁) (psiMatrix Q β₁ μ₁) H_ar H_ab := by
  let Q : Finset (Fin 2) := {0}
  let H_rb : Matrix (Fin 1) (Fin 2) ℂ :=
    Matrix.of fun _ j ↦ if j = 0 then (1 / 10 : ℂ) else 10
  let H_rw : Matrix (Fin 1) (Fin 2) ℂ :=
    Matrix.of fun _ j ↦ if j = 0 then (20000 : ℂ) else 10000
  let H_ar : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let H_ab : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 20
  let H_aw : Matrix (Fin 1) (Fin 1) ℂ := 1
  let β0 : Fin 2 → ℂ := fun _ ↦ 1
  let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  let β1 : Fin 2 → ℂ := fun i ↦ if i = 0 then (1 / 2 : ℂ) else 1
  let μ1 : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else Real.pi
  let Θ₀ := thetaMatrix Q β0 μ0
  let Ψ₀ := psiMatrix Q β0 μ0
  let P_a_star := covertPowerThreshold 100 (1 / 100) 1 H_rw Θ₀ Ψ₀ H_ar H_aw
  let P_r_max := P_a_star * (1 / 100) + 1
  have hH_rb : H_rb ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_rb] at this
  have hH_rw : H_rw ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_rw] at this
  have hH_ar : H_ar ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_ar] at this
  have hH_ab : H_ab ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_ab] at this
  have hβ0 : HasUnitPassiveModulus Q β0 :=
    hasUnitPassiveModulus_of_norm_eq_one Q (fun _ ↦ norm_one)
  have hβ1 : HasUnitPassiveModulus Q β1 := fun i hi ↦ by
    have hi0 : i ≠ 0 := fun h ↦ hi (h ▸ by simp [Q])
    simp [β1, hi0]
  have hμ0 : ∀ i : Fin 2, μ0 i ∈ Set.Ico 0 (2 * Real.pi) :=
    fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩
  have hμ1 : ∀ i : Fin 2, μ1 i ∈ Set.Ico 0 (2 * Real.pi) := fun i ↦ by
    fin_cases i
    · change (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi)
      exact ⟨le_rfl, Real.two_pi_pos⟩
    · change Real.pi ∈ Set.Ico 0 (2 * Real.pi)
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hpi : phaseFactor Real.pi = -1 := by
    rw [phaseFactor_def, mul_comm, Complex.exp_pi_mul_I]
  have hΘ₀_eq : Θ₀ = 1 := by
    dsimp only [Θ₀]
    rw [thetaMatrix_def, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun j ↦ by fin_cases j <;> simp [Q, β0, μ0])
  have hΨ₀_eq : Ψ₀ = Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else 0) := by
    dsimp only [Ψ₀]
    rw [psiMatrix_def]
    exact congrArg Matrix.diagonal (funext fun j ↦ by fin_cases j <;> simp [Q, β0, μ0])
  have hΘ₁_eq : thetaMatrix Q β1 μ1 =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℂ) else -1) := by
    rw [thetaMatrix_def]
    refine congrArg Matrix.diagonal (funext fun j ↦ ?_)
    fin_cases j <;> simp [Q, β1, μ1, hpi]
  have hΨ₁_eq : psiMatrix Q β1 μ1 =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 / 2 : ℂ) else 0) := by
    rw [psiMatrix_def]
    refine congrArg Matrix.diagonal (funext fun j ↦ ?_)
    fin_cases j <;> simp [Q, β1, μ1]
  have hUw0_det : (willieSignalCov H_rw Θ₀ H_ar H_aw).det.re = 30001 ^ 2 := by
    rw [willieSignalCov_def, effectiveWillieChannel_def, hΘ₀_eq, Matrix.det_fin_one]
    simp [H_rw, H_ar, H_aw, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hUw0_pos : 0 < (willieSignalCov H_rw Θ₀ H_ar H_aw).det.re := by
    rw [hUw0_det]; positivity
  have hM0_det : (willieNoiseCov H_rw Ψ₀).det.re = 400000001 := by
    rw [willieNoiseCov_def, hΨ₀_eq, Matrix.det_fin_one]
    simp [H_rw, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hPstar_pos : 0 < P_a_star :=
    covertPowerThreshold_pos (by norm_num : (0 : ℝ) < 100) zero_lt_one
      (by norm_num : (1 / 100 : ℝ) ≠ 0) H_rw Θ₀ Ψ₀ H_ar H_aw hUw0_pos
  have hPr_max_pos : 0 < P_r_max := by dsimp only [P_r_max]; linarith
  have hstar_eq : willieKLDivergence 100 P_a_star 1 H_rw Θ₀ Ψ₀ H_ar H_aw =
      2 * (1 / 100 : ℝ) ^ 2 :=
    willieKLDivergence_covertPowerThreshold (by norm_num) zero_lt_one (1 / 100) H_rw Θ₀ Ψ₀
      H_ar H_aw hUw0_pos
  have hkl1_gt : 2 * (1 / 100 : ℝ) ^ 2 < willieKLDivergence 100 1 1 H_rw Θ₀ Ψ₀ H_ar H_aw := by
    rw [willieKLDivergence_def, klDivergenceD01_def, willieSINR_def, hUw0_det, hM0_det]
    have hγ_ge : (2 : ℝ) ≤ (30001 : ℝ) ^ 2 * 1 / ((400000001 : ℝ) * 1) := by norm_num
    have hγ_nn : (0 : ℝ) ≤ (30001 : ℝ) ^ 2 * 1 / ((400000001 : ℝ) * 1) := by positivity
    have hmono := monotoneOn_klDivergenceD01 (by norm_num : (0 : ℝ) ≤ 100)
      (by norm_num : (0 : ℝ) ≤ 2) hγ_nn hγ_ge
    rw [klDivergenceD01_def] at hmono
    have hexp_lt : (Real.exp 1 : ℝ) < 3 := by linarith [Real.exp_one_lt_d9]
    have hlog3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt
    have h2 : 2 * (1 / 100 : ℝ) ^ 2 < 100 * (Real.log (1 + 2) - 2 / (1 + 2)) := by
      rw [show (1 + 2 : ℝ) = 3 by norm_num]
      linarith
    exact lt_of_lt_of_le h2 hmono
  have hPstar_lt1 : P_a_star < 1 := by
    by_contra! hle
    have hmono := monotoneOn_willieKLDivergence (by norm_num : (0 : ℝ) ≤ 100) zero_lt_one
      H_rw Θ₀ Ψ₀ H_ar H_aw zero_le_one hPstar_pos.le hle
    linarith
  have hPstar_lt10 : P_a_star < 10 := by linarith
  have hopt_eq : P_a_star = optimalTransmitPower 10 100 (1 / 100) 1 H_rw Θ₀ Ψ₀ H_ar H_aw := by
    rw [optimalTransmitPower_def, min_eq_left hPstar_lt10.le]
  have hbv0 : bobVecNormSq H_rb 0 = 1 / 100 := by
    simp [bobVecNormSq_def, H_rb]; norm_num
  have hgain0 : ∑ n ∈ Q, ‖β0 n‖ ^ 2 * bobVecNormSq H_rb n = 1 / 100 := by
    simp [Q, β0, hbv0]
  have hidle0 : ∑ n ∈ Q, ‖β0 n‖ ^ 2 = 1 := by simp [Q, β0]
  have hrmax_eq : relayPowerMaxTransmitPower Q 10 P_r_max 1 H_rb β0 = min 10 P_a_star := by
    rw [relayPowerMaxTransmitPower_def, hgain0, hidle0]
    have hg : (0 : ℝ) < 1 / 100 := by norm_num
    simp only [hg, ↓reduceIte]
    have hdiv : (P_r_max - 1 * 1) / (1 / 100 : ℝ) = P_a_star := by
      dsimp only [P_r_max]; ring
    rw [hdiv]
  have hopt_rb_eq : P_a_star = optimalTransmitPowerWithRelayBudget Q 10 P_r_max 100 (1 / 100) 1 1
      H_rb H_rw H_ar H_aw β0 μ0 := by
    rw [optimalTransmitPowerWithRelayBudget_def, hrmax_eq, min_eq_right hPstar_lt10.le, min_self]
  have hfeas0 : IsFeasibleP1WithRelayBudget Q (1 / 100) 10 P_r_max 100 1 1 H_rb H_rw H_ar H_aw
      β0 μ0 P_a_star := by
    rw [hopt_rb_eq]
    refine isFeasibleP1WithRelayBudget_optimalTransmitPower Q (1 / 100) (by norm_num)
      (by norm_num) zero_lt_one H_rb H_rw H_ar H_aw hβ0 ?_ μ0 hUw0_pos
    rw [hidle0]; dsimp only [P_r_max]; linarith
  have hfixed_sweep : ∀ w : ℂ,
      coordinateSweep Q P_a_star 1 P_r_max H_rb H_ar H_ab w (β0, μ0) = (β0, μ0) := by
    intro w
    have hρ : 0 ≤ transmitSNR P_a_star 1 := transmitSNR_nonneg hPstar_pos.le zero_lt_one
    have hθ0 : thetaCoeff Q β0 μ0 = fun _ ↦ 1 := funext fun j ↦ by
      fin_cases j <;> simp [Q, β0, μ0]
    have hR0 : remChannel H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 0 =
        Matrix.of fun _ _ ↦ (30 : ℂ) := by
      rw [remChannel_def, hθ0]
      ext i j; fin_cases i; fin_cases j
      simp [H_rb, H_ar, H_ab, outerProd_apply, bobVec_apply, aliceVec_apply]; norm_num
    have hE0 : (matrixE (matrixA Q (transmitSNR P_a_star 1) H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 0)
        (matrixB Q (transmitSNR P_a_star 1) H_rb H_ar 0) w).PosDef :=
      posDef_matrixE (posDef_matrixA Q hρ H_rb H_ar H_ab _ 0)
        (posSemidef_matrixB Q hρ H_rb H_ar 0) w
    have hbc0 : star (matrixCVec (transmitSNR P_a_star 1) H_rb H_ar H_ab
          (thetaCoeff Q β0 μ0) 0 0) * bobVec H_rb 0 0 =
        ((3 * P_a_star : ℝ) : ℂ) := by
      rw [matrixCVec_def, hR0, transmitSNR_def, div_one]
      simp [Matrix.mulVec, dotProduct, bobVec_apply, aliceVec_apply, H_rb, H_ar]
      norm_num; ring
    have hphase0 : optimalPhaseNormalized (eigenLambda
        (matrixE (matrixA Q (transmitSNR P_a_star 1) H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 0)
          (matrixB Q (transmitSNR P_a_star 1) H_rb H_ar 0) w)
        (bobVec H_rb 0) (matrixCVec (transmitSNR P_a_star 1) H_rb H_ar H_ab
          (thetaCoeff Q β0 μ0) 0)) = 0 :=
      optimalPhaseNormalized_eigenLambda_fin_one_of_pos hE0 (by positivity) hbc0
    have harg0 : Complex.arg (eigenLambda
        (matrixE (matrixA Q (transmitSNR P_a_star 1) H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 0)
          (matrixB Q (transmitSNR P_a_star 1) H_rb H_ar 0) w)
        (bobVec H_rb 0) (matrixCVec (transmitSNR P_a_star 1) H_rb H_ar H_ab
          (thetaCoeff Q β0 μ0) 0)) = 0 := by
      have hL := arg_eigenLambda_fin_one hE0 (bobVec H_rb 0)
        (matrixCVec (transmitSNR P_a_star 1) H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 0)
      have hbc' : outerProd (bobVec H_rb 0) (matrixCVec (transmitSNR P_a_star 1) H_rb H_ar H_ab
            (thetaCoeff Q β0 μ0) 0) 0 0 = ((3 * P_a_star : ℝ) : ℂ) := by
        rw [outerProd_apply, mul_comm]; exact hbc0
      rw [hL, hbc', Complex.arg_ofReal_of_nonneg (by positivity)]
    have hamp0 : optimalActiveAmplitude Q P_a_star 1 P_r_max H_rb β0 0 = 1 := by
      have hoth : otherRelayPower Q P_a_star 1 H_rb β0 0 = 0 := by simp [otherRelayPower_def, Q]
      rw [optimalActiveAmplitude_def, hoth, hbv0]
      have hnum : (P_r_max - 0) / (1 + P_a_star * (1 / 100)) = 1 := by
        dsimp only [P_r_max]
        have hd : (1 : ℝ) + P_a_star * (1 / 100) ≠ 0 := by positivity
        field_simp [hd]; ring
      rw [hnum, Real.sqrt_one]
    have hs0_β : (updateBlockAt Q P_a_star 1 P_r_max H_rb H_ar H_ab w 0 (β0, μ0)).1 = β0 := by
      rw [updateBlockAt_def]; dsimp only
      have h0Q : (0 : Fin 2) ∈ Q := by simp [Q]
      simp only [h0Q, ↓reduceIte]
      ext i
      fin_cases i
      · change Function.update β0 0 _ 0 = β0 0
        rw [Function.update_self, optimalThetaCoeff_of_mem P_a_star 1 P_r_max H_rb β0 h0Q _,
          hamp0, harg0, neg_zero, phaseFactor_zero, mul_one, Complex.ofReal_one]
      · simp [β0]
    have hs0_μ : (updateBlockAt Q P_a_star 1 P_r_max H_rb H_ar H_ab w 0 (β0, μ0)).2 = μ0 := by
      rw [updateBlockAt_def]; dsimp only; rw [hphase0]
      ext i; fin_cases i <;> simp [μ0]
    have hs0 : updateBlockAt Q P_a_star 1 P_r_max H_rb H_ar H_ab w 0 (β0, μ0) = (β0, μ0) :=
      Prod.ext hs0_β hs0_μ
    have hR1 : remChannel H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 1 =
        Matrix.of fun _ _ ↦ ((201 / 10 : ℝ) : ℂ) := by
      rw [remChannel_def, hθ0]
      ext i j; fin_cases i; fin_cases j
      simp [H_rb, H_ar, H_ab, outerProd_apply, bobVec_apply, aliceVec_apply]; norm_num
    have hE1 : (matrixE (matrixA Q (transmitSNR P_a_star 1) H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 1)
        (matrixB Q (transmitSNR P_a_star 1) H_rb H_ar 1) w).PosDef :=
      posDef_matrixE (posDef_matrixA Q hρ H_rb H_ar H_ab _ 1)
        (posSemidef_matrixB Q hρ H_rb H_ar 1) w
    have hbc1 : star (matrixCVec (transmitSNR P_a_star 1) H_rb H_ar H_ab
          (thetaCoeff Q β0 μ0) 1 0) * bobVec H_rb 1 0 =
        ((201 * P_a_star : ℝ) : ℂ) := by
      rw [matrixCVec_def, hR1, transmitSNR_def, div_one]
      simp [Matrix.mulVec, dotProduct, bobVec_apply, aliceVec_apply, H_rb, H_ar]
      norm_num; ring
    have hphase1 : optimalPhaseNormalized (eigenLambda
        (matrixE (matrixA Q (transmitSNR P_a_star 1) H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 1)
          (matrixB Q (transmitSNR P_a_star 1) H_rb H_ar 1) w)
        (bobVec H_rb 1) (matrixCVec (transmitSNR P_a_star 1) H_rb H_ar H_ab
          (thetaCoeff Q β0 μ0) 1)) = 0 :=
      optimalPhaseNormalized_eigenLambda_fin_one_of_pos hE1 (by positivity) hbc1
    have hs1_β : (updateBlockAt Q P_a_star 1 P_r_max H_rb H_ar H_ab w 1 (β0, μ0)).1 = β0 := by
      rw [updateBlockAt_def]; dsimp only; simp [Q]
    have hs1_μ : (updateBlockAt Q P_a_star 1 P_r_max H_rb H_ar H_ab w 1 (β0, μ0)).2 = μ0 := by
      rw [updateBlockAt_def]; dsimp only; rw [hphase1]
      ext i; fin_cases i <;> simp [μ0]
    have hs1 : updateBlockAt Q P_a_star 1 P_r_max H_rb H_ar H_ab w 1 (β0, μ0) = (β0, μ0) :=
      Prod.ext hs1_β hs1_μ
    have hfr : (List.finRange 2) = [0, 1] := rfl
    rw [coordinateSweep_def, hfr, coordinateSweepList_cons, coordinateSweepList_cons,
      coordinateSweepList_nil, hs0, hs1]
  have hfixed_ao : ∀ w : ℂ,
      aoRound Q 10 P_r_max 100 (1 / 100) 1 1 H_rb H_rw H_ar H_ab H_aw w (β0, μ0, P_a_star) =
        (β0, μ0, P_a_star) := fun w ↦ by
    rw [aoRound_def]
    dsimp only
    rw [hfixed_sweep w, ← hopt_rb_eq]
  have hUw1_det : (willieSignalCov H_rw (thetaMatrix Q β1 μ1) H_ar H_aw).det.re = 1 := by
    rw [willieSignalCov_def, effectiveWillieChannel_def, hΘ₁_eq, Matrix.det_fin_one]
    simp [H_rw, H_ar, H_aw, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hM1_det : (willieNoiseCov H_rw (psiMatrix Q β1 μ1)).det.re = 100000001 := by
    rw [willieNoiseCov_def, hΨ₁_eq, Matrix.det_fin_one]
    simp [H_rw, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hkl1 : willieKLDivergence 100 10 1 H_rw (thetaMatrix Q β1 μ1)
      (psiMatrix Q β1 μ1) H_ar H_aw ≤ 2 * (1 / 100 : ℝ) ^ 2 := by
    rw [willieKLDivergence_def, willieSINR_def, hUw1_det, hM1_det, mul_one]
    have h1 := klDivergenceD01_le_mul (L := 100) (γ := 1 * 10 / 100000001)
      (by norm_num) (by norm_num)
    linarith
  have hPr1 : relayTransmitPower 10 1 H_rb (psiMatrix Q β1 μ1) ≤ P_r_max := by
    rw [relayTransmitPower_psiMatrix_eq_sum]
    simp only [Q, Finset.sum_singleton, hbv0]
    have hbn : ‖β1 0‖ = 1 / 2 := by norm_num [β1]
    rw [hbn]
    dsimp only [P_r_max]
    linarith
  have hfeas1 : IsFeasibleP1WithRelayBudget Q (1 / 100) 10 P_r_max 100 1 1 H_rb H_rw H_ar H_aw
      β1 μ1 10 := ⟨⟨hkl1, hβ1, by norm_num, le_rfl⟩, hPr1⟩
  have hR0_eq : bobNoiseCov H_rb Ψ₀ = Matrix.of fun _ _ ↦ (101 / 100 : ℂ) := by
    rw [bobNoiseCov_def, hΨ₀_eq]
    ext i j; fin_cases i; fin_cases j
    simp [H_rb, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
  have hR0_inv : (bobNoiseCov H_rb Ψ₀)⁻¹ = Matrix.of fun _ _ ↦ (100 / 101 : ℂ) := by
    apply Matrix.inv_eq_left_inv; rw [hR0_eq]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hUb0_eq : bobSignalCov H_rb Θ₀ H_ar H_ab =
      Matrix.of fun _ _ ↦ (90601 / 100 : ℂ) := by
    rw [bobSignalCov_def, effectiveBobChannel_def, hΘ₀_eq]
    ext i j; fin_cases i; fin_cases j
    simp [H_rb, H_ar, H_ab, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
  have hrate0 : bobCovertRate P_a_star 1 H_rb Θ₀ Ψ₀ H_ar H_ab =
      Real.logb 2 (1 + P_a_star * (90601 / 101)) := by
    rw [bobCovertRate_def, bobOmegaMatrix_def, hUb0_eq, hR0_inv, div_one, Matrix.det_fin_one,
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_one]
    simp only [Matrix.of_apply, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    congr 1; norm_num
  have hR1_eq : bobNoiseCov H_rb (psiMatrix Q β1 μ1) =
      Matrix.of fun _ _ ↦ (401 / 400 : ℂ) := by
    rw [bobNoiseCov_def, hΨ₁_eq]
    ext i j; fin_cases i; fin_cases j
    simp [H_rb, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
  have hR1_inv : (bobNoiseCov H_rb (psiMatrix Q β1 μ1))⁻¹ =
      Matrix.of fun _ _ ↦ (400 / 401 : ℂ) := by
    apply Matrix.inv_eq_left_inv; rw [hR1_eq]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hUb1_eq : bobSignalCov H_rb (thetaMatrix Q β1 μ1) H_ar H_ab =
      Matrix.of fun _ _ ↦ (40401 / 400 : ℂ) := by
    rw [bobSignalCov_def, effectiveBobChannel_def, hΘ₁_eq]
    ext i j; fin_cases i; fin_cases j
    simp [H_rb, H_ar, H_ab, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
  have hrate1 : bobCovertRate 10 1 H_rb (thetaMatrix Q β1 μ1) (psiMatrix Q β1 μ1) H_ar H_ab =
      Real.logb 2 (1 + 10 * (40401 / 401)) := by
    rw [bobCovertRate_def, bobOmegaMatrix_def, hUb1_eq, hR1_inv, div_one, Matrix.det_fin_one,
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_one]
    simp only [Matrix.of_apply, Complex.add_re, Complex.one_re, Complex.mul_re]
    congr 1; norm_num
  have hrate_lt : bobCovertRate P_a_star 1 H_rb Θ₀ Ψ₀ H_ar H_ab <
      bobCovertRate 10 1 H_rb (thetaMatrix Q β1 μ1) (psiMatrix Q β1 μ1) H_ar H_ab := by
    rw [hrate0, hrate1]
    exact Real.logb_lt_logb one_lt_two (by positivity) (by linarith)
  refine ⟨Q, 1 / 100, 10, P_r_max, 1, 1, (100 : ℕ), H_rb, H_rw, H_ar, H_ab, H_aw,
    β0, μ0, β1, μ1, 10,
    by simp [activeCount_def, Q], by norm_num, by norm_num, hPr_max_pos, by norm_num, zero_lt_one,
    zero_lt_one, rfl, hβ0, hβ1, hμ0, hμ1, hH_rb, hH_rw, hH_ar, hH_ab, one_ne_zero, ?_⟩
  rw [show ((100 : ℕ) : ℝ) = 100 by norm_num]
  exact ⟨hUw0_pos, hPstar_pos, hPstar_lt10, hopt_eq, hopt_rb_eq, hfixed_sweep, hfixed_ao,
    hfeas0, hfeas1, hrate_lt⟩

/-- Counterexample showing that Problem $\mathrm{(P3)}$ (Eqs. (18)–(20)) omits the covertness
constraint $\mathcal{D}_{01} \le 2\epsilon^2$: under all Section II standing hypotheses
($L \in \mathbb{N}_+$, $\sigma_b^2 = \sigma_w^2$, $[0, 2\pi)$ phases, all five channels nonzero,
positive Willie signal determinant) and starting from a configuration satisfying
`IsFeasibleP1WithRelayBudget` and `IsFeasibleP3`, for every modulus parameter $w \in \mathbb{C}$
the closed-form `(P3)`-optimal passive update at $n = 1 \notin \mathbb{Q}$ strictly increases
$f_0$ and preserves `IsFeasibleP3` and $P_r \le P_r^{\mathrm{max}}$, yet violates
$\mathcal{D}_{01} \le 2\epsilon^2$. -/
theorem errata_p3_omits_covertness_constraint :
    ∃ (Q : Finset (Fin 2)) (P_a ε P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
      (H_rb H_rw : Matrix (Fin 1) (Fin 2) ℂ) (H_ar : Matrix (Fin 2) (Fin 1) ℂ)
      (H_ab H_aw : Matrix (Fin 1) (Fin 1) ℂ) (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ) (n : Fin 2),
      activeCount Q = 1 ∧ 0 < P_a ∧ 0 < ε ∧ 0 < P_a_max ∧ 0 < P_r_max ∧ 0 < (L : ℝ) ∧
      0 < σ_b_sq ∧ 0 < σ_w_sq ∧ σ_b_sq = σ_w_sq ∧
      (∀ i : Fin 2, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      H_rb ≠ 0 ∧ H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_ab ≠ 0 ∧ H_aw ≠ 0 ∧ n ∉ Q ∧
      0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re ∧
      IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β μ P_a ∧
      IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n (thetaCoeff Q β μ n) ∧
      ∀ w : ℂ,
        let s' := updateBlockAt Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w n (β, μ)
        IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb s'.1 n (thetaCoeff Q s'.1 s'.2 n) ∧
        covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab ≤
          covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q s'.1 s'.2) (psiMatrix Q s'.1 s'.2)
            H_ar H_ab ∧
        2 * ε ^ 2 < willieKLDivergence (L : ℝ) P_a σ_w_sq H_rw (thetaMatrix Q s'.1 s'.2)
          (psiMatrix Q s'.1 s'.2) H_ar H_aw ∧
        ¬ IsFeasibleP1 Q ε P_a_max (L : ℝ) σ_w_sq H_rw H_ar H_aw s'.1 s'.2 P_a ∧
        ¬ IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
          s'.1 s'.2 P_a := by
  let Q : Finset (Fin 2) := {0}
  let H_rb : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let H_rw : Matrix (Fin 1) (Fin 2) ℂ := H_rb
  let H_ar : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let H_ab : Matrix (Fin 1) (Fin 1) ℂ := 1
  let H_aw : Matrix (Fin 1) (Fin 1) ℂ := 1
  let β0 : Fin 2 → ℂ := fun _ ↦ 1
  let μ0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else Real.pi
  have hH_rb : H_rb ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_rb] at this
  have hH_ar : H_ar ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_ar] at this
  have hβ0 : HasUnitPassiveModulus Q β0 := hasUnitPassiveModulus_of_norm_eq_one Q (fun _ ↦ norm_one)
  have hμ0 : ∀ i : Fin 2, μ0 i ∈ Set.Ico 0 (2 * Real.pi) := fun i ↦ by
    fin_cases i
    · change (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi)
      exact ⟨le_rfl, Real.two_pi_pos⟩
    · change Real.pi ∈ Set.Ico 0 (2 * Real.pi)
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hpi : phaseFactor Real.pi = -1 := by
    rw [phaseFactor_def, mul_comm, Complex.exp_pi_mul_I]
  have hΘ₀_eq : thetaMatrix Q β0 μ0 =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else -1) := by
    rw [thetaMatrix_def]
    exact congrArg Matrix.diagonal (funext fun j ↦ by fin_cases j <;> simp [Q, β0, μ0, hpi])
  have hΨ₀_eq : psiMatrix Q β0 μ0 =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else 0) := by
    rw [psiMatrix_def]
    exact congrArg Matrix.diagonal (funext fun j ↦ by fin_cases j <;> simp [Q, β0, μ0])
  have hUw0_det : (willieSignalCov H_rw (thetaMatrix Q β0 μ0) H_ar H_aw).det.re = 1 := by
    rw [willieSignalCov_def, effectiveWillieChannel_def, hΘ₀_eq, Matrix.det_fin_one]
    simp [H_rw, H_rb, H_ar, H_aw, Matrix.mul_apply, Fin.sum_univ_two]
  have hUw0_pos : 0 < (willieSignalCov H_rw (thetaMatrix Q β0 μ0) H_ar H_aw).det.re := by
    rw [hUw0_det]; norm_num
  have hM0_det : (willieNoiseCov H_rw (psiMatrix Q β0 μ0)).det.re = 2 := by
    rw [willieNoiseCov_def, hΨ₀_eq, Matrix.det_fin_one]
    simp [H_rw, H_rb, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hkl0 : willieKLDivergence ((1 : ℕ) : ℝ) 1 1 H_rw (thetaMatrix Q β0 μ0)
      (psiMatrix Q β0 μ0) H_ar H_aw ≤ 2 * (1 / 2 : ℝ) ^ 2 := by
    rw [willieKLDivergence_def, Nat.cast_one, klDivergenceD01_def, willieSINR_def,
      hUw0_det, hM0_det]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at hlog ⊢; linarith
  have hPr0 : relayTransmitPower 1 1 H_rb (psiMatrix Q β0 μ0) ≤ 2 := by
    rw [relayTransmitPower_psiMatrix_eq_sum]
    simp [Q, bobVecNormSq_def, H_rb, β0]; norm_num
  have hfeas0 : IsFeasibleP1WithRelayBudget Q (1 / 2) 1 2 ((1 : ℕ) : ℝ) 1 1 H_rb H_rw H_ar H_aw
      β0 μ0 1 := ⟨⟨hkl0, hβ0, zero_le_one, le_rfl⟩, hPr0⟩
  have hfeasP3_0 : IsFeasibleP3 Q 1 1 2 H_rb β0 1 (thetaCoeff Q β0 μ0 1) :=
    isFeasibleP3_thetaCoeff_of_relayBudget zero_le_one zero_lt_one H_rb β0 μ0 hPr0 1
  have h1_notMem : (1 : Fin 2) ∉ Q := by simp [Q]
  have hθ0_eq : thetaCoeff Q β0 μ0 = fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else -1 :=
    funext fun j ↦ by fin_cases j <;> simp [Q, β0, μ0, hpi]
  have hR1 : remChannel H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 1 =
      Matrix.of fun _ _ ↦ (2 : ℂ) := by
    rw [remChannel_def, hθ0_eq]
    ext i j; fin_cases i; fin_cases j
    simp [H_rb, H_ar, H_ab, outerProd_apply, bobVec_apply, aliceVec_apply]; norm_num
  have hbc : star (matrixCVec (transmitSNR 1 1) H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 1 0) *
      bobVec H_rb 1 0 = ((2 : ℝ) : ℂ) := by
    rw [matrixCVec_def, hR1, transmitSNR_def, div_one]
    simp [Matrix.mulVec, dotProduct, bobVec_apply, aliceVec_apply, H_rb, H_ar]
  refine ⟨Q, 1, 1 / 2, 1, 2, 1, 1, (1 : ℕ), H_rb, H_rw, H_ar, H_ab, H_aw, β0, μ0, 1,
    by simp [activeCount_def, Q], zero_lt_one, by norm_num, zero_lt_one, by norm_num, by norm_num,
    zero_lt_one, zero_lt_one, rfl, hμ0, hH_rb, hH_rb, hH_ar, one_ne_zero, one_ne_zero, h1_notMem,
    hUw0_pos, hfeas0, hfeasP3_0, ?_⟩
  intro w
  dsimp only
  set s' := updateBlockAt Q 1 1 2 H_rb H_ar H_ab w 1 (β0, μ0)
  have hs'_β : s'.1 = β0 := by simp [s', updateBlockAt_def, h1_notMem]
  have hE1 : (matrixE (matrixA Q (transmitSNR 1 1) H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 1)
      (matrixB Q (transmitSNR 1 1) H_rb H_ar 1) w).PosDef :=
    posDef_matrixE
      (posDef_matrixA Q (transmitSNR_nonneg zero_le_one zero_lt_one) H_rb H_ar H_ab _ 1)
      (posSemidef_matrixB Q (transmitSNR_nonneg zero_le_one zero_lt_one) H_rb H_ar 1) w
  have hphase_eq : optimalPhaseNormalized (eigenLambda
      (matrixE (matrixA Q (transmitSNR 1 1) H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 1)
        (matrixB Q (transmitSNR 1 1) H_rb H_ar 1) w)
      (bobVec H_rb 1) (matrixCVec (transmitSNR 1 1) H_rb H_ar H_ab (thetaCoeff Q β0 μ0) 1)) =
      0 :=
    optimalPhaseNormalized_eigenLambda_fin_one_of_pos hE1 (by norm_num) hbc
  have hs'_μ1 : phaseFactor (s'.2 1) = 1 := by
    have hμ1_val : s'.2 1 = 0 := by
      change (updateBlockAt Q 1 1 2 H_rb H_ar H_ab w 1 (β0, μ0)).2 1 = 0
      rw [updateBlockAt_def]
      dsimp only
      rw [Function.update_self, hphase_eq]
    rw [hμ1_val, phaseFactor_zero]
  have hs'_μ0 : s'.2 0 = 0 := by
    simp [s', updateBlockAt_def, μ0]
  have hΘ'_eq : thetaMatrix Q s'.1 s'.2 = 1 := by
    rw [thetaMatrix_def, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun j ↦ by
      fin_cases j <;> simp [hs'_β, Q, β0, hs'_μ0, hs'_μ1])
  have hΨ'_eq : psiMatrix Q s'.1 s'.2 = psiMatrix Q β0 μ0 := by
    rw [psiMatrix_def, psiMatrix_def]
    exact congrArg Matrix.diagonal (funext fun j ↦ by
      fin_cases j <;> simp [hs'_β, Q, β0, hs'_μ0, μ0])
  have hUw'_det : (willieSignalCov H_rw (thetaMatrix Q s'.1 s'.2) H_ar H_aw).det.re = 9 := by
    rw [willieSignalCov_def, effectiveWillieChannel_def, hΘ'_eq, Matrix.det_fin_one]
    simp [H_rw, H_rb, H_ar, H_aw, Matrix.mul_apply]; norm_num
  have hM'_det : (willieNoiseCov H_rw (psiMatrix Q s'.1 s'.2)).det.re = 2 := by
    rw [hΨ'_eq, hM0_det]
  have hkl_gt : 2 * (1 / 2 : ℝ) ^ 2 < willieKLDivergence ((1 : ℕ) : ℝ) 1 1 H_rw
      (thetaMatrix Q s'.1 s'.2) (psiMatrix Q s'.1 s'.2) H_ar H_aw := by
    rw [willieKLDivergence_def, Nat.cast_one, klDivergenceD01_def, willieSINR_def,
      hUw'_det, hM'_det]
    have hlog4 : Real.log 4 < Real.log (1 + 9 / 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have h2 : (1 / 2 : ℝ) < 2 * Real.log 2 - (9 / 2 : ℝ) / (1 + 9 / 2) := by
      linarith [Real.log_two_gt_d9]
    norm_num at h2 ⊢
    linarith
  obtain ⟨_, _, hPr', hrate'⟩ :=
    covertRateUpperBound_le_updateBlockAt Q zero_le_one zero_lt_one H_rb H_ar H_ab w 1
      (state := (β0, μ0)) hβ0 hPr0
  have hfeasP3' : IsFeasibleP3 Q 1 1 2 H_rb s'.1 1 (thetaCoeff Q s'.1 s'.2 1) :=
    isFeasibleP3_thetaCoeff_of_relayBudget zero_le_one zero_lt_one H_rb s'.1 s'.2 hPr' 1
  have hnot1 : ¬ IsFeasibleP1 Q (1 / 2) 1 ((1 : ℕ) : ℝ) 1 H_rw H_ar H_aw s'.1 s'.2 1 :=
    fun h1 ↦ by
      rw [isFeasibleP1_iff] at h1; linarith [h1.1]
  have hnot2 : ¬ IsFeasibleP1WithRelayBudget Q (1 / 2) 1 2 ((1 : ℕ) : ℝ) 1 1 H_rb H_rw H_ar H_aw
      s'.1 s'.2 1 := fun h1 ↦ by
    rw [isFeasibleP1WithRelayBudget_iff, isFeasibleP1_iff] at h1; linarith [h1.1.1]
  exact ⟨hfeasP3', hrate', hkl_gt, hnot1, hnot2⟩

end Papers.arxiv_2203_12223

end

namespace Papers.arxiv_2203_12223

/-- Direct negated-universal refutation of Problems $\mathrm{(P1)}$ and $\mathrm{(P2)}$ without
the relay power budget $P_r \le P_r^{\mathrm{max}}$: under all Section II standing hypotheses
($L \in \mathbb{N}_+$, $\sigma_b^2 = \sigma_w^2$, $[0, 2\pi)$ phases, all five channels nonzero,
$P_a > 0$, positive Willie signal determinant), there exist instances in which `IsFeasibleP1` fails
to bound `relayTransmitPower`, `covertRateUpperBound`, or satisfy `IsFeasibleP1WithRelayBudget`.
-/
public theorem errata_p1_p2_omits_relay_budget_disproof :
    ¬ (∀ (Q : Finset (Fin 1)) (ε P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
        (H_rb H_rw H_ar H_ab H_aw : Matrix (Fin 1) (Fin 1) ℂ),
        activeCount Q = 1 → 0 < ε → 0 < P_a_max → 0 < P_r_max → 0 < (L : ℝ) →
        0 < σ_b_sq → 0 < σ_w_sq → σ_b_sq = σ_w_sq →
        H_rb ≠ 0 → H_rw ≠ 0 → H_ar ≠ 0 → H_ab ≠ 0 → H_aw ≠ 0 →
        ∃ M : ℝ, ∀ (β : Fin 1 → ℂ) (μ : Fin 1 → ℝ) (P_a : ℝ),
          0 < P_a → (∀ i : Fin 1, μ i ∈ Set.Ico 0 (2 * Real.pi)) →
          0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re →
          IsFeasibleP1 Q ε P_a_max (L : ℝ) σ_w_sq H_rw H_ar H_aw β μ P_a →
          relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ≤ M ∨
          covertRateUpperBound P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ)
            H_ar H_ab ≤ M ∨
          IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq
            H_rb H_rw H_ar H_aw β μ P_a) := by
  intro hAll
  rcases errata_p1_p2_omits_relay_budget with
    ⟨Q, ε, P_a_max, σ_b_sq, σ_w_sq, L, H_rb, H_rw, H_ar, H_ab, H_aw,
      hcnt, hε, hPam, hL, hσb, hσw, hσeq, hrb, hrw, har, hab, haw, hfor⟩
  obtain ⟨M, hM⟩ := hAll Q ε P_a_max 1 σ_b_sq σ_w_sq L H_rb H_rw H_ar H_ab H_aw
    hcnt hε hPam zero_lt_one hL hσb hσw hσeq hrb hrw har hab haw
  obtain ⟨β, μ, P_a, hPa, hμ, hUw, hfeas, hPrM, hrateM, hnotrb⟩ := hfor 1 M zero_lt_one
  rcases hM β μ P_a hPa hμ hUw hfeas with h1 | h2 | h3
  · linarith
  · linarith
  · exact hnotrb h3

/-- Direct negated-universal refutation of Section III-D (line 390)'s assertion that $P_a$ does
not affect the optimization of $\mathbf{\Theta}$: under all Section II–IV standing hypotheses
and joint feasibility `IsFeasibleP1WithRelayBudget`, it is false that every multi-antenna
configuration yields the same optimal active amplitude, optimal normalized passive phase, and
`coordinateSweep` output at two transmit powers $P_{a,1} < P_{a,2}$. -/
public theorem errata_line390_Pa_affects_theta_disproof :
    ¬ (∀ (Q : Finset (Fin 2)) (ε P_a1 P_a2 P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
        (H_rb H_rw H_ar H_ab H_aw : Matrix (Fin 2) (Fin 2) ℂ)
        (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ) (w : ℂ),
        activeCount Q = 1 → 0 < ε → 0 < P_a1 → P_a1 < P_a2 → P_a2 ≤ P_a_max →
        0 < P_r_max → 0 < (L : ℝ) → 0 < σ_b_sq → 0 < σ_w_sq → σ_b_sq = σ_w_sq →
        HasUnitPassiveModulus Q β → (∀ i : Fin 2, μ i ∈ Set.Ico 0 (2 * Real.pi)) →
        H_rb ≠ 0 → H_rw ≠ 0 → H_ar ≠ 0 → H_ab ≠ 0 → H_aw ≠ 0 →
        0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re →
        IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
          β μ P_a1 →
        IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
          β μ P_a2 →
        optimalActiveAmplitude Q P_a1 σ_b_sq P_r_max H_rb β 0 =
          optimalActiveAmplitude Q P_a2 σ_b_sq P_r_max H_rb β 0 ∧
        (let θ := thetaCoeff Q β μ
        let A1 := matrixA Q (transmitSNR P_a1 σ_b_sq) H_rb H_ar H_ab θ 1
        let B1 := matrixB Q (transmitSNR P_a1 σ_b_sq) H_rb H_ar 1
        let A2 := matrixA Q (transmitSNR P_a2 σ_b_sq) H_rb H_ar H_ab θ 1
        let B2 := matrixB Q (transmitSNR P_a2 σ_b_sq) H_rb H_ar 1
        let lam1 := eigenLambda (matrixE A1 B1 w) (bobVec H_rb 1)
          (matrixCVec (transmitSNR P_a1 σ_b_sq) H_rb H_ar H_ab θ 1)
        let lam2 := eigenLambda (matrixE A2 B2 w) (bobVec H_rb 1)
          (matrixCVec (transmitSNR P_a2 σ_b_sq) H_rb H_ar H_ab θ 1)
        optimalPhaseNormalized lam1 = optimalPhaseNormalized lam2) ∧
        (coordinateSweep Q P_a1 σ_b_sq P_r_max H_rb H_ar H_ab w (β, μ)).1 =
          (coordinateSweep Q P_a2 σ_b_sq P_r_max H_rb H_ar H_ab w (β, μ)).1) := by
  intro hAll
  rcases errata_line390_Pa_affects_theta_counterexample with
    ⟨Q, ε, P_a1, P_a2, P_a_max, P_r_max, σ_b_sq, σ_w_sq, L, H_rb, H_rw, H_ar, H_ab, H_aw, β, μ,
      hcnt, hε, h1, h12, h2m, hPr, hL, hσb, hσw, hσeq, hβ, hμ, hrb, hrw, har, hab, haw, hUw,
      hf1, hf2, hamp, hfor⟩
  exact (hfor 1).1 (hAll Q ε P_a1 P_a2 P_a_max P_r_max σ_b_sq σ_w_sq L H_rb H_rw H_ar H_ab H_aw
    β μ 1 hcnt hε h1 h12 h2m hPr hL hσb hσw hσeq hβ hμ hrb hrw har hab haw hUw hf1 hf2).2.1

/-- Direct negated-universal refutation of Section III-D (line 390)'s assertion that
$P_a^*$ for a given $\mathbf{\Theta}$ is the global optimal solution: under all Section II–IV
standing hypotheses, normalized $[0, 2\pi)$ phases, joint feasibility
`IsFeasibleP1WithRelayBudget`, and exact `coordinateSweep`/`aoRound` fixed-point stationarity, it
is false that `P_a_star` achieves at least the Bob covert rate of every jointly feasible
configuration. -/
public theorem errata_line390_not_global_optimal_disproof :
    ¬ (∀ (Q : Finset (Fin 2)) (ε P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
        (H_rb H_rw : Matrix (Fin 1) (Fin 2) ℂ) (H_ar : Matrix (Fin 2) (Fin 1) ℂ)
        (H_ab H_aw : Matrix (Fin 1) (Fin 1) ℂ) (β₀ : Fin 2 → ℂ) (μ₀ : Fin 2 → ℝ)
        (β₁ : Fin 2 → ℂ) (μ₁ : Fin 2 → ℝ) (P_a₁ : ℝ),
        activeCount Q = 1 → 0 < ε → 0 < P_a_max → 0 < P_r_max → 0 < (L : ℝ) → 0 < σ_b_sq →
        0 < σ_w_sq → σ_b_sq = σ_w_sq →
        HasUnitPassiveModulus Q β₀ → HasUnitPassiveModulus Q β₁ →
        (∀ i : Fin 2, μ₀ i ∈ Set.Ico 0 (2 * Real.pi)) →
        (∀ i : Fin 2, μ₁ i ∈ Set.Ico 0 (2 * Real.pi)) →
        H_rb ≠ 0 → H_rw ≠ 0 → H_ar ≠ 0 → H_ab ≠ 0 → H_aw ≠ 0 →
        let Θ₀ := thetaMatrix Q β₀ μ₀
        let Ψ₀ := psiMatrix Q β₀ μ₀
        let P_a_star := covertPowerThreshold (L : ℝ) ε σ_w_sq H_rw Θ₀ Ψ₀ H_ar H_aw
        0 < (willieSignalCov H_rw Θ₀ H_ar H_aw).det.re →
        0 < P_a_star → P_a_star < P_a_max →
        P_a_star = optimalTransmitPower P_a_max (L : ℝ) ε σ_w_sq H_rw Θ₀ Ψ₀ H_ar H_aw →
        P_a_star = optimalTransmitPowerWithRelayBudget Q P_a_max P_r_max (L : ℝ) ε σ_b_sq σ_w_sq
          H_rb H_rw H_ar H_aw β₀ μ₀ →
        (∀ w : ℂ, coordinateSweep Q P_a_star σ_b_sq P_r_max H_rb H_ar H_ab w (β₀, μ₀) =
          (β₀, μ₀)) →
        (∀ w : ℂ, aoRound Q P_a_max P_r_max (L : ℝ) ε σ_b_sq σ_w_sq H_rb H_rw H_ar H_ab H_aw w
          (β₀, μ₀, P_a_star) = (β₀, μ₀, P_a_star)) →
        IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
          β₀ μ₀ P_a_star →
        IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
          β₁ μ₁ P_a₁ →
        bobCovertRate P_a₁ σ_b_sq H_rb (thetaMatrix Q β₁ μ₁) (psiMatrix Q β₁ μ₁) H_ar H_ab ≤
          bobCovertRate P_a_star σ_b_sq H_rb Θ₀ Ψ₀ H_ar H_ab) := by
  intro hAll
  rcases errata_line390_not_global_optimal_counterexample with
    ⟨Q, ε, P_a_max, P_r_max, σ_b_sq, σ_w_sq, L, H_rb, H_rw, H_ar, H_ab, H_aw, β₀, μ₀, β₁, μ₁,
      P_a₁, hcnt, hε, hPa, hPr, hL, hσb, hσw, hσeq, hβ0, hβ1, hμ0, hμ1, hrb, hrw, har, hab, haw,
      hUw, hPpos, hPlt, hopt, hrbopt, hsweep, hao, hf0, hf1, hlt⟩
  exact absurd (hAll Q ε P_a_max P_r_max σ_b_sq σ_w_sq L H_rb H_rw H_ar H_ab H_aw β₀ μ₀ β₁ μ₁
    P_a₁ hcnt hε hPa hPr hL hσb hσw hσeq hβ0 hβ1 hμ0 hμ1 hrb hrw har hab haw hUw hPpos hPlt
    hopt hrbopt hsweep hao hf0 hf1) (not_le_of_gt hlt)

/-- Direct negated-universal refutation of Problem $\mathrm{(P3)}$ omitting the covertness
constraint $\mathcal{D}_{01} \le 2\epsilon^2$: under all Section II standing hypotheses
($L \in \mathbb{N}_+$, $\sigma_b^2 = \sigma_w^2$, $[0, 2\pi)$ phases, all five channels nonzero,
positive Willie signal determinant), joint feasibility of `IsFeasibleP1WithRelayBudget` and
`IsFeasibleP3` does not guarantee that a `(P3)`-optimal coordinate update `updateBlockAt` remains
feasible for `IsFeasibleP1` or `IsFeasibleP1WithRelayBudget`. -/
public theorem errata_p3_omits_covertness_constraint_disproof :
    ¬ (∀ (Q : Finset (Fin 2)) (P_a ε P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
        (H_rb H_rw : Matrix (Fin 1) (Fin 2) ℂ) (H_ar : Matrix (Fin 2) (Fin 1) ℂ)
        (H_ab H_aw : Matrix (Fin 1) (Fin 1) ℂ) (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ) (n : Fin 2)
        (w : ℂ),
        activeCount Q = 1 → 0 < P_a → 0 < ε → 0 < P_a_max → 0 < P_r_max →
        0 < (L : ℝ) → 0 < σ_b_sq → 0 < σ_w_sq → σ_b_sq = σ_w_sq →
        (∀ i : Fin 2, μ i ∈ Set.Ico 0 (2 * Real.pi)) →
        H_rb ≠ 0 → H_rw ≠ 0 → H_ar ≠ 0 → H_ab ≠ 0 → H_aw ≠ 0 → n ∉ Q →
        0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re →
        IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq
          H_rb H_rw H_ar H_aw β μ P_a →
        IsFeasibleP3 Q P_a σ_b_sq P_r_max H_rb β n (thetaCoeff Q β μ n) →
        let s' := updateBlockAt Q P_a σ_b_sq P_r_max H_rb H_ar H_ab w n (β, μ)
        IsFeasibleP1 Q ε P_a_max (L : ℝ) σ_w_sq H_rw H_ar H_aw s'.1 s'.2 P_a ∨
        IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq
          H_rb H_rw H_ar H_aw s'.1 s'.2 P_a) := by
  intro hAll
  rcases errata_p3_omits_covertness_constraint with
    ⟨Q, P_a, ε, P_a_max, P_r_max, σ_b_sq, σ_w_sq, L, H_rb, H_rw, H_ar, H_ab, H_aw, β, μ, n,
      hcnt, hPa, hε, hPam, hPrm, hL, hσb, hσw, hσeq, hμ, hrb, hrw, har, hab, haw, hnQ, hUw,
      hfeas1, hfeas3, hfor⟩
  obtain ⟨_, _, _, hnot1, hnot2⟩ := hfor 1
  rcases hAll Q P_a ε P_a_max P_r_max σ_b_sq σ_w_sq L H_rb H_rw H_ar H_ab H_aw β μ n 1
    hcnt hPa hε hPam hPrm hL hσb hσw hσeq hμ hrb hrw har hab haw hnQ hUw hfeas1 hfeas3 with
    h1 | h2
  · exact hnot1 h1
  · exact hnot2 h2

end Papers.arxiv_2203_12223
