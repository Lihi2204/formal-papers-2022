module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyu Wang, Tiejun Lv, Jie Zeng, Wei Ni,
   "Placement and Resource Allocation of Wireless-Powered Multiantenna UAV for Energy-Efficient
   Multiuser NOMA", arXiv:2204.09350 (v1), https://arxiv.org/abs/2204.09350. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_09350.IntraPairGame
public import Papers.arxiv_2204_09350.PowerTimeErrata
public import Papers.arxiv_2204_09350.UAVPlacement

import Mathlib.Topology.Order.Compact

/-!
# Section III-D & Appendix C: Block Coordinate Descent Steps and Stepwise Monotonicity

Formalization of the three-block coordinate-descent (BCD) updates of Algorithm 4 (`algorithm4`),
the stepwise energy-efficiency monotonicity inequalities (`EQ:AP4-1`–`EQ:AP4-final`) from
Appendix C, and concrete counterexamples documenting the objective mismatch in `EQ:AP4-1` under
`IsOptimalP2` and constraint dropping in `equP5` (`arXiv:2204.09350v1`, Section III-D and
Appendix C).

## Main declarations

* `Papers.arxiv_2204_09350.IsFeasibleAlphaBlockP1`,
  `Papers.arxiv_2204_09350.IsOptimalAlphaBlockP1`,
  `Papers.arxiv_2204_09350.IsOptimalPlacementBlockP1`: feasible and optimal coordinate-block
  slices of joint problem $\mathbf{P1}$ for the intra-pair NOMA coefficients $\{\alpha_{n,k}\}$ and
  the UAV horizontal placement $(x_0, y_0)$.
* `Papers.arxiv_2204_09350.sumThroughput_mono_alpha_of_gain_le`,
  `Papers.arxiv_2204_09350.energyEfficiency_mono_alpha_of_gain_le`,
  `Papers.arxiv_2204_09350.energyEfficiency_strictMono_alpha_of_gain_lt`,
  `Papers.arxiv_2204_09350.isOptimalAlphaBlockP1_half`: monotonicity of $R_{\mathrm{sum}}$ and
  $\Xi_{\mathrm{EE}}$ in $\alpha_{n,0}$ when $|h_{n,1}|^2 \le |h_{n,0}|^2$ and closed-form
  optimality of $\alpha_{n,k} = 1/2$.
* `Papers.arxiv_2204_09350.algorithm4_step3_mono_ee`,
  `Papers.arxiv_2204_09350.algorithm4_step4_two_step_chain`,
  `Papers.arxiv_2204_09350.algorithm4_step5_mono_ee`,
  `Papers.arxiv_2204_09350.algorithm4_step5_feasible_mono_ee`,
  `Papers.arxiv_2204_09350.IsAlgorithm4Step`,
  `Papers.arxiv_2204_09350.algorithm4_iter_mono_ee`: repaired Appendix C stepwise chains
  (`EQ:AP4-1`, `EQ:AP4-2`, `EQ:AP4-3`, and `EQ:AP4-final`).
* `Papers.arxiv_2204_09350.exists_isOptimalP2_decreases_ee`,
  `Papers.arxiv_2204_09350.exists_isOptimalP5_not_isFeasibleP1`: concrete counterexamples showing
  that globally solving $\mathbf{P2}$ (`IsOptimalP2`) can strictly decrease $\Xi_{\mathrm{EE}}$
  and that globally solving unconstrained box subproblem $\mathbf{P5}$ (`IsOptimalP5`) can leave
  the $\mathbf{P1}$ feasible region by violating `C1`.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-D (`ll. 824–858`, Algorithm 4 `algorithm4`): `IsFeasibleAlphaBlockP1`,
    `IsOptimalAlphaBlockP1`, `IsOptimalPlacementBlockP1`, `IsAlgorithm4Step`.
  * Appendix C (`ll. 1160–1210`, `EQ:AP4-1`–`EQ:AP4-final`): `algorithm4_step3_mono_ee`,
    `algorithm4_step4_two_step_chain`, `algorithm4_step5_mono_ee`,
    `algorithm4_step5_feasible_mono_ee`, `algorithm4_iter_mono_ee`.

## Formalization Notes

* **Appendix C `EQ:AP4-1` (`ll. 1163–1172`)**: `equP2` maximizes the sum of per-user fractional
  utilities $\Pi$ (`intraPairEE`) with user-power-dependent denominators rather than the
  $\alpha$-slice of $\Xi_{\mathrm{EE}}$; `exists_isOptimalP2_decreases_ee` constructs a
  $\mathbf{P1}$-feasible network with $|h_{0,0}|^2 > |h_{0,1}|^2$ on which a global maximizer of
  $\mathbf{P2}$ exists and every global maximizer strictly decreases $\Xi_{\mathrm{EE}}$.
* **Section III-D Step 5 (`l. 852`) & Appendix C `EQ:AP4-3` (`ll. 1188–1197`)**: `equP5` imposes
  only box constraints `C5`–`C6` and omits harvested-power and rate constraints `C1`, `C3`, `C4`;
  `exists_isOptimalP5_not_isFeasibleP1` exhibits a $\mathbf{P1}$-feasible state from which every
  global maximizer of $\mathbf{P5}$ violates `C1`.
-/

@[expose] public section

namespace Papers.arxiv_2204_09350

section BlockSlicesAndAlphaMonotonicity

/-- Feasibility predicate for the intra-pair NOMA coefficient block $\{\alpha_{n,k}\}$ of problem
$\mathbf{P1}$ at fixed $(x_0, y_0, \tau, \mathbf{w}_{PU}, \mathbf{q}, p)$: QoS rate constraints
`C3`–`C4`, nonnegativity, unit-sum `C7`, and SIC decoding order $\alpha_{n,0} \le \alpha_{n,1}$. -/
def IsFeasibleAlphaBlockP1 (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) : Prop :=
  (∀ n, net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q p α n)) ∧
    (∀ n, net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) ∧
    (∀ n k, 0 ≤ α n k) ∧
    (∀ n, α n 0 + α n 1 = 1) ∧
    (∀ n, α n 0 ≤ α n 1)

/-- Definitional equation for `Papers.arxiv_2204_09350.IsFeasibleAlphaBlockP1`. -/
theorem isFeasibleAlphaBlockP1_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    IsFeasibleAlphaBlockP1 net x₀ y₀ q p α =
      ((∀ n, net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q p α n)) ∧
        (∀ n, net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) ∧
        (∀ n k, 0 ≤ α n k) ∧
        (∀ n, α n 0 + α n 1 = 1) ∧
        (∀ n, α n 0 ≤ α n 1)) :=
  rfl

@[simp, grind =]
theorem isFeasibleAlphaBlockP1_iff (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    IsFeasibleAlphaBlockP1 net x₀ y₀ q p α ↔
      (∀ n, net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q p α n)) ∧
        (∀ n, net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) ∧
        (∀ n k, 0 ≤ α n k) ∧
        (∀ n, α n 0 + α n 1 = 1) ∧
        (∀ n, α n 0 ≤ α n 1) :=
  Iff.rfl

/-- Projection of joint $\mathbf{P1}$ feasibility onto `IsFeasibleAlphaBlockP1`. -/
theorem IsFeasibleP1.to_isFeasibleAlphaBlockP1 {net : NomaNetwork} {x₀ y₀ τ : ℝ}
    {wPU : EuclideanSpace ℂ (Fin net.numAntennas)}
    {q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)}
    {p : Fin net.numPairs → ℝ} {α : Fin net.numPairs → Fin 2 → ℝ}
    (h : IsFeasibleP1 net x₀ y₀ τ wPU q p α) :
    IsFeasibleAlphaBlockP1 net x₀ y₀ q p α := by
  rcases h with ⟨_, _, _, hcc, hce, _, _, hα0, hαsum, hαle, _⟩
  exact ⟨hcc, hce, hα0, hαsum, hαle⟩

/-- Updating $\alpha$ to any `IsFeasibleAlphaBlockP1` matrix preserves joint $\mathbf{P1}$
feasibility. -/
theorem IsFeasibleP1.update_alpha {net : NomaNetwork} {x₀ y₀ τ : ℝ}
    {wPU : EuclideanSpace ℂ (Fin net.numAntennas)}
    {q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)}
    {p : Fin net.numPairs → ℝ} {α α' : Fin net.numPairs → Fin 2 → ℝ}
    (h : IsFeasibleP1 net x₀ y₀ τ wPU q p α)
    (hα' : IsFeasibleAlphaBlockP1 net x₀ y₀ q p α') :
    IsFeasibleP1 net x₀ y₀ τ wPU q p α' := by
  rcases h with ⟨hp, hpt, htau, _, _, hx, hy, _, _, _, hpac⟩
  rcases hα' with ⟨hcc', hce', hα0', hαsum', hαle'⟩
  exact ⟨hp, hpt, htau, hcc', hce', hx, hy, hα0', hαsum', hαle', hpac⟩

/-- Updating $(p, \tau)$ to any `IsFeasibleP3` pair preserves joint $\mathbf{P1}$ feasibility. -/
theorem IsFeasibleP1.update_powerTime {net : NomaNetwork} {x₀ y₀ τ τ' : ℝ}
    {wPU : EuclideanSpace ℂ (Fin net.numAntennas)}
    {q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)}
    {p p' : Fin net.numPairs → ℝ} {α : Fin net.numPairs → Fin 2 → ℝ}
    (h : IsFeasibleP1 net x₀ y₀ τ wPU q p α)
    (hp' : IsFeasibleP3 net x₀ y₀ wPU q α p' τ') :
    IsFeasibleP1 net x₀ y₀ τ' wPU q p' α := by
  rw [isFeasibleP1_iff_isFeasibleP3_and] at h ⊢
  exact ⟨hp', h.2⟩

/-- Global optimality predicate for the $\alpha$-block slice of problem $\mathbf{P1}$. -/
def IsOptimalAlphaBlockP1 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) : Prop :=
  IsFeasibleAlphaBlockP1 net x₀ y₀ q p α ∧
    ∀ α', IsFeasibleAlphaBlockP1 net x₀ y₀ q p α' →
      energyEfficiency net x₀ y₀ τ wPU q p α' ≤ energyEfficiency net x₀ y₀ τ wPU q p α

/-- Definitional equation for `Papers.arxiv_2204_09350.IsOptimalAlphaBlockP1`. -/
theorem isOptimalAlphaBlockP1_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    IsOptimalAlphaBlockP1 net x₀ y₀ τ wPU q p α =
      (IsFeasibleAlphaBlockP1 net x₀ y₀ q p α ∧
        ∀ α', IsFeasibleAlphaBlockP1 net x₀ y₀ q p α' →
          energyEfficiency net x₀ y₀ τ wPU q p α' ≤
            energyEfficiency net x₀ y₀ τ wPU q p α) :=
  rfl

@[simp, grind =]
theorem isOptimalAlphaBlockP1_iff (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    IsOptimalAlphaBlockP1 net x₀ y₀ τ wPU q p α ↔
      IsFeasibleAlphaBlockP1 net x₀ y₀ q p α ∧
        ∀ α', IsFeasibleAlphaBlockP1 net x₀ y₀ q p α' →
          energyEfficiency net x₀ y₀ τ wPU q p α' ≤
            energyEfficiency net x₀ y₀ τ wPU q p α :=
  Iff.rfl

/-- Global optimality predicate for the UAV placement $(x_0, y_0)$ block slice of problem
$\mathbf{P1}$, retaining joint $\mathbf{P1}$ feasibility (`C1`–`C8`). -/
def IsOptimalPlacementBlockP1 (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ : ℝ) : Prop :=
  IsFeasibleP1 net x₀ y₀ τ wPU q p α ∧
    ∀ x₀' y₀', IsFeasibleP1 net x₀' y₀' τ wPU q p α →
      energyEfficiency net x₀' y₀' τ wPU q p α ≤ energyEfficiency net x₀ y₀ τ wPU q p α

/-- Definitional equation for `Papers.arxiv_2204_09350.IsOptimalPlacementBlockP1`. -/
theorem isOptimalPlacementBlockP1_def (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ : ℝ) :
    IsOptimalPlacementBlockP1 net τ wPU q p α x₀ y₀ =
      (IsFeasibleP1 net x₀ y₀ τ wPU q p α ∧
        ∀ x₀' y₀', IsFeasibleP1 net x₀' y₀' τ wPU q p α →
          energyEfficiency net x₀' y₀' τ wPU q p α ≤
            energyEfficiency net x₀ y₀ τ wPU q p α) :=
  rfl

@[simp, grind =]
theorem isOptimalPlacementBlockP1_iff (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀ y₀ : ℝ) :
    IsOptimalPlacementBlockP1 net τ wPU q p α x₀ y₀ ↔
      IsFeasibleP1 net x₀ y₀ τ wPU q p α ∧
        ∀ x₀' y₀', IsFeasibleP1 net x₀' y₀' τ wPU q p α →
          energyEfficiency net x₀' y₀' τ wPU q p α ≤
            energyEfficiency net x₀ y₀ τ wPU q p α :=
  Iff.rfl

/-- Any unconstrained $\mathbf{P5}$ box maximizer (`IsOptimalP5`) that happens to satisfy
`IsFeasibleP1` is automatically an optimal placement-block update (`IsOptimalPlacementBlockP1`). -/
theorem IsOptimalP5.to_isOptimalPlacementBlockP1 {net : NomaNetwork} {τ : ℝ}
    {wPU : EuclideanSpace ℂ (Fin net.numAntennas)}
    {q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)}
    {p : Fin net.numPairs → ℝ} {α : Fin net.numPairs → Fin 2 → ℝ}
    {x₀ y₀ : ℝ} (hOpt5 : IsOptimalP5 net τ wPU q p α x₀ y₀)
    (hFeas1 : IsFeasibleP1 net x₀ y₀ τ wPU q p α) :
    IsOptimalPlacementBlockP1 net τ wPU q p α x₀ y₀ :=
  ⟨hFeas1, fun x₀' y₀' h' ↦ hOpt5.2 x₀' y₀' h'.to_isFeasibleP5⟩

private lemma pair_log_diff_le_of_gain_le {g₀ g₁ p a₁ a₂ : ℝ}
    (hg₁ : 0 ≤ g₁) (hgle : g₁ ≤ g₀) (hp : 0 ≤ p)
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) :
    Real.log (1 + a₁ * p * g₀) - Real.log (1 + a₁ * p * g₁) ≤
      Real.log (1 + a₂ * p * g₀) - Real.log (1 + a₂ * p * g₁) := by
  have ha₂ : 0 ≤ a₂ := ha₁.trans ha₁₂
  have hg₀ : 0 ≤ g₀ := hg₁.trans hgle
  rw [← Real.log_div (by positivity) (by positivity),
    ← Real.log_div (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (1 + a₂ * p * g₀) * (1 + a₁ * p * g₁) -
      (1 + a₁ * p * g₀) * (1 + a₂ * p * g₁) =
      (a₂ - a₁) * p * (g₀ - g₁) := by ring
  have hnn : 0 ≤ (a₂ - a₁) * p * (g₀ - g₁) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha₁₂) hp) (sub_nonneg.mpr hgle)
  linarith

private lemma pair_log_diff_lt_of_gain_lt {g₀ g₁ p a₁ a₂ : ℝ}
    (hg₁ : 0 ≤ g₁) (hglt : g₁ < g₀) (hp : 0 < p)
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Real.log (1 + a₁ * p * g₀) - Real.log (1 + a₁ * p * g₁) <
      Real.log (1 + a₂ * p * g₀) - Real.log (1 + a₂ * p * g₁) := by
  have ha₂ : 0 ≤ a₂ := ha₁.trans ha₁₂.le
  have hg₀ : 0 ≤ g₀ := hg₁.trans hglt.le
  rw [← Real.log_div (by positivity) (by positivity),
    ← Real.log_div (by positivity) (by positivity)]
  refine Real.log_lt_log (by positivity) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (1 + a₂ * p * g₀) * (1 + a₁ * p * g₁) -
      (1 + a₁ * p * g₀) * (1 + a₂ * p * g₁) =
      (a₂ - a₁) * p * (g₀ - g₁) := by ring
  have hpos : 0 < (a₂ - a₁) * p * (g₀ - g₁) :=
    mul_pos (mul_pos (sub_pos.mpr ha₁₂) hp) (sub_pos.mpr hglt)
  linarith

/-- Monotonicity of $R_{\mathrm{sum}}$ in the CC power-allocation coefficients $\alpha_{n,0}$ along
the simplex $\alpha_{n,0} + \alpha_{n,1} = 1$ whenever $|h_{n,1}|^2 \le |h_{n,0}|^2$. -/
theorem sumThroughput_mono_alpha_of_gain_le (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α₁ α₂ : Fin net.numPairs → Fin 2 → ℝ)
    (hτT : τ ≤ net.cycleTime) (hp : ∀ n, 0 ≤ p n)
    (hα₁ : ∀ n k, 0 ≤ α₁ n k) (hα₂ : ∀ n k, 0 ≤ α₂ n k)
    (hsum₁ : ∀ n, α₁ n 0 + α₁ n 1 = 1) (hsum₂ : ∀ n, α₂ n 0 + α₂ n 1 = 1)
    (hgain : ∀ n, beamformedGain net x₀ y₀ q n 1 ≤ beamformedGain net x₀ y₀ q n 0)
    (hle : ∀ n, α₁ n 0 ≤ α₂ n 0) :
    sumThroughput net x₀ y₀ τ q p α₁ ≤ sumThroughput net x₀ y₀ τ q p α₂ := by
  rw [sumThroughput_eq_diff_of_logs net x₀ y₀ τ q p α₁ hp hα₁,
    sumThroughput_eq_diff_of_logs net x₀ y₀ τ q p α₂ hp hα₂]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
    (mul_nonneg (sub_nonneg.mpr hτT) net.bandwidth_pos.le)
  have h1 : 1 + α₁ n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
      α₁ n 1 * p n * beamformedGain net x₀ y₀ q n 1 =
      1 + p n * beamformedGain net x₀ y₀ q n 1 := by
    linear_combination (hsum₁ n) * (p n * beamformedGain net x₀ y₀ q n 1)
  have h2 : 1 + α₂ n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
      α₂ n 1 * p n * beamformedGain net x₀ y₀ q n 1 =
      1 + p n * beamformedGain net x₀ y₀ q n 1 := by
    linear_combination (hsum₂ n) * (p n * beamformedGain net x₀ y₀ q n 1)
  rw [h1, h2]
  simp only [Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiff := pair_log_diff_le_of_gain_le (beamformedGain_nonneg net x₀ y₀ q n 1) (hgain n)
    (hp n) (hα₁ n 0) (hle n)
  have hdiv := div_le_div_of_nonneg_right hdiff hlog2.le
  rw [sub_div, sub_div] at hdiv
  linarith

/-- Monotonicity of $\Xi_{\mathrm{EE}}$ in $\alpha_{n,0}$ along $\alpha_{n,0} + \alpha_{n,1} = 1$
whenever $0 \le \tau < T$ and $|h_{n,1}|^2 \le |h_{n,0}|^2$. -/
theorem energyEfficiency_mono_alpha_of_gain_le (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α₁ α₂ : Fin net.numPairs → Fin 2 → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime) (hp : ∀ n, 0 ≤ p n)
    (hα₁ : ∀ n k, 0 ≤ α₁ n k) (hα₂ : ∀ n k, 0 ≤ α₂ n k)
    (hsum₁ : ∀ n, α₁ n 0 + α₁ n 1 = 1) (hsum₂ : ∀ n, α₂ n 0 + α₂ n 1 = 1)
    (hgain : ∀ n, beamformedGain net x₀ y₀ q n 1 ≤ beamformedGain net x₀ y₀ q n 0)
    (hle : ∀ n, α₁ n 0 ≤ α₂ n 0) :
    energyEfficiency net x₀ y₀ τ wPU q p α₁ ≤ energyEfficiency net x₀ y₀ τ wPU q p α₂ := by
  rw [energyEfficiency_apply, energyEfficiency_apply]
  exact div_le_div_of_nonneg_right
    (sumThroughput_mono_alpha_of_gain_le net x₀ y₀ τ q p α₁ α₂ hτT.le hp hα₁ hα₂ hsum₁ hsum₂
      hgain hle)
    (totalEnergy_pos net x₀ y₀ τ wPU hτ0 hτT).le

/-- Strict monotonicity of $\Xi_{\mathrm{EE}}$ in $\alpha_{n,0}$ along
$\alpha_{n,0} + \alpha_{n,1} = 1$ when $0 \le \tau < T$, $|h_{n,1}|^2 \le |h_{n,0}|^2$ for all
pairs, and at least one pair $n_0$ has $p_{n_0} > 0$, $|h_{n_0,1}|^2 < |h_{n_0,0}|^2$, and
$\alpha_{1,n_0,0} < \alpha_{2,n_0,0}$. -/
theorem energyEfficiency_strictMono_alpha_of_gain_lt (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α₁ α₂ : Fin net.numPairs → Fin 2 → ℝ) (n₀ : Fin net.numPairs)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime) (hp : ∀ n, 0 ≤ p n)
    (hα₁ : ∀ n k, 0 ≤ α₁ n k) (hα₂ : ∀ n k, 0 ≤ α₂ n k)
    (hsum₁ : ∀ n, α₁ n 0 + α₁ n 1 = 1) (hsum₂ : ∀ n, α₂ n 0 + α₂ n 1 = 1)
    (hgain : ∀ n, beamformedGain net x₀ y₀ q n 1 ≤ beamformedGain net x₀ y₀ q n 0)
    (hle : ∀ n, α₁ n 0 ≤ α₂ n 0)
    (hpn₀ : 0 < p n₀)
    (hgain₀ : beamformedGain net x₀ y₀ q n₀ 1 < beamformedGain net x₀ y₀ q n₀ 0)
    (hlt₀ : α₁ n₀ 0 < α₂ n₀ 0) :
    energyEfficiency net x₀ y₀ τ wPU q p α₁ < energyEfficiency net x₀ y₀ τ wPU q p α₂ := by
  rw [energyEfficiency_apply, energyEfficiency_apply,
    sumThroughput_eq_diff_of_logs net x₀ y₀ τ q p α₁ hp hα₁,
    sumThroughput_eq_diff_of_logs net x₀ y₀ τ q p α₂ hp hα₂]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hE : 0 < totalEnergy net x₀ y₀ τ wPU := totalEnergy_pos net x₀ y₀ τ wPU hτ0 hτT
  have hTB : 0 < (net.cycleTime - τ) * net.bandwidth :=
    mul_pos (sub_pos.mpr hτT) net.bandwidth_pos
  refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ hTB) hE
  refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨n₀, Finset.mem_univ n₀, ?_⟩
  · have h1 : 1 + α₁ n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
        α₁ n 1 * p n * beamformedGain net x₀ y₀ q n 1 =
        1 + p n * beamformedGain net x₀ y₀ q n 1 := by
      linear_combination (hsum₁ n) * (p n * beamformedGain net x₀ y₀ q n 1)
    have h2 : 1 + α₂ n 0 * p n * beamformedGain net x₀ y₀ q n 1 +
        α₂ n 1 * p n * beamformedGain net x₀ y₀ q n 1 =
        1 + p n * beamformedGain net x₀ y₀ q n 1 := by
      linear_combination (hsum₂ n) * (p n * beamformedGain net x₀ y₀ q n 1)
    rw [h1, h2]
    simp only [Real.logb]
    have hdiff := pair_log_diff_le_of_gain_le (beamformedGain_nonneg net x₀ y₀ q n 1) (hgain n)
      (hp n) (hα₁ n 0) (hle n)
    have hdiv := div_le_div_of_nonneg_right hdiff hlog2.le
    rw [sub_div, sub_div] at hdiv
    linarith
  · have h1 : 1 + α₁ n₀ 0 * p n₀ * beamformedGain net x₀ y₀ q n₀ 1 +
        α₁ n₀ 1 * p n₀ * beamformedGain net x₀ y₀ q n₀ 1 =
        1 + p n₀ * beamformedGain net x₀ y₀ q n₀ 1 := by
      linear_combination (hsum₁ n₀) * (p n₀ * beamformedGain net x₀ y₀ q n₀ 1)
    have h2 : 1 + α₂ n₀ 0 * p n₀ * beamformedGain net x₀ y₀ q n₀ 1 +
        α₂ n₀ 1 * p n₀ * beamformedGain net x₀ y₀ q n₀ 1 =
        1 + p n₀ * beamformedGain net x₀ y₀ q n₀ 1 := by
      linear_combination (hsum₂ n₀) * (p n₀ * beamformedGain net x₀ y₀ q n₀ 1)
    rw [h1, h2]
    simp only [Real.logb]
    have hdiff := pair_log_diff_lt_of_gain_lt (beamformedGain_nonneg net x₀ y₀ q n₀ 1) hgain₀
      hpn₀ (hα₁ n₀ 0) hlt₀
    have hdiv := div_lt_div_of_pos_right hdiff hlog2
    rw [sub_div, sub_div] at hdiv
    linarith

/-- Closed-form optimality of equal NOMA splitting $\alpha_{n,k} = 1/2$ over
`IsFeasibleAlphaBlockP1` whenever $|h_{n,1}|^2 \le |h_{n,0}|^2$ and $(1/2, 1/2)$ is feasible. -/
theorem isOptimalAlphaBlockP1_half (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ)
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime) (hp : ∀ n, 0 ≤ p n)
    (hgain : ∀ n, beamformedGain net x₀ y₀ q n 1 ≤ beamformedGain net x₀ y₀ q n 0)
    (hfeas : IsFeasibleAlphaBlockP1 net x₀ y₀ q p (fun _ _ ↦ 1 / 2)) :
    IsOptimalAlphaBlockP1 net x₀ y₀ τ wPU q p (fun _ _ ↦ 1 / 2) := by
  refine ⟨hfeas, fun α' hα' ↦ ?_⟩
  refine energyEfficiency_mono_alpha_of_gain_le net x₀ y₀ τ wPU q p α' (fun _ _ ↦ 1 / 2)
    hτ0 hτT hp hα'.2.2.1 hfeas.2.2.1 hα'.2.2.2.1 hfeas.2.2.2.1 hgain fun n ↦ ?_
  have hsum := hα'.2.2.2.1 n
  have hle := hα'.2.2.2.2 n
  linarith

end BlockSlicesAndAlphaMonotonicity

section AppendixCStepwiseMonotonicity

/-- Repaired Appendix C `EQ:AP4-1`: updating $\alpha^{(r)}$ to an optimal $\alpha$-block solution
$\alpha^{(r+1)}$ (`IsOptimalAlphaBlockP1`) from a $\mathbf{P1}$-feasible state preserves
$\mathbf{P1}$ feasibility and monotonically increases $\Xi_{\mathrm{EE}}$. -/
theorem algorithm4_step3_mono_ee (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α αNext : Fin net.numPairs → Fin 2 → ℝ)
    (hFeas : IsFeasibleP1 net x₀ y₀ τ wPU q p α)
    (hOpt3 : IsOptimalAlphaBlockP1 net x₀ y₀ τ wPU q p αNext) :
    IsFeasibleP1 net x₀ y₀ τ wPU q p αNext ∧
      energyEfficiency net x₀ y₀ τ wPU q p α ≤ energyEfficiency net x₀ y₀ τ wPU q p αNext :=
  ⟨hFeas.update_alpha hOpt3.1, hOpt3.2 α hFeas.to_isFeasibleAlphaBlockP1⟩

/-- Repaired Appendix C `EQ:AP4-2` two-step inequality chain: after Step 3 (`IsOptimalAlphaBlockP1`)
and Step 4 (`IsOptimalP4Exact`), both step `(a)` (via the exact $(T - \tau)$-scaled SCA minorant
`scaMinorantP4Exact`) and step `(b)` (global minorization) hold while preserving `IsFeasibleP1`:
$$\Xi_{\mathrm{EE}}(\alpha^{(r)}, p^{(r)}, \tau^{(r)})
  \le \mathrm{scaMinorantP4Exact}(\alpha^{(r+1)}; p^{(r+1)}, \tau^{(r+1)})
  \le \Xi_{\mathrm{EE}}(\alpha^{(r+1)}, p^{(r+1)}, \tau^{(r+1)}).$$ -/
theorem algorithm4_step4_two_step_chain (net : NomaNetwork) (x₀ y₀ τ τNext : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p pNext : Fin net.numPairs → ℝ) (α αNext : Fin net.numPairs → Fin 2 → ℝ)
    (hFeas : IsFeasibleP1 net x₀ y₀ τ wPU q p α)
    (hOpt3 : IsOptimalAlphaBlockP1 net x₀ y₀ τ wPU q p αNext)
    (hOpt4 : IsOptimalP4Exact net x₀ y₀ wPU q αNext p pNext τNext) :
    IsFeasibleP1 net x₀ y₀ τNext wPU q pNext αNext ∧
      energyEfficiency net x₀ y₀ τ wPU q p α ≤
        scaMinorantP4Exact net x₀ y₀ wPU q αNext p pNext τNext ∧
      scaMinorantP4Exact net x₀ y₀ wPU q αNext p pNext τNext ≤
        energyEfficiency net x₀ y₀ τNext wPU q pNext αNext := by
  obtain ⟨hFeas3, hStep3⟩ := algorithm4_step3_mono_ee net x₀ y₀ τ wPU q p α αNext hFeas hOpt3
  have hFeasP3 : IsFeasibleP3 net x₀ y₀ wPU q αNext p τ := hFeas3.to_isFeasibleP3
  have hSelf : energyEfficiency net x₀ y₀ τ wPU q p αNext =
      scaMinorantP4Exact net x₀ y₀ wPU q αNext p p τ :=
    (scaMinorantP4Exact_self net x₀ y₀ wPU q αNext p τ hFeasP3.1 hOpt3.1.2.2.1).symm
  have hStepA : scaMinorantP4Exact net x₀ y₀ wPU q αNext p p τ ≤
      scaMinorantP4Exact net x₀ y₀ wPU q αNext p pNext τNext := by
    rw [scaMinorantP4Exact_def, scaMinorantP4Exact_def]
    exact neg_le_neg (hOpt4.2 p τ hFeasP3)
  have hStepB : scaMinorantP4Exact net x₀ y₀ wPU q αNext p pNext τNext ≤
      energyEfficiency net x₀ y₀ τNext wPU q pNext αNext :=
    energyEfficiency_ge_scaMinorantP4Exact net x₀ y₀ wPU q αNext p pNext τNext
      hOpt4.1.2.2.1.1 hOpt4.1.2.2.1.2 hFeasP3.1 hOpt4.1.1 hOpt3.1.2.2.1
  exact ⟨hFeas3.update_powerTime hOpt4.1, hStep3.trans (hSelf.trans_le hStepA), hStepB⟩

/-- Appendix C `EQ:AP4-3` under unconstrained $\mathbf{P5}$ box optimality (`IsOptimalP5`). -/
theorem algorithm4_step5_mono_ee (net : NomaNetwork) (x₀ y₀ x₀Next y₀Next τNext : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (pNext : Fin net.numPairs → ℝ) (αNext : Fin net.numPairs → Fin 2 → ℝ)
    (hFeas5 : IsFeasibleP5 net x₀ y₀)
    (hOpt5 : IsOptimalP5 net τNext wPU q pNext αNext x₀Next y₀Next) :
    energyEfficiency net x₀ y₀ τNext wPU q pNext αNext ≤
      energyEfficiency net x₀Next y₀Next τNext wPU q pNext αNext :=
  hOpt5.2 x₀ y₀ hFeas5

/-- Repaired Appendix C `EQ:AP4-3` under $\mathbf{P1}$-feasible placement-block optimality
(`IsOptimalPlacementBlockP1`), preserving joint $\mathbf{P1}$ feasibility for the next BCD round. -/
theorem algorithm4_step5_feasible_mono_ee (net : NomaNetwork) (x₀ y₀ x₀Next y₀Next τNext : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (pNext : Fin net.numPairs → ℝ) (αNext : Fin net.numPairs → Fin 2 → ℝ)
    (hFeas : IsFeasibleP1 net x₀ y₀ τNext wPU q pNext αNext)
    (hOpt5 : IsOptimalPlacementBlockP1 net τNext wPU q pNext αNext x₀Next y₀Next) :
    IsFeasibleP1 net x₀Next y₀Next τNext wPU q pNext αNext ∧
      energyEfficiency net x₀ y₀ τNext wPU q pNext αNext ≤
        energyEfficiency net x₀Next y₀Next τNext wPU q pNext αNext :=
  ⟨hOpt5.1, hOpt5.2 x₀ y₀ hFeas⟩

/-- One full three-block iteration of Algorithm 4 (`algorithm4`), sequentially updating
$\alpha^{(r+1)}$ via `IsOptimalAlphaBlockP1`, $(p^{(r+1)}, \tau^{(r+1)})$ via `IsOptimalP4Exact`,
and $(x_0^{(r+1)}, y_0^{(r+1)})$ via `IsOptimalPlacementBlockP1`. -/
def IsAlgorithm4Step (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (x₀ y₀ τ : ℝ) (p : Fin net.numPairs → ℝ)
    (x₀Next y₀Next τNext : ℝ) (pNext : Fin net.numPairs → ℝ)
    (αNext : Fin net.numPairs → Fin 2 → ℝ) : Prop :=
  IsOptimalAlphaBlockP1 net x₀ y₀ τ wPU q p αNext ∧
    IsOptimalP4Exact net x₀ y₀ wPU q αNext p pNext τNext ∧
    IsOptimalPlacementBlockP1 net τNext wPU q pNext αNext x₀Next y₀Next

/-- Definitional equation for `Papers.arxiv_2204_09350.IsAlgorithm4Step`. -/
theorem isAlgorithm4Step_def (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (x₀ y₀ τ : ℝ) (p : Fin net.numPairs → ℝ)
    (x₀Next y₀Next τNext : ℝ) (pNext : Fin net.numPairs → ℝ)
    (αNext : Fin net.numPairs → Fin 2 → ℝ) :
    IsAlgorithm4Step net wPU q x₀ y₀ τ p x₀Next y₀Next τNext pNext αNext =
      (IsOptimalAlphaBlockP1 net x₀ y₀ τ wPU q p αNext ∧
        IsOptimalP4Exact net x₀ y₀ wPU q αNext p pNext τNext ∧
        IsOptimalPlacementBlockP1 net τNext wPU q pNext αNext x₀Next y₀Next) :=
  rfl

@[simp, grind =]
theorem isAlgorithm4Step_iff (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (x₀ y₀ τ : ℝ) (p : Fin net.numPairs → ℝ)
    (x₀Next y₀Next τNext : ℝ) (pNext : Fin net.numPairs → ℝ)
    (αNext : Fin net.numPairs → Fin 2 → ℝ) :
    IsAlgorithm4Step net wPU q x₀ y₀ τ p x₀Next y₀Next τNext pNext αNext ↔
      IsOptimalAlphaBlockP1 net x₀ y₀ τ wPU q p αNext ∧
        IsOptimalP4Exact net x₀ y₀ wPU q αNext p pNext τNext ∧
        IsOptimalPlacementBlockP1 net τNext wPU q pNext αNext x₀Next y₀Next :=
  Iff.rfl

/-- Repaired Appendix C `EQ:AP4-final`: any full Algorithm 4 BCD step (`IsAlgorithm4Step`) from a
$\mathbf{P1}$-feasible state produces a $\mathbf{P1}$-feasible state with nondecreasing system
energy efficiency:
$$\Xi_{\mathrm{EE}}(\alpha^{(r)}, p^{(r)}, \tau^{(r)}, x_0^{(r)}, y_0^{(r)})
  \le \Xi_{\mathrm{EE}}(\alpha^{(r+1)}, p^{(r+1)}, \tau^{(r+1)}, x_0^{(r+1)}, y_0^{(r+1)}).$$ -/
theorem algorithm4_iter_mono_ee (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (x₀ y₀ τ : ℝ) (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (x₀Next y₀Next τNext : ℝ) (pNext : Fin net.numPairs → ℝ)
    (αNext : Fin net.numPairs → Fin 2 → ℝ)
    (hFeas : IsFeasibleP1 net x₀ y₀ τ wPU q p α)
    (hStep : IsAlgorithm4Step net wPU q x₀ y₀ τ p x₀Next y₀Next τNext pNext αNext) :
    IsFeasibleP1 net x₀Next y₀Next τNext wPU q pNext αNext ∧
      energyEfficiency net x₀ y₀ τ wPU q p α ≤
        energyEfficiency net x₀Next y₀Next τNext wPU q pNext αNext := by
  rcases hStep with ⟨hOpt3, hOpt4, hOpt5⟩
  obtain ⟨hFeas4, hleA, hleB⟩ :=
    algorithm4_step4_two_step_chain net x₀ y₀ τ τNext wPU q p pNext α αNext hFeas hOpt3 hOpt4
  obtain ⟨hFeas5, hle5⟩ :=
    algorithm4_step5_feasible_mono_ee net x₀ y₀ x₀Next y₀Next τNext wPU q pNext αNext hFeas4 hOpt5
  exact ⟨hFeas5, (hleA.trans hleB).trans hle5⟩

end AppendixCStepwiseMonotonicity

section AppendixCCounterexamples

private noncomputable def p2MismatchNet : NomaNetwork where
  numPairs := 1
  numAntennas := 1
  radius := 50
  altitude := 100
  beaconX := -100
  beaconY := 0
  userPos := fun _ k ↦ WithLp.toLp 2 ![if k = 0 then 0 else 10, 0, 0]
  cycleTime := 1
  bandwidth := 1
  refPathLoss := 10100 * (2 : ℝ) ^ (30 : ℕ)
  pathLossExp := 2
  wavelength := 1 / 8
  antennaSpacing := 1 / 16
  beaconPower := 400 / (101 * (2 : ℝ) ^ (30 : ℕ))
  harvestEff := 1
  rfChainPower := 1 / 4
  userCircuitPower := 1 / 8
  rotaryWing :=
    { p0 := 1 / 4, pi := 1 / 4, uTip := 200, v0 := 36 / 5, d0 := 3 / 10, solidity := 1 / 20,
      airDensity := 49 / 40, discArea := 79 / 100, p0_pos := by norm_num, pi_pos := by norm_num,
      uTip_pos := by norm_num, v0_pos := by norm_num, d0_pos := by norm_num,
      solidity_pos := by norm_num, airDensity_pos := by norm_num, discArea_pos := by norm_num }
  minRate := 1 / 10
  perAntennaMaxPower := 2
  xMin := -50
  xMax := 50
  yMin := -50
  yMax := 50
  numPairs_pos := by decide
  numAntennas_pos := by decide
  radius_pos := by norm_num
  altitude_pos := by norm_num
  beacon_outside := by norm_num
  cycleTime_pos := by norm_num
  bandwidth_pos := by norm_num
  refPathLoss_pos := by norm_num
  pathLossExp_pos := by norm_num
  wavelength_pos := by norm_num
  antennaSpacing_pos := by norm_num
  beaconPower_pos := by norm_num
  harvestEff_pos := by norm_num
  harvestEff_le := by norm_num
  rfChainPower_pos := by norm_num
  userCircuitPower_pos := by norm_num
  minRate_nonneg := by norm_num
  perAntennaMaxPower_pos := by norm_num
  xBounds_lt := by norm_num
  yBounds_lt := by norm_num

/-- **Erratum Counterexample for Appendix C `EQ:AP4-1` (`ll. 1163–1172`)**: on a concrete
1-pair, 1-antenna network satisfying $|h_{0,0}|^2 > |h_{0,1}|^2 > 0$, starting from a
$\mathbf{P1}$-feasible point with $\alpha^{(r)} = (1/2, 1/2)$, subproblem $\mathbf{P2}$ (`equP2`,
`IsOptimalP2`) admits a global maximizer $\alpha^*$ and **every** global maximizer of $\mathbf{P2}$
strictly decreases system energy efficiency $\Xi_{\mathrm{EE}}$. -/
theorem exists_isOptimalP2_decreases_ee :
    ∃ (net : NomaNetwork) (x₀ y₀ τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
      (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
      (p : Fin net.numPairs → ℝ)
      (αRef : Fin net.numPairs → Fin 2 → ℝ),
      IsFeasibleP1 net x₀ y₀ τ wPU q p αRef ∧
      (∀ n, beamformedGain net x₀ y₀ q n 1 < beamformedGain net x₀ y₀ q n 0) ∧
      (∃ αStar : Fin net.numPairs → Fin 2 → ℝ,
        ∀ n, IsOptimalP2 net x₀ y₀ τ wPU q p n (αStar n)) ∧
      ∀ αStar : Fin net.numPairs → Fin 2 → ℝ,
        (∀ n, IsOptimalP2 net x₀ y₀ τ wPU q p n (αStar n)) →
          energyEfficiency net x₀ y₀ τ wPU q p αStar <
            energyEfficiency net x₀ y₀ τ wPU q p αRef := by
  let net := p2MismatchNet
  have hN_nat : net.numPairs = 1 := rfl
  have hM_nat : net.numAntennas = 1 := rfl
  let n0 : Fin net.numPairs := ⟨0, net.numPairs_pos⟩
  let i0 : Fin net.numAntennas := ⟨0, net.numAntennas_pos⟩
  have hn_eq : ∀ n : Fin net.numPairs, n = n0 :=
    fun n ↦ Fin.ext (Nat.lt_one_iff.mp (hN_nat ▸ n.isLt))
  have hi_eq : ∀ m : Fin net.numAntennas, m = i0 :=
    fun m ↦ Fin.ext (Nat.lt_one_iff.mp (hM_nat ▸ m.isLt))
  let wPU := ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net 0 0)
  let q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas) :=
    fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  let p : Fin net.numPairs → ℝ := fun _ ↦ 2
  let αRef : Fin net.numPairs → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hM : (net.numAntennas : ℝ) = 1 := by simp [hM_nat]
  have hN : (net.numPairs : ℝ) = 1 := by simp [hN_nat]
  have hd_pos : ∀ k : Fin 2, 0 < distUser net 0 0 n0 k :=
    fun k ↦ distUser_pos net 0 0 n0 k (by fin_cases k <;> simp [net, p2MismatchNet])
  have hplPB : pathLossPB net 0 0 = (101 / 200 : ℝ) * (2 : ℝ) ^ (30 : ℕ) := by
    have hsq : distPB net 0 0 ^ 2 = 20000 := by
      rw [distPB_sq_eq]; simp [net, p2MismatchNet]; norm_num
    rw [pathLossPB_apply]
    have href : net.refPathLoss = 10100 * (2 : ℝ) ^ (30 : ℕ) := rfl
    have hexp : net.pathLossExp = 2 := rfl
    rw [href, hexp, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (distPB_pos net 0 0).le, Real.rpow_natCast, hsq]
    norm_num
  have hPT : wptHarvestedPower net 0 0 (1 / 2) wPU = 2 := by
    rw [wptHarvestedPower_eq_of_steering, hM, hplPB]
    have hT : net.cycleTime = 1 := rfl
    have hP : net.beaconPower = 400 / (101 * (2 : ℝ) ^ (30 : ℕ)) := rfl
    have hxi : net.harvestEff = 1 := rfl
    rw [hT, hP, hxi]
    norm_num
  have hPs : systemCircuitPower net 0 0 (1 / 2) wPU = 3 := by
    rw [systemCircuitPower_apply, uavHoverPower_apply, propulsionPower_zero, hPT]
    have hpa : net.rfChainPower = 1 / 4 := rfl
    have hpu : net.userCircuitPower = 1 / 8 := rfl
    have hp0 : net.rotaryWing.p0 = 1 / 4 := rfl
    have hpi : net.rotaryWing.pi = 1 / 4 := rfl
    rw [hM, hN, hpa, hpu, hp0, hpi]
    norm_num
  have hgain_eq : ∀ k : Fin 2, beamformedGain net 0 0 q n0 k = pathLossUser net 0 0 n0 k := by
    intro k
    rw [beamformedGain_eq_product]
    have hsum : (∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net 0 0 n0 k) m) * q n0 m) = 1 := by
      refine Finset.sum_eq_single i0 (fun m _ hm ↦ absurd (hi_eq m) hm)
        (fun h ↦ absurd (Finset.mem_univ i0) h) |>.trans ?_
      have h1 : (i0 : ℕ) = 0 := rfl
      rw [ulaSteeringVec_apply, h1, hM]
      simp [q, i0]
    rw [hsum, norm_one, one_pow, mul_one, hM, one_mul]
  have hg0 : beamformedGain net 0 0 q n0 0 = (101 / 100 : ℝ) * (2 : ℝ) ^ (30 : ℕ) := by
    have hsq : distUser net 0 0 n0 0 ^ 2 = 10000 := by
      rw [distUser_sq_eq]; simp [net, p2MismatchNet]; norm_num
    rw [hgain_eq 0, pathLossUser_apply]
    have href : net.refPathLoss = 10100 * (2 : ℝ) ^ (30 : ℕ) := rfl
    have hexp : net.pathLossExp = 2 := rfl
    rw [href, hexp, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (hd_pos 0).le, Real.rpow_natCast, hsq]
    norm_num
  have hg1 : beamformedGain net 0 0 q n0 1 = (2 : ℝ) ^ (30 : ℕ) := by
    have hsq : distUser net 0 0 n0 1 ^ 2 = 10100 := by
      rw [distUser_sq_eq]; simp [net, p2MismatchNet]; norm_num
    rw [hgain_eq 1, pathLossUser_apply]
    have href : net.refPathLoss = 10100 * (2 : ℝ) ^ (30 : ℕ) := rfl
    have hexp : net.pathLossExp = 2 := rfl
    rw [href, hexp, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (hd_pos 1).le, Real.rpow_natCast, hsq]
    norm_num
  have hgain_lt : ∀ n, beamformedGain net 0 0 q n 1 < beamformedGain net 0 0 q n 0 := by
    intro n
    rw [hn_eq n, hg0, hg1]
    norm_num
  have hq_norm : ∀ n, ‖q n‖ ^ 2 = 1 := by
    intro n
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_eq_single i0 (fun m _ hm ↦ absurd (hi_eq m) hm)
      (fun h ↦ absurd (Finset.mem_univ i0) h) |>.trans ?_
    simp [q, i0]
  have hlogb_ge : ∀ x : ℝ, (1 : ℝ) ≤ x → (1 : ℝ) / 10 ≤ Real.logb 2 (1 + x) := by
    intro x hx
    have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
    have hmono : Real.logb 2 2 ≤ Real.logb 2 (1 + x) :=
      Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
    linarith
  have hFeas1 : IsFeasibleP1 net 0 0 (1 / 2) wPU q p αRef := by
    have hT : net.cycleTime = 1 := rfl
    have hB : net.bandwidth = 1 := rfl
    have hmin : net.minRate = 1 / 10 := rfl
    have hPmax : net.perAntennaMaxPower = 2 := rfl
    refine ⟨fun _ ↦ by norm_num, ?_, ⟨by norm_num, by rw [hT]; norm_num⟩,
      fun n ↦ ?_, fun n ↦ ?_, ⟨by simp [net, p2MismatchNet], by simp [net, p2MismatchNet]⟩,
      ⟨by simp [net, p2MismatchNet], by simp [net, p2MismatchNet]⟩,
      fun _ _ ↦ by dsimp [αRef]; norm_num, fun _ ↦ by dsimp [αRef]; norm_num,
      fun _ ↦ by dsimp [αRef]; norm_num, ?_⟩
    · rw [Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
        (fun h ↦ absurd (Finset.mem_univ n0) h), hPT]
    · rw [hn_eq n, userRate_apply, hB, hmin, one_mul, ccSnr_apply, ← beamformedGain_apply, hg0]
      refine hlogb_ge _ ?_
      dsimp [αRef, p]
      norm_num
    · rw [hn_eq n, userRate_apply, hB, hmin, one_mul, ceSinr_apply, ← beamformedGain_apply, hg1]
      dsimp [αRef, p]
      have hge : (1 : ℝ) / 2 ≤ 1 / 2 * 2 * (2 : ℝ) ^ (30 : ℕ) /
          (1 + 1 / 2 * 2 * (2 : ℝ) ^ (30 : ℕ)) := by
        rw [le_div_iff₀ (by positivity)]
        norm_num
      have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) ≤ (3 / 2 : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        norm_num
      have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 3 / 2 :=
        le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow
      rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_rpow zero_lt_two]
      exact Real.log_le_log (by positivity) (by linarith)
    · rw [Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
        (fun h ↦ absurd (Finset.mem_univ n0) h), hq_norm n0, hPmax]
      dsimp [p]
      norm_num
  have hPi_ref_lt : intraPairEE net 0 0 (1 / 2) wPU q n0 (fun k ↦ αRef n0 k * p n0) < 8 := by
    rw [intraPairEE_apply, hg0, hg1, hPs]
    have hB : net.bandwidth = 1 := rfl
    rw [hB, one_mul, one_mul]
    dsimp [αRef, p]
    have hlog1 : Real.logb 2 (1 + 1 / 2 * 2 * ((101 / 100 : ℝ) * (2 : ℝ) ^ (30 : ℕ))) < 31 := by
      have hlt : 1 + 1 / 2 * 2 * ((101 / 100 : ℝ) * (2 : ℝ) ^ (30 : ℕ)) < (2 : ℝ) ^ (31 : ℕ) := by
        norm_num
      have hpow : Real.logb 2 ((2 : ℝ) ^ (31 : ℕ)) = 31 := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        norm_num
      exact (Real.logb_lt_logb one_lt_two (by positivity) hlt).trans_eq hpow
    have hlog2 : Real.logb 2 (1 + 1 / 2 * 2 * (2 : ℝ) ^ (30 : ℕ) /
        (1 + 1 / 2 * 2 * (2 : ℝ) ^ (30 : ℕ))) < 1 := by
      have hlt : 1 + 1 / 2 * 2 * (2 : ℝ) ^ (30 : ℕ) /
          (1 + 1 / 2 * 2 * (2 : ℝ) ^ (30 : ℕ)) < 2 := by
        have hdiv : 1 / 2 * 2 * (2 : ℝ) ^ (30 : ℕ) /
            (1 + 1 / 2 * 2 * (2 : ℝ) ^ (30 : ℕ)) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith)
        linarith
      exact (Real.logb_lt_logb one_lt_two (by positivity) hlt).trans_eq
        (Real.logb_self_eq_one one_lt_two)
    have hd1 : (1 : ℝ) / 2 * 2 + 3 = 4 := by norm_num
    rw [hd1]
    linarith
  let αAltPair : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 / 4 else 3 / 4
  have hFeasAlt : IsFeasibleP2 net p n0 αAltPair := by
    refine ⟨by dsimp [p]; norm_num, fun k ↦ ?_, by dsimp [αAltPair]; norm_num,
      by dsimp [αAltPair]; norm_num⟩
    fin_cases k <;> dsimp [αAltPair] <;> norm_num
  have hPi_alt_gt : 8 < intraPairEE net 0 0 (1 / 2) wPU q n0 (fun k ↦ αAltPair k * p n0) := by
    rw [intraPairEE_apply, hg0, hg1, hPs]
    have hB : net.bandwidth = 1 := rfl
    rw [hB, one_mul, one_mul]
    dsimp [αAltPair, p]
    have hlog1 : (29 : ℝ) <
        Real.logb 2 (1 + 1 / 4 * 2 * ((101 / 100 : ℝ) * (2 : ℝ) ^ (30 : ℕ))) := by
      have hgt : (2 : ℝ) ^ (29 : ℕ) <
          1 + 1 / 4 * 2 * ((101 / 100 : ℝ) * (2 : ℝ) ^ (30 : ℕ)) := by
        norm_num
      have hpow : Real.logb 2 ((2 : ℝ) ^ (29 : ℕ)) = 29 := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        norm_num
      exact hpow.symm.trans_lt (Real.logb_lt_logb one_lt_two (by positivity) hgt)
    have hlog2_nn : 0 ≤ Real.logb 2 (1 + 3 / 4 * 2 * (2 : ℝ) ^ (30 : ℕ) /
        (1 + 1 / 4 * 2 * (2 : ℝ) ^ (30 : ℕ))) :=
      Real.logb_nonneg one_lt_two (by linarith [show (0 : ℝ) ≤
        3 / 4 * 2 * (2 : ℝ) ^ (30 : ℕ) / (1 + 1 / 4 * 2 * (2 : ℝ) ^ (30 : ℕ)) by positivity])
    have hd1 : (1 : ℝ) / 4 * 2 + 3 = 7 / 2 := by norm_num
    have hd2 : (3 : ℝ) / 4 * 2 + 3 = 9 / 2 := by norm_num
    rw [hd1, hd2]
    linarith
  have hexists_opt2 : ∃ αStar : Fin net.numPairs → Fin 2 → ℝ,
      ∀ n, IsOptimalP2 net 0 0 (1 / 2) wPU q p n (αStar n) := by
    let φ : ℝ → ℝ := fun a ↦
      intraPairEE net 0 0 (1 / 2) wPU q n0 (fun k ↦ (if k = 0 then a else 1 - a) * p n0)
    have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) (1 / 2)) := by
      intro a ha
      have ha0 : 0 ≤ a := ha.1
      have ha1 : a ≤ 1 / 2 := ha.2
      have hB : net.bandwidth = 1 := rfl
      have hfun : φ = fun x : ℝ ↦
          (Real.log (1 + (x * 2) * beamformedGain net 0 0 q n0 0) / Real.log 2) / (x * 2 + 3) +
          (Real.log (1 + ((1 - x) * 2) * beamformedGain net 0 0 q n0 1 /
            (1 + (x * 2) * beamformedGain net 0 0 q n0 1)) / Real.log 2) / ((1 - x) * 2 + 3) := by
        ext x
        simp only [φ, intraPairEE_apply, hB, hPs, one_mul, Real.logb, ↓reduceIte,
          show ¬((1 : Fin 2) = 0) by decide, p]
      rw [hfun]
      have hg0_nn : 0 ≤ beamformedGain net 0 0 q n0 0 := beamformedGain_nonneg net 0 0 q n0 0
      have hg1_nn : 0 ≤ beamformedGain net 0 0 q n0 1 := beamformedGain_nonneg net 0 0 q n0 1
      have hpos1 : 1 + (a * 2) * beamformedGain net 0 0 q n0 0 ≠ 0 := by positivity
      have hpos2 : 1 + (a * 2) * beamformedGain net 0 0 q n0 1 ≠ 0 := by positivity
      have hpos3 : 1 + ((1 - a) * 2) * beamformedGain net 0 0 q n0 1 /
          (1 + (a * 2) * beamformedGain net 0 0 q n0 1) ≠ 0 := by
        have hnn : 0 ≤ ((1 - a) * 2) * beamformedGain net 0 0 q n0 1 /
            (1 + (a * 2) * beamformedGain net 0 0 q n0 1) :=
          div_nonneg (mul_nonneg (by linarith) hg1_nn) (by positivity)
        linarith
      have hd0 : a * 2 + 3 ≠ 0 := by linarith
      have hd1 : (1 - a) * 2 + 3 ≠ 0 := by linarith
      refine ContinuousAt.continuousWithinAt ?_
      fun_prop (disch := assumption)
    obtain ⟨aStar, haStar_mem, haStar_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcont
    refine ⟨fun _ k ↦ if k = 0 then aStar else 1 - aStar, fun n ↦ ?_⟩
    rw [hn_eq n]
    refine ⟨⟨by dsimp [p]; norm_num, fun k ↦ ?_, by simp, by simp; linarith [haStar_mem.2]⟩,
      fun αPair' hfeas' ↦ ?_⟩
    · fin_cases k <;> simp <;> linarith [haStar_mem.1, haStar_mem.2]
    · have ha'_mem : αPair' 0 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨hfeas'.2.1 0, by linarith [hfeas'.2.2.1, hfeas'.2.2.2]⟩
      have heq' : (fun k : Fin 2 ↦ αPair' k * p n0) =
          fun k : Fin 2 ↦ (if k = 0 then αPair' 0 else 1 - αPair' 0) * p n0 := by
        ext k
        congr 1
        fin_cases k <;> simp
        linarith [hfeas'.2.2.1]
      rw [heq']
      exact isMaxOn_iff.mp haStar_max (αPair' 0) ha'_mem
  refine ⟨net, 0, 0, 1 / 2, wPU, q, p, αRef, hFeas1, hgain_lt, hexists_opt2,
    fun αStar hOptStar ↦ ?_⟩
  have hOpt0 := hOptStar n0
  have hPi_le := hOpt0.2 αAltPair hFeasAlt
  have haStar_lt : αStar n0 0 < 1 / 2 := by
    have hsum := hOpt0.1.2.2.1
    have hle := hOpt0.1.2.2.2
    have ha_le : αStar n0 0 ≤ 1 / 2 := by linarith
    refine lt_of_le_of_ne ha_le fun heq ↦ ?_
    have ha1 : αStar n0 1 = 1 / 2 := by linarith
    have hpair_eq : (fun k : Fin 2 ↦ αStar n0 k * p n0) =
        fun k : Fin 2 ↦ αRef n0 k * p n0 := by
      ext k
      fin_cases k <;> simp [αRef, heq, ha1]
    rw [hpair_eq] at hPi_le
    linarith [hPi_ref_lt, hPi_alt_gt, hPi_le]
  have hT : (1 : ℝ) / 2 < net.cycleTime := by
    have hc : net.cycleTime = 1 := rfl
    rw [hc]; norm_num
  exact energyEfficiency_strictMono_alpha_of_gain_lt net 0 0 (1 / 2) wPU q p αStar αRef n0
    (by norm_num) hT (fun _ ↦ by dsimp [p]; norm_num)
    (fun n k ↦ (hOptStar n).1.2.1 k) (fun _ _ ↦ by dsimp [αRef]; norm_num)
    (fun n ↦ (hOptStar n).1.2.2.1) (fun _ ↦ by dsimp [αRef]; norm_num)
    (fun n ↦ (hgain_lt n).le) (fun n ↦ by rw [hn_eq n]; dsimp [αRef]; exact haStar_lt.le)
    (by dsimp [p]; norm_num) (hgain_lt n0) haStar_lt

private noncomputable def p5InfeasibleNet : NomaNetwork where
  numPairs := 1
  numAntennas := 1
  radius := 50
  altitude := 10
  beaconX := -60
  beaconY := 0
  userPos := fun _ k ↦ WithLp.toLp 2 ![if k = 0 then 39 else 40, 0, 0]
  cycleTime := 1
  bandwidth := 1
  refPathLoss := 500
  pathLossExp := 2
  wavelength := 1 / 8
  antennaSpacing := 1 / 16
  beaconPower := 1
  harvestEff := 1
  rfChainPower := 1
  userCircuitPower := 1
  rotaryWing :=
    { p0 := 1, pi := 1, uTip := 200, v0 := 36 / 5, d0 := 3 / 10, solidity := 1 / 20,
      airDensity := 49 / 40, discArea := 79 / 100, p0_pos := by norm_num, pi_pos := by norm_num,
      uTip_pos := by norm_num, v0_pos := by norm_num, d0_pos := by norm_num,
      solidity_pos := by norm_num, airDensity_pos := by norm_num, discArea_pos := by norm_num }
  minRate := 0
  perAntennaMaxPower := 10
  xMin := -40
  xMax := 40
  yMin := -40
  yMax := 40
  numPairs_pos := by decide
  numAntennas_pos := by decide
  radius_pos := by norm_num
  altitude_pos := by norm_num
  beacon_outside := by norm_num
  cycleTime_pos := by norm_num
  bandwidth_pos := by norm_num
  refPathLoss_pos := by norm_num
  pathLossExp_pos := by norm_num
  wavelength_pos := by norm_num
  antennaSpacing_pos := by norm_num
  beaconPower_pos := by norm_num
  harvestEff_pos := by norm_num
  harvestEff_le := by norm_num
  rfChainPower_pos := by norm_num
  userCircuitPower_pos := by norm_num
  minRate_nonneg := by norm_num
  perAntennaMaxPower_pos := by norm_num
  xBounds_lt := by norm_num
  yBounds_lt := by norm_num

/-- **Erratum Counterexample for Section III-D Step 5 (`l. 852`) & Appendix C `EQ:AP4-3`**:
because subproblem $\mathbf{P5}$ (`equP5`) enforces only the horizontal box `C5`–`C6` and drops
the harvested-power constraint `C1`, on a concrete 1-pair, 1-antenna network starting from a
$\mathbf{P1}$-feasible state, **every** global maximizer $(x_0^*, y_0^*)$ of $\mathbf{P5}$
(`IsOptimalP5`) violates `C1` (`wptHarvestedPower < ∑ p_n`) and hence fails `IsFeasibleP1`. -/
theorem exists_isOptimalP5_not_isFeasibleP1 :
    ∃ (net : NomaNetwork) (x₀ y₀ τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
      (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
      (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ),
      IsFeasibleP1 net x₀ y₀ τ wPU q p α ∧
      (∃ x₀Star y₀Star, IsOptimalP5 net τ wPU q p α x₀Star y₀Star) ∧
      ∀ x₀Star y₀Star, IsOptimalP5 net τ wPU q p α x₀Star y₀Star →
        ¬ IsFeasibleP1 net x₀Star y₀Star τ wPU q p α := by
  let net := p5InfeasibleNet
  have hN_nat : net.numPairs = 1 := rfl
  have hM_nat : net.numAntennas = 1 := rfl
  let n0 : Fin net.numPairs := ⟨0, net.numPairs_pos⟩
  let i0 : Fin net.numAntennas := ⟨0, net.numAntennas_pos⟩
  have hn_eq : ∀ n : Fin net.numPairs, n = n0 :=
    fun n ↦ Fin.ext (Nat.lt_one_iff.mp (hN_nat ▸ n.isLt))
  have hi_eq : ∀ m : Fin net.numAntennas, m = i0 :=
    fun m ↦ Fin.ext (Nat.lt_one_iff.mp (hM_nat ▸ m.isLt))
  let wPU : EuclideanSpace ℂ (Fin net.numAntennas) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  let q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas) :=
    fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  let p : Fin net.numPairs → ℝ := fun _ ↦ 1
  let α : Fin net.numPairs → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hM : (net.numAntennas : ℝ) = 1 := by simp [hM_nat]
  have hN : (net.numPairs : ℝ) = 1 := by simp [hN_nat]
  have ha_one : ∀ θ (m : Fin net.numAntennas),
      ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength θ m = 1 := by
    intro θ m
    have hm0 : (m : ℕ) = 0 := by rw [hi_eq m]
    have hM_sqrt : Real.sqrt (net.numAntennas : ℝ) = 1 := by rw [hM, Real.sqrt_one]
    rw [ulaSteeringVec_apply, hM_sqrt, hm0]
    simp only [div_one, Nat.cast_zero, mul_zero, zero_mul, zero_div,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  have hwpt_eq : ∀ x y : ℝ,
      wptHarvestedPower net x y (1 / 2) wPU = 500 / ((x + 60) ^ 2 + y ^ 2 + 100) := by
    intro x y
    rw [wptHarvestedPower_eq_product]
    have hsum : (∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodPB net x y) j) * wPU j) = 1 := by
      refine Finset.sum_eq_single i0 (fun j _ hj ↦ absurd (hi_eq j) hj)
        (fun h ↦ absurd (Finset.mem_univ i0) h) |>.trans ?_
      rw [ha_one]
      simp [wPU, i0]
    have hsq : distPB net x y ^ 2 = (x + 60) ^ 2 + y ^ 2 + 100 := by
      rw [distPB_sq_eq]
      change (x - (-60)) ^ 2 + (y - 0) ^ 2 + 10 ^ 2 = (x + 60) ^ 2 + y ^ 2 + 100
      ring
    have hpl : pathLossPB net x y = 500 / ((x + 60) ^ 2 + y ^ 2 + 100) := by
      rw [pathLossPB_apply]
      have href : net.refPathLoss = 500 := rfl
      have hexp : net.pathLossExp = 2 := rfl
      rw [href, hexp, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (distPB_pos net x y).le, Real.rpow_natCast, hsq, div_eq_mul_inv]
    have hT : net.cycleTime = 1 := rfl
    have hP : net.beaconPower = 1 := rfl
    have hxi : net.harvestEff = 1 := rfl
    rw [hsum, norm_one, one_pow, mul_one, hM, hpl, hT, hP, hxi]
    ring
  have hgain_eq : ∀ (x y : ℝ) (k : Fin 2),
      beamformedGain net x y q n0 k =
        500 / ((x - if k = 0 then 39 else 40) ^ 2 + y ^ 2 + 100) := by
    intro x y k
    rw [beamformedGain_eq_product]
    have hsum : (∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x y n0 k) m) * q n0 m) = 1 := by
      refine Finset.sum_eq_single i0 (fun m _ hm ↦ absurd (hi_eq m) hm)
        (fun h ↦ absurd (Finset.mem_univ i0) h) |>.trans ?_
      rw [ha_one]
      simp [q, i0]
    have hd_pos : 0 < distUser net x y n0 k :=
      distUser_pos net x y n0 k (by fin_cases k <;> simp [net, p5InfeasibleNet])
    have hsq : distUser net x y n0 k ^ 2 =
        (x - if k = 0 then 39 else 40) ^ 2 + y ^ 2 + 100 := by
      rw [distUser_sq_eq]
      fin_cases k <;> simp [net, p5InfeasibleNet] <;> ring
    have hpl : pathLossUser net x y n0 k =
        500 / ((x - if k = 0 then 39 else 40) ^ 2 + y ^ 2 + 100) := by
      rw [pathLossUser_apply]
      have href : net.refPathLoss = 500 := rfl
      have hexp : net.pathLossExp = 2 := rfl
      rw [href, hexp, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hd_pos.le, Real.rpow_natCast, hsq, div_eq_mul_inv]
    rw [hsum, norm_one, one_pow, mul_one, hM, one_mul, hpl]
  have hFeasInit : IsFeasibleP1 net (-40) 0 (1 / 2) wPU q p α := by
    have hT : net.cycleTime = 1 := rfl
    have hB : net.bandwidth = 1 := rfl
    have hmin : net.minRate = 0 := rfl
    have hPmax : net.perAntennaMaxPower = 10 := rfl
    refine ⟨fun _ ↦ zero_le_one, ?_, ⟨by norm_num, by rw [hT]; norm_num⟩,
      fun n ↦ ?_, fun n ↦ ?_, ⟨by simp [net, p5InfeasibleNet], by simp [net, p5InfeasibleNet]⟩,
      ⟨by simp [net, p5InfeasibleNet], by simp [net, p5InfeasibleNet]⟩,
      fun _ _ ↦ by dsimp [α]; norm_num, fun _ ↦ by dsimp [α]; norm_num,
      fun _ ↦ by dsimp [α]; norm_num, ?_⟩
    · rw [Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
        (fun h ↦ absurd (Finset.mem_univ n0) h), hwpt_eq (-40) 0]
      dsimp [p]
      norm_num
    · rw [hmin, userRate_apply, hB, one_mul]
      exact Real.logb_nonneg one_lt_two (by
        rw [ccSnr_apply]
        dsimp only [α, p]
        exact le_add_of_nonneg_right (by positivity))
    · rw [hmin, userRate_apply, hB, one_mul]
      exact Real.logb_nonneg one_lt_two (by
        rw [ceSinr_apply]
        dsimp only [α, p]
        exact le_add_of_nonneg_right (by positivity))
    · rw [Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
        (fun h ↦ absurd (Finset.mem_univ n0) h), EuclideanSpace.norm_sq_eq,
        Finset.sum_eq_single i0 (fun m _ hm ↦ absurd (hi_eq m) hm)
          (fun h ↦ absurd (Finset.mem_univ i0) h), hPmax]
      simp [p, q, i0]
  have hee_formula : ∀ x y : ℝ,
      energyEfficiency net x y (1 / 2) wPU q p α =
        ((1 / 2 : ℝ) * (Real.logb 2 (1 + 250 / ((x - 39) ^ 2 + y ^ 2 + 100)) +
          Real.logb 2 (1 + (250 / ((x - 40) ^ 2 + y ^ 2 + 100)) /
            (1 + 250 / ((x - 40) ^ 2 + y ^ 2 + 100))))) /
        (11 / 2 + 500 / ((x + 60) ^ 2 + y ^ 2 + 100)) := by
    intro x y
    rw [energyEfficiency_apply, sumThroughput_apply,
      Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
        (fun h ↦ absurd (Finset.mem_univ n0) h),
      userRate_apply, userRate_apply, ccSnr_apply, ceSinr_apply,
      ← beamformedGain_apply, ← beamformedGain_apply, hgain_eq x y 0, hgain_eq x y 1,
      totalEnergy_apply, uavHoverPower_apply, propulsionPower_zero, hwpt_eq x y]
    have hT : net.cycleTime = 1 := rfl
    have hB : net.bandwidth = 1 := rfl
    have hpa : net.rfChainPower = 1 := rfl
    have hpu : net.userCircuitPower = 1 := rfl
    have hp0 : net.rotaryWing.p0 = 1 := rfl
    have hpi : net.rotaryWing.pi = 1 := rfl
    rw [hT, hB, hM, hN, hpa, hpu, hp0, hpi]
    simp only [α, p, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide]
    ring_nf
  have hee_strict : energyEfficiency net (-40) 0 (1 / 2) wPU q p α <
      energyEfficiency net 40 0 (1 / 2) wPU q p α := by
    rw [hee_formula (-40) 0, hee_formula 40 0]
    have hl1 : Real.logb 2 (1 + 250 / ((-40 - 39 : ℝ) ^ 2 + 0 ^ 2 + 100)) <
        Real.logb 2 (1 + 250 / ((40 - 39 : ℝ) ^ 2 + 0 ^ 2 + 100)) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    have hl2 : Real.logb 2 (1 + (250 / ((-40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100)) /
          (1 + 250 / ((-40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100))) <
        Real.logb 2 (1 + (250 / ((40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100)) /
          (1 + 250 / ((40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100))) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    have hnum_pos : 0 < (1 / 2 : ℝ) * (Real.logb 2 (1 + 250 / ((40 - 39 : ℝ) ^ 2 + 0 ^ 2 + 100)) +
        Real.logb 2 (1 + (250 / ((40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100)) /
          (1 + 250 / ((40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100)))) := by
      have h1 : 0 < Real.logb 2 (1 + 250 / ((40 - 39 : ℝ) ^ 2 + 0 ^ 2 + 100)) :=
        Real.logb_pos one_lt_two (by norm_num)
      have h2 : 0 < Real.logb 2 (1 + (250 / ((40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100)) /
          (1 + 250 / ((40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100))) :=
        Real.logb_pos one_lt_two (by norm_num)
      linarith
    have hstep1 := div_lt_div_of_pos_right (by linarith :
        (1 / 2 : ℝ) * (Real.logb 2 (1 + 250 / ((-40 - 39 : ℝ) ^ 2 + 0 ^ 2 + 100)) +
          Real.logb 2 (1 + (250 / ((-40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100)) /
            (1 + 250 / ((-40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100)))) <
        (1 / 2 : ℝ) * (Real.logb 2 (1 + 250 / ((40 - 39 : ℝ) ^ 2 + 0 ^ 2 + 100)) +
          Real.logb 2 (1 + (250 / ((40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100)) /
            (1 + 250 / ((40 - 40 : ℝ) ^ 2 + 0 ^ 2 + 100)))))
      (by norm_num : (0 : ℝ) < 11 / 2 + 500 / ((-40 + 60) ^ 2 + 0 ^ 2 + 100))
    have hstep2 := div_lt_div_of_pos_left hnum_pos
      (by norm_num : (0 : ℝ) < 11 / 2 + 500 / ((40 + 60) ^ 2 + 0 ^ 2 + 100))
      (by norm_num : (11 / 2 : ℝ) + 500 / ((40 + 60) ^ 2 + 0 ^ 2 + 100) <
        11 / 2 + 500 / ((-40 + 60) ^ 2 + 0 ^ 2 + 100))
    exact hstep1.trans hstep2
  have hexists_opt5 : ∃ x₀Star y₀Star, IsOptimalP5 net (1 / 2) wPU q p α x₀Star y₀Star := by
    let box : Set (ℝ × ℝ) := Set.Icc (-40 : ℝ) 40 ×ˢ Set.Icc (-40 : ℝ) 40
    have hcont : ContinuousOn (fun xy : ℝ × ℝ ↦ energyEfficiency net xy.1 xy.2 (1 / 2) wPU q p α)
        box := by
      intro xy _
      have hfun : (fun z : ℝ × ℝ ↦ energyEfficiency net z.1 z.2 (1 / 2) wPU q p α) =
          fun z : ℝ × ℝ ↦
            ((1 / 2 : ℝ) *
              (Real.log (1 + 250 / ((z.1 - 39) ^ 2 + z.2 ^ 2 + 100)) / Real.log 2 +
                Real.log (1 + (250 / ((z.1 - 40) ^ 2 + z.2 ^ 2 + 100)) /
                  (1 + 250 / ((z.1 - 40) ^ 2 + z.2 ^ 2 + 100))) / Real.log 2)) /
            (11 / 2 + 500 / ((z.1 + 60) ^ 2 + z.2 ^ 2 + 100)) := by
        ext z
        rw [hee_formula z.1 z.2, Real.logb, Real.logb]
      rw [hfun]
      have hd1 : (xy.1 - 39) ^ 2 + xy.2 ^ 2 + 100 ≠ 0 := by positivity
      have hd2 : (xy.1 - 40) ^ 2 + xy.2 ^ 2 + 100 ≠ 0 := by positivity
      have hd3 : (xy.1 + 60) ^ 2 + xy.2 ^ 2 + 100 ≠ 0 := by positivity
      have hl1 : 1 + 250 / ((xy.1 - 39) ^ 2 + xy.2 ^ 2 + 100) ≠ 0 := by positivity
      have hl2 : 1 + 250 / ((xy.1 - 40) ^ 2 + xy.2 ^ 2 + 100) ≠ 0 := by positivity
      have hl3 : 1 + (250 / ((xy.1 - 40) ^ 2 + xy.2 ^ 2 + 100)) /
          (1 + 250 / ((xy.1 - 40) ^ 2 + xy.2 ^ 2 + 100)) ≠ 0 := by positivity
      have hden : (11 / 2 : ℝ) + 500 / ((xy.1 + 60) ^ 2 + xy.2 ^ 2 + 100) ≠ 0 := by positivity
      refine ContinuousAt.continuousWithinAt ?_
      fun_prop (disch := assumption)
    obtain ⟨⟨xS, yS⟩, hmem, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨((-40 : ℝ), (0 : ℝ)), ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩ hcont
    exact ⟨xS, yS, ⟨⟨hmem.1, hmem.2⟩, fun x' y' hfeas' ↦
      isMaxOn_iff.mp hmax (x', y') ⟨hfeas'.1, hfeas'.2⟩⟩⟩
  refine ⟨net, -40, 0, 1 / 2, wPU, q, p, α, hFeasInit, hexists_opt5,
    fun x₀Star y₀Star hOpt5 hFeasStar ↦ ?_⟩
  have hfeas40 : IsFeasibleP5 net 40 0 :=
    ⟨⟨by simp [net, p5InfeasibleNet], by simp [net, p5InfeasibleNet]⟩,
      ⟨by simp [net, p5InfeasibleNet], by simp [net, p5InfeasibleNet]⟩⟩
  have hee_ge := hOpt5.2 40 0 hfeas40
  have hne : (x₀Star, y₀Star) ≠ ((-40 : ℝ), (0 : ℝ)) := by
    intro heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    linarith [hee_strict, hee_ge]
  have hxMin : -40 ≤ x₀Star := hOpt5.1.1.1
  have hsq_gt : (500 : ℝ) < (x₀Star + 60) ^ 2 + y₀Star ^ 2 + 100 := by
    by_contra! hle
    have hx_ge : (400 : ℝ) ≤ (x₀Star + 60) ^ 2 := by nlinarith
    have hy0 : y₀Star = 0 := by nlinarith [sq_nonneg y₀Star]
    have hx40 : x₀Star = -40 := by nlinarith [sq_nonneg (x₀Star + 40), sq_nonneg y₀Star]
    exact hne (Prod.ext hx40 hy0)
  have hc1 := hFeasStar.2.1
  rw [Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
    (fun h ↦ absurd (Finset.mem_univ n0) h), hwpt_eq x₀Star y₀Star] at hc1
  dsimp [p] at hc1
  rw [le_div_iff₀ (by positivity)] at hc1
  linarith

end AppendixCCounterexamples

end Papers.arxiv_2204_09350

end
