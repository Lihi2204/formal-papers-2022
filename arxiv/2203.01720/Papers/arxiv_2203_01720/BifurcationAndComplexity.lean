module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Klimm, "Topological data analysis
   of truncated contagion maps", arXiv:2203.01720 (v1), https://arxiv.org/abs/2203.01720, DOI:
   https://doi.org/10.1063/5.0090114. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01720.NoisyGeometricNetworks
public import Papers.arxiv_2203_01720.WattsThresholdModel
public import Papers.arxiv_2203_01720.ContagionMaps
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bifurcation Regimes, WFP/ANC Dynamics, and Complexity Bounds

Formalizes Section III (bifurcation thresholds Eqs. (4)–(5), contagion regimes, dynamical wave
front propagation (WFP) and appearance of new clusters (ANC) theorems on noisy ring lattices, and
the heuristic truncation $s^* = N / 10$) and Section V (computational complexity bounds
$\mathcal{O}(N^2 d)$ versus $\mathcal{O}(N s d)$ and log-linear power-law scaling
$\delta t = \zeta N^\gamma$) from Florian Klimm, *Topological data analysis of truncated contagion
maps*, `arXiv:2203.01720v1`, under standard Lean axioms.

## Main declarations

- **Critical bifurcation thresholds** (Sec. III, Eqs. (4)–(5)): `wfpThreshold`, `ancThreshold`,
  `wfpThreshold_pos`, `wfpThreshold_le_half`, `ancThreshold_nonneg`, `ancThreshold_lt_one`,
  `wfpThreshold_eq_ancThreshold_iff`, `ancThreshold_lt_wfpThreshold_iff`, and
  `wfpThreshold_lt_ancThreshold_iff`.
- **Contagion regimes and benchmark parameter points** (Sec. III): `IsExclusivelyWFP`,
  `IsExclusivelyANC`, `IsBothWFPAndANC`, `IsNeitherRegime`, `ancThreshold_noisiness_six_two`,
  `wfpThreshold_noisiness_six_two`, and exact regime membership at $T \in \{0.05, 0.2, 0.3, 0.45\}$
  for $\alpha = 2 / 6 = 1 / 3$.
- **Dynamical WFP and ANC theorems on noisy ring lattices** (Sec. III):
  `wfpThreshold_noisiness_eq`, `ancThreshold_noisiness_eq`,
  `not_activatesAt_of_ancThreshold_le_of_disjoint_ringLattice`,
  `activatesAt_of_lt_ancThreshold_of_subset_nonGeometric`,
  `ringLattice_ball_subset_wtmActiveSet_of_lt_wfpThreshold`, and
  `wtmActiveSet_ringLattice_eq_clusterSeed_of_wfpThreshold_le`.
- **Heuristic truncation and computational complexity** (Sec. III & Sec. V):
  `heuristicTruncation`, `heuristicTruncation_fourHundred`,
  `heuristicTruncation_twoHundredTwentyThree`, `fullContagionWorkBound`,
  `truncatedContagionStepWork`, `truncatedContagionWorkBound`,
  `truncatedContagionStepWork_le_full`, `truncatedContagionStepWork_le_bound`,
  `truncatedContagionStepWork_eq_of_le`, `powerLawScaling`, `log_powerLawScaling`, and
  `powerLawScaling_div`.

## Source correspondence

- `topologicalAnalysisTruncated.tex`, Section III (lines 273–284):
  `wfpThreshold` ($T^{\mathrm{(WFP)}} = 1/(2 + 2\alpha)$), `ancThreshold`
  ($T^{\mathrm{(ANC)}} = \alpha/(1 + \alpha)$), intersection at $(\alpha, T) = (1/2, 1/3)$, the
  four regimes (`IsExclusivelyWFP`, `IsExclusivelyANC`, `IsBothWFPAndANC`, `IsNeitherRegime`),
  benchmark evaluations at $\alpha = 1/3$ and $T \in \{0.05, 0.2, 0.3, 0.45\}$, WFP/ANC single-step
  and multi-step dynamics on noisy ring lattices, and heuristic truncation $s^* = N / 10$.
- `topologicalAnalysisTruncated.tex`, Section V (lines 351–355) and
  Section VI (line 376): `fullContagionWorkBound` ($\mathcal{O}(N^2 d)$),
  `truncatedContagionStepWork` / `truncatedContagionWorkBound` ($\mathcal{O}(N s d)$),
  `powerLawScaling` ($\delta t = \zeta N^\gamma$), `log_powerLawScaling`, `powerLawScaling_div`,
  and $s^* = \lfloor 223 / 10 \rfloor = 22$.
-/

@[expose] public section

namespace Papers.arxiv_2203_01720

/-! ### 1. Critical bifurcation thresholds for WFP and ANC -/

section BifurcationThresholds

/-- Critical threshold $T^{\mathrm{(WFP)}} = 1 / (2 + 2\alpha)$ above which wave front propagation
(WFP) does not occur on a noisy ring lattice of noisiness $\alpha$. -/
noncomputable def wfpThreshold (α : ℝ) : ℝ := 1 / (2 + 2 * α)

/-- Definitional unfolding of `wfpThreshold`. -/
theorem wfpThreshold_def : wfpThreshold = fun α : ℝ ↦ 1 / (2 + 2 * α) := by rfl

/-- Evaluation of `wfpThreshold` at `α`. -/
@[simp, grind =]
theorem wfpThreshold_apply (α : ℝ) : wfpThreshold α = 1 / (2 + 2 * α) := by rfl

/-- At zero noisiness `α = 0`, `wfpThreshold 0 = 1 / 2`. -/
theorem wfpThreshold_zero : wfpThreshold 0 = 1 / 2 := by norm_num [wfpThreshold]

/-- Strict positivity of `wfpThreshold α` for `0 ≤ α`. -/
theorem wfpThreshold_pos {α : ℝ} (hα : 0 ≤ α) : 0 < wfpThreshold α := by
  rw [wfpThreshold_apply]; positivity

/-- Upper bound `wfpThreshold α ≤ 1 / 2` for `0 ≤ α`. -/
theorem wfpThreshold_le_half {α : ℝ} (hα : 0 ≤ α) : wfpThreshold α ≤ 1 / 2 := by
  rw [wfpThreshold_apply, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- `wfpThreshold` is antitone on `[-1, ∞)` (and in particular on `[0, ∞)`). -/
theorem wfpThreshold_anti {α₁ α₂ : ℝ} (hα₁ : -1 < α₁) (h : α₁ ≤ α₂) :
    wfpThreshold α₂ ≤ wfpThreshold α₁ := by
  rw [wfpThreshold_apply, wfpThreshold_apply, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- `wfpThreshold` is strictly antitone on `(-1, ∞)`. -/
theorem wfpThreshold_lt_wfpThreshold_of_lt {α₁ α₂ : ℝ} (hα₁ : -1 < α₁) (h : α₁ < α₂) :
    wfpThreshold α₂ < wfpThreshold α₁ := by
  rw [wfpThreshold_apply, wfpThreshold_apply, div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Critical threshold $T^{\mathrm{(ANC)}} = \alpha / (1 + \alpha)$ above which appearance of new
clusters (ANC) does not occur on a noisy ring lattice of noisiness $\alpha$. -/
noncomputable def ancThreshold (α : ℝ) : ℝ := α / (1 + α)

/-- Definitional unfolding of `ancThreshold`. -/
theorem ancThreshold_def : ancThreshold = fun α : ℝ ↦ α / (1 + α) := by rfl

/-- Evaluation of `ancThreshold` at `α`. -/
@[simp, grind =]
theorem ancThreshold_apply (α : ℝ) : ancThreshold α = α / (1 + α) := by rfl

/-- At zero noisiness `α = 0`, `ancThreshold 0 = 0`. -/
theorem ancThreshold_zero : ancThreshold 0 = 0 := by norm_num [ancThreshold]

/-- Nonnegativity of `ancThreshold α` for `0 ≤ α`. -/
theorem ancThreshold_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ ancThreshold α := by
  rw [ancThreshold_apply]; positivity

/-- For `0 ≤ α`, `0 < ancThreshold α` holds if and only if `0 < α`. -/
theorem ancThreshold_pos_iff {α : ℝ} (hα : 0 ≤ α) : 0 < ancThreshold α ↔ 0 < α := by
  rw [ancThreshold_apply, div_pos_iff_of_pos_right (by linarith)]

/-- Strict upper bound `ancThreshold α < 1` for `0 ≤ α`. -/
theorem ancThreshold_lt_one {α : ℝ} (hα : 0 ≤ α) : ancThreshold α < 1 := by
  rw [ancThreshold_apply, div_lt_one (by linarith)]
  linarith

/-- `ancThreshold` is monotone on `(-1, ∞)` (and in particular on `[0, ∞)`). -/
theorem ancThreshold_mono {α₁ α₂ : ℝ} (hα₁ : -1 < α₁) (h : α₁ ≤ α₂) :
    ancThreshold α₁ ≤ ancThreshold α₂ := by
  rw [ancThreshold_apply, ancThreshold_apply, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- `ancThreshold` is strictly monotone on `(-1, ∞)`. -/
theorem ancThreshold_lt_ancThreshold_of_lt {α₁ α₂ : ℝ} (hα₁ : -1 < α₁) (h : α₁ < α₂) :
    ancThreshold α₁ < ancThreshold α₂ := by
  rw [ancThreshold_apply, ancThreshold_apply, div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Evaluation `wfpThreshold (1 / 2) = 1 / 3` at the bifurcation intersection point. -/
theorem wfpThreshold_half : wfpThreshold (1 / 2) = 1 / 3 := by norm_num [wfpThreshold]

/-- Evaluation `ancThreshold (1 / 2) = 1 / 3` at the bifurcation intersection point. -/
theorem ancThreshold_half : ancThreshold (1 / 2) = 1 / 3 := by norm_num [ancThreshold]

/-- Algebraic difference between `wfpThreshold α` and `ancThreshold α` for `-1 < α`. -/
theorem wfpThreshold_sub_ancThreshold {α : ℝ} (hα : -1 < α) :
    wfpThreshold α - ancThreshold α = (1 - 2 * α) / (2 * (1 + α)) := by
  have h1 : 1 + α ≠ 0 := by linarith
  have h2 : 2 + 2 * α ≠ 0 := by linarith
  rw [wfpThreshold_apply, ancThreshold_apply]
  field_simp [h1, h2]

/-- For `-1 < α`, the WFP and ANC thresholds intersect exclusively at `α = 1 / 2`. -/
theorem wfpThreshold_eq_ancThreshold_iff {α : ℝ} (hα : -1 < α) :
    wfpThreshold α = ancThreshold α ↔ α = 1 / 2 := by
  rw [← sub_eq_zero, wfpThreshold_sub_ancThreshold hα, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by linarith)⟩
  have hden_pos : 0 < 2 * (1 + α) := mul_pos (by norm_num) (by linarith)
  rcases h with hnum | hden
  · linarith
  · exact absurd hden hden_pos.ne'

/-- For `-1 < α`, `ancThreshold α < wfpThreshold α` holds if and only if `α < 1 / 2`. -/
theorem ancThreshold_lt_wfpThreshold_iff {α : ℝ} (hα : -1 < α) :
    ancThreshold α < wfpThreshold α ↔ α < 1 / 2 := by
  rw [← sub_pos, wfpThreshold_sub_ancThreshold hα,
    div_pos_iff_of_pos_right (mul_pos (by norm_num) (by linarith))]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `-1 < α`, `wfpThreshold α < ancThreshold α` holds if and only if `1 / 2 < α`. -/
theorem wfpThreshold_lt_ancThreshold_iff {α : ℝ} (hα : -1 < α) :
    wfpThreshold α < ancThreshold α ↔ 1 / 2 < α := by
  have hdiff : ancThreshold α - wfpThreshold α = (2 * α - 1) / (2 * (1 + α)) := by
    have hsub := wfpThreshold_sub_ancThreshold hα
    have hneg : -((1 - 2 * α) / (2 * (1 + α))) = (2 * α - 1) / (2 * (1 + α)) := by ring
    linarith
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right (mul_pos (by norm_num) (by linarith)), sub_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end BifurcationThresholds

/-! ### 2. Contagion regimes and benchmark evaluations -/

section ContagionRegimes

/-- Parameter regime in which exclusively wave front propagation (WFP) occurs:
`0 ≤ T`, `ancThreshold α ≤ T`, and `T < wfpThreshold α`. -/
def IsExclusivelyWFP (α T : ℝ) : Prop :=
  0 ≤ T ∧ ancThreshold α ≤ T ∧ T < wfpThreshold α

/-- Definitional unfolding of `IsExclusivelyWFP`. -/
theorem isExclusivelyWFP_def (α T : ℝ) :
    IsExclusivelyWFP α T = (0 ≤ T ∧ ancThreshold α ≤ T ∧ T < wfpThreshold α) := by rfl

/-- Logical characterization of `IsExclusivelyWFP`. -/
@[simp, grind =]
theorem isExclusivelyWFP_iff (α T : ℝ) :
    IsExclusivelyWFP α T ↔ 0 ≤ T ∧ ancThreshold α ≤ T ∧ T < wfpThreshold α := by rfl

/-- Parameter regime in which exclusively appearance of new clusters (ANC) occurs:
`0 ≤ T`, `wfpThreshold α ≤ T`, and `T < ancThreshold α`. -/
def IsExclusivelyANC (α T : ℝ) : Prop :=
  0 ≤ T ∧ wfpThreshold α ≤ T ∧ T < ancThreshold α

/-- Definitional unfolding of `IsExclusivelyANC`. -/
theorem isExclusivelyANC_def (α T : ℝ) :
    IsExclusivelyANC α T = (0 ≤ T ∧ wfpThreshold α ≤ T ∧ T < ancThreshold α) := by rfl

/-- Logical characterization of `IsExclusivelyANC`. -/
@[simp, grind =]
theorem isExclusivelyANC_iff (α T : ℝ) :
    IsExclusivelyANC α T ↔ 0 ≤ T ∧ wfpThreshold α ≤ T ∧ T < ancThreshold α := by rfl

/-- Parameter regime in which both WFP and ANC occur:
`0 ≤ T`, `T < wfpThreshold α`, and `T < ancThreshold α`. -/
def IsBothWFPAndANC (α T : ℝ) : Prop :=
  0 ≤ T ∧ T < wfpThreshold α ∧ T < ancThreshold α

/-- Definitional unfolding of `IsBothWFPAndANC`. -/
theorem isBothWFPAndANC_def (α T : ℝ) :
    IsBothWFPAndANC α T = (0 ≤ T ∧ T < wfpThreshold α ∧ T < ancThreshold α) := by rfl

/-- Logical characterization of `IsBothWFPAndANC`. -/
@[simp, grind =]
theorem isBothWFPAndANC_iff (α T : ℝ) :
    IsBothWFPAndANC α T ↔ 0 ≤ T ∧ T < wfpThreshold α ∧ T < ancThreshold α := by rfl

/-- Parameter regime in which neither WFP nor ANC occurs:
`0 ≤ T`, `wfpThreshold α ≤ T`, and `ancThreshold α ≤ T`. -/
def IsNeitherRegime (α T : ℝ) : Prop :=
  0 ≤ T ∧ wfpThreshold α ≤ T ∧ ancThreshold α ≤ T

/-- Definitional unfolding of `IsNeitherRegime`. -/
theorem isNeitherRegime_def (α T : ℝ) :
    IsNeitherRegime α T = (0 ≤ T ∧ wfpThreshold α ≤ T ∧ ancThreshold α ≤ T) := by rfl

/-- Logical characterization of `IsNeitherRegime`. -/
@[simp, grind =]
theorem isNeitherRegime_iff (α T : ℝ) :
    IsNeitherRegime α T ↔ 0 ≤ T ∧ wfpThreshold α ≤ T ∧ ancThreshold α ≤ T := by rfl

/-- Exhaustive four-way partition of the nonnegative threshold half-plane `0 ≤ T`. -/
theorem contagion_regime_partition (α : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsBothWFPAndANC α T ∨ IsExclusivelyWFP α T ∨ IsExclusivelyANC α T ∨ IsNeitherRegime α T := by
  rcases lt_or_ge T (wfpThreshold α) with hW | hW <;>
    rcases lt_or_ge T (ancThreshold α) with hA | hA
  · exact Or.inl ⟨hT, hW, hA⟩
  · exact Or.inr (Or.inl ⟨hT, hA, hW⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hT, hW, hA⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hT, hW, hA⟩))

/-- For `-1 < α` with `1 / 2 ≤ α`, the exclusively WFP regime is empty. -/
theorem not_isExclusivelyWFP_of_half_le {α : ℝ} (hα : 1 / 2 ≤ α) (T : ℝ) :
    ¬ IsExclusivelyWFP α T := by
  rintro ⟨_, hA, hW⟩
  have hcmp : ¬ ancThreshold α < wfpThreshold α :=
    mt (ancThreshold_lt_wfpThreshold_iff (by linarith)).mp (by linarith)
  linarith

/-- For `-1 < α` with `α ≤ 1 / 2`, the exclusively ANC regime is empty. -/
theorem not_isExclusivelyANC_of_le_half {α : ℝ} (hα₀ : -1 < α) (hα₁ : α ≤ 1 / 2) (T : ℝ) :
    ¬ IsExclusivelyANC α T := by
  rintro ⟨_, hW, hA⟩
  have hcmp : ¬ wfpThreshold α < ancThreshold α :=
    mt (wfpThreshold_lt_ancThreshold_iff hα₀).mp (by linarith)
  linarith

/-- At benchmark noisiness $\alpha = 1 / 3$, `ancThreshold (1 / 3) = 1 / 4`. -/
theorem ancThreshold_one_third : ancThreshold (1 / 3) = 1 / 4 := by norm_num [ancThreshold]

/-- At benchmark noisiness $\alpha = 1 / 3$, `wfpThreshold (1 / 3) = 3 / 8`. -/
theorem wfpThreshold_one_third : wfpThreshold (1 / 3) = 3 / 8 := by norm_num [wfpThreshold]

/-- At $(d^{(G)}, d^{(NG)}) = (6, 2)$, `ancThreshold (noisiness 6 2) = 1 / 4`. -/
theorem ancThreshold_noisiness_six_two : ancThreshold (noisiness 6 2) = 1 / 4 := by
  rw [noisiness_six_two, ancThreshold_one_third]

/-- At $(d^{(G)}, d^{(NG)}) = (6, 2)$, `wfpThreshold (noisiness 6 2) = 3 / 8`. -/
theorem wfpThreshold_noisiness_six_two : wfpThreshold (noisiness 6 2) = 3 / 8 := by
  rw [noisiness_six_two, wfpThreshold_one_third]

/-- Benchmark threshold $T = 0.05$ at $\alpha = 2 / 6 = 1 / 3$ lies in `IsBothWFPAndANC`. -/
theorem isBothWFPAndANC_benchmark_zero_five : IsBothWFPAndANC (noisiness 6 2) 0.05 := by
  rw [isBothWFPAndANC_iff, wfpThreshold_noisiness_six_two, ancThreshold_noisiness_six_two]
  norm_num

/-- Benchmark threshold $T = 0.2$ at $\alpha = 2 / 6 = 1 / 3$ lies in `IsBothWFPAndANC`. -/
theorem isBothWFPAndANC_benchmark_two_tenths : IsBothWFPAndANC (noisiness 6 2) 0.2 := by
  rw [isBothWFPAndANC_iff, wfpThreshold_noisiness_six_two, ancThreshold_noisiness_six_two]
  norm_num

/-- Benchmark threshold $T = 0.3$ at $\alpha = 2 / 6 = 1 / 3$ lies in `IsExclusivelyWFP`. -/
theorem isExclusivelyWFP_benchmark_three_tenths : IsExclusivelyWFP (noisiness 6 2) 0.3 := by
  rw [isExclusivelyWFP_iff, wfpThreshold_noisiness_six_two, ancThreshold_noisiness_six_two]
  norm_num

/-- Benchmark threshold $T = 0.45$ at $\alpha = 2 / 6 = 1 / 3$ lies in `IsNeitherRegime`. -/
theorem isNeitherRegime_benchmark_forty_five : IsNeitherRegime (noisiness 6 2) 0.45 := by
  rw [isNeitherRegime_iff, wfpThreshold_noisiness_six_two, ancThreshold_noisiness_six_two]
  norm_num

end ContagionRegimes

/-! ### 3. Dynamical WFP and ANC theorems on noisy ring lattices -/

section NoisyRingLatticeDynamics

/-- Exact degree-ratio expression for `wfpThreshold (noisiness (2 * k) d_NG)` when `0 < k`. -/
theorem wfpThreshold_noisiness_eq {k d_NG : ℕ} (hk : 0 < k) :
    wfpThreshold (noisiness (2 * k) d_NG) = (k : ℝ) / ((2 * k + d_NG : ℕ) : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hden_ne : 2 * (k : ℝ) + (d_NG : ℝ) ≠ 0 := by positivity
  rw [wfpThreshold_apply, noisiness_apply]
  push_cast
  field_simp [hk_ne, hden_ne]

/-- Exact degree-ratio expression for `ancThreshold (noisiness (2 * k) d_NG)` when `0 < k`. -/
theorem ancThreshold_noisiness_eq {k d_NG : ℕ} (hk : 0 < k) :
    ancThreshold (noisiness (2 * k) d_NG) = (d_NG : ℝ) / ((2 * k + d_NG : ℕ) : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hden_ne : 2 * (k : ℝ) + (d_NG : ℝ) ≠ 0 := by positivity
  rw [ancThreshold_apply, noisiness_apply]
  push_cast
  field_simp [hk_ne, hden_ne]

/-- **ANC suppression theorem**: on any noisy ring lattice `IsNoisyRingLattice k d_NG G_NG G` with
`0 < k` and `ancThreshold (noisiness (2 * k) d_NG) ≤ T`, no vertex `v` whose geometric neighborhood
`(ringLattice N k).neighborSet v` is disjoint from the active set `A` can activate in the next
step. -/
theorem not_activatesAt_of_ancThreshold_le_of_disjoint_ringLattice {N k d_NG : ℕ}
    {G_NG G : SimpleGraph (Fin N)} (hNRL : IsNoisyRingLattice k d_NG G_NG G) (hk : 0 < k)
    {T : ℝ} (hT : ancThreshold (noisiness (2 * k) d_NG) ≤ T) {A : Finset (Fin N)} {v : Fin N}
    (hdisj : Disjoint ((ringLattice N k).neighborSet v) (A : Set (Fin N))) :
    ¬ activatesAt G T A v := by
  intro hact
  rw [activatesAt_iff] at hact
  rcases hact with ⟨_, hlt⟩
  have hdeg : (G.neighborSet v).ncard = 2 * k + d_NG := hNRL.ncard_neighborSet_eq v
  obtain ⟨_, hreg, _, hG_eq⟩ := (isNoisyRingLattice_iff k d_NG G_NG G).mp hNRL
  have hden_pos : (0 : ℝ) < ((2 * k + d_NG : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinter_sub : G.neighborSet v ∩ (A : Set (Fin N)) ⊆ G_NG.neighborSet v := by
    intro u hu
    rw [hG_eq, SimpleGraph.neighborSet_sup, Set.union_inter_distrib_right,
      hdisj.inter_eq, Set.empty_union] at hu
    exact hu.1
  have hcnt_le : activeNeighborCount G A v ≤ d_NG := by
    rw [activeNeighborCount_def, ← hreg v]
    exact Set.ncard_le_ncard hinter_sub (Set.toFinite _)
  have hcnt_le_real : (activeNeighborCount G A v : ℝ) ≤ (d_NG : ℝ) := Nat.cast_le.mpr hcnt_le
  have hfrac_le :
      (activeNeighborCount G A v : ℝ) / ((G.neighborSet v).ncard : ℝ) ≤
        ancThreshold (noisiness (2 * k) d_NG) := by
    rw [hdeg, ancThreshold_noisiness_eq hk]
    exact div_le_div_of_nonneg_right hcnt_le_real hden_pos.le
  linarith

/-- **ANC nucleation theorem**: on any noisy ring lattice `IsNoisyRingLattice k d_NG G_NG G` with
`0 < k` and `0 ≤ T < ancThreshold (noisiness (2 * k) d_NG)`, any vertex `v` all of whose
non-geometric neighbors `G_NG.neighborSet v` are active activates in one step. -/
theorem activatesAt_of_lt_ancThreshold_of_subset_nonGeometric {N k d_NG : ℕ}
    {G_NG G : SimpleGraph (Fin N)} (hNRL : IsNoisyRingLattice k d_NG G_NG G) (hk : 0 < k)
    {T : ℝ} (_ : 0 ≤ T) (hT₁ : T < ancThreshold (noisiness (2 * k) d_NG))
    {A : Finset (Fin N)} {v : Fin N} (hsub : G_NG.neighborSet v ⊆ (A : Set (Fin N))) :
    activatesAt G T A v := by
  have hdeg : (G.neighborSet v).ncard = 2 * k + d_NG := hNRL.ncard_neighborSet_eq v
  obtain ⟨_, hreg, _, hG_eq⟩ := (isNoisyRingLattice_iff k d_NG G_NG G).mp hNRL
  have hdeg_pos : 0 < (G.neighborSet v).ncard := by omega
  have hden_pos : (0 : ℝ) < ((2 * k + d_NG : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNG_sub : G_NG.neighborSet v ⊆ G.neighborSet v ∩ (A : Set (Fin N)) := by
    refine Set.subset_inter (fun u hu ↦ ?_) hsub
    rw [hG_eq, SimpleGraph.neighborSet_sup]
    exact Or.inr hu
  have hcnt_ge : d_NG ≤ activeNeighborCount G A v := by
    rw [activeNeighborCount_def, ← hreg v]
    exact Set.ncard_le_ncard hNG_sub (Set.toFinite _)
  have hcnt_ge_real : (d_NG : ℝ) ≤ (activeNeighborCount G A v : ℝ) := Nat.cast_le.mpr hcnt_ge
  rw [activatesAt_iff]
  refine ⟨hdeg_pos, lt_of_lt_of_le hT₁ ?_⟩
  rw [ancThreshold_noisiness_eq hk, hdeg]
  exact div_le_div_of_nonneg_right hcnt_ge_real hden_pos.le

private def ringLatticeFwdStep {N k : ℕ} (hkN : 2 * k < N) (i : Fin N) (r : Fin k) : Fin N :=
  i + ⟨r.val + 1, by omega⟩

private def ringLatticeBwdStep {N k : ℕ} (hkN : 2 * k < N) (i : Fin N) (r : Fin k) : Fin N :=
  i - ⟨r.val + 1, by omega⟩

private lemma ringLatticeFwdStep_injective {N k : ℕ} (hkN : 2 * k < N) (i : Fin N) :
    Function.Injective (ringLatticeFwdStep hkN i) := by
  intro r₁ r₂ h
  dsimp only [ringLatticeFwdStep] at h
  have h' : (⟨r₁.val + 1, by omega⟩ : Fin N) = ⟨r₂.val + 1, by omega⟩ := add_left_cancel h
  have hv := congrArg Fin.val h'
  dsimp only at hv
  exact Fin.ext (by omega)

private lemma ringLatticeBwdStep_injective {N k : ℕ} (hkN : 2 * k < N) (i : Fin N) :
    Function.Injective (ringLatticeBwdStep hkN i) := by
  intro r₁ r₂ h
  have : NeZero N := ⟨i.pos.ne'⟩
  dsimp only [ringLatticeBwdStep] at h
  have h' : (⟨r₁.val + 1, by omega⟩ : Fin N) = ⟨r₂.val + 1, by omega⟩ := sub_right_inj.mp h
  have hv := congrArg Fin.val h'
  dsimp only at hv
  exact Fin.ext (by omega)

private lemma ringLatticeFwdStep_adj {N k : ℕ} (hkN : 2 * k < N) (i : Fin N) (r : Fin k) :
    (ringLattice N k).Adj i (ringLatticeFwdStep hkN i r) := by
  have : NeZero N := ⟨i.pos.ne'⟩
  dsimp only [ringLatticeFwdStep]
  let δ : Fin N := ⟨r.val + 1, by omega⟩
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by
    have hv := congrArg Fin.val h0; rw [Fin.val_zero] at hv; dsimp [δ] at hv; omega
  rw [ringLattice_adj]
  refine ⟨fun h ↦ hδ_ne ?_, ?_⟩
  · have h' := congrArg (· - i) h.symm; rwa [add_sub_cancel_left, sub_self] at h'
  · rw [cyclicDist_comm, cyclicDist_eq_cyclicDist_sub_zero, add_sub_cancel_left, cyclicDist_def]
    exact (min_le_left _ _).trans (by rw [sub_zero]; dsimp [δ]; omega)

private lemma ringLatticeBwdStep_adj {N k : ℕ} (hkN : 2 * k < N) (i : Fin N) (r : Fin k) :
    (ringLattice N k).Adj i (ringLatticeBwdStep hkN i r) := by
  have : NeZero N := ⟨i.pos.ne'⟩
  dsimp only [ringLatticeBwdStep]
  let δ : Fin N := ⟨r.val + 1, by omega⟩
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by
    have hv := congrArg Fin.val h0; rw [Fin.val_zero] at hv; dsimp [δ] at hv; omega
  rw [ringLattice_adj]
  refine ⟨fun h ↦ hδ_ne ?_, ?_⟩
  · have h' := (congrArg (i - ·) h).symm; rwa [sub_sub_cancel, sub_self] at h'
  · rw [cyclicDist_eq_cyclicDist_sub_zero, sub_sub_cancel, cyclicDist_def]
    exact (min_le_left _ _).trans (by rw [sub_zero]; dsimp [δ]; omega)

private lemma ringLatticeFwdStep_ne_bwdStep {N k : ℕ} (hkN : 2 * k < N) (i : Fin N)
    (r₁ r₂ : Fin k) : ringLatticeFwdStep hkN i r₁ ≠ ringLatticeBwdStep hkN i r₂ := by
  have : NeZero N := ⟨i.pos.ne'⟩
  intro h
  dsimp only [ringLatticeFwdStep, ringLatticeBwdStep] at h
  let δ₁ : Fin N := ⟨r₁.val + 1, by omega⟩
  let δ₂ : Fin N := ⟨r₂.val + 1, by omega⟩
  have hsum : δ₁ + δ₂ = 0 := by
    have h1 := congrArg (· - i) h
    rw [add_sub_cancel_left, sub_right_comm, sub_self, zero_sub] at h1
    exact add_eq_zero_iff_eq_neg.mpr h1
  have hv := congrArg Fin.val hsum
  rw [Fin.val_add, Fin.val_zero, Nat.mod_eq_of_lt (by dsimp [δ₁, δ₂]; omega)] at hv
  dsimp [δ₁, δ₂] at hv
  omega

/-- **WFP wavefront propagation theorem**: on any noisy ring lattice
`IsNoisyRingLattice k d_NG G_NG G` with `0 < k`, `0 ≤ T < wfpThreshold (noisiness (2 * k) d_NG)`,
and `2 * (k + t) < N`, every vertex `i` within cyclic distance `k + t` of `j` is active at step
`t` starting from `clusterSeed G j`. -/
theorem ringLattice_ball_subset_wtmActiveSet_of_lt_wfpThreshold {N k d_NG : ℕ}
    {G_NG G : SimpleGraph (Fin N)} (hNRL : IsNoisyRingLattice k d_NG G_NG G) (hk : 0 < k)
    {T : ℝ} (_ : 0 ≤ T) (hT₁ : T < wfpThreshold (noisiness (2 * k) d_NG))
    (j : Fin N) {t : ℕ} (ht : 2 * (k + t) < N) {i : Fin N} (hi : cyclicDist i j ≤ k + t) :
    i ∈ wtmActiveSet G T (clusterSeed G j) t := by
  have : NeZero N := ⟨i.pos.ne'⟩
  obtain ⟨_, _, _, hG_eq⟩ := (isNoisyRingLattice_iff k d_NG G_NG G).mp hNRL
  induction t generalizing i with
  | zero =>
    rw [wtmActiveSet_zero, mem_clusterSeed_iff]
    rw [add_zero, ← mem_clusterSeed_ringLattice_iff, mem_clusterSeed_iff] at hi
    rcases hi with rfl | hadj
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [hG_eq]
      exact Or.inl hadj
  | succ t ih =>
    rw [wtmActiveSet_succ, mem_wtmStep_iff]
    rcases le_or_gt (cyclicDist i j) (k + t) with hle | hgt
    · exact Or.inl (ih (by omega) hle)
    · right
      have hcyc : cyclicDist i j = k + t + 1 := by omega
      have hkN : 2 * k < N := by omega
      let A := wtmActiveSet G T (clusterSeed G j) t
      have hex_step : ∃ f : Fin k → Fin N, Function.Injective f ∧
          ∀ r : Fin k, (ringLattice N k).Adj i (f r) ∧ cyclicDist (f r) j ≤ k + t := by
        rcases le_total (i - j).val (j - i).val with hij | hji
        · have hij_eq : (i - j).val = k + t + 1 := by
            rw [cyclicDist_def, min_eq_left hij] at hcyc; exact hcyc
          refine ⟨ringLatticeBwdStep hkN i, ringLatticeBwdStep_injective hkN i, fun r ↦ ?_⟩
          refine ⟨ringLatticeBwdStep_adj hkN i r, ?_⟩
          let δ : Fin N := ⟨r.val + 1, by omega⟩
          have hδ_le : δ.val ≤ (i - j).val := by dsimp [δ]; omega
          have hsub_val : (ringLatticeBwdStep hkN i r - j).val = k + t - r.val := by
            dsimp only [ringLatticeBwdStep]
            change ((i - δ) - j).val = k + t - r.val
            rw [sub_right_comm, Fin.sub_val_of_le hδ_le, hij_eq]
            dsimp [δ]; omega
          rw [cyclicDist_def]
          exact (min_le_left _ _).trans (by omega)
        · have hji_eq : (j - i).val = k + t + 1 := by
            rw [cyclicDist_def, min_eq_right hji] at hcyc; exact hcyc
          refine ⟨ringLatticeFwdStep hkN i, ringLatticeFwdStep_injective hkN i, fun r ↦ ?_⟩
          refine ⟨ringLatticeFwdStep_adj hkN i r, ?_⟩
          let δ : Fin N := ⟨r.val + 1, by omega⟩
          have hδ_le : δ.val ≤ (j - i).val := by dsimp [δ]; omega
          have hsub_val : (j - ringLatticeFwdStep hkN i r).val = k + t - r.val := by
            dsimp only [ringLatticeFwdStep]
            change (j - (i + δ)).val = k + t - r.val
            rw [sub_add_eq_sub_sub, Fin.sub_val_of_le hδ_le, hji_eq]
            dsimp [δ]; omega
          rw [cyclicDist_def]
          exact (min_le_right _ _).trans (by omega)
      obtain ⟨f, hf_inj, hf_prop⟩ := hex_step
      have hsub_inter : ((Finset.univ.image f : Finset (Fin N)) : Set (Fin N)) ⊆
          G.neighborSet i ∩ (A : Set (Fin N)) := by
        intro m hm
        rw [Finset.mem_coe, Finset.mem_image] at hm
        obtain ⟨r, _, rfl⟩ := hm
        obtain ⟨hadj, hdist⟩ := hf_prop r
        refine ⟨?_, Finset.mem_coe.mpr (ih (by omega) hdist)⟩
        rw [hG_eq]
        exact Or.inl hadj
      have hcnt_ge : k ≤ activeNeighborCount G A i := by
        rw [activeNeighborCount_def]
        have hcard : ((Finset.univ.image f : Finset (Fin N)) : Set (Fin N)).ncard = k := by
          rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
            Fintype.card_fin]
        rw [← hcard]
        exact Set.ncard_le_ncard hsub_inter (Set.toFinite _)
      have hdeg : (G.neighborSet i).ncard = 2 * k + d_NG := hNRL.ncard_neighborSet_eq i
      have hden_pos : (0 : ℝ) < ((2 * k + d_NG : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcnt_ge_real : (k : ℝ) ≤ (activeNeighborCount G A i : ℝ) := Nat.cast_le.mpr hcnt_ge
      rw [activatesAt_iff]
      refine ⟨by omega, lt_of_lt_of_le hT₁ ?_⟩
      rw [wfpThreshold_noisiness_eq hk, hdeg]
      exact div_le_div_of_nonneg_right hcnt_ge_real hden_pos.le

private lemma neighborSet_ringLattice_eq_image_union {N k : ℕ} (hkN : 2 * k < N) (i : Fin N) :
    (ringLattice N k).neighborSet i =
      ((Finset.univ.image (ringLatticeFwdStep hkN i) : Finset (Fin N)) : Set (Fin N)) ∪
        ((Finset.univ.image (ringLatticeBwdStep hkN i) : Finset (Fin N)) : Set (Fin N)) := by
  let S : Set (Fin N) :=
    ((Finset.univ.image (ringLatticeFwdStep hkN i) : Finset (Fin N)) : Set (Fin N)) ∪
      ((Finset.univ.image (ringLatticeBwdStep hkN i) : Finset (Fin N)) : Set (Fin N))
  have hsub : S ⊆ (ringLattice N k).neighborSet i := by
    rintro m (hm | hm)
    · rw [Finset.mem_coe, Finset.mem_image] at hm
      obtain ⟨r, _, rfl⟩ := hm
      exact ringLatticeFwdStep_adj hkN i r
    · rw [Finset.mem_coe, Finset.mem_image] at hm
      obtain ⟨r, _, rfl⟩ := hm
      exact ringLatticeBwdStep_adj hkN i r
  have hdisj : Disjoint
      ((Finset.univ.image (ringLatticeFwdStep hkN i) : Finset (Fin N)) : Set (Fin N))
      ((Finset.univ.image (ringLatticeBwdStep hkN i) : Finset (Fin N)) : Set (Fin N)) := by
    rw [Set.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_coe, Finset.mem_image] at hm₁ hm₂
    obtain ⟨r₁, _, rfl⟩ := hm₁
    obtain ⟨r₂, _, heq⟩ := hm₂
    exact ringLatticeFwdStep_ne_bwdStep hkN i r₁ r₂ heq.symm
  have hcard : S.ncard = ((ringLattice N k).neighborSet i).ncard := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_coe_finset, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (ringLatticeFwdStep_injective hkN i),
      Finset.card_image_of_injective _ (ringLatticeBwdStep_injective hkN i),
      Finset.card_univ, Fintype.card_fin, SimpleGraph.ncard_neighborSet,
      degree_ringLattice hkN i]
    omega
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)).symm

private lemma card_filter_le_sub_of_lt {k d : ℕ} (hd : k + 1 ≤ d) :
    (Finset.univ.filter (fun r : Fin k ↦ d ≤ k + r.val + 1)).card ≤ 2 * k + 1 - d := by
  have hsub : Finset.univ.filter (fun r : Fin k ↦ d ≤ k + r.val + 1) ⊆
      (Finset.Ico (d - k - 1) k).attach.image (fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_image]
    refine ⟨⟨r.val, Finset.mem_Ico.mpr ⟨by omega, r.isLt⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact Fin.ext rfl
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by
    rw [Finset.card_attach, Nat.card_Ico]; omega))

private lemma fin_val_neg_of_ne_zero {N : ℕ} [NeZero N] {x : Fin N} (hx : x ≠ 0) :
    (-x).val = N - x.val := by
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext (by simpa using h))
  have hsum : (⟨N - x.val, by omega⟩ : Fin N) + x = 0 :=
    Fin.ext (by rw [Fin.val_add, Nat.sub_add_cancel x.isLt.le, Nat.mod_self, Fin.val_zero])
  rw [(eq_neg_of_add_eq_zero_left hsum).symm]

private lemma fin_sub_val_add_sub_val {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (i - j).val + (j - i).val = N := by
  have : NeZero N := ⟨i.pos.ne'⟩
  rw [(neg_sub i j).symm, fin_val_neg_of_ne_zero (sub_ne_zero.mpr hij)]
  have := (i - j).isLt; omega

/-- **WFP stagnation theorem on pure ring lattices**: when `3 * k + 1 < N` and
`wfpThreshold (noisiness (2 * k) 0) ≤ T` (i.e., `1 / 2 ≤ T`), a cluster-seeded contagion on
`ringLattice N k` never spreads beyond its initial cluster seed `clusterSeed (ringLattice N k) j`.
-/
theorem wtmActiveSet_ringLattice_eq_clusterSeed_of_wfpThreshold_le {N k : ℕ} (hN : 3 * k + 1 < N)
    {T : ℝ} (hT : wfpThreshold (noisiness (2 * k) 0) ≤ T) (j : Fin N) (t : ℕ) :
    wtmActiveSet (ringLattice N k) T (clusterSeed (ringLattice N k) j) t =
      clusterSeed (ringLattice N k) j := by
  have hT_half : 1 / 2 ≤ T := by
    have hw : wfpThreshold (noisiness (2 * k) 0) = 1 / 2 := by
      rw [noisiness_apply, wfpThreshold_apply]
      norm_num
    linarith
  have hT₀ : 0 ≤ T := by linarith
  have hkN : 2 * k < N := by omega
  have hstep : wtmStep (ringLattice N k) T (clusterSeed (ringLattice N k) j) =
      clusterSeed (ringLattice N k) j := by
    ext i
    rw [mem_wtmStep_iff]
    refine ⟨fun hi ↦ hi.elim id fun hact ↦ ?_, Or.inl⟩
    by_cases hmem : i ∈ clusterSeed (ringLattice N k) j
    · exact hmem
    · exfalso
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [ringLattice_zero, activatesAt_iff] at hact
          simp at hact
        · exact hk_pos
      have : NeZero N := ⟨by omega⟩
      have hcyc_ge : k + 1 ≤ cyclicDist i j := by
        by_contra hlt
        exact hmem (mem_clusterSeed_ringLattice_iff.mpr (by omega))
      have hij_ne : i ≠ j := fun h0 ↦ by subst h0; simp at hcyc_ge
      have hd₁_ge : k + 1 ≤ (i - j).val := by
        rw [cyclicDist_def] at hcyc_ge; exact le_trans hcyc_ge (min_le_left _ _)
      have hd₂_ge : k + 1 ≤ (j - i).val := by
        rw [cyclicDist_def] at hcyc_ge; exact le_trans hcyc_ge (min_le_right _ _)
      have hd_sum : (i - j).val + (j - i).val = N := fin_sub_val_add_sub_val hij_ne
      have hnb_eq := neighborSet_ringLattice_eq_image_union hkN i
      have hdisj : Disjoint
          (((Finset.univ.image (ringLatticeFwdStep hkN i) : Finset (Fin N)) : Set (Fin N)) ∩
            (clusterSeed (ringLattice N k) j : Set (Fin N)))
          (((Finset.univ.image (ringLatticeBwdStep hkN i) : Finset (Fin N)) : Set (Fin N)) ∩
            (clusterSeed (ringLattice N k) j : Set (Fin N))) := by
        rw [Set.disjoint_left]
        intro m hm₁ hm₂
        rw [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image] at hm₁ hm₂
        obtain ⟨⟨r₁, _, rfl⟩, _⟩ := hm₁
        obtain ⟨⟨r₂, _, heq⟩, _⟩ := hm₂
        exact ringLatticeFwdStep_ne_bwdStep hkN i r₁ r₂ heq.symm
      have hcnt_eq : activeNeighborCount (ringLattice N k) (clusterSeed (ringLattice N k) j) i =
          (Finset.univ.filter (fun r : Fin k ↦
            ringLatticeFwdStep hkN i r ∈ clusterSeed (ringLattice N k) j)).card +
          (Finset.univ.filter (fun r : Fin k ↦
            ringLatticeBwdStep hkN i r ∈ clusterSeed (ringLattice N k) j)).card := by
        rw [activeNeighborCount_def, hnb_eq, Set.union_inter_distrib_right,
          Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        congr 1
        · have hset :
              ((Finset.univ.image (ringLatticeFwdStep hkN i) : Finset (Fin N)) : Set (Fin N)) ∩
                (clusterSeed (ringLattice N k) j : Set (Fin N)) =
              ((Finset.univ.filter (fun r : Fin k ↦
                ringLatticeFwdStep hkN i r ∈ clusterSeed (ringLattice N k) j)).image
                (ringLatticeFwdStep hkN i) : Finset (Fin N)) := by
            ext m
            simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨r, hr⟩, hm⟩ ↦ ⟨r, hr ▸ hm, hr⟩, fun ⟨r, hm, hr⟩ ↦ ⟨⟨r, hr⟩, hr ▸ hm⟩⟩
          rw [hset, Set.ncard_coe_finset,
            Finset.card_image_of_injective _ (ringLatticeFwdStep_injective hkN i)]
        · have hset :
              ((Finset.univ.image (ringLatticeBwdStep hkN i) : Finset (Fin N)) : Set (Fin N)) ∩
                (clusterSeed (ringLattice N k) j : Set (Fin N)) =
              ((Finset.univ.filter (fun r : Fin k ↦
                ringLatticeBwdStep hkN i r ∈ clusterSeed (ringLattice N k) j)).image
                (ringLatticeBwdStep hkN i) : Finset (Fin N)) := by
            ext m
            simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨r, hr⟩, hm⟩ ↦ ⟨r, hr ▸ hm, hr⟩, fun ⟨r, hm, hr⟩ ↦ ⟨⟨r, hr⟩, hr ▸ hm⟩⟩
          rw [hset, Set.ncard_coe_finset,
            Finset.card_image_of_injective _ (ringLatticeBwdStep_injective hkN i)]
      have hfwd_le : (Finset.univ.filter (fun r : Fin k ↦
          ringLatticeFwdStep hkN i r ∈ clusterSeed (ringLattice N k) j)).card ≤
          (Finset.univ.filter (fun r : Fin k ↦ (j - i).val ≤ k + r.val + 1)).card := by
        refine Finset.card_le_card fun r hr ↦ ?_
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ r, ?_⟩
        have hcyc_r := mem_clusterSeed_ringLattice_iff.mp hr.2
        let δ : Fin N := ⟨r.val + 1, by omega⟩
        have hδ_lt : (i - j).val + δ.val < N := by dsimp only [δ]; omega
        have hv1 : (ringLatticeFwdStep hkN i r - j).val = (i - j).val + r.val + 1 := by
          dsimp only [ringLatticeFwdStep]
          change ((i + δ) - j).val = (i - j).val + r.val + 1
          rw [add_sub_right_comm, Fin.val_add, Nat.mod_eq_of_lt hδ_lt]
          dsimp only [δ]; omega
        have hδ_le : δ.val ≤ (j - i).val := by dsimp only [δ]; omega
        have hv2 : (j - ringLatticeFwdStep hkN i r).val = (j - i).val - (r.val + 1) := by
          dsimp only [ringLatticeFwdStep]
          change (j - (i + δ)).val = (j - i).val - (r.val + 1)
          rw [sub_add_eq_sub_sub, Fin.sub_val_of_le hδ_le]
        rw [cyclicDist_def, hv1, hv2] at hcyc_r
        omega
      have hbwd_le : (Finset.univ.filter (fun r : Fin k ↦
          ringLatticeBwdStep hkN i r ∈ clusterSeed (ringLattice N k) j)).card ≤
          (Finset.univ.filter (fun r : Fin k ↦ (i - j).val ≤ k + r.val + 1)).card := by
        refine Finset.card_le_card fun r hr ↦ ?_
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ r, ?_⟩
        have hcyc_r := mem_clusterSeed_ringLattice_iff.mp hr.2
        let δ : Fin N := ⟨r.val + 1, by omega⟩
        have hδ_le : δ.val ≤ (i - j).val := by dsimp only [δ]; omega
        have hv1 : (ringLatticeBwdStep hkN i r - j).val = (i - j).val - (r.val + 1) := by
          dsimp only [ringLatticeBwdStep]
          change ((i - δ) - j).val = (i - j).val - (r.val + 1)
          rw [sub_right_comm, Fin.sub_val_of_le hδ_le]
        have hδ_lt : (j - i).val + δ.val < N := by dsimp only [δ]; omega
        have hv2 : (j - ringLatticeBwdStep hkN i r).val = (j - i).val + r.val + 1 := by
          dsimp only [ringLatticeBwdStep]
          change (j - (i - δ)).val = (j - i).val + r.val + 1
          rw [sub_sub_eq_add_sub, add_sub_right_comm, Fin.val_add, Nat.mod_eq_of_lt hδ_lt]
          dsimp only [δ]; omega
        rw [cyclicDist_def, hv1, hv2] at hcyc_r
        omega
      have hsum_le :
          activeNeighborCount (ringLattice N k) (clusterSeed (ringLattice N k) j) i ≤ k := by
        have h1 := hfwd_le.trans (card_filter_le_sub_of_lt hd₂_ge)
        have h2 := hbwd_le.trans (card_filter_le_sub_of_lt hd₁_ge)
        omega
      have hmul := (activatesAt_iff_mul_lt hT₀).mp hact
      have hdeg : ((ringLattice N k).neighborSet i).ncard = 2 * k := by
        rw [SimpleGraph.ncard_neighborSet]; exact degree_ringLattice hkN i
      rw [hdeg, Nat.cast_mul, Nat.cast_ofNat] at hmul
      have hcntR : (activeNeighborCount (ringLattice N k) (clusterSeed (ringLattice N k) j) i : ℝ) ≤
          (k : ℝ) := Nat.cast_le.mpr hsum_le
      nlinarith [show (0 : ℝ) < (k : ℝ) from Nat.cast_pos.mpr hk_pos]
  induction t with
  | zero => exact wtmActiveSet_zero _ _ _
  | succ t ih => rw [wtmActiveSet_succ, ih, hstep]

end NoisyRingLatticeDynamics

/-! ### 4. Heuristic truncation and computational complexity bounds -/

section HeuristicTruncationAndComplexity

/-- Simple heuristic truncation step bound $s^* = \lfloor N / 10 \rfloor$ for a network on `N`
nodes. -/
def heuristicTruncation (N : ℕ) : ℕ := N / 10

/-- Definitional unfolding of `heuristicTruncation`. -/
theorem heuristicTruncation_def (N : ℕ) : heuristicTruncation N = N / 10 := by rfl

/-- `heuristicTruncation N` never exceeds `N`. -/
theorem heuristicTruncation_le (N : ℕ) : heuristicTruncation N ≤ N := Nat.div_le_self N 10

/-- `heuristicTruncation` is monotone in `N`. -/
theorem heuristicTruncation_mono : Monotone heuristicTruncation :=
  fun _ _ h ↦ Nat.div_le_div_right h

/-- At `N = 400`, the heuristic truncation yields `s^* = 400 / 10 = 40`. -/
theorem heuristicTruncation_fourHundred : heuristicTruncation 400 = 40 := by decide

/-- At `N = 223` (single-cell oocyte network size), the heuristic truncation yields
`s^* = 223 / 10 = 22`. -/
theorem heuristicTruncation_twoHundredTwentyThree : heuristicTruncation 223 = 22 := by decide

/-- Worst-case operation count bound $N^2 d$ for computing the full contagion map over `N`
cluster seeds of average degree `d` across up to `N` activation steps. -/
def fullContagionWorkBound (N d : ℕ) : ℕ := N * N * d

/-- Definitional unfolding of `fullContagionWorkBound`. -/
theorem fullContagionWorkBound_def (N d : ℕ) : fullContagionWorkBound N d = N * N * d := by rfl

/-- Effective step-capped operation count $N \min(s, N - 1) d$ for computing the `s`-truncated
contagion map on an `N`-node graph of average degree `d` (accounting for steady-state stabilization
in at most `N - 1` steps). -/
def truncatedContagionStepWork (N s d : ℕ) : ℕ := N * min s (N - 1) * d

/-- Definitional unfolding of `truncatedContagionStepWork`. -/
theorem truncatedContagionStepWork_def (N s d : ℕ) :
    truncatedContagionStepWork N s d = N * min s (N - 1) * d := by rfl

/-- Asymptotic operation count bound $N s d$ for computing the `s`-truncated contagion map. -/
def truncatedContagionWorkBound (N s d : ℕ) : ℕ := N * s * d

/-- Definitional unfolding of `truncatedContagionWorkBound`. -/
theorem truncatedContagionWorkBound_def (N s d : ℕ) :
    truncatedContagionWorkBound N s d = N * s * d := by rfl

/-- The effective truncated contagion step work never exceeds the full contagion work bound
`N^2 d`. -/
theorem truncatedContagionStepWork_le_full (N s d : ℕ) :
    truncatedContagionStepWork N s d ≤ fullContagionWorkBound N d := by
  rw [truncatedContagionStepWork_def, fullContagionWorkBound_def]
  have hmin : min s (N - 1) ≤ N := (min_le_right s (N - 1)).trans (Nat.sub_le N 1)
  exact Nat.mul_le_mul_right d (Nat.mul_le_mul_left N hmin)

/-- The effective truncated contagion step work never exceeds the asymptotic bound `N * s * d`. -/
theorem truncatedContagionStepWork_le_bound (N s d : ℕ) :
    truncatedContagionStepWork N s d ≤ truncatedContagionWorkBound N s d := by
  rw [truncatedContagionStepWork_def, truncatedContagionWorkBound_def]
  exact Nat.mul_le_mul_right d (Nat.mul_le_mul_left N (min_le_left s (N - 1)))

/-- Whenever `N - 1 ≤ s`, the effective truncated contagion step work saturates at the steady-state
work `N * (N - 1) * d`. -/
theorem truncatedContagionStepWork_eq_of_le {N s d : ℕ} (hs : N - 1 ≤ s) :
    truncatedContagionStepWork N s d = N * (N - 1) * d := by
  rw [truncatedContagionStepWork_def, min_eq_right hs]

/-- Under the heuristic truncation $s^* = \lfloor N / 10 \rfloor$, the truncated work bound achieves
at least a tenfold reduction relative to `fullContagionWorkBound N d`. -/
theorem ten_mul_truncatedContagionWorkBound_heuristic_le_full (N d : ℕ) :
    10 * truncatedContagionWorkBound N (heuristicTruncation N) d ≤ fullContagionWorkBound N d := by
  rw [truncatedContagionWorkBound_def, heuristicTruncation_def, fullContagionWorkBound_def]
  calc 10 * (N * (N / 10) * d) = N * (10 * (N / 10)) * d := by ring
    _ ≤ N * N * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left N (Nat.mul_div_le N 10))

/-- Power-law runtime scaling model $\delta t = \zeta N^\gamma$ with prefactor $\zeta > 0$ and
scaling exponent $\gamma \in \mathbb{R}$ as a function of problem size $N > 0$. -/
noncomputable def powerLawScaling (ζ γ N : ℝ) : ℝ := ζ * N ^ γ

/-- Definitional unfolding of `powerLawScaling`. -/
theorem powerLawScaling_def (ζ γ N : ℝ) : powerLawScaling ζ γ N = ζ * N ^ γ := by rfl

/-- Positivity of `powerLawScaling ζ γ N` for `0 < ζ` and `0 < N`. -/
theorem powerLawScaling_pos {ζ γ N : ℝ} (hζ : 0 < ζ) (hN : 0 < N) :
    0 < powerLawScaling ζ γ N :=
  mul_pos hζ (Real.rpow_pos_of_pos hN γ)

/-- **Log-linearization identity**: for `0 < ζ` and `0 < N`,
$\log(\zeta N^\gamma) = \log \zeta + \gamma \log N$. -/
theorem log_powerLawScaling {ζ γ N : ℝ} (hζ : 0 < ζ) (hN : 0 < N) :
    Real.log (powerLawScaling ζ γ N) = Real.log ζ + γ * Real.log N := by
  rw [powerLawScaling_def, Real.log_mul hζ.ne' (Real.rpow_pos_of_pos hN γ).ne', Real.log_rpow hN]

/-- **Scaling exponent ratio**: for equal prefactors `ζ ≠ 0` and `0 < N`, the ratio of two
power-law scalings with exponents `γ₁` and `γ₂` equals `N ^ (γ₁ - γ₂)`. -/
theorem powerLawScaling_div {ζ γ₁ γ₂ N : ℝ} (hζ : ζ ≠ 0) (hN : 0 < N) :
    powerLawScaling ζ γ₁ N / powerLawScaling ζ γ₂ N = N ^ (γ₁ - γ₂) := by
  rw [powerLawScaling_def, powerLawScaling_def, mul_div_mul_left _ _ hζ, ← Real.rpow_sub hN]

end HeuristicTruncationAndComplexity

end Papers.arxiv_2203_01720
