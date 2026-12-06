module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludo Dekker, Kerim Đelić, Maarten van Dijk,
   Sven Holtrop, Noah Keuper, Lizanne van der Laan, Tess van Leeuwen, Caspar Meijs, Hanneke
   Schroten, Lisanne van Wijk, "Interpolating Location Data with Brownian Motion",
   arXiv:2207.01618 (v1), https://arxiv.org/abs/2207.01618v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Bridge
public import Papers.arxiv_2207_01618.RiceLaguerre
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.BrownianMotion.BesselProcess
import Papers.arxiv_2207_01618.Background
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Two-Dimensional Brownian Bridge Movement Model and Discretized Path Length

This module formalizes Section 3.2, Section 4.1.1, and
Section 4.1.2 of `arXiv:2207.01618v1`:

1. **Two-dimensional standard and general Brownian bridge** (Section 3.2, Equations (1)–(2)):
   * `stdBrownianBridge2D T W₁ W₂ t ω = (X_t(ω), Y_t(ω))` in `EuclideanSpace ℝ (Fin 2)` built from
     two independent one-dimensional Brownian motions `W₁, W₂`, with endpoint pinning at `0` and `T`
     and marginal distribution `N₂(0, (t(T - t) / T) I₂)`.
   * `bridgeMean T d t = (t / T) • d` (Equation (1)) and
     `bridgeVar σ_m T t = σ_m² * (t * (T - t) / T)`.
   * `generalBrownianBridge2D σ_m T d W₁ W₂ t ω = μ(t) + σ_m (X_t(ω), Y_t(ω))`
     (Equation (2)), with marginal distribution
     `N₂(μ(t), σ²(t) I₂)` and stationary increment distribution `Z_t - Z_s ∼ Z_{t - s}`.
2. **Discretized Brownian bridge path and path length** (Section 4.1.1):
   * `discretizedBridgePath n tGrid Z` (piecewise-linear interpolated trajectory).
   * `discretePathLength n tGrid Z` (`ℓ^n(Z) = ∑_{k=1}^n ‖Z_{t_k} - Z_{t_{k-1}}‖`) and
     `uniformDiscretePathLength n T Z` on the uniform grid `t_k = k T / n`.
3. **Expected path length, Jensen lower bound, and Equation (3) distributional analysis**
   (Section 4.1.2):
   * Rescaled single-step law `n Z_{T / n} ∼ N₂(d, σ_m² T (n - 1) I₂)` and Rice law of
     `‖n Z_{T / n}‖` with `A = ‖d‖` and `B = σ_m² T (n - 1)`.
   * Main expected path length theorem `expectation_uniformDiscretePathLength`
     (Equation (4)):
     `E[ℓ^n(Z)] = σ_m √(T(n - 1)) √(π / 2) L_{1/2}(-‖d‖² / (2 σ_m² T (n - 1)))`.
   * Lower bound `norm_le_expectation_uniformDiscretePathLength`: `‖d‖ ≤ E[ℓ^n(Z)]`.
   * Counterexample `not_identDistrib_uniformDiscretePathLength_two_of_ne_zero` and
     `not_hasLaw_uniformDiscretePathLength_two_riceMeasure_of_ne_zero` showing that the full-sum
     distributional identity `ℓ^n(Z) ∼ ‖n Z_{T / n}‖` claimed in Equation (3) fails for `n = 2`
     whenever `d ≠ 0` (while holding at
     `n = 2, d = 0` via `hasLaw_uniformDiscretePathLength_two_zero_dist`, and while its expectation
     Equation (4) holds for all `n ≥ 2` and all `d` by linearity of expectation).

## Main declarations

* `Papers.arxiv_2207_01618.stdBrownianBridge2D`,
  `Papers.arxiv_2207_01618.hasLaw_stdBrownianBridge2D_eval`,
  `Papers.arxiv_2207_01618.hasLaw_stdBrownianBridge2D_sub`.
* `Papers.arxiv_2207_01618.bridgeMean`, `Papers.arxiv_2207_01618.bridgeVar`,
  `Papers.arxiv_2207_01618.generalBrownianBridge2D`,
  `Papers.arxiv_2207_01618.hasLaw_generalBrownianBridge2D_eval`,
  `Papers.arxiv_2207_01618.hasLaw_generalBrownianBridge2D_sub`,
  `Papers.arxiv_2207_01618.identDistrib_generalBrownianBridge2D_sub`.
* `Papers.arxiv_2207_01618.discretizedBridgePath`,
  `Papers.arxiv_2207_01618.discretePathLength`,
  `Papers.arxiv_2207_01618.uniformGrid`,
  `Papers.arxiv_2207_01618.uniformDiscretePathLength`.
* `Papers.arxiv_2207_01618.hasLaw_nsmul_generalBrownianBridge2D_div`,
  `Papers.arxiv_2207_01618.hasLaw_norm_nsmul_generalBrownianBridge2D_rice`,
  `Papers.arxiv_2207_01618.expectation_uniformDiscretePathLength`,
  `Papers.arxiv_2207_01618.norm_le_expectation_uniformDiscretePathLength`.
* `Papers.arxiv_2207_01618.hasLaw_uniformDiscretePathLength_two_zero_dist`,
  `Papers.arxiv_2207_01618.not_hasLaw_uniformDiscretePathLength_two_riceMeasure_of_ne_zero`,
  `Papers.arxiv_2207_01618.not_identDistrib_uniformDiscretePathLength_two_of_ne_zero`,
  `Papers.arxiv_2207_01618.exists_counterexample_eq_discpathlength`.

## Source correspondence

* `cbs_project.tex` (`arXiv:2207.01618v1`):
  * Section 3.2 (`cbs_project.tex:260–296`) & Equation (2) (`cbs_project.tex:313–317`):
    `stdBrownianBridge2D`, `bridgeMean`, `bridgeVar`, `generalBrownianBridge2D`,
    `hasLaw_stdBrownianBridge2D_eval`, `hasLaw_generalBrownianBridge2D_eval`.
  * Section 4.1.1 (`cbs_project.tex:309–325`): `discretizedBridgePath`, `discretePathLength`,
    `uniformGrid`, `uniformDiscretePathLength`.
  * Section 4.1.2 (`cbs_project.tex:328–364`), Equation (3) (`cbs_project.tex:344`), and
    Equation (4) (`cbs_project.tex:356`):
    `hasLaw_generalBrownianBridge2D_sub`, `identDistrib_generalBrownianBridge2D_sub`,
    `hasLaw_nsmul_generalBrownianBridge2D_div`,
    `hasLaw_norm_nsmul_generalBrownianBridge2D_rice`,
    `expectation_uniformDiscretePathLength`,
    `norm_le_expectation_uniformDiscretePathLength`,
    `not_hasLaw_uniformDiscretePathLength_two_riceMeasure_of_ne_zero`,
    `not_identDistrib_uniformDiscretePathLength_two_of_ne_zero`.

## Formalization Notes

* Equation (3) (`cbs_project.tex:344`) writes
  `ℓ^n(Z) ∼ ∑_{k=1}^n ‖Z_{T/n}‖ = n ‖Z_{T/n}‖ = ‖n Z_{T/n}‖` and concludes
  (`cbs_project.tex:350–353`) that `ℓ^n(Z)` itself has the Rice distribution with parameters
  `A = ‖d‖` and `B = σ_m² T (n - 1)`. Because `∑_{k=1}^n ‖Z_{t_k} - Z_{t_{k-1}}‖` is a sum of
  `n` dependent identically distributed norms rather than `n` copies of the same random variable
  `‖Z_{T/n}‖`, this distributional equality fails for `n = 2` whenever `d ≠ 0`: almost surely
  `‖d‖ ≤ ℓ^2(Z)`, whereas `riceMeasure ‖d‖ (σ_m √T)` assigns strictly positive measure to
  `(-∞, ‖d‖)` (see `not_hasLaw_uniformDiscretePathLength_two_riceMeasure_of_ne_zero`,
  `not_identDistrib_uniformDiscretePathLength_two_of_ne_zero`,
  `exists_counterexample_eq_discpathlength`, and `README.md#formalization-notes`).
  However, each marginal step satisfies `‖Z_{t_k} - Z_{t_{k-1}}‖ ∼ ‖Z_{T/n}‖`, so by linearity of
  expectation `E[ℓ^n(Z)] = n E[‖Z_{T/n}‖] = E[‖n Z_{T/n}‖]`, and the main expectation formula
  Equation (4) (`expectation_uniformDiscretePathLength`) holds for all `0 < σ_m`, `0 < T`,
  `2 ≤ n`, and `d`, with the degenerate `n = 1` case (`E[ℓ^1(Z)] = ‖d‖`) handled separately by
  `expectation_uniformDiscretePathLength_one`.
* Section 4.1.1 (`cbs_project.tex:319`): the piecewise-linear trajectory formula in the paper
  writes `(t - t_{k-1})` without dividing by `(t_k - t_{k-1})`; `discretizedBridgePath` matches
  the paper literally, while `discretePathLength` (`cbs_project.tex:323`) sums the Euclidean
  increment norms `‖Z_{t_k} - Z_{t_{k-1}}‖` directly.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01618

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

/-! ### 1. Two-Dimensional Standard and General Brownian Bridge (Section 3.2) -/

section BrownianBridge2D

variable {Ω : Type*}

/-- **Two-dimensional standard Brownian bridge** `(X_t, Y_t)` on `[0, T]` in
`EuclideanSpace ℝ (Fin 2)` (Section 3.2, line 262), constructed from two one-dimensional processes
`W₁, W₂ : ℝ≥0 → Ω → ℝ` via `X_t = brownianBridge T W₁ t` and `Y_t = brownianBridge T W₂ t`. -/
def stdBrownianBridge2D (T : ℝ≥0) (W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![brownianBridge T W₁ t ω, brownianBridge T W₂ t ω]

/-- Definitional unfolding of `stdBrownianBridge2D`. -/
theorem stdBrownianBridge2D_def (T : ℝ≥0) (W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stdBrownianBridge2D T W₁ W₂ t ω =
      WithLp.toLp 2 ![brownianBridge T W₁ t ω, brownianBridge T W₂ t ω] := by
  rfl

/-- First coordinate of `stdBrownianBridge2D`. -/
@[simp, grind =]
theorem stdBrownianBridge2D_apply_zero (T : ℝ≥0) (W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stdBrownianBridge2D T W₁ W₂ t ω 0 = brownianBridge T W₁ t ω := by
  rfl

/-- Second coordinate of `stdBrownianBridge2D`. -/
@[simp, grind =]
theorem stdBrownianBridge2D_apply_one (T : ℝ≥0) (W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stdBrownianBridge2D T W₁ W₂ t ω 1 = brownianBridge T W₂ t ω := by
  rfl

/-- At `t = T`, `stdBrownianBridge2D T W₁ W₂ T ω = 0` for every `ω` (Section 3.2, line 266). -/
@[simp]
theorem stdBrownianBridge2D_self (T : ℝ≥0) (W₁ W₂ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    stdBrownianBridge2D T W₁ W₂ T ω = 0 := by
  ext i
  fin_cases i <;> simp [stdBrownianBridge2D]

/-- **Mean trajectory `μ(t) = (t / T) d`** of the general 2D Brownian bridge from the origin `0` to
`d ∈ ℝ²` over `[0, T]` (Equation (1), Section 3.2 line 275). -/
def bridgeMean (T : ℝ) (d : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (t / T) • d

/-- Definitional unfolding of `bridgeMean`. -/
theorem bridgeMean_def (T : ℝ) (d : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bridgeMean T d t = (t / T) • d := by
  rfl

/-- At `t = 0`, `μ(0) = 0`. -/
@[simp, grind =]
theorem bridgeMean_zero (T : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    bridgeMean T d 0 = 0 := by
  simp [bridgeMean_def]

/-- At `t = T` (`T ≠ 0`), `μ(T) = d`. -/
@[simp]
theorem bridgeMean_self {T : ℝ} (hT : T ≠ 0) (d : EuclideanSpace ℝ (Fin 2)) :
    bridgeMean T d T = d := by
  simp [bridgeMean_def, div_self hT]

/-- Linearity of `bridgeMean` on differences: `μ(t) - μ(s) = μ(t - s)`. -/
theorem bridgeMean_sub (T : ℝ) (d : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    bridgeMean T d t - bridgeMean T d s = bridgeMean T d (t - s) := by
  rw [bridgeMean_def, bridgeMean_def, bridgeMean_def, ← sub_smul, sub_div]

/-- At `t = T / n` (`T ≠ 0`, `n ≠ 0`), `n • μ(T / n) = d` (Section 4.1.2, line 346). -/
theorem nsmul_bridgeMean_div {T : ℝ} (hT : T ≠ 0) (d : EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) • bridgeMean T d (T / (n : ℝ)) = d := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [bridgeMean_def, smul_smul]
  have h1 : (n : ℝ) * (T / (n : ℝ) / T) = 1 := by
    field_simp [hT, hn']
  rw [h1, one_smul]

/-- **Per-coordinate variance trajectory `σ²(t) = σ_m² t (T - t) / T`** of the general 2D Brownian
bridge (Section 3.2, line 289 and Equation (2), line 317). -/
def bridgeVar (σ_m T t : ℝ) : ℝ :=
  σ_m ^ 2 * (t * (T - t) / T)

/-- Definitional unfolding of `bridgeVar`. -/
theorem bridgeVar_def (σ_m T t : ℝ) :
    bridgeVar σ_m T t = σ_m ^ 2 * (t * (T - t) / T) := by
  rfl

/-- At `t = 0`, `σ²(0) = 0`. -/
@[simp, grind =]
theorem bridgeVar_zero (σ_m T : ℝ) : bridgeVar σ_m T 0 = 0 := by
  simp [bridgeVar_def]

/-- At `t = T`, `σ²(T) = 0`. -/
@[simp, grind =]
theorem bridgeVar_self (σ_m T : ℝ) : bridgeVar σ_m T T = 0 := by
  simp [bridgeVar_def]

/-- On `[0, T]` (`0 < T`), `0 ≤ σ²(t)`. -/
theorem bridgeVar_nonneg (σ_m : ℝ) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    0 ≤ bridgeVar σ_m T t := by
  rw [bridgeVar_def]
  exact mul_nonneg (sq_nonneg σ_m) (div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hT.le)

/-- On `(0, T)` with `σ_m ≠ 0`, `0 < σ²(t)`. -/
theorem bridgeVar_pos {σ_m T t : ℝ} (hσ : σ_m ≠ 0) (ht0 : 0 < t) (htT : t < T) :
    0 < bridgeVar σ_m T t := by
  have hT : 0 < T := ht0.trans htT
  have hσ2 : 0 < σ_m ^ 2 := sq_pos_of_ne_zero hσ
  have hsub : 0 < T - t := sub_pos.mpr htT
  rw [bridgeVar_def]
  positivity

/-- **Step variance identity** (Section 4.1.2, line 346):
for `T ≠ 0` and `n ≠ 0`, `σ²(T / n) = σ_m² T (n - 1) / n²`. -/
theorem bridgeVar_div_nat (σ_m : ℝ) {T : ℝ} (hT : T ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    bridgeVar σ_m T (T / (n : ℝ)) = σ_m ^ 2 * T * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [bridgeVar_def]
  field_simp [hT, hn']

/-- Rescaled variance at `T / n`: `(n : ℝ)^2 * bridgeVar σ_m T (T / n) = σ_m^2 * T * (n - 1)`
(Section 4.1.2, line 348). -/
theorem mul_sq_bridgeVar_div_nat (σ_m : ℝ) {T : ℝ} (hT : T ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) ^ 2 * bridgeVar σ_m T (T / (n : ℝ)) = σ_m ^ 2 * T * ((n : ℝ) - 1) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [bridgeVar_div_nat σ_m hT hn]
  field_simp [hn']

/-- **General two-dimensional Brownian bridge** `Z_t = μ(t) + σ_m (X_t, Y_t)` on `[0, T]` with
diffusion coefficient `σ_m` and endpoint `d ∈ ℝ²` (Section 3.2 line 287 and Equation (2), line
315). -/
def generalBrownianBridge2D (σ_m : ℝ) (T : ℝ≥0) (d : EuclideanSpace ℝ (Fin 2))
    (W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  bridgeMean (T : ℝ) d (t : ℝ) + σ_m • stdBrownianBridge2D T W₁ W₂ t ω

/-- Definitional unfolding of `generalBrownianBridge2D`. -/
theorem generalBrownianBridge2D_def (σ_m : ℝ) (T : ℝ≥0) (d : EuclideanSpace ℝ (Fin 2))
    (W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    generalBrownianBridge2D σ_m T d W₁ W₂ t ω =
      bridgeMean (T : ℝ) d (t : ℝ) + σ_m • stdBrownianBridge2D T W₁ W₂ t ω := by
  rfl

/-- At `t = T` (`0 < T`), `Z_T(ω) = d` for all `ω` (Section 3.2, line 296). -/
@[simp]
theorem generalBrownianBridge2D_self (σ_m : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (d : EuclideanSpace ℝ (Fin 2)) (W₁ W₂ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    generalBrownianBridge2D σ_m T d W₁ W₂ T ω = d := by
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  simp [generalBrownianBridge2D_def, hT_ne]

/-- **Increment decomposition of `generalBrownianBridge2D`** (Section 4.1.2, line 332):
for `s ≤ t`, `Z_t - Z_s = ((t - s) / T) d + σ_m ((X_t - X_s, Y_t - Y_s))`. -/
theorem generalBrownianBridge2D_sub (σ_m : ℝ) (T : ℝ≥0) (d : EuclideanSpace ℝ (Fin 2))
    (W₁ W₂ : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    generalBrownianBridge2D σ_m T d W₁ W₂ t ω - generalBrownianBridge2D σ_m T d W₁ W₂ s ω =
      bridgeMean (T : ℝ) d ((t - s : ℝ≥0) : ℝ) +
        σ_m • (stdBrownianBridge2D T W₁ W₂ t ω - stdBrownianBridge2D T W₁ W₂ s ω) := by
  rw [generalBrownianBridge2D_def, generalBrownianBridge2D_def, NNReal.coe_sub hst,
    ← bridgeMean_sub, smul_sub]
  abel

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- At `t = 0`, `stdBrownianBridge2D T W₁ W₂ 0 = 0` almost surely (Section 3.2, line 266). -/
theorem stdBrownianBridge2D_zero_ae {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, stdBrownianBridge2D T W₁ W₂ 0 ω = 0 := by
  filter_upwards [ae_brownianBridge_zero hW₁ T, ae_brownianBridge_zero hW₂ T] with ω h1 h2
  ext i
  fin_cases i
  · exact h1
  · exact h2

/-- At `t = 0`, `Z_0 = 0` almost surely (Section 3.2, line 296). -/
theorem generalBrownianBridge2D_zero_ae {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (σ_m : ℝ) (T : ℝ≥0) (d : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂P, generalBrownianBridge2D σ_m T d W₁ W₂ 0 ω = 0 := by
  filter_upwards [stdBrownianBridge2D_zero_ae hW₁ hW₂ T] with ω hω
  simp [generalBrownianBridge2D_def, hω]

/-- Independence of the coordinates `X_t` and `Y_t` of `stdBrownianBridge2D` when `W₁` and `W₂` are
independent processes (`IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P`). -/
theorem indepFun_brownianBridge_coords {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P) (T t : ℝ≥0) :
    IndepFun (brownianBridge T W₁ t) (brownianBridge T W₂ t) P := by
  let g : (ℝ≥0 → ℝ) → ℝ := fun f ↦ if t < T then f t - (t : ℝ) / (T : ℝ) * f T else 0
  have hg : Measurable g := by
    by_cases h : t < T <;> simp only [g, h, ↓reduceIte] <;> fun_prop
  exact hIndep.comp hg hg

/-- Independence of the coordinate increments `X_t - X_s` and `Y_t - Y_s` when `W₁` and `W₂` are
independent processes. -/
theorem indepFun_brownianBridge_sub_coords {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P) (T s t : ℝ≥0) :
    IndepFun (fun ω ↦ brownianBridge T W₁ t ω - brownianBridge T W₁ s ω)
      (fun ω ↦ brownianBridge T W₂ t ω - brownianBridge T W₂ s ω) P := by
  let g : (ℝ≥0 → ℝ) → ℝ := fun f ↦
    (if t < T then f t - (t : ℝ) / (T : ℝ) * f T else 0) -
      (if s < T then f s - (s : ℝ) / (T : ℝ) * f T else 0)
  have hg : Measurable g := by
    refine Measurable.sub ?_ ?_
    · by_cases ht : t < T <;> simp only [ht, ↓reduceIte] <;> fun_prop
    · by_cases hs : s < T <;> simp only [hs, ↓reduceIte] <;> fun_prop
  exact hIndep.comp hg hg

/-- **Marginal law of the 2D standard Brownian bridge** (Section 3.2, line 262):
for `0 < T` and `t ≤ T`, `(X_t, Y_t) ∼ N₂(0, (t(T - t) / T) I₂)`. -/
theorem hasLaw_stdBrownianBridge2D_eval {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T) :
    HasLaw (stdBrownianBridge2D T W₁ W₂ t)
      (multivariateGaussian 0
        (((t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
  have hv_nn : 0 ≤ (t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ) :=
    div_nonneg (mul_nonneg t.coe_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))) T.coe_nonneg
  let σ : ℝ := Real.sqrt ((t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ))
  have hσ2 : σ ^ 2 = (t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ) := Real.sq_sqrt hv_nn
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) =
      ⟨(t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ), hv_nn⟩ := by
    ext
    exact hσ2
  have hX : HasLaw (brownianBridge T W₁ t) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hv]
    exact hasLaw_brownianBridge1D_eval hW₁ hT ht
  have hY : HasLaw (brownianBridge T W₂ t) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hv]
    exact hasLaw_brownianBridge1D_eval hW₂ hT ht
  have hpair := hasLaw_pair_indep_gaussianReal_isotropic
    (indepFun_brownianBridge_coords hIndep T t) hX hY
  have hzero : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    fin_cases i <;> rfl
  rwa [hzero, hσ2] at hpair

/-- **Increment law of the 2D standard Brownian bridge** (Section 4.1.2, line 334):
for `0 < T` and `s ≤ t ≤ T`,
`(X_t - X_s, Y_t - Y_s) ∼ N₂(0, ((t - s)(T - (t - s)) / T) I₂)`. -/
theorem hasLaw_stdBrownianBridge2D_sub {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    {T s t : ℝ≥0} (hT : 0 < T) (hst : s ≤ t) (ht : t ≤ T) :
    HasLaw (fun ω ↦ stdBrownianBridge2D T W₁ W₂ t ω - stdBrownianBridge2D T W₁ W₂ s ω)
      (multivariateGaussian 0
        ((((t - s : ℝ≥0) : ℝ) * ((T : ℝ) - ((t - s : ℝ≥0) : ℝ)) / (T : ℝ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
  have hv_nn : 0 ≤ ((t - s : ℝ≥0) : ℝ) * ((T : ℝ) - ((t - s : ℝ≥0) : ℝ)) / (T : ℝ) :=
    div_nonneg (mul_nonneg (t - s).coe_nonneg
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (tsub_le_self.trans ht)))) T.coe_nonneg
  let σ : ℝ := Real.sqrt (((t - s : ℝ≥0) : ℝ) * ((T : ℝ) - ((t - s : ℝ≥0) : ℝ)) / (T : ℝ))
  have hσ2 : σ ^ 2 = ((t - s : ℝ≥0) : ℝ) * ((T : ℝ) - ((t - s : ℝ≥0) : ℝ)) / (T : ℝ) :=
    Real.sq_sqrt hv_nn
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) =
      ⟨((t - s : ℝ≥0) : ℝ) * ((T : ℝ) - ((t - s : ℝ≥0) : ℝ)) / (T : ℝ), hv_nn⟩ := by
    ext
    exact hσ2
  have hX : HasLaw (fun ω ↦ brownianBridge T W₁ t ω - brownianBridge T W₁ s ω)
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hv]
    exact hasLaw_brownianBridge1D_sub hW₁ hT hst ht
  have hY : HasLaw (fun ω ↦ brownianBridge T W₂ t ω - brownianBridge T W₂ s ω)
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hv]
    exact hasLaw_brownianBridge1D_sub hW₂ hT hst ht
  have hpair := hasLaw_pair_indep_gaussianReal_isotropic
    (indepFun_brownianBridge_sub_coords hIndep T s t) hX hY
  have hzero : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    fin_cases i <;> rfl
  rw [hzero, hσ2] at hpair
  refine hpair.congr (.of_forall fun ω ↦ ?_)
  ext i
  fin_cases i <;> rfl

private lemma hasLaw_affine_isotropic_multivariateGaussian
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 ≤ c)
    (hV : HasLaw V (multivariateGaussian 0 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P)
    (a : ℝ) (m : EuclideanSpace ℝ (Fin 2)) :
    HasLaw (fun ω ↦ m + a • V ω)
      (multivariateGaussian m ((a ^ 2 * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := a • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hcov : A * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * A.transpose =
      (a ^ 2 * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> ring
  have hmean : A.toEuclideanLin 0 + m = m := by simp
  have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    (Matrix.PosSemidef.one.smul hc) A m
  rw [hcov, hmean] at haff
  rw [← haff]
  have hfun : (fun ω ↦ m + a • V ω) = (fun x ↦ A.toEuclideanLin x + m) ∘ V := by
    ext ω i
    fin_cases i <;> simp [A, add_comm]
  rw [hfun]
  have hm_aff : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin x + m) := by
    fun_prop
  exact ⟨hm_aff.comp_aemeasurable hV.aemeasurable,
    (AEMeasurable.map_map_of_aemeasurable hm_aff.aemeasurable hV.aemeasurable).symm.trans
      (congrArg (Measure.map _) hV.map_eq)⟩

/-- **Marginal distribution of the general 2D Brownian bridge (Equation (2), lines 289 and 315)**:
for `0 < T` and `t ≤ T`, `Z_t ∼ N₂(μ(t), σ²(t) I₂)`. -/
theorem hasLaw_generalBrownianBridge2D_eval {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    (σ_m : ℝ) {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T) (d : EuclideanSpace ℝ (Fin 2)) :
    HasLaw (generalBrownianBridge2D σ_m T d W₁ W₂ t)
      (multivariateGaussian (bridgeMean (T : ℝ) d (t : ℝ))
        (bridgeVar σ_m (T : ℝ) (t : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
  have hv_nn : 0 ≤ (t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ) :=
    div_nonneg (mul_nonneg t.coe_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))) T.coe_nonneg
  exact hasLaw_affine_isotropic_multivariateGaussian hv_nn
    (hasLaw_stdBrownianBridge2D_eval hW₁ hW₂ hIndep hT ht) σ_m (bridgeMean (T : ℝ) d (t : ℝ))

/-- **Increment distribution of the general 2D Brownian bridge** (Section 4.1.2, lines 335–337):
for `0 < T` and `s ≤ t ≤ T`,
`Z_t - Z_s ∼ N₂(μ(t - s), σ²(t - s) I₂)`. -/
theorem hasLaw_generalBrownianBridge2D_sub {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    (σ_m : ℝ) {T s t : ℝ≥0} (hT : 0 < T) (hst : s ≤ t) (ht : t ≤ T)
    (d : EuclideanSpace ℝ (Fin 2)) :
    HasLaw (fun ω ↦
        generalBrownianBridge2D σ_m T d W₁ W₂ t ω - generalBrownianBridge2D σ_m T d W₁ W₂ s ω)
      (multivariateGaussian (bridgeMean (T : ℝ) d ((t - s : ℝ≥0) : ℝ))
        (bridgeVar σ_m (T : ℝ) ((t - s : ℝ≥0) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
  have hv_nn : 0 ≤ ((t - s : ℝ≥0) : ℝ) * ((T : ℝ) - ((t - s : ℝ≥0) : ℝ)) / (T : ℝ) :=
    div_nonneg (mul_nonneg (t - s).coe_nonneg
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (tsub_le_self.trans ht)))) T.coe_nonneg
  have h := hasLaw_affine_isotropic_multivariateGaussian hv_nn
    (hasLaw_stdBrownianBridge2D_sub hW₁ hW₂ hIndep hT hst ht) σ_m
    (bridgeMean (T : ℝ) d ((t - s : ℝ≥0) : ℝ))
  refine h.congr (.of_forall fun ω ↦ ?_)
  exact generalBrownianBridge2D_sub σ_m T d W₁ W₂ hst ω

/-- **Stationary increment identity `Z_t - Z_s ∼ Z_{t - s}`** (Section 4.1.2, line 336):
for `0 < T` and `s ≤ t ≤ T`, `Z_t - Z_s` and `Z_{t - s}` are identically distributed. -/
theorem identDistrib_generalBrownianBridge2D_sub {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    (σ_m : ℝ) {T s t : ℝ≥0} (hT : 0 < T) (hst : s ≤ t) (ht : t ≤ T)
    (d : EuclideanSpace ℝ (Fin 2)) :
    IdentDistrib
      (fun ω ↦
        generalBrownianBridge2D σ_m T d W₁ W₂ t ω - generalBrownianBridge2D σ_m T d W₁ W₂ s ω)
      (generalBrownianBridge2D σ_m T d W₁ W₂ (t - s)) P P := by
  have h1 := hasLaw_generalBrownianBridge2D_sub hW₁ hW₂ hIndep σ_m hT hst ht d
  have hts : t - s ≤ T := tsub_le_self.trans ht
  have h2 := hasLaw_generalBrownianBridge2D_eval hW₁ hW₂ hIndep σ_m hT hts d
  exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩

/-- **Identical distribution of increment norms `‖Z_t - Z_s‖ ∼ ‖Z_{t - s}‖`**
(Section 4.1.2, lines 336–340). -/
theorem identDistrib_norm_generalBrownianBridge2D_sub {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    (σ_m : ℝ) {T s t : ℝ≥0} (hT : 0 < T) (hst : s ≤ t) (ht : t ≤ T)
    (d : EuclideanSpace ℝ (Fin 2)) :
    IdentDistrib
      (fun ω ↦
        ‖generalBrownianBridge2D σ_m T d W₁ W₂ t ω - generalBrownianBridge2D σ_m T d W₁ W₂ s ω‖)
      (fun ω ↦ ‖generalBrownianBridge2D σ_m T d W₁ W₂ (t - s) ω‖) P P :=
  (identDistrib_generalBrownianBridge2D_sub hW₁ hW₂ hIndep σ_m hT hst ht d).comp
    continuous_norm.measurable

end BrownianBridge2D

/-! ### 2. Discretized Path and Discretized Path Length (Section 4.1.1) -/

section DiscretizedPath

variable {Ω : Type*}

/-- **Piecewise-linear discretized bridge path** on `[0, T]` with grid
`0 = t_0 < t_1 < ... < t_n = T` (Section 4.1.1, line 319):
`t ↦ ∑_{k=1}^n 1_{(t_{k-1}, t_k]}(t) (Z_{t_{k-1}} + (t - t_{k-1}) (Z_{t_k} - Z_{t_{k-1}}))`. -/
def discretizedBridgePath (n : ℕ) (tGrid : ℕ → ℝ≥0)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ k ∈ Finset.Icc 1 n,
    (Set.Ioc (tGrid (k - 1) : ℝ) (tGrid k : ℝ)).indicator
      (fun s ↦
        Z (tGrid (k - 1)) ω +
          (s - (tGrid (k - 1) : ℝ)) • (Z (tGrid k) ω - Z (tGrid (k - 1)) ω))
      t

/-- Definitional unfolding of `discretizedBridgePath`. -/
theorem discretizedBridgePath_def (n : ℕ) (tGrid : ℕ → ℝ≥0)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ) (ω : Ω) :
    discretizedBridgePath n tGrid Z t ω =
      ∑ k ∈ Finset.Icc 1 n,
        (Set.Ioc (tGrid (k - 1) : ℝ) (tGrid k : ℝ)).indicator
          (fun s ↦
            Z (tGrid (k - 1)) ω +
              (s - (tGrid (k - 1) : ℝ)) • (Z (tGrid k) ω - Z (tGrid (k - 1)) ω))
          t := by
  rfl

/-- **Discretized path length** `ℓ^n(Z) = ∑_{k=1}^n ‖Z_{t_k} - Z_{t_{k-1}}‖`
(Section 4.1.1, line 323). -/
def discretePathLength (n : ℕ) (tGrid : ℕ → ℝ≥0)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ‖Z (tGrid k) ω - Z (tGrid (k - 1)) ω‖

/-- Definitional unfolding of `discretePathLength`. -/
theorem discretePathLength_def (n : ℕ) (tGrid : ℕ → ℝ≥0)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    discretePathLength n tGrid Z ω =
      ∑ k ∈ Finset.Icc 1 n, ‖Z (tGrid k) ω - Z (tGrid (k - 1)) ω‖ := by
  rfl

/-- Reindexing `discretePathLength` over `Finset.range n`:
`ℓ^n(Z) = ∑_{k=0}^{n-1} ‖Z_{t_{k+1}} - Z_{t_k}‖`. -/
theorem discretePathLength_eq_sum_range (n : ℕ) (tGrid : ℕ → ℝ≥0)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    discretePathLength n tGrid Z ω =
      ∑ k ∈ Finset.range n, ‖Z (tGrid (k + 1)) ω - Z (tGrid k) ω‖ := by
  rw [discretePathLength_def]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, Finset.sum_range_succ,
      Nat.add_sub_cancel]

/-- `discretePathLength n tGrid Z ω` is always nonnegative. -/
theorem discretePathLength_nonneg (n : ℕ) (tGrid : ℕ → ℝ≥0)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    0 ≤ discretePathLength n tGrid Z ω := by
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- **Pathwise triangle-inequality lower bound**: for any grid `tGrid` and `n : ℕ`,
`‖Z (tGrid n) ω - Z (tGrid 0) ω‖ ≤ discretePathLength n tGrid Z ω`. -/
theorem norm_sub_le_discretePathLength (n : ℕ) (tGrid : ℕ → ℝ≥0)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    ‖Z (tGrid n) ω - Z (tGrid 0) ω‖ ≤ discretePathLength n tGrid Z ω := by
  rw [discretePathLength_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc
      ‖Z (tGrid (m + 1)) ω - Z (tGrid 0) ω‖
        = ‖(Z (tGrid m) ω - Z (tGrid 0) ω) + (Z (tGrid (m + 1)) ω - Z (tGrid m) ω)‖ := by
          congr 1
          abel
      _ ≤ ‖Z (tGrid m) ω - Z (tGrid 0) ω‖ + ‖Z (tGrid (m + 1)) ω - Z (tGrid m) ω‖ :=
          norm_add_le _ _
      _ ≤ (∑ k ∈ Finset.range m, ‖Z (tGrid (k + 1)) ω - Z (tGrid k) ω‖) +
            ‖Z (tGrid (m + 1)) ω - Z (tGrid m) ω‖ := by
          gcongr

/-- **Uniform discretization grid `t_k = k T / n`** of `[0, T]` into `n` intervals of equal length
(Section 4.1.2, line 342). -/
def uniformGrid (T : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * T / (n : ℝ≥0)

/-- Definitional unfolding of `uniformGrid`. -/
theorem uniformGrid_def (T : ℝ≥0) (n k : ℕ) :
    uniformGrid T n k = (k : ℝ≥0) * T / (n : ℝ≥0) := by
  rfl

/-- At `k = 0`, `t_0 = 0`. -/
@[simp, grind =]
theorem uniformGrid_zero (T : ℝ≥0) (n : ℕ) : uniformGrid T n 0 = 0 := by
  simp [uniformGrid_def]

/-- At `k = n` (`n ≠ 0`), `t_n = T`. -/
@[simp]
theorem uniformGrid_self (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    uniformGrid T n n = T := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [uniformGrid_def, mul_div_cancel_left₀ T hn']

/-- Monotonicity `uniformGrid T n k ≤ uniformGrid T n (k + 1)`. -/
theorem uniformGrid_le_succ (T : ℝ≥0) (n k : ℕ) :
    uniformGrid T n k ≤ uniformGrid T n (k + 1) := by
  rw [uniformGrid_def, uniformGrid_def]
  gcongr
  exact k.le_succ

/-- Equal step size `t_{k+1} - t_k = T / n` of `uniformGrid`. -/
theorem uniformGrid_succ_sub (T : ℝ≥0) (n k : ℕ) :
    uniformGrid T n (k + 1) - uniformGrid T n k = T / (n : ℝ≥0) := by
  ext
  rw [NNReal.coe_sub (uniformGrid_le_succ T n k)]
  simp only [uniformGrid_def]
  push_cast
  ring

/-- For `k ≤ n`, `uniformGrid T n k ≤ T`. -/
theorem uniformGrid_le (T : ℝ≥0) {n k : ℕ} (hkn : k ≤ n) :
    uniformGrid T n k ≤ T := by
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := Nat.le_zero.mp hkn
    subst hk0
    simp
  · calc
      uniformGrid T n k ≤ uniformGrid T n n := by
        rw [uniformGrid_def, uniformGrid_def]
        gcongr
      _ = T := uniformGrid_self T hn

/-- **Uniformly discretized path length `ℓ^n(Z)`** with grid `t_k = k T / n`
(Section 4.1.2, lines 342–345). -/
def uniformDiscretePathLength (n : ℕ) (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) : ℝ :=
  discretePathLength n (uniformGrid T n) Z ω

/-- Definitional unfolding of `uniformDiscretePathLength`. -/
theorem uniformDiscretePathLength_def (n : ℕ) (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    uniformDiscretePathLength n T Z ω = discretePathLength n (uniformGrid T n) Z ω := by
  rfl

/-- `uniformDiscretePathLength` as a `Finset.range n` sum. -/
theorem uniformDiscretePathLength_eq_sum_range (n : ℕ) (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    uniformDiscretePathLength n T Z ω =
      ∑ k ∈ Finset.range n,
        ‖Z (uniformGrid T n (k + 1)) ω - Z (uniformGrid T n k) ω‖ := by
  exact discretePathLength_eq_sum_range n (uniformGrid T n) Z ω

end DiscretizedPath

/-! ### 3. Expected Path Length, Jensen Lower Bound, and Eq. (3) Counterexample (Section 4.1.2) -/

section ExpectedPathLength

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_norm_of_hasLaw_multivariateGaussian
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μ : EuclideanSpace ℝ (Fin 2)} {v : ℝ}
    (hV : HasLaw V (multivariateGaussian μ (v • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P) :
    Integrable (fun ω ↦ ‖V ω‖) P :=
  hV.hasGaussianLaw.integrable.norm

/-- **Rescaled single-step distribution `n Z_{T / n} ∼ N₂(d, σ_m² T (n - 1) I₂)`**
(Section 4.1.2, lines 346–348): for `0 < T` and `1 ≤ n`,
`n • Z_{T / n}` has law `multivariateGaussian d ((σ_m² T (n - 1)) • 1)`. -/
theorem hasLaw_nsmul_generalBrownianBridge2D_div {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    (σ_m : ℝ) {T : ℝ≥0} (hT : 0 < T) (d : EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ (n : ℝ) • generalBrownianBridge2D σ_m T d W₁ W₂ (T / (n : ℝ≥0)) ω)
      (multivariateGaussian d
        ((σ_m ^ 2 * (T : ℝ) * ((n : ℝ) - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have ht_le : T / (n : ℝ≥0) ≤ T := by
    simpa [uniformGrid_def] using uniformGrid_le T hn
  have ht_mem : ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨(T / (n : ℝ≥0)).coe_nonneg, NNReal.coe_le_coe.mpr ht_le⟩
  have hstep := hasLaw_generalBrownianBridge2D_eval hW₁ hW₂ hIndep σ_m hT ht_le d
  let A : Matrix (Fin 2) (Fin 2) ℝ := (n : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hcov :
      A * (bridgeVar σ_m (T : ℝ) ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        A.transpose =
      ((σ_m ^ 2 * (T : ℝ) * ((n : ℝ) - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hmul := mul_sq_bridgeVar_div_nat σ_m hT_pos.ne' hn0
    rw [NNReal.coe_div, NNReal.coe_natCast]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, ← hmul] <;> ring
  have hmean :
      A.toEuclideanLin (bridgeMean (T : ℝ) d ((T / (n : ℝ≥0) : ℝ≥0) : ℝ)) + 0 = d := by
    have hns := nsmul_bridgeMean_div hT_pos.ne' d hn0
    rw [NNReal.coe_div, NNReal.coe_natCast, add_zero]
    have hA : A.toEuclideanLin (bridgeMean (T : ℝ) d ((T : ℝ) / (n : ℝ))) =
        (n : ℝ) • bridgeMean (T : ℝ) d ((T : ℝ) / (n : ℝ)) := by
      ext i
      fin_cases i <;> simp [A]
    rw [hA, hns]
  have haff := map_affine_multivariateGaussian (bridgeMean (T : ℝ) d ((T / (n : ℝ≥0) : ℝ≥0) : ℝ))
    (Matrix.PosSemidef.one.smul (bridgeVar_nonneg σ_m hT_pos ht_mem)) A 0
  rw [hcov, hmean] at haff
  rw [← haff]
  have hfun : (fun ω ↦ (n : ℝ) • generalBrownianBridge2D σ_m T d W₁ W₂ (T / (n : ℝ≥0)) ω) =
      (fun x ↦ A.toEuclideanLin x + 0) ∘
        generalBrownianBridge2D σ_m T d W₁ W₂ (T / (n : ℝ≥0)) := by
    ext ω i
    fin_cases i <;> simp [A]
  rw [hfun]
  have hm_aff : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin x + 0) := by
    fun_prop
  exact ⟨hm_aff.comp_aemeasurable hstep.aemeasurable,
    (AEMeasurable.map_map_of_aemeasurable hm_aff.aemeasurable hstep.aemeasurable).symm.trans
      (congrArg (Measure.map _) hstep.map_eq)⟩

/-- **Rice distribution of `‖n Z_{T / n}‖`** (Section 4.1.2, lines 350–353):
for `0 < σ_m`, `0 < T`, and `2 ≤ n`, `‖n • Z_{T / n}‖` has the Rice distribution
`riceMeasure ‖d‖ (σ_m * √(T * (n - 1)))` with parameters `A = ‖d‖` and `B = σ_m² T (n - 1)`. -/
theorem hasLaw_norm_nsmul_generalBrownianBridge2D_rice {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    {σ_m : ℝ} {T : ℝ≥0} (hσ : 0 < σ_m) (hT : 0 < T) (d : EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 2 ≤ n) :
    HasLaw (fun ω ↦ ‖(n : ℝ) • generalBrownianBridge2D σ_m T d W₁ W₂ (T / (n : ℝ≥0)) ω‖)
      (riceMeasure ‖d‖ (σ_m * Real.sqrt ((T : ℝ) * ((n : ℝ) - 1)))) P := by
  have hn1 : 1 ≤ n := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hn_sub : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hσ_eff : 0 < σ_m * Real.sqrt ((T : ℝ) * ((n : ℝ) - 1)) := by positivity
  have hσ_sq :
      (σ_m * Real.sqrt ((T : ℝ) * ((n : ℝ) - 1))) ^ 2 = σ_m ^ 2 * (T : ℝ) * ((n : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hZ := hasLaw_nsmul_generalBrownianBridge2D_div hW₁ hW₂ hIndep σ_m hT d hn1
  rw [← hσ_sq] at hZ
  exact hasLaw_norm_multivariateGaussian_rice hσ_eff hZ

/-- **Expected value of `‖n Z_{T / n}‖`** (Section 4.1.2, lines 354–357):
for `0 < σ_m`, `0 < T`, and `2 ≤ n`,
`E[‖n Z_{T / n}‖] = σ_m √(T(n - 1)) √(π / 2) L_{1/2}(-‖d‖² / (2 σ_m² T (n - 1)))`. -/
theorem expectation_norm_nsmul_generalBrownianBridge2D_div {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    {σ_m : ℝ} {T : ℝ≥0} (hσ : 0 < σ_m) (hT : 0 < T) (d : EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ ω, ‖(n : ℝ) • generalBrownianBridge2D σ_m T d W₁ W₂ (T / (n : ℝ≥0)) ω‖ ∂P =
      σ_m * Real.sqrt ((T : ℝ) * ((n : ℝ) - 1)) * Real.sqrt (Real.pi / 2) *
        laguerreHalf (-‖d‖ ^ 2 / (2 * σ_m ^ 2 * (T : ℝ) * ((n : ℝ) - 1))) := by
  have hn1 : 1 ≤ n := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hn_sub : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hσ_eff : 0 < σ_m * Real.sqrt ((T : ℝ) * ((n : ℝ) - 1)) := by positivity
  have hσ_sq :
      (σ_m * Real.sqrt ((T : ℝ) * ((n : ℝ) - 1))) ^ 2 = σ_m ^ 2 * (T : ℝ) * ((n : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hZ := hasLaw_nsmul_generalBrownianBridge2D_div hW₁ hW₂ hIndep σ_m hT d hn1
  rw [← hσ_sq] at hZ
  rw [expectation_norm_multivariateGaussian_rice hσ_eff hZ, hσ_sq]
  congr 2
  ring

/-- **Reduction of `E[ℓ^n(Z)]` to `E[‖n Z_{T / n}‖]` by linearity of expectation**
(Section 4.1.2, lines 339–345 and 361–363):
for `0 < T` and `n : ℕ`,
`E[ℓ^n(Z)] = n * E[‖Z_{T / n}‖] = E[‖n • Z_{T / n}‖]`. -/
theorem expectation_uniformDiscretePathLength_eq_expectation_norm_nsmul {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    (σ_m : ℝ) {T : ℝ≥0} (hT : 0 < T) (d : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    ∫ ω, uniformDiscretePathLength n T (generalBrownianBridge2D σ_m T d W₁ W₂) ω ∂P =
      ∫ ω, ‖(n : ℝ) • generalBrownianBridge2D σ_m T d W₁ W₂ (T / (n : ℝ≥0)) ω‖ ∂P := by
  let Z := generalBrownianBridge2D σ_m T d W₁ W₂
  have hstep_id : ∀ k ∈ Finset.range n,
      IdentDistrib
        (fun ω ↦ ‖Z (uniformGrid T n (k + 1)) ω - Z (uniformGrid T n k) ω‖)
        (fun ω ↦ ‖Z (T / (n : ℝ≥0)) ω‖) P P := by
    intro k hk
    have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hst : uniformGrid T n k ≤ uniformGrid T n (k + 1) := uniformGrid_le_succ T n k
    have ht : uniformGrid T n (k + 1) ≤ T := uniformGrid_le T hkn
    have hid := identDistrib_norm_generalBrownianBridge2D_sub hW₁ hW₂ hIndep σ_m hT hst ht d
    rwa [uniformGrid_succ_sub] at hid
  have hstep_int : ∀ k ∈ Finset.range n,
      Integrable (fun ω ↦ ‖Z (uniformGrid T n (k + 1)) ω - Z (uniformGrid T n k) ω‖) P := by
    intro k hk
    have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hst : uniformGrid T n k ≤ uniformGrid T n (k + 1) := uniformGrid_le_succ T n k
    have ht : uniformGrid T n (k + 1) ≤ T := uniformGrid_le T hkn
    exact integrable_norm_of_hasLaw_multivariateGaussian
      (hasLaw_generalBrownianBridge2D_sub hW₁ hW₂ hIndep σ_m hT hst ht d)
  simp_rw [uniformDiscretePathLength_eq_sum_range]
  rw [integral_finsetSum (Finset.range n) hstep_int]
  have hsum_eq :
      (∑ k ∈ Finset.range n,
        ∫ ω, ‖Z (uniformGrid T n (k + 1)) ω - Z (uniformGrid T n k) ω‖ ∂P) =
      (n : ℝ) * ∫ ω, ‖Z (T / (n : ℝ≥0)) ω‖ ∂P := by
    calc
      (∑ k ∈ Finset.range n,
          ∫ ω, ‖Z (uniformGrid T n (k + 1)) ω - Z (uniformGrid T n k) ω‖ ∂P)
        = ∑ _k ∈ Finset.range n, ∫ ω, ‖Z (T / (n : ℝ≥0)) ω‖ ∂P :=
          Finset.sum_congr rfl fun k hk ↦ (hstep_id k hk).integral_eq
      _ = (n : ℝ) * ∫ ω, ‖Z (T / (n : ℝ≥0)) ω‖ ∂P := by
          simp
  rw [hsum_eq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]

/-- **Main Result of Section 4.1: Expected Path Length of a Discretized Brownian Bridge
(Equation (4), line 356)**:
for `0 < σ_m`, `0 < T`, and `2 ≤ n`,
`E[ℓ^n(Z)] = σ_m √(T(n - 1)) √(π / 2) L_{1/2}(-‖d‖² / (2 σ_m² T (n - 1)))`. -/
theorem expectation_uniformDiscretePathLength {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    {σ_m : ℝ} {T : ℝ≥0} (hσ : 0 < σ_m) (hT : 0 < T) (d : EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ ω, uniformDiscretePathLength n T (generalBrownianBridge2D σ_m T d W₁ W₂) ω ∂P =
      σ_m * Real.sqrt ((T : ℝ) * ((n : ℝ) - 1)) * Real.sqrt (Real.pi / 2) *
        laguerreHalf (-‖d‖ ^ 2 / (2 * σ_m ^ 2 * (T : ℝ) * ((n : ℝ) - 1))) := by
  rw [expectation_uniformDiscretePathLength_eq_expectation_norm_nsmul hW₁ hW₂ hIndep σ_m hT d n,
    expectation_norm_nsmul_generalBrownianBridge2D_div hW₁ hW₂ hIndep hσ hT d hn]

/-- At `n = 1` (single straight-line segment from `Z_0 = 0` to `Z_T = d`, Section 4.1.3 line 386),
`E[ℓ^1(Z)] = ‖d‖`. -/
theorem expectation_uniformDiscretePathLength_one {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (σ_m : ℝ) {T : ℝ≥0} (hT : 0 < T) (d : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, uniformDiscretePathLength 1 T (generalBrownianBridge2D σ_m T d W₁ W₂) ω ∂P = ‖d‖ := by
  have _ : IsProbabilityMeasure P := hW₁.isGaussianProcess.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂P,
      uniformDiscretePathLength 1 T (generalBrownianBridge2D σ_m T d W₁ W₂) ω = ‖d‖ := by
    filter_upwards [generalBrownianBridge2D_zero_ae hW₁ hW₂ σ_m T d] with ω h0
    simp [uniformDiscretePathLength_eq_sum_range, hT, h0]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Jensen lower bound for the expected path length** (Section 4.1.2, lines 359–363):
for `0 < σ_m`, `0 < T`, and `2 ≤ n`, `‖d‖ ≤ E[ℓ^n(Z)]`. -/
theorem norm_le_expectation_uniformDiscretePathLength {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    {σ_m : ℝ} {T : ℝ≥0} (hσ : 0 < σ_m) (hT : 0 < T) (d : EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 2 ≤ n) :
    ‖d‖ ≤ ∫ ω, uniformDiscretePathLength n T (generalBrownianBridge2D σ_m T d W₁ W₂) ω ∂P := by
  rw [expectation_uniformDiscretePathLength hW₁ hW₂ hIndep hσ hT d hn]
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hn_sub : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hσ_eff : 0 < σ_m * Real.sqrt ((T : ℝ) * ((n : ℝ) - 1)) := by positivity
  have h := le_mul_sqrt_pi_div_two_mul_laguerreHalf (norm_nonneg d) hσ_eff
  have hσ_sq :
      (σ_m * Real.sqrt ((T : ℝ) * ((n : ℝ) - 1))) ^ 2 = σ_m ^ 2 * (T : ℝ) * ((n : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hσ_sq, show -‖d‖ ^ 2 / (2 * (σ_m ^ 2 * (T : ℝ) * ((n : ℝ) - 1))) =
    -‖d‖ ^ 2 / (2 * σ_m ^ 2 * (T : ℝ) * ((n : ℝ) - 1)) by ring] at h
  exact h

/-! ### 4. Distributional Analysis and Counterexample for Equation (3) -/

/-- Almost-sure lower bound `‖d‖ ≤ ℓ^n(Z)` for any `1 ≤ n` and `0 < T`. -/
theorem norm_le_uniformDiscretePathLength_ae {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (σ_m : ℝ) {T : ℝ≥0} (hT : 0 < T) (d : EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, ‖d‖ ≤ uniformDiscretePathLength n T (generalBrownianBridge2D σ_m T d W₁ W₂) ω := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  filter_upwards [generalBrownianBridge2D_zero_ae hW₁ hW₂ σ_m T d] with ω h0
  have htri := norm_sub_le_discretePathLength n (uniformGrid T n)
    (generalBrownianBridge2D σ_m T d W₁ W₂) ω
  simpa [uniformDiscretePathLength_def, hn0, hT, h0] using htri

/-- **Special case `n = 2, d = 0` where Equation (3) holds**:
for a round trip (`d = 0`) with `n = 2` steps, `Z_0 = 0` and `Z_T = 0`, so
`ℓ^2(Z) = ‖Z_{T/2} - Z_0‖ + ‖Z_T - Z_{T/2}‖ =ₐₛ 2 ‖Z_{T/2}‖ = ‖2 Z_{T/2}‖`, which has the
Rayleigh (`riceMeasure 0 (σ_m √T)`) distribution. -/
theorem hasLaw_uniformDiscretePathLength_two_zero_dist {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    {σ_m : ℝ} {T : ℝ≥0} (hσ : 0 < σ_m) (hT : 0 < T) :
    HasLaw (uniformDiscretePathLength 2 T (generalBrownianBridge2D σ_m T 0 W₁ W₂))
      (riceMeasure 0 (σ_m * Real.sqrt (T : ℝ))) P := by
  have hrice := hasLaw_norm_nsmul_generalBrownianBridge2D_rice hW₁ hW₂ hIndep hσ hT 0
    (le_rfl : 2 ≤ 2)
  rw [norm_zero, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, mul_one] at hrice
  refine hrice.congr ?_
  filter_upwards [generalBrownianBridge2D_zero_ae hW₁ hW₂ σ_m T 0] with ω h0
  rw [uniformDiscretePathLength_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
  have hg1 : uniformGrid T 2 1 = T / 2 := by
    simp [uniformGrid_def]
  have hg2 : uniformGrid T 2 2 = T := uniformGrid_self T (by decide)
  simp only [uniformGrid_zero, hg1, hg2, h0, sub_zero,
    generalBrownianBridge2D_self σ_m hT 0 W₁ W₂ ω, zero_sub, norm_neg, Nat.cast_ofNat]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), two_mul]

/-- For `0 < A` and `0 < σ`, `riceMeasure A σ` assigns strictly positive measure to `(-∞, A)`. -/
theorem riceMeasure_Iio_pos {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    0 < riceMeasure A σ (Iio A) := by
  have hsub : Icc (A / 2) (3 * A / 4) ⊆ Iio A := by
    intro x hx
    rw [Set.mem_Iio]
    linarith [hx.2]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [riceMeasure_def, withDensity_apply _ measurableSet_Icc]
  have hpos_x : ∀ x ∈ Icc (A / 2) (3 * A / 4),
      ENNReal.ofReal ((A / (2 * σ ^ 2)) * Real.exp (-((3 * A / 4) ^ 2 + A ^ 2) / (2 * σ ^ 2))) ≤
        ricePDF A σ x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    rw [ricePDF_def, ricePDFReal_of_pos hA.le hσ hx_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : A / (2 * σ ^ 2) ≤ x / σ ^ 2 := by
      rw [show A / (2 * σ ^ 2) = (A / 2) / σ ^ 2 by ring]
      exact div_le_div_of_nonneg_right hx.1 (sq_nonneg σ)
    have h2 : Real.exp (-((3 * A / 4) ^ 2 + A ^ 2) / (2 * σ ^ 2)) ≤
        Real.exp (-(x ^ 2 + A ^ 2) / (2 * σ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hx_sq : x ^ 2 ≤ (3 * A / 4) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hx_pos, abs_of_pos (by positivity)]; exact hx.2)
      have hnum : -((3 * A / 4) ^ 2 + A ^ 2) ≤ -(x ^ 2 + A ^ 2) := by linarith
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have h3 : 1 ≤ Real.besselI 0 (A * x / σ ^ 2) := by
      have hsum := Real.hasSum_besselI_natCast 0 (A * x / σ ^ 2)
      rw [Nat.cast_zero] at hsum
      have h0 : (1 : ℝ) = (A * x / σ ^ 2 / 2) ^ (2 * 0 + 0) / ((0 ! : ℝ) * ((0 + 0)! : ℝ)) := by
        simp
      rw [h0]
      exact le_hasSum hsum 0 fun j _ ↦ by positivity
    calc
      A / (2 * σ ^ 2) * Real.exp (-((3 * A / 4) ^ 2 + A ^ 2) / (2 * σ ^ 2))
        = A / (2 * σ ^ 2) * Real.exp (-((3 * A / 4) ^ 2 + A ^ 2) / (2 * σ ^ 2)) * 1 := by ring
      _ ≤ (x / σ ^ 2) * Real.exp (-(x ^ 2 + A ^ 2) / (2 * σ ^ 2)) *
            Real.besselI 0 (A * x / σ ^ 2) := by
          refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 zero_le_one ?_
          positivity
  have hlower := setLIntegral_mono' (μ := volume) measurableSet_Icc hpos_x
  rw [setLIntegral_const, Real.volume_Icc] at hlower
  have hconst_pos : 0 < ENNReal.ofReal
      ((A / (2 * σ ^ 2)) * Real.exp (-((3 * A / 4) ^ 2 + A ^ 2) / (2 * σ ^ 2))) *
      ENNReal.ofReal (3 * A / 4 - A / 2) := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact lt_of_lt_of_le hconst_pos hlower

/-- **Counterexample to Equation (3) (`cbs_project.tex:344, 350–353`)**:
for `n = 2`, `0 < σ_m`, `0 < T`, and any nonzero displacement `d ≠ 0`, the discretized path length
`ℓ^2(Z)` does **not** have the Rice distribution `riceMeasure ‖d‖ (σ_m √T)` claimed in
Section 4.1.2. -/
theorem not_hasLaw_uniformDiscretePathLength_two_riceMeasure_of_ne_zero {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    {σ_m : ℝ} {T : ℝ≥0} (hσ : 0 < σ_m) (hT : 0 < T) {d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) :
    ¬ HasLaw (uniformDiscretePathLength 2 T (generalBrownianBridge2D σ_m T d W₁ W₂))
        (riceMeasure ‖d‖ (σ_m * Real.sqrt (T : ℝ))) P := by
  intro hlaw
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hσ_eff : 0 < σ_m * Real.sqrt (T : ℝ) := by positivity
  have hpos : 0 < riceMeasure ‖d‖ (σ_m * Real.sqrt (T : ℝ)) (Iio ‖d‖) :=
    riceMeasure_Iio_pos hd_pos hσ_eff
  have hae := norm_le_uniformDiscretePathLength_ae hW₁ hW₂ σ_m hT d (by decide : 1 ≤ 2)
  have hnull : P (uniformDiscretePathLength 2 T (generalBrownianBridge2D σ_m T d W₁ W₂) ⁻¹'
      Iio ‖d‖) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with ω hω
    rw [Set.mem_preimage, Set.mem_Iio, not_lt]
    exact hω
  have hmap : riceMeasure ‖d‖ (σ_m * Real.sqrt (T : ℝ)) (Iio ‖d‖) = 0 := by
    rw [← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio, hnull]
  exact hpos.ne' hmap

/-- **Counterexample to Equation (3) (`cbs_project.tex:344`)**:
for `n = 2`, `0 < σ_m`, `0 < T`, and any nonzero displacement `d ≠ 0`, the discretized path length
`ℓ^2(Z)` is **not** identically distributed to `‖2 • Z_{T / 2}‖`. -/
theorem not_identDistrib_uniformDiscretePathLength_two_of_ne_zero {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P)
    {σ_m : ℝ} {T : ℝ≥0} (hσ : 0 < σ_m) (hT : 0 < T) {d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) :
    ¬ IdentDistrib
        (uniformDiscretePathLength 2 T (generalBrownianBridge2D σ_m T d W₁ W₂))
        (fun ω ↦ ‖(2 : ℝ) • generalBrownianBridge2D σ_m T d W₁ W₂ (T / 2) ω‖) P P := by
  intro hid
  have hrice := hasLaw_norm_nsmul_generalBrownianBridge2D_rice hW₁ hW₂ hIndep hσ hT d
    (le_rfl : 2 ≤ 2)
  rw [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by ring, mul_one] at hrice
  have hlaw : HasLaw (uniformDiscretePathLength 2 T (generalBrownianBridge2D σ_m T d W₁ W₂))
      (riceMeasure ‖d‖ (σ_m * Real.sqrt (T : ℝ))) P :=
    ⟨hid.aemeasurable_fst, hid.map_eq.trans hrice.map_eq⟩
  exact not_hasLaw_uniformDiscretePathLength_two_riceMeasure_of_ne_zero hW₁ hW₂ hσ hT hd hlaw

/-- **Concrete inhabited counterexample to Equation (3) on canonical
2D Wiener space**: on `(piGluedWienerMeasure (Fin 2))` with independent coordinate standard
Brownian motions `W₁ = piGluedWienerProcess (Fin 2) 0` and
`W₂ = piGluedWienerProcess (Fin 2) 1`, parameters `σ_m = 1 > 0`, `T = 1 > 0`,
`d = (1, 0) ≠ 0`, and `n = 2` satisfy all standing assumptions of Section 3.2 and Section 4.1, yet
`ℓ^2(Z)` is not identically distributed to `‖2 • Z_{T / 2}‖` and does not have law
`riceMeasure ‖d‖ (σ_m √T)`. -/
theorem exists_counterexample_eq_discpathlength :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W₁ W₂ : ℝ≥0 → Ω → ℝ),
      IsBrownianReal W₁ P ∧ IsBrownianReal W₂ P ∧
      IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P ∧
      let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      ¬ IdentDistrib
          (uniformDiscretePathLength 2 1 (generalBrownianBridge2D 1 1 d W₁ W₂))
          (fun ω ↦ ‖(2 : ℝ) • generalBrownianBridge2D 1 1 d W₁ W₂ (1 / 2) ω‖) P P ∧
      ¬ HasLaw (uniformDiscretePathLength 2 1 (generalBrownianBridge2D 1 1 d W₁ W₂))
          (riceMeasure ‖d‖ 1) P := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let W₁ : ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2) 0
  let W₂ : ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2) 1
  have hB : IsIndepBrownian (piGluedWienerProcess (Fin 2)) P :=
    isIndepBrownian_piGluedWienerProcess (Fin 2)
  have hW₁ : IsBrownianReal W₁ P := ⟨hB.1.2.1 0, hB.2 0⟩
  have hW₂ : IsBrownianReal W₂ P := ⟨hB.1.2.1 1, hB.2 1⟩
  have hIndep : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P :=
    hB.1.2.2.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hd : d ≠ 0 := by
    intro h
    have h0 : d 0 = 0 := by simp [h]
    simp [d] at h0
  refine ⟨Ω, inferInstance, P, inferInstance, W₁, W₂, hW₁, hW₂, hIndep, ?_, ?_⟩
  · exact not_identDistrib_uniformDiscretePathLength_two_of_ne_zero
      hW₁.toIsPreBrownianReal hW₂.toIsPreBrownianReal hIndep one_pos one_pos hd
  · have h := not_hasLaw_uniformDiscretePathLength_two_riceMeasure_of_ne_zero
      hW₁.toIsPreBrownianReal hW₂.toIsPreBrownianReal one_pos (one_pos : (0 : ℝ≥0) < 1) hd
    simpa using h

end ExpectedPathLength

end Papers.arxiv_2207_01618

end
