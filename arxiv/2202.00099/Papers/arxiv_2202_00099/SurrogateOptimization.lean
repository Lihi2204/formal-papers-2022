module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Sindlev Andersen, Marco Chiarandini,
   and Kristian Debrabant, "A Comparison of Different Approaches to Dynamic Origin-Destination
   Matrix Estimation in Urban Traffic", arXiv:2202.00099 (v2), https://arxiv.org/abs/2202.00099.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_00099.ExperimentalSetup
public import Papers.arxiv_2202_00099.GradientCalculus
public import Papers.arxiv_2202_00099.MLModels

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Surrogate-Based DODE Optimization, Basinhopping, and Demand Non-Identifiability

Formalization of the supervised Dynamic Traffic Assignment (DTA) training dataset, sensor-subset
robustness of multi-target vector surrogates versus scalar count-discrepancy surrogates, Lipschitz
approximation and optimization regret bounds for the surrogate DODE objective, global-minimum
existence for ReLU feed-forward neural network surrogates, the Wales–Doye / SciPy basinhopping
global optimization algorithm with constrained local minimization and Metropolis acceptance, and
the rank-nullity underdetermination theorem explaining why distinct feasible OD demand vectors can
reproduce identical sensor arc counts from Sections 4.2, 6.3.2, and 7 of Andersen, Chiarandini,
and Debrabant, *"A Comparison of Different Approaches to Dynamic Origin-Destination Matrix
Estimation in Urban Traffic"*, `arXiv:2202.00099v2`.

## Main declarations

* **Supervised DTA dataset and active-sensor robustness**:
  `TrafficDODE.dtaDatasetSample`, `TrafficDODE.dtaDatasetSample_def`,
  `TrafficDODE.dtaDatasetSample_fst`, `TrafficDODE.dtaDatasetSample_snd`,
  `TrafficDODE.dtaDatasetSample_dtaReal_nonneg`, `TrafficDODE.restrictedCountDiscrepancy`,
  `TrafficDODE.restrictedCountDiscrepancy_def`, `TrafficDODE.restrictedCountDiscrepancy_univ`,
  `TrafficDODE.restrictedCountDiscrepancy_empty`, `TrafficDODE.restrictedCountDiscrepancy_self`,
  `TrafficDODE.restrictedCountDiscrepancy_nonneg`, `TrafficDODE.restrictedCountDiscrepancy_congr`,
  `TrafficDODE.restrictedCountDiscrepancy_eq_zero_iff`,
  `TrafficDODE.exists_same_countDiscrepancy_ne_restrictedCountDiscrepancy`.
* **Surrogate DODE objective, Lipschitz stability, regret bound, and FNN minimum existence**:
  `TrafficDODE.surrogateObjective`, `TrafficDODE.surrogateObjective_def`,
  `TrafficDODE.surrogateObjective_eq_add`, `TrafficDODE.surrogateObjective_nonneg`,
  `TrafficDODE.abs_countDiscrepancy_sub_le`,
  `TrafficDODE.abs_surrogateObjective_sub_dodeObjective_le`,
  `TrafficDODE.dodeObjective_surrogateMinimizer_le`, `TrafficDODE.fnnDtaSurrogate`,
  `TrafficDODE.fnnDtaSurrogate_def`, `TrafficDODE.fnnDtaSurrogate_apply`,
  `TrafficDODE.continuous_fnnDtaSurrogate`,
  `TrafficDODE.exists_isMinOn_fnn_surrogateObjective`.
* **Basinhopping with constrained local minimization and Metropolis acceptance**:
  `TrafficDODE.metropolisAcceptProb`, `TrafficDODE.metropolisAcceptProb_def`,
  `TrafficDODE.metropolisAcceptProb_eq_one_of_le`,
  `TrafficDODE.metropolisAcceptProb_lt_one_iff`, `TrafficDODE.metropolisAcceptProb_mem_Ioc`,
  `TrafficDODE.basinhoppingStep`, `TrafficDODE.basinhoppingStep_def`,
  `TrafficDODE.basinhoppingStep_eq_localMin_of_le`, `TrafficDODE.basinhoppingStep_mem_feas`,
  `TrafficDODE.basinhoppingIter`, `TrafficDODE.basinhoppingIter_zero`,
  `TrafficDODE.basinhoppingIter_succ`, `TrafficDODE.basinhoppingBest`,
  `TrafficDODE.basinhoppingBest_zero`, `TrafficDODE.basinhoppingBest_succ`,
  `TrafficDODE.basinhoppingIter_mem_feas`, `TrafficDODE.basinhoppingBest_mem_feas`,
  `TrafficDODE.f_basinhoppingBest_antitone`, `TrafficDODE.f_basinhoppingBest_le_iter`,
  `TrafficDODE.f_basinhoppingBest_le_localMin`, `TrafficDODE.f_basinhoppingBest_le_init`,
  `TrafficDODE.f_basinhoppingBest_dodeFeasibleSet_le`.
* **Dimension underdetermination and OD demand non-identifiability**:
  `TrafficDODE.dodeObjective_zero_first_weight`,
  `TrafficDODE.exists_nullspace_demand_same_counts`,
  `TrafficDODE.exists_distinct_feasible_demand_same_assignMatCounts`,
  `TrafficDODE.card_gridCountSpace`, `TrafficDODE.card_gridDemandSpace`,
  `TrafficDODE.card_countVars_lt_card_demandVars`, `TrafficDODE.instNonemptyGridODPairs`,
  `TrafficDODE.exists_grid_distinct_feasible_demand_same_assignMatCounts`.

## Source correspondence

`main.tex` (`arXiv:2202.00099v2`):
* Section 4.2.1 (Sampling Strategy): supervised DTA dataset
  $\mathcal{D}_\Gamma = \{(\mathbf{x}_1, \Gamma(\mathbf{x}_1)), \dots,
  (\mathbf{x}_n, \Gamma(\mathbf{x}_n))\}$ (`dtaDatasetSample`, `dtaDatasetSample_dtaReal_nonneg`).
* Section 4.2.2 (Machine Learning Algorithms), Eq. (18): active-sensor arc-count discrepancy
  and robustness of vector-valued surrogates $\hat{\Gamma}$ to sensor failures versus scalar
  $f^{(2)}$ surrogates (`restrictedCountDiscrepancy`, `restrictedCountDiscrepancy_univ`,
  `restrictedCountDiscrepancy_congr`, `restrictedCountDiscrepancy_eq_zero_iff`,
  `exists_same_countDiscrepancy_ne_restrictedCountDiscrepancy`).
* Section 4.2.3 (Optimization): outer-level surrogate DODE optimization, surrogate error and
  regret bounds, ReLU
  FNN global minimum existence, and basinhopping with local constrained minimization (`SLSQP`) and
  Metropolis acceptance (`surrogateObjective`, `abs_countDiscrepancy_sub_le`,
  `abs_surrogateObjective_sub_dodeObjective_le`, `dodeObjective_surrogateMinimizer_le`,
  `fnnDtaSurrogate`, `exists_isMinOn_fnn_surrogateObjective`, `metropolisAcceptProb`,
  `basinhoppingStep`, `basinhoppingIter`, `basinhoppingBest`, `basinhoppingIter_mem_feas`,
  `basinhoppingBest_mem_feas`, `f_basinhoppingBest_antitone`, `f_basinhoppingBest_le_init`).
* Sections 6.3.2 and 7 (Table 1): underdetermination of `528` OD demand variables from `192` arc
  count variables and exact arc-count reproduction by distinct feasible demand vectors
  (`dodeObjective_zero_first_weight`, `exists_nullspace_demand_same_counts`,
  `exists_distinct_feasible_demand_same_assignMatCounts`, `card_countVars_lt_card_demandVars`,
  `exists_grid_distinct_feasible_demand_same_assignMatCounts`).
-/

@[expose] public section

namespace Papers.arxiv_2202_00099.TrafficDODE

open scoped BigOperators

/-! ### Supervised DTA Dataset and Sensor-Subset Robustness -/

section DtaDataset

variable {W Q S : Type*}

/-- The `i`-th input-output pair `(xSample i, Γ (xSample i))` of the supervised DTA dataset
`D_Γ = {(x₁, Γ(x₁)), ..., (xₙ, Γ(xₙ))}` generated from sampled OD demand vectors `xSample`. -/
def dtaDatasetSample {n : ℕ} (Γ : (W × S → ℝ) → (Q × S → ℝ))
    (xSample : Fin n → (W × S → ℝ)) (i : Fin n) : (W × S → ℝ) × (Q × S → ℝ) :=
  (xSample i, Γ (xSample i))

/-- Definitional expansion of `TrafficDODE.dtaDatasetSample`. -/
theorem dtaDatasetSample_def {n : ℕ} (Γ : (W × S → ℝ) → (Q × S → ℝ))
    (xSample : Fin n → (W × S → ℝ)) (i : Fin n) :
    dtaDatasetSample Γ xSample i = (xSample i, Γ (xSample i)) := rfl

/-- First projection of `dtaDatasetSample` recovers the sampled OD demand vector `xSample i`. -/
@[simp, grind =]
theorem dtaDatasetSample_fst {n : ℕ} (Γ : (W × S → ℝ) → (Q × S → ℝ))
    (xSample : Fin n → (W × S → ℝ)) (i : Fin n) :
    (dtaDatasetSample Γ xSample i).1 = xSample i := rfl

/-- Second projection of `dtaDatasetSample` recovers the simulated DTA output `Γ (xSample i)`. -/
@[simp, grind =]
theorem dtaDatasetSample_snd {n : ℕ} (Γ : (W × S → ℝ) → (Q × S → ℝ))
    (xSample : Fin n → (W × S → ℝ)) (i : Fin n) :
    (dtaDatasetSample Γ xSample i).2 = Γ (xSample i) := rfl

/-- When the DTA map arises from integer vehicle counts via `dtaReal`, every target arc-count
coordinate in `dtaDatasetSample` is nonnegative. -/
theorem dtaDatasetSample_dtaReal_nonneg {n : ℕ} (Γ : (W × S → ℝ) → (Q × S → ℕ))
    (xSample : Fin n → (W × S → ℝ)) (i : Fin n) (qs : Q × S) :
    0 ≤ (dtaDatasetSample (dtaReal Γ) xSample i).2 qs := by
  rw [dtaDatasetSample_snd, dtaReal_def]
  exact Nat.cast_nonneg (Γ (xSample i) qs)

end DtaDataset

section RestrictedCountDiscrepancy

variable {Q S : Type*} [Fintype S]

/-- Relative $\ell^2$ arc-count discrepancy restricted to an active subset `Q' : Finset Q` of
operational sensors, ignoring failed or inactive sensors outside `Q'`. -/
noncomputable def restrictedCountDiscrepancy (Q' : Finset Q) (c cObs : Q × S → ℝ) : ℝ :=
  Real.sqrt (∑ q ∈ Q', ∑ s : S, (c (q, s) - cObs (q, s)) ^ 2) /
    Real.sqrt (∑ q ∈ Q', ∑ s : S, (cObs (q, s)) ^ 2)

/-- Definitional expansion of `TrafficDODE.restrictedCountDiscrepancy`. -/
theorem restrictedCountDiscrepancy_def (Q' : Finset Q) (c cObs : Q × S → ℝ) :
    restrictedCountDiscrepancy Q' c cObs =
      Real.sqrt (∑ q ∈ Q', ∑ s : S, (c (q, s) - cObs (q, s)) ^ 2) /
        Real.sqrt (∑ q ∈ Q', ∑ s : S, (cObs (q, s)) ^ 2) := rfl

/-- Over the full sensor set `Finset.univ`, `restrictedCountDiscrepancy` coincides with the
network-wide arc-count discrepancy `countDiscrepancy`. -/
@[simp, grind =]
theorem restrictedCountDiscrepancy_univ [Fintype Q] (c cObs : Q × S → ℝ) :
    restrictedCountDiscrepancy (Finset.univ : Finset Q) c cObs = countDiscrepancy c cObs := by
  rw [restrictedCountDiscrepancy_def, countDiscrepancy_eq_sqrt_div,
    Fintype.sum_prod_type, Fintype.sum_prod_type]

/-- Over an empty active sensor set, `restrictedCountDiscrepancy` evaluates to `0`. -/
@[simp, grind =]
theorem restrictedCountDiscrepancy_empty (c cObs : Q × S → ℝ) :
    restrictedCountDiscrepancy (∅ : Finset Q) c cObs = 0 := by
  simp [restrictedCountDiscrepancy_def]

/-- Evaluating `restrictedCountDiscrepancy` at the observed arc counts itself yields `0`. -/
@[simp, grind =]
theorem restrictedCountDiscrepancy_self (Q' : Finset Q) (cObs : Q × S → ℝ) :
    restrictedCountDiscrepancy Q' cObs cObs = 0 := by
  simp [restrictedCountDiscrepancy_def]

/-- The active-sensor arc-count discrepancy is always nonnegative. -/
theorem restrictedCountDiscrepancy_nonneg (Q' : Finset Q) (c cObs : Q × S → ℝ) :
    0 ≤ restrictedCountDiscrepancy Q' c cObs := by
  rw [restrictedCountDiscrepancy_def]
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Sensor-failure invariance: `restrictedCountDiscrepancy Q' c cObs` depends only on the arc
counts at active sensors `q ∈ Q'`, so a multi-target surrogate `ΓHat` can evaluate active-subset
discrepancies directly without retraining when sensors outside `Q'` fail. -/
theorem restrictedCountDiscrepancy_congr (Q' : Finset Q) {c₁ c₂ : Q × S → ℝ}
    (cObs : Q × S → ℝ) (h : ∀ q ∈ Q', ∀ s : S, c₁ (q, s) = c₂ (q, s)) :
    restrictedCountDiscrepancy Q' c₁ cObs = restrictedCountDiscrepancy Q' c₂ cObs := by
  rw [restrictedCountDiscrepancy_def, restrictedCountDiscrepancy_def]
  congr 2
  refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [h q hq s]

/-- Whenever at least one active sensor in `Q'` records a nonzero observed count,
`restrictedCountDiscrepancy Q' c cObs = 0` if and only if `c` matches `cObs` on every active
sensor `q ∈ Q'` and time interval `s : S`. -/
theorem restrictedCountDiscrepancy_eq_zero_iff {Q' : Finset Q} {c cObs : Q × S → ℝ}
    (hc : ∃ q ∈ Q', ∃ s : S, cObs (q, s) ≠ 0) :
    restrictedCountDiscrepancy Q' c cObs = 0 ↔
      ∀ q ∈ Q', ∀ s : S, c (q, s) = cObs (q, s) := by
  rcases hc with ⟨q₀, hq₀, s₀, hs₀⟩
  have hobs_pos : 0 < ∑ q ∈ Q', ∑ s : S, (cObs (q, s)) ^ 2 := by
    have hsq_pos : 0 < (cObs (q₀, s₀)) ^ 2 := sq_pos_of_ne_zero hs₀
    have hinner : (cObs (q₀, s₀)) ^ 2 ≤ ∑ s : S, (cObs (q₀, s)) ^ 2 :=
      Finset.single_le_sum (fun s _ ↦ sq_nonneg (cObs (q₀, s))) (Finset.mem_univ s₀)
    have houter : ∑ s : S, (cObs (q₀, s)) ^ 2 ≤ ∑ q ∈ Q', ∑ s : S, (cObs (q, s)) ^ 2 :=
      Finset.single_le_sum (fun q _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg (cObs (q, s))) hq₀
    exact hsq_pos.trans_le (hinner.trans houter)
  have hden_ne : Real.sqrt (∑ q ∈ Q', ∑ s : S, (cObs (q, s)) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hobs_pos).ne'
  have hnum_nonneg : 0 ≤ ∑ q ∈ Q', ∑ s : S, (c (q, s) - cObs (q, s)) ^ 2 :=
    Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg _
  rw [restrictedCountDiscrepancy_def, div_eq_zero_iff, or_iff_left hden_ne,
    Real.sqrt_eq_zero hnum_nonneg,
    Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg _)]
  constructor
  · intro h q hq s
    have hq0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ sq_nonneg _).mp (h q hq) s
      (Finset.mem_univ s)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hq0)
  · intro h q hq
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [h q hq s, sub_self, sq_eq_zero_iff]

/-- Separation between scalar $f^{(2)}$ surrogates and vector-valued $\hat{\Gamma}$ surrogates
under sensor failure: on a two-sensor network (`Fin 2 × Fin 1`) with strictly positive observed
counts, there exist arc-count predictions `c₁, c₂` having identical full-network scalar
discrepancy `countDiscrepancy c₁ cObs = countDiscrepancy c₂ cObs` yet distinct active-sensor
discrepancies `restrictedCountDiscrepancy {0} c₁ cObs ≠ restrictedCountDiscrepancy {0} c₂ cObs`
when sensor `1` fails. -/
theorem exists_same_countDiscrepancy_ne_restrictedCountDiscrepancy :
    ∃ c₁ c₂ cObs : Fin 2 × Fin 1 → ℝ,
      (∀ qs, 0 < cObs qs) ∧
      countDiscrepancy c₁ cObs = countDiscrepancy c₂ cObs ∧
      restrictedCountDiscrepancy ({0} : Finset (Fin 2)) c₁ cObs ≠
        restrictedCountDiscrepancy ({0} : Finset (Fin 2)) c₂ cObs := by
  let cObs : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1
  let c₁ : Fin 2 × Fin 1 → ℝ := fun qs ↦ if qs.1 = 0 then 2 else 1
  let c₂ : Fin 2 × Fin 1 → ℝ := fun qs ↦ if qs.1 = 0 then 1 else 2
  refine ⟨c₁, c₂, cObs, fun _ ↦ by norm_num [cObs], ?_, ?_⟩
  · rw [countDiscrepancy_eq_sqrt_div, countDiscrepancy_eq_sqrt_div]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
      c₁, c₂, cObs]
    norm_num
  · rw [restrictedCountDiscrepancy_def, restrictedCountDiscrepancy_def]
    simp only [Finset.sum_singleton, Fin.sum_univ_one, Fin.isValue, c₁, c₂, cObs]
    norm_num

end RestrictedCountDiscrepancy

/-! ### Surrogate DODE Objective, Error Bounds, Regret Bound, and FNN Global Minimum -/

section SurrogateObjective

variable {W Q S : Type*} [Fintype W] [Fintype Q] [Fintype S]

/-- Surrogate outer-level DODE objective `F̂(x)` obtained by replacing the simulator DTA map `Γ`
with a learned multi-target surrogate `ΓHat : (W × S → ℝ) → (Q × S → ℝ)`. -/
noncomputable def surrogateObjective (ω₁ ω₂ : ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ)
    (ΓHat : (W × S → ℝ) → (Q × S → ℝ)) (x : W × S → ℝ) : ℝ :=
  dodeObjective ω₁ ω₂ xSeed cObs ΓHat x

/-- Definitional expansion of `TrafficDODE.surrogateObjective`. -/
theorem surrogateObjective_def (ω₁ ω₂ : ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ)
    (ΓHat : (W × S → ℝ) → (Q × S → ℝ)) (x : W × S → ℝ) :
    surrogateObjective ω₁ ω₂ xSeed cObs ΓHat x = dodeObjective ω₁ ω₂ xSeed cObs ΓHat x := rfl

/-- Additive decomposition of `TrafficDODE.surrogateObjective` into demand discrepancy and
surrogate arc-count discrepancy. -/
theorem surrogateObjective_eq_add (ω₁ ω₂ : ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ)
    (ΓHat : (W × S → ℝ) → (Q × S → ℝ)) (x : W × S → ℝ) :
    surrogateObjective ω₁ ω₂ xSeed cObs ΓHat x =
      ω₁ * demandDiscrepancy x xSeed + ω₂ * countDiscrepancy (ΓHat x) cObs :=
  dodeObjective_def ω₁ ω₂ xSeed cObs ΓHat x

/-- Nonnegativity of `surrogateObjective` for nonnegative objective weights. -/
theorem surrogateObjective_nonneg {ω₁ ω₂ : ℝ} (h₁ : 0 ≤ ω₁) (h₂ : 0 ≤ ω₂)
    (xSeed : W × S → ℝ) (cObs : Q × S → ℝ) (ΓHat : (W × S → ℝ) → (Q × S → ℝ))
    (x : W × S → ℝ) :
    0 ≤ surrogateObjective ω₁ ω₂ xSeed cObs ΓHat x :=
  dodeObjective_nonneg h₁ h₂ xSeed cObs ΓHat x

/-- Lipschitz stability of `countDiscrepancy` with respect to arc-count prediction error: for any
nonzero observed count vector `cObs ≠ 0`, changing the predicted counts from `c₂` to `c₁` changes
`countDiscrepancy` by at most `‖c₁ - c₂‖₂ / ‖cObs‖₂`. -/
theorem abs_countDiscrepancy_sub_le {cObs : Q × S → ℝ} (hc : cObs ≠ 0)
    (c₁ c₂ : Q × S → ℝ) :
    |countDiscrepancy c₁ cObs - countDiscrepancy c₂ cObs| ≤
      NumericalAnalysis.l2GridNorm (c₁ - c₂) / NumericalAnalysis.l2GridNorm cObs := by
  rw [countDiscrepancy_def, countDiscrepancy_def, abs_le]
  have h₁₂ := NumericalAnalysis.relativeL2Error_triangle_le hc c₁ c₂
  have h₂₁ := NumericalAnalysis.relativeL2Error_triangle_le hc c₂ c₁
  rw [NumericalAnalysis.l2GridNorm_sub_comm c₂ c₁] at h₂₁
  constructor <;> linarith

/-- Pointwise approximation error bound between the surrogate DODE objective `surrogateObjective`
and the true DODE objective `dodeObjective`: because the demand-discrepancy term `f^(1)` does not
depend on the DTA map, the objective gap at `x` is bounded by
`ω₂ * ‖ΓHat x - Γ x‖₂ / ‖cObs‖₂`. -/
theorem abs_surrogateObjective_sub_dodeObjective_le (ω₁ : ℝ) {ω₂ : ℝ} (hω₂ : 0 ≤ ω₂)
    (xSeed : W × S → ℝ) {cObs : Q × S → ℝ} (hc : cObs ≠ 0)
    (ΓHat Γ : (W × S → ℝ) → (Q × S → ℝ)) (x : W × S → ℝ) :
    |surrogateObjective ω₁ ω₂ xSeed cObs ΓHat x - dodeObjective ω₁ ω₂ xSeed cObs Γ x| ≤
      ω₂ * NumericalAnalysis.l2GridNorm (ΓHat x - Γ x) / NumericalAnalysis.l2GridNorm cObs := by
  rw [surrogateObjective_eq_add, dodeObjective_def]
  have hsub :
      ω₁ * demandDiscrepancy x xSeed + ω₂ * countDiscrepancy (ΓHat x) cObs -
          (ω₁ * demandDiscrepancy x xSeed + ω₂ * countDiscrepancy (Γ x) cObs) =
        ω₂ * (countDiscrepancy (ΓHat x) cObs - countDiscrepancy (Γ x) cObs) := by
    ring
  rw [hsub, abs_mul, abs_of_nonneg hω₂, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_countDiscrepancy_sub_le hc (ΓHat x) (Γ x)) hω₂

/-- Surrogate optimization regret bound: if `xHat ∈ Feas` minimizes `surrogateObjective` over
`Feas` and the surrogate `ΓHat` approximates the true DTA map `Γ` uniformly within discrete
$\ell^2$ error `ε` on `Feas`, then the true DODE objective at `xHat` exceeds the true DODE
objective at any feasible `xStar ∈ Feas` by at most `2 * ω₂ * ε / ‖cObs‖₂`. -/
theorem dodeObjective_surrogateMinimizer_le (ω₁ : ℝ) {ω₂ ε : ℝ} (hω₂ : 0 ≤ ω₂)
    (xSeed : W × S → ℝ) {cObs : Q × S → ℝ} (hc : cObs ≠ 0)
    (ΓHat Γ : (W × S → ℝ) → (Q × S → ℝ)) {Feas : Set (W × S → ℝ)}
    {xHat : W × S → ℝ} (hxHat : xHat ∈ Feas)
    (hmin : ∀ y ∈ Feas, surrogateObjective ω₁ ω₂ xSeed cObs ΓHat xHat ≤
      surrogateObjective ω₁ ω₂ xSeed cObs ΓHat y)
    (herr : ∀ y ∈ Feas, NumericalAnalysis.l2GridNorm (ΓHat y - Γ y) ≤ ε)
    {xStar : W × S → ℝ} (hxStar : xStar ∈ Feas) :
    dodeObjective ω₁ ω₂ xSeed cObs Γ xHat ≤
      dodeObjective ω₁ ω₂ xSeed cObs Γ xStar +
        2 * ω₂ * ε / NumericalAnalysis.l2GridNorm cObs := by
  have hnorm_nonneg : 0 ≤ NumericalAnalysis.l2GridNorm cObs :=
    NumericalAnalysis.l2GridNorm_nonneg cObs
  have hgap_hat :
      dodeObjective ω₁ ω₂ xSeed cObs Γ xHat -
          surrogateObjective ω₁ ω₂ xSeed cObs ΓHat xHat ≤
        ω₂ * ε / NumericalAnalysis.l2GridNorm cObs := by
    have habs := (abs_le.mp
      (abs_surrogateObjective_sub_dodeObjective_le ω₁ hω₂ xSeed hc ΓHat Γ xHat)).1
    have hle :
        ω₂ * NumericalAnalysis.l2GridNorm (ΓHat xHat - Γ xHat) /
            NumericalAnalysis.l2GridNorm cObs ≤
          ω₂ * ε / NumericalAnalysis.l2GridNorm cObs :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (herr xHat hxHat) hω₂) hnorm_nonneg
    linarith
  have hgap_star :
      surrogateObjective ω₁ ω₂ xSeed cObs ΓHat xStar -
          dodeObjective ω₁ ω₂ xSeed cObs Γ xStar ≤
        ω₂ * ε / NumericalAnalysis.l2GridNorm cObs := by
    have habs := (abs_le.mp
      (abs_surrogateObjective_sub_dodeObjective_le ω₁ hω₂ xSeed hc ΓHat Γ xStar)).2
    have hle :
        ω₂ * NumericalAnalysis.l2GridNorm (ΓHat xStar - Γ xStar) /
            NumericalAnalysis.l2GridNorm cObs ≤
          ω₂ * ε / NumericalAnalysis.l2GridNorm cObs :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (herr xStar hxStar) hω₂) hnorm_nonneg
    linarith
  have hopt := hmin xStar hxStar
  have htwo :
      ω₂ * ε / NumericalAnalysis.l2GridNorm cObs +
          ω₂ * ε / NumericalAnalysis.l2GridNorm cObs =
        2 * ω₂ * ε / NumericalAnalysis.l2GridNorm cObs := by
    ring
  linarith

end SurrogateObjective

section FNNSurrogateMinimum

/-- Multi-target DTA surrogate `(W × S → ℝ) → (Q × S → ℝ)` induced by a ReLU feed-forward neural
network `Φ : NeuralNetwork.ANNChain dIn dOut` via coordinate index bijections
`eIn : W × S ≃ Fin dIn` and `eOut : Q × S ≃ Fin dOut`. -/
def fnnDtaSurrogate {W Q S : Type*} {dIn dOut : ℕ}
    (eIn : W × S ≃ Fin dIn) (eOut : Q × S ≃ Fin dOut)
    (Φ : NeuralNetwork.ANNChain dIn dOut) (x : W × S → ℝ) : Q × S → ℝ :=
  fun qs ↦ Φ.realize NeuralNetwork.relu (fun i ↦ x (eIn.symm i)) (eOut qs)

/-- Definitional expansion of `TrafficDODE.fnnDtaSurrogate`. -/
theorem fnnDtaSurrogate_def {W Q S : Type*} {dIn dOut : ℕ}
    (eIn : W × S ≃ Fin dIn) (eOut : Q × S ≃ Fin dOut)
    (Φ : NeuralNetwork.ANNChain dIn dOut) (x : W × S → ℝ) :
    fnnDtaSurrogate eIn eOut Φ x =
      fun qs ↦ Φ.realize NeuralNetwork.relu (fun i ↦ x (eIn.symm i)) (eOut qs) := rfl

/-- Coordinatewise evaluation of `TrafficDODE.fnnDtaSurrogate`. -/
@[simp, grind =]
theorem fnnDtaSurrogate_apply {W Q S : Type*} {dIn dOut : ℕ}
    (eIn : W × S ≃ Fin dIn) (eOut : Q × S ≃ Fin dOut)
    (Φ : NeuralNetwork.ANNChain dIn dOut) (x : W × S → ℝ) (qs : Q × S) :
    fnnDtaSurrogate eIn eOut Φ x qs =
      Φ.realize NeuralNetwork.relu (fun i ↦ x (eIn.symm i)) (eOut qs) := rfl

/-- Continuity of the ReLU FNN surrogate map `fnnDtaSurrogate eIn eOut Φ` in the product
topology. -/
theorem continuous_fnnDtaSurrogate {W Q S : Type*} {dIn dOut : ℕ}
    (eIn : W × S ≃ Fin dIn) (eOut : Q × S ≃ Fin dOut)
    (Φ : NeuralNetwork.ANNChain dIn dOut) :
    Continuous (fnnDtaSurrogate eIn eOut Φ) := by
  have hin : Continuous (fun x : W × S → ℝ ↦ fun i : Fin dIn ↦ x (eIn.symm i)) :=
    continuous_pi fun i ↦ continuous_apply (eIn.symm i)
  have hmid : Continuous (fun x : W × S → ℝ ↦
      Φ.realize NeuralNetwork.relu (fun i ↦ x (eIn.symm i))) :=
    (continuous_fnnSurrogate Φ).comp hin
  exact continuous_pi fun qs ↦ (continuous_apply (eOut qs)).comp hmid

/-- Global minimum existence for the ReLU FNN surrogate DODE problem: on any nonempty compact
feasible set `dodeFeasibleSet xLower xUpper originOf o`, `surrogateObjective` instantiated with
`fnnDtaSurrogate eIn eOut Φ` attains a global minimum. -/
theorem exists_isMinOn_fnn_surrogateObjective {W Q S O : Type*}
    [Fintype W] [Fintype Q] [Fintype S] [DecidableEq O] {dIn dOut : ℕ}
    (ω₁ ω₂ : ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ)
    (eIn : W × S ≃ Fin dIn) (eOut : Q × S ≃ Fin dOut)
    (Φ : NeuralNetwork.ANNChain dIn dOut)
    (xLower xUpper : W × S → ℝ) (originOf : W → O) (o : O → ℝ)
    (hne : (dodeFeasibleSet xLower xUpper originOf o).Nonempty) :
    ∃ xStar ∈ dodeFeasibleSet xLower xUpper originOf o,
      IsMinOn (surrogateObjective ω₁ ω₂ xSeed cObs (fnnDtaSurrogate eIn eOut Φ))
        (dodeFeasibleSet xLower xUpper originOf o) xStar := by
  have hfun : surrogateObjective ω₁ ω₂ xSeed cObs (fnnDtaSurrogate eIn eOut Φ) =
      dodeObjective ω₁ ω₂ xSeed cObs (fnnDtaSurrogate eIn eOut Φ) :=
    funext fun x ↦ surrogateObjective_def ω₁ ω₂ xSeed cObs (fnnDtaSurrogate eIn eOut Φ) x
  rw [hfun]
  exact exists_isMinOn_dodeObjective_of_continuous ω₁ ω₂ xSeed cObs
    (fnnDtaSurrogate eIn eOut Φ) xLower xUpper originOf o hne
    (continuous_fnnDtaSurrogate eIn eOut Φ).continuousOn

end FNNSurrogateMinimum

/-! ### Basinhopping with Constrained Local Minimization and Metropolis Acceptance -/

section Basinhopping

/-- Metropolis acceptance probability `min(1, exp(-(fCand - fCurr) / T))` governing acceptance of
a locally minimized candidate with objective value `fCand` from an incumbent with value `fCurr`
at temperature `T`. -/
noncomputable def metropolisAcceptProb (T fCurr fCand : ℝ) : ℝ :=
  min 1 (Real.exp (-(fCand - fCurr) / T))

/-- Definitional expansion of `TrafficDODE.metropolisAcceptProb`. -/
theorem metropolisAcceptProb_def (T fCurr fCand : ℝ) :
    metropolisAcceptProb T fCurr fCand = min 1 (Real.exp (-(fCand - fCurr) / T)) := rfl

/-- At positive temperature `0 < T`, any non-worsening candidate (`fCand ≤ fCurr`) has Metropolis
acceptance probability equal to `1`, so improving local minima are accepted unconditionally. -/
theorem metropolisAcceptProb_eq_one_of_le {T fCurr fCand : ℝ} (hT : 0 < T)
    (hf : fCand ≤ fCurr) :
    metropolisAcceptProb T fCurr fCand = 1 := by
  rw [metropolisAcceptProb_def]
  have hnonneg : 0 ≤ -(fCand - fCurr) / T := div_nonneg (by linarith) hT.le
  exact min_eq_left (Real.one_le_exp hnonneg)

/-- At positive temperature `0 < T`, the Metropolis acceptance probability is strictly less than
`1` if and only if the candidate strictly worsens the objective (`fCurr < fCand`). -/
theorem metropolisAcceptProb_lt_one_iff {T fCurr fCand : ℝ} (hT : 0 < T) :
    metropolisAcceptProb T fCurr fCand < 1 ↔ fCurr < fCand := by
  rw [metropolisAcceptProb_def, min_lt_iff]
  simp only [lt_irrefl, false_or, Real.exp_lt_one_iff, div_neg_iff]
  constructor
  · rintro (⟨_, hTneg⟩ | ⟨hneg, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨by linarith, hT⟩

/-- The Metropolis acceptance probability always lies in `(0, 1]`. -/
theorem metropolisAcceptProb_mem_Ioc (T fCurr fCand : ℝ) :
    metropolisAcceptProb T fCurr fCand ∈ Set.Ioc 0 1 := by
  rw [metropolisAcceptProb_def, Set.mem_Ioc]
  exact ⟨lt_min zero_lt_one (Real.exp_pos _), min_le_left _ _⟩

/-- Single iteration of the Wales–Doye / SciPy `basinhopping` Markov chain: perturb `xCurr` via
`perturbStep`, apply the constrained local minimizer `localMin`, and accept the resulting local
minimum `xCand` iff the uniform threshold `uStep` satisfies
`uStep ≤ metropolisAcceptProb T (f xCurr) (f xCand)`. -/
noncomputable def basinhoppingStep {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturbStep : X → X) (T uStep : ℝ) (xCurr : X) : X :=
  let xCand := localMin (perturbStep xCurr)
  if uStep ≤ metropolisAcceptProb T (f xCurr) (f xCand) then xCand else xCurr

/-- Definitional expansion of `TrafficDODE.basinhoppingStep`. -/
theorem basinhoppingStep_def {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturbStep : X → X) (T uStep : ℝ) (xCurr : X) :
    basinhoppingStep f localMin perturbStep T uStep xCurr =
      if uStep ≤ metropolisAcceptProb T (f xCurr) (f (localMin (perturbStep xCurr))) then
        localMin (perturbStep xCurr)
      else
        xCurr := rfl

/-- When `0 < T` and `uStep ≤ 1`, any locally minimized perturbation whose objective value does
not exceed `f xCurr` is unconditionally accepted by `basinhoppingStep`. -/
theorem basinhoppingStep_eq_localMin_of_le {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturbStep : X → X) {T uStep : ℝ} (hT : 0 < T) (hu : uStep ≤ 1) {xCurr : X}
    (hf : f (localMin (perturbStep xCurr)) ≤ f xCurr) :
    basinhoppingStep f localMin perturbStep T uStep xCurr = localMin (perturbStep xCurr) := by
  rw [basinhoppingStep_def, metropolisAcceptProb_eq_one_of_le hT hf, ite_eq_left hu]

/-- Feasibility preservation of `basinhoppingStep`: if `xCurr ∈ Feas` and `localMin` maps into
`Feas`, then the next basinhopping state lies in `Feas`. -/
theorem basinhoppingStep_mem_feas {X : Type*} {Feas : Set X} (f : X → ℝ)
    {localMin : X → X} (hFeas : ∀ z, localMin z ∈ Feas)
    (perturbStep : X → X) (T uStep : ℝ) {xCurr : X} (hx : xCurr ∈ Feas) :
    basinhoppingStep f localMin perturbStep T uStep xCurr ∈ Feas := by
  rw [basinhoppingStep_def]
  split_ifs
  · exact hFeas (perturbStep xCurr)
  · exact hx

/-- `τ`-step Markov-chain trajectory of `basinhopping`, initialized at the constrained local
minimum `localMin x₀` and updated at step `τ` using perturbation `perturb τ` and acceptance
threshold `u τ`. -/
noncomputable def basinhoppingIter {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => localMin x₀
  | τ + 1 =>
    basinhoppingStep f localMin (perturb τ) T (u τ)
      (basinhoppingIter f localMin perturb T u x₀ τ)

/-- Initial state (`τ = 0`) of `basinhoppingIter` is `localMin x₀`. -/
@[simp, grind =]
theorem basinhoppingIter_zero {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) :
    basinhoppingIter f localMin perturb T u x₀ 0 = localMin x₀ := rfl

/-- Stepwise recurrence for `basinhoppingIter` at iteration `τ + 1`. -/
@[simp, grind =]
theorem basinhoppingIter_succ {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) (τ : ℕ) :
    basinhoppingIter f localMin perturb T u x₀ (τ + 1) =
      basinhoppingStep f localMin (perturb τ) T (u τ)
        (basinhoppingIter f localMin perturb T u x₀ τ) := rfl

/-- Incumbent best-so-far local minimum recorded by `basinhopping` across iterations `0, ..., τ`,
matching SciPy's `Storage` return value of the lowest-objective feasible local minimum visited. -/
noncomputable def basinhoppingBest {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => basinhoppingIter f localMin perturb T u x₀ 0
  | τ + 1 =>
    let xBest := basinhoppingBest f localMin perturb T u x₀ τ
    let xNext := basinhoppingIter f localMin perturb T u x₀ (τ + 1)
    if f xNext < f xBest then xNext else xBest

/-- Initial best-so-far state (`τ = 0`) of `basinhoppingBest` is `localMin x₀`. -/
@[simp, grind =]
theorem basinhoppingBest_zero {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) :
    basinhoppingBest f localMin perturb T u x₀ 0 = localMin x₀ := rfl

/-- Stepwise recurrence for `TrafficDODE.basinhoppingBest`. -/
theorem basinhoppingBest_succ {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) (τ : ℕ) :
    basinhoppingBest f localMin perturb T u x₀ (τ + 1) =
      if f (basinhoppingIter f localMin perturb T u x₀ (τ + 1)) <
          f (basinhoppingBest f localMin perturb T u x₀ τ) then
        basinhoppingIter f localMin perturb T u x₀ (τ + 1)
      else
        basinhoppingBest f localMin perturb T u x₀ τ := rfl

/-- Every iterate `basinhoppingIter ... τ` lies in `Feas` whenever the constrained local minimizer
`localMin` maps into `Feas`. -/
theorem basinhoppingIter_mem_feas {X : Type*} {Feas : Set X} (f : X → ℝ)
    {localMin : X → X} (hFeas : ∀ z, localMin z ∈ Feas)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) (τ : ℕ) :
    basinhoppingIter f localMin perturb T u x₀ τ ∈ Feas := by
  induction τ with
  | zero => exact hFeas x₀
  | succ τ ih => exact basinhoppingStep_mem_feas f hFeas (perturb τ) T (u τ) ih

/-- The incumbent best-so-far solution `basinhoppingBest ... τ` lies in `Feas` at every iteration
`τ`. -/
theorem basinhoppingBest_mem_feas {X : Type*} {Feas : Set X} (f : X → ℝ)
    {localMin : X → X} (hFeas : ∀ z, localMin z ∈ Feas)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) (τ : ℕ) :
    basinhoppingBest f localMin perturb T u x₀ τ ∈ Feas := by
  induction τ with
  | zero => exact hFeas x₀
  | succ τ ih =>
    rw [basinhoppingBest_succ]
    split_ifs
    · exact basinhoppingIter_mem_feas f hFeas perturb T u x₀ (τ + 1)
    · exact ih

/-- The best-so-far objective value `τ ↦ f (basinhoppingBest ... τ)` is monotonically
non-increasing (`Antitone`) in the iteration count `τ`. -/
theorem f_basinhoppingBest_antitone {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) :
    Antitone (fun τ ↦ f (basinhoppingBest f localMin perturb T u x₀ τ)) := by
  refine antitone_nat_of_succ_le fun τ ↦ ?_
  rw [basinhoppingBest_succ]
  split_ifs with h
  · exact h.le
  · exact le_rfl

/-- At horizon `τ`, `basinhoppingBest` achieves an objective value no larger than that of every
visited chain state `basinhoppingIter ... k` for `k ≤ τ`. -/
theorem f_basinhoppingBest_le_iter {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) {k τ : ℕ} (hk : k ≤ τ) :
    f (basinhoppingBest f localMin perturb T u x₀ τ) ≤
      f (basinhoppingIter f localMin perturb T u x₀ k) := by
  have hant : f (basinhoppingBest f localMin perturb T u x₀ τ) ≤
      f (basinhoppingBest f localMin perturb T u x₀ k) :=
    f_basinhoppingBest_antitone f localMin perturb T u x₀ hk
  refine hant.trans ?_
  cases k with
  | zero => exact le_rfl
  | succ m =>
    rw [basinhoppingBest_succ]
    split_ifs with h
    · exact le_rfl
    · exact not_lt.mp h

/-- For every iteration `τ`, `f (basinhoppingBest ... τ) ≤ f (localMin x₀)`. -/
theorem f_basinhoppingBest_le_localMin {X : Type*} (f : X → ℝ) (localMin : X → X)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) (x₀ : X) (τ : ℕ) :
    f (basinhoppingBest f localMin perturb T u x₀ τ) ≤ f (localMin x₀) :=
  f_basinhoppingBest_le_iter f localMin perturb T u x₀ (Nat.zero_le τ)

/-- Whenever `x₀ ∈ Feas` and `localMin` does not increase `f` on `Feas`, the best-so-far
basinhopping state satisfies `f (basinhoppingBest ... τ) ≤ f (localMin x₀) ≤ f x₀`. -/
theorem f_basinhoppingBest_le_init {X : Type*} {Feas : Set X} (f : X → ℝ)
    {localMin : X → X} (hDesc : ∀ z ∈ Feas, f (localMin z) ≤ f z)
    (perturb : ℕ → X → X) (T : ℝ) (u : ℕ → ℝ) {x₀ : X} (hx₀ : x₀ ∈ Feas) (τ : ℕ) :
    f (basinhoppingBest f localMin perturb T u x₀ τ) ≤ f (localMin x₀) ∧
      f (localMin x₀) ≤ f x₀ :=
  ⟨f_basinhoppingBest_le_localMin f localMin perturb T u x₀ τ, hDesc x₀ hx₀⟩

/-- Specialization of `basinhopping` feasibility and monotone objective descent to the constrained
surrogate DODE problem on `dodeFeasibleSet xLower xUpper originOf o`. -/
theorem f_basinhoppingBest_dodeFeasibleSet_le {W Q S O : Type*}
    [Fintype W] [Fintype Q] [Fintype S] [DecidableEq O]
    (ω₁ ω₂ : ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ)
    (ΓHat : (W × S → ℝ) → (Q × S → ℝ))
    (xLower xUpper : W × S → ℝ) (originOf : W → O) (o : O → ℝ)
    {localMin : (W × S → ℝ) → (W × S → ℝ)}
    (hFeas : ∀ z, localMin z ∈ dodeFeasibleSet xLower xUpper originOf o)
    (hDesc : ∀ z ∈ dodeFeasibleSet xLower xUpper originOf o,
      surrogateObjective ω₁ ω₂ xSeed cObs ΓHat (localMin z) ≤
        surrogateObjective ω₁ ω₂ xSeed cObs ΓHat z)
    (perturb : ℕ → (W × S → ℝ) → (W × S → ℝ)) (T : ℝ) (u : ℕ → ℝ)
    {x₀ : W × S → ℝ} (hx₀ : x₀ ∈ dodeFeasibleSet xLower xUpper originOf o) (τ : ℕ) :
    basinhoppingBest (surrogateObjective ω₁ ω₂ xSeed cObs ΓHat) localMin perturb T u x₀ τ ∈
        dodeFeasibleSet xLower xUpper originOf o ∧
      surrogateObjective ω₁ ω₂ xSeed cObs ΓHat
          (basinhoppingBest (surrogateObjective ω₁ ω₂ xSeed cObs ΓHat)
            localMin perturb T u x₀ τ) ≤
        surrogateObjective ω₁ ω₂ xSeed cObs ΓHat x₀ := by
  let f := surrogateObjective ω₁ ω₂ xSeed cObs ΓHat
  have hmem := basinhoppingBest_mem_feas f hFeas perturb T u x₀ τ
  obtain ⟨h₁, h₂⟩ := f_basinhoppingBest_le_init f hDesc perturb T u hx₀ τ
  exact ⟨hmem, h₁.trans h₂⟩

end Basinhopping

/-! ### Underdetermination and Non-Identifiability of OD Demands from Arc Counts -/

section Underdetermination

/-- In the unseeded ("None" seed matrix, `ω₁ = 0`) regime, `dodeObjective` reduces purely to the
weighted arc-count discrepancy `ω₂ * countDiscrepancy (c x) cObs`, independent of `xSeed`. -/
@[simp, grind =]
theorem dodeObjective_zero_first_weight {W Q S : Type*} [Fintype W] [Fintype Q] [Fintype S]
    (ω₂ : ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ)
    (c : (W × S → ℝ) → (Q × S → ℝ)) (x : W × S → ℝ) :
    dodeObjective 0 ω₂ xSeed cObs c x = ω₂ * countDiscrepancy (c x) cObs := by
  rw [dodeObjective_def, zero_mul, zero_add]

/-- Rank-nullity underdetermination of OD demands from arc counts: whenever there are strictly
fewer sensor-count variables `|Q × S|` than OD-demand variables `|W × S|`, the causal assignment
matrix map `assignMatCounts p` has a nontrivial nullspace vector `v ≠ 0` with
`assignMatCounts p v = 0`. -/
theorem exists_nullspace_demand_same_counts {W Q S : Type*}
    [Fintype W] [Fintype Q] [Fintype S] [Preorder S]
    [DecidableRel ((· ≤ ·) : S → S → Prop)]
    (hcard : Fintype.card (Q × S) < Fintype.card (W × S))
    (p : Q → S → W → S → ℝ) :
    ∃ v : W × S → ℝ, v ≠ 0 ∧ assignMatCounts p v = 0 := by
  have hfin : Module.finrank ℝ (Q × S → ℝ) < Module.finrank ℝ (W × S → ℝ) := by
    simpa only [Module.finrank_pi] using hcard
  have hne_bot : LinearMap.ker (assignMatCountsLinearMap p) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hfin
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rw [LinearMap.mem_ker, assignMatCountsLinearMap_apply] at hv_ker
  exact ⟨v, hv_ne, hv_ker⟩

/-- Feasible non-identifiability of OD demands from arc counts: whenever
`Fintype.card (Q × S) < Fintype.card (W × S)` and the ground-truth demand `xTrue` lies in the
strict interior of `dodeFeasibleSet xLower xUpper originOf o`, there exists a distinct feasible
demand vector `xAlt ∈ dodeFeasibleSet xLower xUpper originOf o` (`xAlt ≠ xTrue`) that reproduces
the exact same assigned arc counts `assignMatCounts p xAlt = assignMatCounts p xTrue` (hence zero
count discrepancy, zero count RMSE, and identical `ω₁ = 0` objective value) while incurring
strictly positive demand error `0 < rootMeanSquareError xAlt xTrue`. -/
theorem exists_distinct_feasible_demand_same_assignMatCounts {W Q S O : Type*}
    [Fintype W] [Fintype Q] [Fintype S] [Preorder S]
    [DecidableRel ((· ≤ ·) : S → S → Prop)] [DecidableEq O]
    (hcard : Fintype.card (Q × S) < Fintype.card (W × S))
    (p : Q → S → W → S → ℝ)
    {xLower xUpper xTrue : W × S → ℝ} {originOf : W → O} {o : O → ℝ}
    (hbox : ∀ ws, xLower ws < xTrue ws ∧ xTrue ws < xUpper ws)
    (hgen : ∀ i, originOutbound originOf xTrue i < o i) :
    ∃ xAlt ∈ dodeFeasibleSet xLower xUpper originOf o,
      xAlt ≠ xTrue ∧
      assignMatCounts p xAlt = assignMatCounts p xTrue ∧
      countDiscrepancy (assignMatCounts p xAlt) (assignMatCounts p xTrue) = 0 ∧
      NumericalAnalysis.rootMeanSquareError
        (assignMatCounts p xAlt) (assignMatCounts p xTrue) = 0 ∧
      0 < NumericalAnalysis.rootMeanSquareError xAlt xTrue ∧
      ∀ (ω₂ : ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ),
        dodeObjective 0 ω₂ xSeed cObs (assignMatCounts p) xAlt =
          dodeObjective 0 ω₂ xSeed cObs (assignMatCounts p) xTrue := by
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_nullspace_demand_same_counts hcard p
  obtain ⟨ws₀, hws₀⟩ := Function.ne_iff.mp hv_ne
  have hWS_univ : (Finset.univ : Finset (W × S)).Nonempty := ⟨ws₀, Finset.mem_univ ws₀⟩
  have hW_univ : (Finset.univ : Finset W).Nonempty := ⟨ws₀.1, Finset.mem_univ ws₀.1⟩
  set M : ℝ := ∑ ws : W × S, |v ws|
  have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hws₀)
    (Finset.single_le_sum (fun ws _ ↦ abs_nonneg (v ws)) (Finset.mem_univ ws₀))
  set δBox : ℝ := (Finset.univ : Finset (W × S)).inf' hWS_univ
    (fun ws ↦ min (xTrue ws - xLower ws) (xUpper ws - xTrue ws))
  have hδBox_pos : 0 < δBox := by
    rw [Finset.lt_inf'_iff]
    intro ws _
    exact lt_min (sub_pos.mpr (hbox ws).1) (sub_pos.mpr (hbox ws).2)
  set δGen : ℝ := (Finset.univ : Finset W).inf' hW_univ
    (fun w ↦ o (originOf w) - originOutbound originOf xTrue (originOf w))
  have hδGen_pos : 0 < δGen := by
    rw [Finset.lt_inf'_iff]
    intro w _
    exact sub_pos.mpr (hgen (originOf w))
  set t : ℝ := min δBox δGen / M
  have ht_pos : 0 < t := div_pos (lt_min hδBox_pos hδGen_pos) hM_pos
  have htM_box : t * M ≤ δBox := by
    rw [div_mul_cancel₀ _ hM_pos.ne']
    exact min_le_left _ _
  have htM_gen : t * M ≤ δGen := by
    rw [div_mul_cancel₀ _ hM_pos.ne']
    exact min_le_right _ _
  let xAlt : W × S → ℝ := xTrue + t • v
  have hxAlt_feas : xAlt ∈ dodeFeasibleSet xLower xUpper originOf o := by
    rw [mem_dodeFeasibleSet_iff]
    refine ⟨fun ws ↦ ?_, fun i ↦ ?_⟩
    · have hv_le : |v ws| ≤ M :=
        Finset.single_le_sum (fun ws' _ ↦ abs_nonneg (v ws')) (Finset.mem_univ ws)
      have hδ_le : δBox ≤ min (xTrue ws - xLower ws) (xUpper ws - xTrue ws) :=
        Finset.inf'_le _ (Finset.mem_univ ws)
      have htv : |t * v ws| ≤ min (xTrue ws - xLower ws) (xUpper ws - xTrue ws) := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact (mul_le_mul_of_nonneg_left hv_le ht_pos.le).trans (htM_box.trans hδ_le)
      obtain ⟨hL, hU⟩ := abs_le.mp htv
      have hmin₁ : min (xTrue ws - xLower ws) (xUpper ws - xTrue ws) ≤ xTrue ws - xLower ws :=
        min_le_left _ _
      have hmin₂ : min (xTrue ws - xLower ws) (xUpper ws - xTrue ws) ≤ xUpper ws - xTrue ws :=
        min_le_right _ _
      change xLower ws ≤ xTrue ws + t * v ws ∧ xTrue ws + t * v ws ≤ xUpper ws
      constructor <;> linarith
    · by_cases hi : ∃ w : W, originOf w = i
      · rcases hi with ⟨w₀, rfl⟩
        have hδ_le : δGen ≤ o (originOf w₀) - originOutbound originOf xTrue (originOf w₀) :=
          Finset.inf'_le _ (Finset.mem_univ w₀)
        have hlin : originOutbound originOf xAlt (originOf w₀) =
            originOutbound originOf xTrue (originOf w₀) +
              t * ∑ w : W with originOf w = originOf w₀, ∑ s : S, v (w, s) := by
          simp only [xAlt, originOutbound_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsum_le : (∑ w : W with originOf w = originOf w₀, ∑ s : S, v (w, s)) ≤ M := by
          calc ∑ w : W with originOf w = originOf w₀, ∑ s : S, v (w, s)
              ≤ ∑ w : W with originOf w = originOf w₀, ∑ s : S, |v (w, s)| :=
                Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun s _ ↦ le_abs_self (v (w, s))
            _ ≤ ∑ w : W, ∑ s : S, |v (w, s)| :=
                Finset.sum_le_univ_sum_of_nonneg fun w ↦
                  Finset.sum_nonneg fun s _ ↦ abs_nonneg (v (w, s))
            _ = M := (Fintype.sum_prod_type' (fun w s ↦ |v (w, s)|)).symm
        rw [hlin]
        have htmul :
            t * ∑ w : W with originOf w = originOf w₀, ∑ s : S, v (w, s) ≤ δGen :=
          (mul_le_mul_of_nonneg_left hsum_le ht_pos.le).trans htM_gen
        linarith
      · push Not at hi
        have hempty : Finset.univ.filter (fun w : W ↦ originOf w = i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _
          exact hi w
        have h0_alt : originOutbound originOf xAlt i = 0 := by
          rw [originOutbound_def, hempty, Finset.sum_empty]
        have h0_true : originOutbound originOf xTrue i = 0 := by
          rw [originOutbound_def, hempty, Finset.sum_empty]
        rw [h0_alt, ← h0_true]
        exact (hgen i).le
  have hxAlt_ne : xAlt ≠ xTrue := by
    intro heq
    have hcoord := congrFun heq ws₀
    simp only [xAlt, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    have hmul0 : t * v ws₀ = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with ht0 | hv0
    · exact ht_pos.ne' ht0
    · exact hws₀ hv0
  have hcounts : assignMatCounts p xAlt = assignMatCounts p xTrue := by
    change assignMatCounts p (xTrue + t • v) = assignMatCounts p xTrue
    rw [assignMatCounts_add, assignMatCounts_smul, hv_ker, smul_zero, add_zero]
  have hdisc : countDiscrepancy (assignMatCounts p xAlt) (assignMatCounts p xTrue) = 0 := by
    rw [hcounts, countDiscrepancy_self]
  have hrmse_counts :
      NumericalAnalysis.rootMeanSquareError
        (assignMatCounts p xAlt) (assignMatCounts p xTrue) = 0 := by
    rw [hcounts, NumericalAnalysis.rootMeanSquareError_eq_l2GridNorm_div_sqrt_card,
      sub_self, NumericalAnalysis.l2GridNorm_zero, zero_div]
  have hrmse_pos : 0 < NumericalAnalysis.rootMeanSquareError xAlt xTrue := by
    rw [NumericalAnalysis.rootMeanSquareError_eq_l2GridNorm_div_sqrt_card]
    have hcard_pos : 0 < (Fintype.card (W × S) : ℝ) :=
      Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hcard)
    have hsub_ne : xTrue - xAlt ≠ 0 := sub_ne_zero.mpr hxAlt_ne.symm
    exact div_pos ((NumericalAnalysis.l2GridNorm_pos_iff _).mpr hsub_ne)
      (Real.sqrt_pos.mpr hcard_pos)
  refine ⟨xAlt, hxAlt_feas, hxAlt_ne, hcounts, hdisc, hrmse_counts, hrmse_pos, ?_⟩
  intro ω₂ xSeed cObs
  rw [dodeObjective_zero_first_weight, dodeObjective_zero_first_weight, hcounts]

/-- Exact dimension `192` of the sensor arc-count space `{q // q ∈ gridArcs} × Fin 4` on the
$4 \times 4$ grid benchmark over $4$ time intervals. -/
theorem card_gridCountSpace : Fintype.card ({q // q ∈ gridArcs} × Fin 4) = 192 := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, card_countVars]

/-- Exact dimension `528` of the OD-demand space `{w // w ∈ gridODPairs} × Fin 4` on the
$4 \times 4$ grid benchmark over $4$ time intervals. -/
theorem card_gridDemandSpace : Fintype.card ({w // w ∈ gridODPairs} × Fin 4) = 528 := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, card_demandVars]

/-- Explicit verification of the underdetermination dimension inequality `192 < 528` on the
$4 \times 4$ grid benchmark (`gridArcs` versus `gridODPairs` across `Fin 4` time intervals). -/
theorem card_countVars_lt_card_demandVars :
    Fintype.card ({q // q ∈ gridArcs} × Fin 4) <
      Fintype.card ({w // w ∈ gridODPairs} × Fin 4) := by
  rw [card_gridCountSpace, card_gridDemandSpace]
  decide

/-- The $4 \times 4$ grid network has at least one OD pair (`132 > 0`). -/
instance instNonemptyGridODPairs : Nonempty {w // w ∈ gridODPairs} :=
  Fintype.card_pos_iff.mp (by rw [Fintype.card_coe, card_gridODPairs]; decide)

/-- Concrete instantiation of OD demand non-identifiability on the $4 \times 4$ grid benchmark:
for any positive ground-truth demand `xTrue` on `{w // w ∈ gridODPairs} × Fin 4` strictly below
`demandUpperBound xTrue`, any strictly slack perimeter-origin generation cap `o`, and any causal
assignment matrix `p`, there exists a distinct feasible demand profile `xAlt` inside
`dodeFeasibleSet demandLowerBound (demandUpperBound xTrue) ...` reproducing the exact same `192`
assigned arc counts with `0 < rootMeanSquareError xAlt xTrue`. -/
theorem exists_grid_distinct_feasible_demand_same_assignMatCounts
    (p : {q // q ∈ gridArcs} → Fin 4 → {w // w ∈ gridODPairs} → Fin 4 → ℝ)
    {xTrue : {w // w ∈ gridODPairs} × Fin 4 → ℝ}
    (hx_pos : ∀ ws, 0 < xTrue ws)
    {o : GridNode → ℝ}
    (hgen : ∀ u : GridNode, originOutbound (fun w : {w // w ∈ gridODPairs} ↦ w.1.1) xTrue u < o u) :
    ∃ xAlt ∈ dodeFeasibleSet demandLowerBound (demandUpperBound xTrue)
        (fun w : {w // w ∈ gridODPairs} ↦ w.1.1) o,
      xAlt ≠ xTrue ∧
      assignMatCounts p xAlt = assignMatCounts p xTrue ∧
      0 < NumericalAnalysis.rootMeanSquareError xAlt xTrue := by
  have hbox : ∀ ws : {w // w ∈ gridODPairs} × Fin 4,
      demandLowerBound ws < xTrue ws ∧ xTrue ws < demandUpperBound xTrue ws := by
    intro ws
    refine ⟨?_, ?_⟩
    · rw [demandLowerBound_apply]
      exact hx_pos ws
    · rw [demandUpperBound_apply]
      have hle : xTrue ws ≤ Finset.univ.sup' Finset.univ_nonempty xTrue :=
        Finset.le_sup' xTrue (Finset.mem_univ ws)
      have hpos : 0 < xTrue ws := hx_pos ws
      linarith
  obtain ⟨xAlt, hxAlt_feas, hxAlt_ne, hcounts, _, _, hrmse_pos, _⟩ :=
    exists_distinct_feasible_demand_same_assignMatCounts
      card_countVars_lt_card_demandVars p hbox hgen
  exact ⟨xAlt, hxAlt_feas, hxAlt_ne, hcounts, hrmse_pos⟩

end Underdetermination

end Papers.arxiv_2202_00099.TrafficDODE
