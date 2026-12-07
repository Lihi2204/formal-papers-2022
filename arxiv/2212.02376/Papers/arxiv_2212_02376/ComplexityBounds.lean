module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v4), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.ConvergenceRate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample and Communication Complexity Bounds of DIAMOND (Corollary 1, `arXiv:2212.02376v4`)

Derivation of finite-horizon reachability of an `ε`-stationary point from Theorem 1's averaged
rate bound, explicit polylogarithmic-to-polynomial horizon selection (`Õ(ε^{-3/2})`), and formal
proof of Corollary 1's sample and communication complexity bounds for `arXiv:2212.02376v4`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.exists_epsStationaryPoint_of_avg_le`,
  `Papers.arxiv_2212_02376.diamondReaches`,
  `Papers.arxiv_2212_02376.diamondReaches_of_avg_le`,
  `Papers.arxiv_2212_02376.diamondReaches_of_theorem1`: trajectory reachability of
  `ε`-stationarity from averaged stationarity bounds.
* `Papers.arxiv_2212_02376.polylogHorizon`,
  `Papers.arxiv_2212_02376.corollary1Horizon`,
  `Papers.arxiv_2212_02376.polylogHorizon6`: explicit horizon maps forcing
  `C (log T + 1)^{2j} / T^{2/3} ≤ ε`.
* `Papers.arxiv_2212_02376.corollary1_comm_complexity`,
  `Papers.arxiv_2212_02376.corollary1_sample_complexity`,
  `Papers.arxiv_2212_02376.corollary1_complexity_of_le_one`: formal `Õ(ε^{-3/2})` sample and
  communication complexity bounds (explicit polylogarithmic factors `(log(1/ε) + 1)^6` and
  `(log(1/ε) + 1)^7`).

## Source correspondence

Anchored to compiled `arXiv:2212.02376v4`:

* `Sec3_Preliminary.tex:35-53` (Definitions 1–3) and
  `Sec5_ConvergenceAnalysis.tex:170-172` (Corollary 1): `diamondReaches`,
  `corollary1Horizon`, `corollary1_comm_complexity`, `corollary1_sample_complexity`,
  `corollary1_complexity_of_le_one`.

## Formalization Notes

* `Sec5_ConvergenceAnalysis.tex:170-172` (Corollary 1): states `O(ε^{-3/2})` sample and
  communication complexities, omitting the polylogarithmic `K = Θ(log T)` and harmonic factors
  from Theorem 1; the exact bounds implied by Theorem 1 are `O(ε^{-3/2} (log(1/ε) + 1)^6)`
  communication rounds and `O(ε^{-3/2} (log(1/ε) + 1)^7)` stochastic oracle samples per node
  (`Õ(ε^{-3/2})`).
* `Sec5_ConvergenceAnalysis.tex:92-93,170-172`: `corollary1_comm_complexity`,
  `corollary1_sample_complexity`, and `corollary1_complexity_of_le_one` inherit Assumption 4's
  `K`-independent upper-level variance bound `σ_f` uniformly over `T ≥ 1` (non-vacuous e.g. when
  `C_{f_y} = 0`), while genuinely coupled randomized Neumann estimators (`Sec4_Algorithm.tex:40-46`
  with `C_{f_y}, C_{g_{xy}} > 0`) have `Ω(K)` variance as explicitly addressed on the 3-agent
  witness in `WitnessRate.lean` (`σ_f = 5 + K`).
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set
open scoped InnerProductSpace Matrix Papers.arxiv_2212_02376

namespace Papers.arxiv_2212_02376

section Reachability

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- If the finite-horizon average of `𝔼[stationaryPointMetric]` over `t < T` is at most `ε`,
then at least one iterate `t < T` is an `ε`-stationary point. -/
theorem exists_epsStationaryPoint_of_avg_le [Nonempty ι]
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K] (sched : DiamondSchedule)
    (init : DiamondInit ι E F)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T : ℕ} (hT : 1 ≤ T) {ε : ℝ}
    (havg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, P.stationaryPointMetric
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y)
        ∂algMeasure T π_f π_g K ≤ ε) :
    ∃ t : ℕ, t < T ∧
      P.IsEpsStationaryPoint (algMeasure T π_f π_g K)
        (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)
        (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y) ε := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT
  have hsum_le : ∑ t ∈ Finset.range T,
      ∫ ω, P.stationaryPointMetric
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y)
        ∂algMeasure T π_f π_g K ≤ (T : ℝ) * ε := by
    calc ∑ t ∈ Finset.range T, _
        = (T : ℝ) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, _) := by field_simp [hT0.ne']
      _ ≤ (T : ℝ) * ε := mul_le_mul_of_nonneg_left havg hT0.le
  have hex : ∃ t ∈ Finset.range T,
      ∫ ω, P.stationaryPointMetric
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y)
        ∂algMeasure T π_f π_g K ≤ ε := by
    by_contra! hnot
    have hne : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
    have hlt : ∑ _t ∈ Finset.range T, ε <
        ∑ t ∈ Finset.range T, ∫ ω, P.stationaryPointMetric
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y)
        ∂algMeasure T π_f π_g K :=
      Finset.sum_lt_sum_of_nonempty hne fun t ht ↦ hnot t ht
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    linarith
  rcases hex with ⟨t, ht_mem, ht_le⟩
  have ht_lt : t < T := Finset.mem_range.mp ht_mem
  exact ⟨t, ht_lt, (P.isEpsStationaryPoint_iff _ _ _ _).mpr
    ⟨integrable_stationaryPointMetric net sched init hup hlo hμL horacle hsf hsg ht_lt.le,
      ht_le⟩⟩

/-- Horizon-`T` reachability predicate stating that the Theorem 1 `DIAMOND` trajectory visits at
least one `ε`-stationary iterate `t < T`. -/
def diamondReaches
    (P : DecentralizedBilevelProblem ι E F) (net : ConsensusNetwork ι)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (pm : BilevelParams) (init : DiamondInit ι E F) (T : ℕ) (ε : ℝ) : Prop :=
  ∃ t : ℕ, t < T ∧
    P.IsEpsStationaryPoint (algMeasure T π_f π_g (theoremK pm T))
      (fun ω ↦ (theorem1Iter net fStoch gStoch pm init T ω t).x)
      (fun ω ↦ (theorem1Iter net fStoch gStoch pm init T ω t).y) ε

theorem diamondReaches_def
    (P : DecentralizedBilevelProblem ι E F) (net : ConsensusNetwork ι)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (pm : BilevelParams) (init : DiamondInit ι E F) (T : ℕ) (ε : ℝ) :
    diamondReaches P net π_f π_g fStoch gStoch pm init T ε ↔
      ∃ t : ℕ, t < T ∧
        P.IsEpsStationaryPoint (algMeasure T π_f π_g (theoremK pm T))
          (fun ω ↦ (theorem1Iter net fStoch gStoch pm init T ω t).x)
          (fun ω ↦ (theorem1Iter net fStoch gStoch pm init T ω t).y) ε :=
  by rfl

/-- Reachability `diamondReaches ... T ε` from a horizon-`T` averaged `stationaryPointMetric`
bound. -/
theorem diamondReaches_of_avg_le [Nonempty ι]
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    {T : ℕ} (hT : 1 ≤ T)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    {ε : ℝ}
    (havg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, P.stationaryPointMetric ((theorem1Iter net fStoch gStoch pm init T ω t).x)
          ((theorem1Iter net fStoch gStoch pm init T ω t).y)
        ∂algMeasure T π_f π_g (theoremK pm T) ≤ ε) :
    diamondReaches P net π_f π_g fStoch gStoch pm init T ε := by
  rw [diamondReaches_def]
  simp only [theorem1Iter_def] at havg ⊢
  exact exists_epsStationaryPoint_of_avg_le net _ init hup hlo hμL horacle hsf hsg hT havg

/-- Reachability `diamondReaches ... T ε` whenever the Theorem 1 bound is at most `ε`. -/
theorem diamondReaches_of_theorem1 [Nonempty ι]
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    {T : ℕ} (hT : 1 ≤ T)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) (hlam : net.lam < 1) {ε : ℝ}
    (hrate : theorem1TotalCoeff P net pm init l_star *
      (Real.log (T : ℝ) + 1) ^ 4 / (T : ℝ) ^ (2 / 3 : ℝ) ≤ ε) :
    diamondReaches P net π_f π_g fStoch gStoch pm init T ε :=
  diamondReaches_of_avg_le net init hup hlo hμL horacle hsf hT hsg
    ((theorem1_stationaryPointMetric net init l_star hup hlo hμL hLf horacle hsf hT hsg
      hlow hlam).trans hrate)

end Reachability

section PolylogHorizons

/-- General polylogarithmic horizon `⌈2^{3 m₃} u (log u + 1)^{3 j}⌉` with
`u = max 1 (C / ε)^{3/2}`. -/
noncomputable def polylogHorizon (m3 j : ℕ) (C ε : ℝ) : ℕ :=
  let u := max 1 (C / ε) ^ (3 / 2 : ℝ)
  Nat.ceil ((2 : ℝ) ^ (3 * m3) * u * (Real.log u + 1) ^ (3 * j))

theorem polylogHorizon_def (m3 j : ℕ) (C ε : ℝ) :
    polylogHorizon m3 j C ε =
      let u := max 1 (C / ε) ^ (3 / 2 : ℝ)
      Nat.ceil ((2 : ℝ) ^ (3 * m3) * u * (Real.log u + 1) ^ (3 * j)) := by
  rfl

theorem polylogHorizon_ge_one (m3 j : ℕ) (C ε : ℝ) : 1 ≤ polylogHorizon m3 j C ε := by
  rw [polylogHorizon_def]
  dsimp only
  set u := max 1 (C / ε) ^ (3 / 2 : ℝ)
  have hu1 : 1 ≤ u := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  have hlog : 1 ≤ Real.log u + 1 := by linarith [Real.log_nonneg hu1]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * m3) := one_le_pow₀ (by norm_num)
  have hlpow : (1 : ℝ) ≤ (Real.log u + 1) ^ (3 * j) := one_le_pow₀ hlog
  have hX : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * m3) * u * (Real.log u + 1) ^ (3 * j) := by
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (3 * m3) * u * (Real.log u + 1) ^ (3 * j) := by gcongr
  exact Nat.one_le_ceil_iff.mpr (by linarith)

theorem polylogHorizon_le (m3 j : ℕ) (C ε : ℝ) :
    let u := max 1 (C / ε) ^ (3 / 2 : ℝ)
    (polylogHorizon m3 j C ε : ℝ) ≤
      (2 : ℝ) ^ (3 * m3 + 1) * u * (Real.log u + 1) ^ (3 * j) := by
  rw [polylogHorizon_def]
  dsimp only
  set u := max 1 (C / ε) ^ (3 / 2 : ℝ)
  have hu1 : 1 ≤ u := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  have hlog : 1 ≤ Real.log u + 1 := by linarith [Real.log_nonneg hu1]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * m3) := one_le_pow₀ (by norm_num)
  have hlpow : (1 : ℝ) ≤ (Real.log u + 1) ^ (3 * j) := one_le_pow₀ hlog
  set X : ℝ := (2 : ℝ) ^ (3 * m3) * u * (Real.log u + 1) ^ (3 * j)
  have hX1 : 1 ≤ X := by
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (3 * m3) * u * (Real.log u + 1) ^ (3 * j) := by gcongr
  have hceil : (Nat.ceil X : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hpow1 : (2 : ℝ) ^ (3 * m3 + 1) = 2 * (2 : ℝ) ^ (3 * m3) := by ring
  calc (Nat.ceil X : ℝ) ≤ X + 1 := hceil.le
    _ ≤ X + X := by linarith
    _ = 2 * X := by ring
    _ = (2 : ℝ) ^ (3 * m3 + 1) * u * (Real.log u + 1) ^ (3 * j) := by rw [hpow1]; dsimp [X]; ring

theorem log_polylogHorizon_add_one_le {m3 j : ℕ} (hj : j ≤ m3) (C ε : ℝ) :
    let u := max 1 (C / ε) ^ (3 / 2 : ℝ)
    Real.log (polylogHorizon m3 j C ε : ℝ) + 1 ≤
      ((3 * m3 + 2 : ℕ) : ℝ) * (Real.log u + 1) := by
  dsimp only
  set u := max 1 (C / ε) ^ (3 / 2 : ℝ)
  have hu1 : 1 ≤ u := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hlog_u : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlog1 : 1 ≤ Real.log u + 1 := by linarith
  have hT1 : (1 : ℝ) ≤ polylogHorizon m3 j C ε := by
    exact_mod_cast polylogHorizon_ge_one m3 j C ε
  have hT0 : (0 : ℝ) < polylogHorizon m3 j C ε := by linarith
  have hT_le := polylogHorizon_le m3 j C ε
  dsimp only [u] at hT_le
  have hlog_T : Real.log (polylogHorizon m3 j C ε : ℝ) ≤
      Real.log ((2 : ℝ) ^ (3 * m3 + 1) * u * (Real.log u + 1) ^ (3 * j)) :=
    Real.log_le_log hT0 hT_le
  have hlog_exp : Real.log ((2 : ℝ) ^ (3 * m3 + 1) * u * (Real.log u + 1) ^ (3 * j)) =
      ((3 * m3 + 1 : ℕ) : ℝ) * Real.log 2 + Real.log u +
        ((3 * j : ℕ) : ℝ) * Real.log (Real.log u + 1) := by
    have h2 : (2 : ℝ) ^ (3 * m3 + 1) ≠ 0 := by positivity
    have h3 : (Real.log u + 1) ^ (3 * j) ≠ 0 := by positivity
    rw [Real.log_mul (mul_ne_zero h2 hu0.ne') h3, Real.log_mul h2 hu0.ne',
      Real.log_pow, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hloglog : Real.log (Real.log u + 1) ≤ Real.log u := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log u + 1)
    linarith
  have hj_le : (3 * j + 1 : ℝ) ≤ (3 * m3 + 2 : ℝ) := by
    have : (j : ℝ) ≤ m3 := by exact_mod_cast hj
    linarith
  have hbound : ((3 * m3 + 1 : ℕ) : ℝ) * Real.log 2 + Real.log u +
      ((3 * j : ℕ) : ℝ) * Real.log (Real.log u + 1) + 1 ≤
      ((3 * m3 + 2 : ℕ) : ℝ) * (Real.log u + 1) := by
    push_cast
    calc ((3 * (m3 : ℝ) + 1) * Real.log 2 + Real.log u +
            (3 * (j : ℝ)) * Real.log (Real.log u + 1) + 1)
        ≤ (3 * (m3 : ℝ) + 1) * 1 + Real.log u + (3 * (j : ℝ)) * Real.log u + 1 := by
          gcongr
      _ = (3 * (m3 : ℝ) + 2) + (3 * (j : ℝ) + 1) * Real.log u := by ring
      _ ≤ (3 * (m3 : ℝ) + 2) + (3 * (m3 : ℝ) + 2) * Real.log u := by gcongr
      _ = (3 * (m3 : ℝ) + 2) * (Real.log u + 1) := by ring
  linarith

theorem polylogHorizon_rpow_spec {m3 j : ℕ} (hj : j ≤ m3)
    (hconst : ((3 * m3 + 2 : ℕ) : ℝ) ^ (2 * j) ≤ (4 : ℝ) ^ m3)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    C * (Real.log (polylogHorizon m3 j C ε : ℝ) + 1) ^ (2 * j) /
        (polylogHorizon m3 j C ε : ℝ) ^ (2 / 3 : ℝ) ≤ ε := by
  set u := max 1 (C / ε) ^ (3 / 2 : ℝ)
  have hu1 : 1 ≤ u := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hlog1 : 1 ≤ Real.log u + 1 := by linarith [Real.log_nonneg hu1]
  have hT_ge : (2 : ℝ) ^ (3 * m3) * u * (Real.log u + 1) ^ (3 * j) ≤
      (polylogHorizon m3 j C ε : ℝ) := by
    rw [polylogHorizon_def]
    exact Nat.le_ceil _
  have hT_pos : (0 : ℝ) < polylogHorizon m3 j C ε := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (polylogHorizon_ge_one m3 j C ε)
  have hm_rpow : ((2 : ℝ) ^ (3 * m3)) ^ (2 / 3 : ℝ) = (4 : ℝ) ^ m3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : ((3 * m3 : ℕ) : ℝ) * (2 / 3 : ℝ) = (2 * m3 : ℕ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    calc (2 : ℝ) ^ (2 * m3) = ((2 : ℝ) ^ 2) ^ m3 := by rw [pow_mul]
      _ = (4 : ℝ) ^ m3 := by norm_num
  have hu_rpow : u ^ (2 / 3 : ℝ) = max 1 (C / ε) := by
    dsimp [u]
    rw [← Real.rpow_mul (le_trans zero_le_one (le_max_left _ _))]
    norm_num
  have hl_rpow : ((Real.log u + 1) ^ (3 * j)) ^ (2 / 3 : ℝ) = (Real.log u + 1) ^ (2 * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have hexp : ((3 * j : ℕ) : ℝ) * (2 / 3 : ℝ) = (2 * j : ℕ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hden_ge : (4 : ℝ) ^ m3 * max 1 (C / ε) * (Real.log u + 1) ^ (2 * j) ≤
      (polylogHorizon m3 j C ε : ℝ) ^ (2 / 3 : ℝ) := by
    have hX : 0 ≤ (2 : ℝ) ^ (3 * m3) * u * (Real.log u + 1) ^ (3 * j) := by positivity
    have hr := Real.rpow_le_rpow hX hT_ge (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hu0.le, hm_rpow, hu_rpow, hl_rpow] at hr
    exact hr
  have hnum_le : (Real.log (polylogHorizon m3 j C ε : ℝ) + 1) ^ (2 * j) ≤
      (4 : ℝ) ^ m3 * (Real.log u + 1) ^ (2 * j) := by
    have h1 := log_polylogHorizon_add_one_le hj C ε
    dsimp only [u] at h1
    have hlog_T_nn : 0 ≤ Real.log (polylogHorizon m3 j C ε : ℝ) + 1 := by
      have hT1 : (1 : ℝ) ≤ polylogHorizon m3 j C ε := by
        exact_mod_cast polylogHorizon_ge_one m3 j C ε
      linarith [Real.log_nonneg hT1]
    calc (Real.log (polylogHorizon m3 j C ε : ℝ) + 1) ^ (2 * j)
        ≤ (((3 * m3 + 2 : ℕ) : ℝ) * (Real.log u + 1)) ^ (2 * j) :=
          pow_le_pow_left₀ hlog_T_nn h1 (2 * j)
      _ = ((3 * m3 + 2 : ℕ) : ℝ) ^ (2 * j) * (Real.log u + 1) ^ (2 * j) := by rw [mul_pow]
      _ ≤ (4 : ℝ) ^ m3 * (Real.log u + 1) ^ (2 * j) := by gcongr
  have hden_pos : 0 < (4 : ℝ) ^ m3 * max 1 (C / ε) * (Real.log u + 1) ^ (2 * j) := by
    have hmax_pos : 0 < max 1 (C / ε) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hcancel : C * ((4 : ℝ) ^ m3 * (Real.log u + 1) ^ (2 * j)) /
      ((4 : ℝ) ^ m3 * max 1 (C / ε) * (Real.log u + 1) ^ (2 * j)) = C / max 1 (C / ε) := by
    have h4 : (4 : ℝ) ^ m3 ≠ 0 := by positivity
    have hl : (Real.log u + 1) ^ (2 * j) ≠ 0 := by positivity
    have hm : max 1 (C / ε) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    field_simp [h4, hl, hm]
  have hdiv_eps : C / max 1 (C / ε) ≤ ε := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    have hce : C / ε ≤ max 1 (C / ε) := le_max_right _ _
    have hcle := (div_le_iff₀ hε).mp hce
    linarith
  calc C * (Real.log (polylogHorizon m3 j C ε : ℝ) + 1) ^ (2 * j) /
        (polylogHorizon m3 j C ε : ℝ) ^ (2 / 3 : ℝ)
      ≤ C * ((4 : ℝ) ^ m3 * (Real.log u + 1) ^ (2 * j)) /
          ((4 : ℝ) ^ m3 * max 1 (C / ε) * (Real.log u + 1) ^ (2 * j)) :=
        div_le_div₀ (by positivity) (by gcongr) hden_pos hden_ge
    _ = C / max 1 (C / ε) := hcancel
    _ ≤ ε := hdiv_eps

/-- Explicit horizon `T(C, ε) = ⌈2^{39} u (log u + 1)^6⌉` for Corollary 1 (`(log T + 1)^4`). -/
noncomputable def corollary1Horizon (C ε : ℝ) : ℕ :=
  polylogHorizon 13 2 C ε

theorem corollary1Horizon_def (C ε : ℝ) :
    corollary1Horizon C ε = polylogHorizon 13 2 C ε := by rfl

theorem corollary1Horizon_ge_one (C ε : ℝ) : 1 ≤ corollary1Horizon C ε :=
  polylogHorizon_ge_one 13 2 C ε

theorem corollary1Horizon_le (C ε : ℝ) :
    let u := max 1 (C / ε) ^ (3 / 2 : ℝ)
    (corollary1Horizon C ε : ℝ) ≤ (2 : ℝ) ^ 40 * u * (Real.log u + 1) ^ 6 := by
  simpa [corollary1Horizon_def] using polylogHorizon_le 13 2 C ε

theorem corollary1Horizon_spec {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    C * (Real.log (corollary1Horizon C ε : ℝ) + 1) ^ 4 /
        (corollary1Horizon C ε : ℝ) ^ (2 / 3 : ℝ) ≤ ε := by
  simpa [corollary1Horizon_def] using
    polylogHorizon_rpow_spec (m3 := 13) (j := 2) (by decide) (by norm_num) hC hε

/-- Explicit horizon `T(C, ε) = ⌈2^{57} u (log u + 1)^9⌉` absorbing `(log T + 1)^6 / T^{2/3}`
for stochastic variance scaling `σ_f = Θ(log T)` in the 3-agent witness. -/
noncomputable def polylogHorizon6 (C ε : ℝ) : ℕ :=
  polylogHorizon 19 3 C ε

theorem polylogHorizon6_def (C ε : ℝ) :
    polylogHorizon6 C ε = polylogHorizon 19 3 C ε := by rfl

theorem polylogHorizon6_ge_one (C ε : ℝ) : 1 ≤ polylogHorizon6 C ε :=
  polylogHorizon_ge_one 19 3 C ε

theorem polylogHorizon6_le (C ε : ℝ) :
    let u := max 1 (C / ε) ^ (3 / 2 : ℝ)
    (polylogHorizon6 C ε : ℝ) ≤ (2 : ℝ) ^ 58 * u * (Real.log u + 1) ^ 9 := by
  simpa [polylogHorizon6_def] using polylogHorizon_le 19 3 C ε

theorem polylogHorizon6_spec {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    C * (Real.log (polylogHorizon6 C ε : ℝ) + 1) ^ 6 /
        (polylogHorizon6 C ε : ℝ) ^ (2 / 3 : ℝ) ≤ ε := by
  simpa [polylogHorizon6_def] using
    polylogHorizon_rpow_spec (m3 := 19) (j := 3) (by decide) (by norm_num) hC hε

/-- Separates `max 1 (C / ε)^{3/2}` and `log(max 1 (C / ε)^{3/2}) + 1` into `C`-only and
`max 1 (1 / ε)` factors for `0 ≤ C` and `0 < ε`. -/
theorem max_div_rpow_and_log_le {C ε : ℝ} (hε : 0 < ε) :
    max 1 (C / ε) ^ (3 / 2 : ℝ) ≤
        max 1 C ^ (3 / 2 : ℝ) * max 1 (1 / ε) ^ (3 / 2 : ℝ) ∧
      Real.log (max 1 (C / ε) ^ (3 / 2 : ℝ)) + 1 ≤
        ((3 / 2 : ℝ) * Real.log (max 1 C) + 3 / 2) * (Real.log (max 1 (1 / ε)) + 1) := by
  have h1C : 1 ≤ max 1 C := le_max_left _ _
  have h1e : 1 ≤ max 1 (1 / ε) := le_max_left _ _
  have h1Ce : 1 ≤ max 1 (C / ε) := le_max_left _ _
  have hmax_le : max 1 (C / ε) ≤ max 1 C * max 1 (1 / ε) := by
    refine max_le (one_le_mul_of_one_le_of_one_le h1C h1e) ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity)
  refine ⟨?_, ?_⟩
  · calc max 1 (C / ε) ^ (3 / 2 : ℝ)
        ≤ (max 1 C * max 1 (1 / ε)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hmax_le (by norm_num)
      _ = max 1 C ^ (3 / 2 : ℝ) * max 1 (1 / ε) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by linarith) (by linarith)
  · have hlog_le : Real.log (max 1 (C / ε)) ≤
        Real.log (max 1 C) + Real.log (max 1 (1 / ε)) := by
      have h1 := Real.log_le_log (by linarith) hmax_le
      rwa [Real.log_mul (by linarith) (by linarith)] at h1
    have ha : 0 ≤ Real.log (max 1 C) := Real.log_nonneg h1C
    have hb : 0 ≤ Real.log (max 1 (1 / ε)) := Real.log_nonneg h1e
    rw [Real.log_rpow (by linarith)]
    nlinarith [mul_nonneg ha hb]

end PolylogHorizons

section Corollary1

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- Explicit horizon-based upper bound on `commComplexity` for `DIAMOND`. -/
theorem corollary1_comm_complexity_explicit
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : ∀ T : ℕ, 1 ≤ T → StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) (hlam : net.lam < 1)
    {ε : ℝ} (hε : 0 < ε) :
    let C := theorem1TotalCoeff P net pm init l_star
    let u := max 1 (C / ε) ^ (3 / 2 : ℝ)
    (∃ T : ℕ, 1 ≤ T ∧ diamondReaches P net π_f π_g fStoch gStoch pm init T ε) ∧
      (commComplexity diamondCommRounds
          (diamondReaches P net π_f π_g fStoch gStoch pm init) ε : ℝ) ≤
        (2 : ℝ) ^ 40 * u * (Real.log u + 1) ^ 6 := by
  dsimp only
  set C := theorem1TotalCoeff P net pm init l_star
  set T₀ := corollary1Horizon C ε
  have hC : 0 ≤ C := theorem1TotalCoeff_nonneg net hup hlo hμL hLf hlam init hlow
  have hT₀ : 1 ≤ T₀ := corollary1Horizon_ge_one C ε
  have hreach : diamondReaches P net π_f π_g fStoch gStoch pm init T₀ ε :=
    diamondReaches_of_theorem1 net init l_star hup hlo hμL hLf horacle hsf hT₀ (hsg T₀ hT₀)
      hlow hlam (corollary1Horizon_spec hC hε)
  have hmem : diamondCommRounds T₀ ∈
      { r : ℕ | ∃ T : ℕ, 1 ≤ T ∧ diamondReaches P net π_f π_g fStoch gStoch pm init T ε ∧
        diamondCommRounds T = r } :=
    ⟨T₀, hT₀, hreach, rfl⟩
  have hsInf : commComplexity diamondCommRounds
      (diamondReaches P net π_f π_g fStoch gStoch pm init) ε ≤ T₀ := by
    rw [commComplexity_def]
    simpa [diamondCommRounds_apply] using Nat.sInf_le hmem
  exact ⟨⟨T₀, hT₀, hreach⟩, (by exact_mod_cast hsInf : (commComplexity _ _ ε : ℝ) ≤ T₀).trans
    (corollary1Horizon_le C ε)⟩

/-- Explicit horizon-based upper bound on `sampleComplexity` for `DIAMOND`. -/
theorem corollary1_sample_complexity_explicit
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : ∀ T : ℕ, 1 ≤ T → StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) (hlam : net.lam < 1)
    {ε : ℝ} (hε : 0 < ε) :
    let C := theorem1TotalCoeff P net pm init l_star
    let u := max 1 (C / ε) ^ (3 / 2 : ℝ)
    (∃ T : ℕ, 1 ≤ T ∧ diamondReaches P net π_f π_g fStoch gStoch pm init T ε) ∧
      (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK pm T) T)
          (diamondReaches P net π_f π_g fStoch gStoch pm init) ε : ℝ) ≤
        (2 : ℝ) ^ 40 * (41 * pm.kLogFactor + 3) * u * (Real.log u + 1) ^ 7 := by
  dsimp only
  set C := theorem1TotalCoeff P net pm init l_star
  set T₀ := corollary1Horizon C ε
  set u := max 1 (C / ε) ^ (3 / 2 : ℝ)
  have hC : 0 ≤ C := theorem1TotalCoeff_nonneg net hup hlo hμL hLf hlam init hlow
  have hT₀ : 1 ≤ T₀ := corollary1Horizon_ge_one C ε
  have hreach : diamondReaches P net π_f π_g fStoch gStoch pm init T₀ ε :=
    diamondReaches_of_theorem1 net init l_star hup hlo hμL hLf horacle hsf hT₀ (hsg T₀ hT₀)
      hlow hlam (corollary1Horizon_spec hC hε)
  have hmem : diamondSamplesPerNode (theoremK pm T₀) T₀ ∈
      { c : ℕ | ∃ T : ℕ, 1 ≤ T ∧ diamondReaches P net π_f π_g fStoch gStoch pm init T ε ∧
        diamondSamplesPerNode (theoremK pm T) T = c } :=
    ⟨T₀, hT₀, hreach, rfl⟩
  have hsInf : sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK pm T) T)
      (diamondReaches P net π_f π_g fStoch gStoch pm init) ε ≤
      (theoremK pm T₀ + 3) * T₀ := by
    rw [sampleComplexity_def]
    simpa [diamondSamplesPerNode_apply] using Nat.sInf_le hmem
  have hu1 : 1 ≤ u := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  have hlog_u : 1 ≤ Real.log u + 1 := by linarith [Real.log_nonneg hu1]
  have hcK : 0 ≤ pm.kLogFactor := (pm.kLogFactor_pos hlo.μ_g_pos hlo.L_g_nonneg).le
  have hlog_T : Real.log (T₀ : ℝ) + 1 ≤ 41 * (Real.log u + 1) := by
    have h := log_polylogHorizon_add_one_le (m3 := 13) (j := 2) (by decide) C ε
    norm_num at h
    exact h
  have hK_le : (theoremK pm T₀ : ℝ) + 3 ≤ (41 * pm.kLogFactor + 3) * (Real.log u + 1) := by
    have hk := theoremK_le pm hlo.μ_g_pos hlo.L_g_nonneg hlo.C_gxy_pos hup.C_fy_nonneg hT₀
    calc (theoremK pm T₀ : ℝ) + 3
        ≤ pm.kLogFactor * (Real.log (T₀ : ℝ) + 1) + 3 := by linarith
      _ ≤ pm.kLogFactor * (41 * (Real.log u + 1)) + 3 * (Real.log u + 1) := by gcongr; linarith
      _ = (41 * pm.kLogFactor + 3) * (Real.log u + 1) := by ring
  have hT₀_le : (T₀ : ℝ) ≤ (2 : ℝ) ^ 40 * u * (Real.log u + 1) ^ 6 :=
    corollary1Horizon_le C ε
  have hsInfR : (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK pm T) T)
      (diamondReaches P net π_f π_g fStoch gStoch pm init) ε : ℝ) ≤
      ((theoremK pm T₀ : ℝ) + 3) * (T₀ : ℝ) := by
    exact_mod_cast hsInf
  refine ⟨⟨T₀, hT₀, hreach⟩, ?_⟩
  calc (sampleComplexity _ _ ε : ℝ)
      ≤ ((theoremK pm T₀ : ℝ) + 3) * (T₀ : ℝ) := hsInfR
    _ ≤ ((41 * pm.kLogFactor + 3) * (Real.log u + 1)) *
          ((2 : ℝ) ^ 40 * u * (Real.log u + 1) ^ 6) :=
        mul_le_mul hK_le hT₀_le (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ 40 * (41 * pm.kLogFactor + 3) * u * (Real.log u + 1) ^ 7 := by ring

/-- **Corollary 1 (Communication Complexity, `Sec5_ConvergenceAnalysis.tex:170-172`)**:
`DIAMOND` attains an `ε`-stationary point in `Õ(ε^{-3/2})` (`O(ε^{-3/2} (log(1/ε) + 1)^6)`)
communication rounds. -/
theorem corollary1_comm_complexity
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : ∀ T : ℕ, 1 ≤ T → StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) (hlam : net.lam < 1) :
    ∃ C_comm : ℝ, 0 < C_comm ∧ ∀ {ε : ℝ}, 0 < ε →
      (∃ T : ℕ, 1 ≤ T ∧ diamondReaches P net π_f π_g fStoch gStoch pm init T ε) ∧
        (commComplexity diamondCommRounds
            (diamondReaches P net π_f π_g fStoch gStoch pm init) ε : ℝ) ≤
          C_comm * max 1 (1 / ε) ^ (3 / 2 : ℝ) * (Real.log (max 1 (1 / ε)) + 1) ^ 6 := by
  set C := theorem1TotalCoeff P net pm init l_star
  set A : ℝ := (3 / 2 : ℝ) * Real.log (max 1 C) + 3 / 2
  have hA : 0 < A := by
    dsimp only [A]
    have hlog := Real.log_nonneg (le_max_left (1 : ℝ) C)
    linarith
  refine ⟨(2 : ℝ) ^ 40 * max 1 C ^ (3 / 2 : ℝ) * A ^ 6, by positivity, fun {ε} hε ↦ ?_⟩
  obtain ⟨hex, hcomm⟩ := corollary1_comm_complexity_explicit net init l_star hup hlo hμL hLf
    horacle hsf hsg hlow hlam hε
  obtain ⟨hu_le, hlog_le⟩ := max_div_rpow_and_log_le hε
  have h1u : 0 ≤ Real.log (max 1 (C / ε) ^ (3 / 2 : ℝ)) + 1 := by
    linarith [Real.log_nonneg (Real.one_le_rpow (le_max_left (1 : ℝ) (C / ε))
      (by norm_num : (0 : ℝ) ≤ 3 / 2))]
  have h1e : 0 ≤ Real.log (max 1 (1 / ε)) + 1 := by
    linarith [Real.log_nonneg (le_max_left 1 (1 / ε))]
  refine ⟨hex, ?_⟩
  calc (commComplexity diamondCommRounds
          (diamondReaches P net π_f π_g fStoch gStoch pm init) ε : ℝ)
      ≤ (2 : ℝ) ^ 40 * max 1 (C / ε) ^ (3 / 2 : ℝ) *
          (Real.log (max 1 (C / ε) ^ (3 / 2 : ℝ)) + 1) ^ 6 := hcomm
    _ ≤ (2 : ℝ) ^ 40 * (max 1 C ^ (3 / 2 : ℝ) * max 1 (1 / ε) ^ (3 / 2 : ℝ)) *
          (A * (Real.log (max 1 (1 / ε)) + 1)) ^ 6 := by
        gcongr
    _ = ((2 : ℝ) ^ 40 * max 1 C ^ (3 / 2 : ℝ) * A ^ 6) *
          max 1 (1 / ε) ^ (3 / 2 : ℝ) * (Real.log (max 1 (1 / ε)) + 1) ^ 6 := by ring

/-- **Corollary 1 (Sample Complexity, `Sec5_ConvergenceAnalysis.tex:170-172`)**:
`DIAMOND` attains an `ε`-stationary point in `Õ(ε^{-3/2})` (`O(ε^{-3/2} (log(1/ε) + 1)^7)`)
stochastic oracle calls per node. -/
theorem corollary1_sample_complexity
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : ∀ T : ℕ, 1 ≤ T → StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) (hlam : net.lam < 1) :
    ∃ C_samp : ℝ, 0 < C_samp ∧ ∀ {ε : ℝ}, 0 < ε →
      (∃ T : ℕ, 1 ≤ T ∧ diamondReaches P net π_f π_g fStoch gStoch pm init T ε) ∧
        (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK pm T) T)
            (diamondReaches P net π_f π_g fStoch gStoch pm init) ε : ℝ) ≤
          C_samp * max 1 (1 / ε) ^ (3 / 2 : ℝ) * (Real.log (max 1 (1 / ε)) + 1) ^ 7 := by
  set C := theorem1TotalCoeff P net pm init l_star
  set A : ℝ := (3 / 2 : ℝ) * Real.log (max 1 C) + 3 / 2
  have hA : 0 < A := by
    dsimp only [A]
    have hlog := Real.log_nonneg (le_max_left (1 : ℝ) C)
    linarith
  have hcK := (pm.kLogFactor_pos hlo.μ_g_pos hlo.L_g_nonneg).le
  refine ⟨(2 : ℝ) ^ 40 * (41 * pm.kLogFactor + 3) * max 1 C ^ (3 / 2 : ℝ) * A ^ 7,
    by positivity, fun {ε} hε ↦ ?_⟩
  obtain ⟨hex, hsamp⟩ := corollary1_sample_complexity_explicit net init l_star hup hlo hμL hLf
    horacle hsf hsg hlow hlam hε
  obtain ⟨hu_le, hlog_le⟩ := max_div_rpow_and_log_le hε
  have h1u : 0 ≤ Real.log (max 1 (C / ε) ^ (3 / 2 : ℝ)) + 1 := by
    linarith [Real.log_nonneg (Real.one_le_rpow (le_max_left (1 : ℝ) (C / ε))
      (by norm_num : (0 : ℝ) ≤ 3 / 2))]
  have h1e : 0 ≤ Real.log (max 1 (1 / ε)) + 1 := by
    linarith [Real.log_nonneg (le_max_left 1 (1 / ε))]
  refine ⟨hex, ?_⟩
  calc (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK pm T) T)
          (diamondReaches P net π_f π_g fStoch gStoch pm init) ε : ℝ)
      ≤ (2 : ℝ) ^ 40 * (41 * pm.kLogFactor + 3) * max 1 (C / ε) ^ (3 / 2 : ℝ) *
          (Real.log (max 1 (C / ε) ^ (3 / 2 : ℝ)) + 1) ^ 7 := hsamp
    _ ≤ (2 : ℝ) ^ 40 * (41 * pm.kLogFactor + 3) *
          (max 1 C ^ (3 / 2 : ℝ) * max 1 (1 / ε) ^ (3 / 2 : ℝ)) *
          (A * (Real.log (max 1 (1 / ε)) + 1)) ^ 7 := by
        gcongr
    _ = ((2 : ℝ) ^ 40 * (41 * pm.kLogFactor + 3) * max 1 C ^ (3 / 2 : ℝ) * A ^ 7) *
          max 1 (1 / ε) ^ (3 / 2 : ℝ) * (Real.log (max 1 (1 / ε)) + 1) ^ 7 := by ring

/-- Specialized `Õ(ε^{-3/2})` complexity bounds for all target accuracies `0 < ε ≤ 1`. -/
theorem corollary1_complexity_of_le_one
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} (init : DiamondInit ι E F) (l_star : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : ∀ T : ℕ, 1 ≤ T → StochasticGradAssumption P π_f π_g fStoch gStoch pm (theoremK pm T))
    (hlow : ∀ x : E, l_star ≤ P.globalUpperObj x) (hlam : net.lam < 1) :
    ∃ C_comm > 0, ∃ C_samp > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (∃ T : ℕ, 1 ≤ T ∧ diamondReaches P net π_f π_g fStoch gStoch pm init T ε) ∧
        (commComplexity diamondCommRounds
            (diamondReaches P net π_f π_g fStoch gStoch pm init) ε : ℝ) ≤
          C_comm * ε ^ (-(3 / 2 : ℝ)) * (Real.log (1 / ε) + 1) ^ 6 ∧
        (sampleComplexity (fun T ↦ diamondSamplesPerNode (theoremK pm T) T)
            (diamondReaches P net π_f π_g fStoch gStoch pm init) ε : ℝ) ≤
          C_samp * ε ^ (-(3 / 2 : ℝ)) * (Real.log (1 / ε) + 1) ^ 7 := by
  obtain ⟨C_comm, hCc, hcomm⟩ := corollary1_comm_complexity net init l_star hup hlo hμL hLf
    horacle hsf hsg hlow hlam
  obtain ⟨C_samp, hCs, hsamp⟩ := corollary1_sample_complexity net init l_star hup hlo hμL hLf
    horacle hsf hsg hlow hlam
  refine ⟨C_comm, hCc, C_samp, hCs, fun {ε} hε hε1 ↦ ?_⟩
  have h1e : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
  have hmax : max 1 (1 / ε) = 1 / ε := max_eq_right h1e
  have hrpow : (1 / ε) ^ (3 / 2 : ℝ) = ε ^ (-(3 / 2 : ℝ)) := by
    rw [one_div, Real.rpow_neg hε.le, Real.inv_rpow hε.le]
  obtain ⟨hex, hcommε⟩ := hcomm hε
  obtain ⟨_, hsampε⟩ := hsamp hε
  refine ⟨hex, ?_, ?_⟩
  · simpa only [hmax, hrpow] using hcommε
  · simpa only [hmax, hrpow] using hsampε

end Corollary1

end Papers.arxiv_2212_02376
