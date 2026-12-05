module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2207_12382.LowerBoundPortfolio

import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Infinite-Horizon Beta Processes and Universal-Portfolio Confidence Sequence Instantiations

This module constructs the canonical infinite-horizon independent identically distributed
`Beta(α, β)` stochastic process on `ℕ → ℝ` and instantiates the continuous two-horse race
blueprint, discrete-horse-race reduction, exact universal-portfolio (`π`-mixture), lower-bound
universal-portfolio (`LBUP`), and hybrid `UP`–`LBUP` confidence sequences on general `Beta(α, β)`
observations as well as the benchmark `Beta(1, 3)` and `Beta(10, 30)` regimes under standard Lean
axioms:

- **Infinite-horizon i.i.d. `Beta(α, β)` process (`0 < α`, `0 < β`)**: product measure
  `betaIIDMeasure`, `[0, 1]`-clamped coordinate process `betaIIDProcess`, almost-everywhere
  agreement with coordinate evaluation and `(0, 1)`-support (`ae_betaIIDProcess_eq_eval`,
  `ae_betaIIDProcess_mem_Ioo`), strictly growing prefix filtration
  `strictMono_prefixFiltration_betaIIDProcess`, mutual independence `iIndepFun_betaIIDProcess`,
  exact mean `integral_betaIIDProcess`, conditional expectation `condExp_betaIIDProcess`, variance
  `variance_betaIIDProcess`, and almost-sure open-interval sample mean
  `ae_sampleMean_betaIIDProcess_mem_Ioo`.
- **Continuous two-horse blueprint and exact UP instantiations**: martingale and false-mean strict
  submartingale characterizations, blueprint coverage
  `blueprintConfidenceSet_coverage_betaIIDProcess`, and exact `Beta(a, b)`-mixture coverage
  `betaIIDProcess_up_interval_coverage` and single-round sample-mean inclusion
  `ae_sampleMean_betaIIDProcess_mem_upSingleStepSet`.
- **`Beta(1, 3)` and `Beta(10, 30)` specializations and joint LBUP / HybridUP benchmark**: common
  conditional mean `1 / 4` (`condExp_betaOneThree`, `condExp_betaTenThirty`), exact variances
  `3 / 80` and `3 / 656` (`variance_betaOneThree`, `variance_betaTenThirty`), strict variance
  hierarchy `beta_variance_strict_chain` and `variance_betaTenThirty_lt_betaOneThree` alongside
  `Bern(1 / 4)` (`3 / 16`), exact UP guarantees (`betaOneThree_up_coverage`,
  `betaTenThirty_up_coverage`), general `Beta(α, β)` LBUP and HybridUP coverage
  `betaIIDProcess_lbup_and_hybridUP_coverage`, and the three-process evolution witness
  `evolution_three_processes_joint_witness`.

## Main declarations

- `Papers.arxiv_2207_12382.betaIIDMeasure`,
  `Papers.arxiv_2207_12382.betaIIDProcess`,
  `Papers.arxiv_2207_12382.isProbabilityMeasure_betaIIDMeasure`,
  `Papers.arxiv_2207_12382.measurable_betaIIDProcess`,
  `Papers.arxiv_2207_12382.betaIIDProcess_mem_Icc`,
  `Papers.arxiv_2207_12382.ae_betaIIDProcess_eq_eval`,
  `Papers.arxiv_2207_12382.ae_betaIIDProcess_mem_Ioo`,
  `Papers.arxiv_2207_12382.strictMono_prefixFiltration_betaIIDProcess`,
  `Papers.arxiv_2207_12382.iIndepFun_betaIIDProcess`,
  `Papers.arxiv_2207_12382.integral_betaIIDProcess`,
  `Papers.arxiv_2207_12382.condExp_betaIIDProcess`,
  `Papers.arxiv_2207_12382.variance_betaIIDProcess`,
  `Papers.arxiv_2207_12382.ae_sampleMean_betaIIDProcess_mem_Ioo`
- `Papers.arxiv_2207_12382.martingale_twoHorseWealthProcess_betaIIDProcess`,
  `Papers.arxiv_2207_12382.exists_strictSubmartingale_betaIIDProcess_of_ne`,
  `Papers.arxiv_2207_12382.blueprintConfidenceSet_coverage_betaIIDProcess`,
  `Papers.arxiv_2207_12382.betaIIDProcess_up_interval_coverage`,
  `Papers.arxiv_2207_12382.ae_sampleMean_betaIIDProcess_mem_upSingleStepSet`
- `Papers.arxiv_2207_12382.condExp_betaOneThree`,
  `Papers.arxiv_2207_12382.variance_betaOneThree`,
  `Papers.arxiv_2207_12382.condExp_betaTenThirty`,
  `Papers.arxiv_2207_12382.variance_betaTenThirty`,
  `Papers.arxiv_2207_12382.beta_variance_strict_chain`,
  `Papers.arxiv_2207_12382.variance_betaTenThirty_lt_betaOneThree`,
  `Papers.arxiv_2207_12382.betaOneThree_up_coverage`,
  `Papers.arxiv_2207_12382.betaTenThirty_up_coverage`,
  `Papers.arxiv_2207_12382.betaIIDProcess_lbup_and_hybridUP_coverage`,
  `Papers.arxiv_2207_12382.evolution_three_processes_joint_witness`

## Source correspondence

From `arXiv:2207.12382` (`main_text.tex`):

- `\label{sec:exps}`, `\label{sec:exp:evolution}` (`main_text.tex:1180–1205`):
  `betaIIDMeasure`, `betaIIDProcess`, `condExp_betaIIDProcess`, `variance_betaIIDProcess`,
  `condExp_betaOneThree`, `variance_betaOneThree`, `condExp_betaTenThirty`,
  `variance_betaTenThirty`, `beta_variance_strict_chain`, `betaOneThree_up_coverage`,
  `betaTenThirty_up_coverage`, `betaIIDProcess_lbup_and_hybridUP_coverage`,
  `evolution_three_processes_joint_witness`.
-/

public section

namespace Papers.arxiv_2207_12382

open Filter Function MeasureTheory ProbabilityTheory Set Convexity
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

/-! ### Infinite-horizon i.i.d. `Beta(α, β)` stochastic process -/

/-- Infinite-horizon product measure `Measure.infinitePi (fun _ : ℕ ↦ betaMeasure α β)` on sample
paths `ℕ → ℝ` for independent identically distributed `Beta(α, β)` observations. -/
noncomputable def betaIIDMeasure (α β : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ betaMeasure α β

theorem betaIIDMeasure_def (α β : ℝ) :
    betaIIDMeasure α β = Measure.infinitePi fun _ : ℕ ↦ betaMeasure α β := by rfl

@[simp, grind =]
theorem betaIIDMeasure_apply (α β : ℝ) (s : Set (ℕ → ℝ)) :
    betaIIDMeasure α β s = (Measure.infinitePi fun _ : ℕ ↦ betaMeasure α β) s := by rfl

/-- Coordinate process `t ↦ ω ↦ if ω t ∈ Set.Icc 0 1 then ω t else α / (α + β)` for infinite-horizon
`Beta(α, β)` trajectories, clamped outside `[0, 1]` to `α / (α + β)` so every sample path lies
pointwise in `[0, 1]` while agreeing `betaIIDMeasure α β`-almost everywhere with `ω ↦ ω t`. -/
noncomputable def betaIIDProcess (α β : ℝ) (t : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if ω t ∈ Set.Icc (0 : ℝ) 1 then ω t else α / (α + β)

theorem betaIIDProcess_def (α β : ℝ) (t : ℕ) :
    betaIIDProcess α β t =
      fun ω : ℕ → ℝ ↦ if ω t ∈ Set.Icc (0 : ℝ) 1 then ω t else α / (α + β) := by rfl

@[simp, grind =]
theorem betaIIDProcess_apply (α β : ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    betaIIDProcess α β t ω = if ω t ∈ Set.Icc (0 : ℝ) 1 then ω t else α / (α + β) := by rfl

private lemma div_add_mem_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    α / (α + β) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hα (add_pos hα hβ), (div_lt_one (add_pos hα hβ)).mpr (by linarith)⟩

/-- For `0 < α` and `0 < β`, `betaIIDMeasure α β` is a probability measure on `ℕ → ℝ`. -/
theorem isProbabilityMeasure_betaIIDMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaIIDMeasure α β) := by
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [betaIIDMeasure_def]
  infer_instance

/-- Marginal law of coordinate `t` under `betaIIDMeasure α β` (`0 < α`, `0 < β`) is
`betaMeasure α β`. -/
theorem betaIIDMeasure_map_eval {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) :
    (betaIIDMeasure α β).map (fun ω : ℕ → ℝ ↦ ω t) = betaMeasure α β := by
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [betaIIDMeasure_def]
  exact Measure.infinitePi_map_eval _ t

/-- Every coordinate `betaIIDProcess α β t` is measurable on `ℕ → ℝ`. -/
theorem measurable_betaIIDProcess (α β : ℝ) :
    ∀ t, Measurable (betaIIDProcess α β t) := fun t ↦ by
  rw [betaIIDProcess_def]
  exact Measurable.ite (measurableSet_Icc.preimage (measurable_pi_apply t))
    (measurable_pi_apply t) measurable_const

/-- For `0 < α` and `0 < β`, every sample path of `betaIIDProcess α β` lies pointwise in
`Set.Icc 0 1`. -/
theorem betaIIDProcess_mem_Icc {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ t ω, betaIIDProcess α β t ω ∈ Set.Icc (0 : ℝ) 1 := fun t ω ↦ by
  rw [betaIIDProcess_apply]
  split_ifs with hω
  · exact hω
  · exact Set.Ioo_subset_Icc_self (div_add_mem_Ioo hα hβ)

private lemma ae_eval_mem_Ioo_betaIIDMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) :
    ∀ᵐ ω ∂betaIIDMeasure α β, ω t ∈ Set.Ioo (0 : ℝ) 1 :=
  (ae_map_iff (measurable_pi_apply t).aemeasurable measurableSet_Ioo).mp
    ((betaIIDMeasure_map_eval hα hβ t).symm ▸ TauCeti.Probability.ae_mem_Ioo_betaMeasure α β)

/-- Under `betaIIDMeasure α β` (`0 < α`, `0 < β`), `betaIIDProcess α β t` agrees almost everywhere
with coordinate evaluation `ω ↦ ω t`. -/
theorem ae_betaIIDProcess_eq_eval {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) :
    betaIIDProcess α β t =ᵐ[betaIIDMeasure α β] fun ω ↦ ω t := by
  filter_upwards [ae_eval_mem_Ioo_betaIIDMeasure hα hβ t] with ω hω
  rw [betaIIDProcess_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.Ioo_subset_Icc_self hω) h]

/-- Under `betaIIDMeasure α β` (`0 < α`, `0 < β`), `betaIIDProcess α β t` takes values almost
everywhere in the open unit interval `Set.Ioo 0 1`. -/
theorem ae_betaIIDProcess_mem_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) :
    ∀ᵐ ω ∂betaIIDMeasure α β, betaIIDProcess α β t ω ∈ Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_eval_mem_Ioo_betaIIDMeasure hα hβ t,
    ae_betaIIDProcess_eq_eval hα hβ t] with ω hω heq
  rwa [heq]

/-- The prefix filtration generated by `betaIIDProcess α β` is strictly increasing on `ℕ`. -/
theorem strictMono_prefixFiltration_betaIIDProcess (α β : ℝ) :
    StrictMono (prefixFiltration (betaIIDProcess α β) (measurable_betaIIDProcess α β)) := by
  let ℱ := prefixFiltration (betaIIDProcess α β) (measurable_betaIIDProcess α β)
  refine strictMono_nat_of_lt_succ fun t ↦ lt_of_le_of_ne (ℱ.mono (Nat.le_succ t)) fun heq ↦ ?_
  let ω₀ : ℕ → ℝ := fun _ ↦ 1 / 4
  let ω₁ : ℕ → ℝ := Function.update ω₀ t (3 / 4)
  let ι : Bool → (ℕ → ℝ) := fun b ↦ if b then ω₁ else ω₀
  have hconst (k : ℕ) (hk : k < t) : betaIIDProcess α β k ∘ ι = fun _ : Bool ↦ 1 / 4 := by
    ext b; cases b <;> simp [ι, ω₀, ω₁, hk.ne] <;> norm_num
  have hle : ℱ t ≤ MeasurableSpace.map ι (⊥ : MeasurableSpace Bool) := by
    dsimp only [ℱ]; rw [prefixFiltration_def]
    refine iSup₂_le fun k hk s hs ↦ ?_
    obtain ⟨B, hB, rfl⟩ := hs
    change MeasurableSet[⊥] ((betaIIDProcess α β k ∘ ι) ⁻¹' B)
    rw [hconst k hk]
    exact (@measurable_const ℝ Bool _ ⊥ (1 / 4)) hB
  let S : Set (ℕ → ℝ) := betaIIDProcess α β t ⁻¹' Set.Ioi (1 / 2)
  have hS_succ : MeasurableSet[ℱ (t + 1)] S :=
    measurable_prefixFiltration_succ (betaIIDProcess α β) (measurable_betaIIDProcess α β) t
      measurableSet_Ioi
  rcases MeasurableSpace.measurableSet_bot_iff.mp (hle S (heq ▸ hS_succ)) with hemp | huniv
  · have htrue : true ∈ ι ⁻¹' S := by simp [S, ι, ω₁]; norm_num
    exact Set.notMem_empty true (hemp ▸ htrue)
  · have hfalse : false ∉ ι ⁻¹' S := by simp [S, ι, ω₀]; norm_num
    exact hfalse (huniv ▸ Set.mem_univ false)

/-- For `0 < α` and `0 < β`, the observations `betaIIDProcess α β` are mutually independent under
`betaIIDMeasure α β`. -/
theorem iIndepFun_betaIIDProcess {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    iIndepFun (betaIIDProcess α β) (betaIIDMeasure α β) := by
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [betaIIDMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ betaMeasure α β)
    (X := fun _ (x : ℝ) ↦ if x ∈ Set.Icc (0 : ℝ) 1 then x else α / (α + β))
    (fun _ ↦ Measurable.ite measurableSet_Icc measurable_id measurable_const)

/-- For `0 < α` and `0 < β`, each observation `betaIIDProcess α β t` has expectation
`α / (α + β)` under `betaIIDMeasure α β`. -/
theorem integral_betaIIDProcess {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) :
    ∫ ω, betaIIDProcess α β t ω ∂betaIIDMeasure α β = α / (α + β) := by
  have hmap := integral_map (μ := betaIIDMeasure α β) (φ := fun ω : ℕ → ℝ ↦ ω t)
    (measurable_pi_apply t).aemeasurable (f := id) measurable_id.aestronglyMeasurable
  rw [betaIIDMeasure_map_eval hα hβ t] at hmap
  exact (integral_congr_ae (ae_betaIIDProcess_eq_eval hα hβ t)).trans
    (hmap.symm.trans (TauCeti.Probability.integral_id_betaMeasure hα hβ))

/-- For `0 < α` and `0 < β`, the conditional expectation of `betaIIDProcess α β t` given the past
σ-algebra `prefixFiltration (betaIIDProcess α β) (measurable_betaIIDProcess α β) t` equals
`α / (α + β)` almost everywhere under `betaIIDMeasure α β`. -/
theorem condExp_betaIIDProcess {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) :
    (betaIIDMeasure α β)[betaIIDProcess α β t |
      (prefixFiltration (betaIIDProcess α β) (measurable_betaIIDProcess α β)) t] =ᵐ[
        betaIIDMeasure α β] fun _ ↦ α / (α + β) := by
  have _ : IsProbabilityMeasure (betaIIDMeasure α β) := isProbabilityMeasure_betaIIDMeasure hα hβ
  have hce := condExp_comp_of_indep (P := betaIIDMeasure α β)
    (fun k ↦ (measurable_prefixFiltration_succ (betaIIDProcess α β)
      (measurable_betaIIDProcess α β) k).stronglyMeasurable)
    ((iIndepFun_betaIIDProcess hα hβ).indep_prefixFiltration (measurable_betaIIDProcess α β))
    (fun x : ℝ ↦ x) measurable_id t
  rwa [integral_betaIIDProcess hα hβ t] at hce

/-- For `0 < α` and `0 < β`, each observation `betaIIDProcess α β t` has variance
`α * β / ((α + β) ^ 2 * (α + β + 1))` under `betaIIDMeasure α β`. -/
theorem variance_betaIIDProcess {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℕ) :
    variance (betaIIDProcess α β t) (betaIIDMeasure α β) =
      α * β / ((α + β) ^ 2 * (α + β + 1)) := by
  rw [variance_congr (ae_betaIIDProcess_eq_eval hα hβ t),
    ← variance_id_map (measurable_pi_apply t).aemeasurable,
    betaIIDMeasure_map_eval hα hβ t]
  exact TauCeti.Probability.variance_id_betaMeasure hα hβ

private lemma sampleMean_mem_Ioo {t : ℕ} (ht : 1 ≤ t) {y : Fin t → ℝ}
    (hy : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) :
    sampleMean y ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : (Finset.univ : Finset (Fin t)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  rw [sampleMean_apply, Fintype.card_fin]
  exact ⟨div_pos (Finset.sum_pos (fun i _ ↦ (hy i).1) hne) ht_pos,
    (div_lt_one ht_pos).mpr
      ((Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ (hy i).2).trans_eq (by simp))⟩

/-- For `0 < α`, `0 < β`, and `1 ≤ t`, the sample mean of the first `t` observations of
`betaIIDProcess α β` lies in `Set.Ioo 0 1` almost everywhere under `betaIIDMeasure α β`. -/
theorem ae_sampleMean_betaIIDProcess_mem_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {t : ℕ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂betaIIDMeasure α β,
      sampleMean (fun i : Fin t ↦ betaIIDProcess α β i.val ω) ∈ Set.Ioo (0 : ℝ) 1 :=
  (ae_all_iff.mpr fun i : Fin t ↦ ae_betaIIDProcess_mem_Ioo hα hβ i.val).mono
    fun _ hω ↦ sampleMean_mem_Ioo ht hω

/-! ### Continuous two-horse blueprint and exact UP instantiations on `Beta(α, β)` -/

/-- Under `betaIIDMeasure α β` (`0 < α`, `0 < β`), `twoHorseWealthProcess` at the true mean
`α / (α + β)` is a martingale with respect to `prefixFiltration (betaIIDProcess α β)` for every
measurable causal simplex strategy `b`. -/
theorem martingale_twoHorseWealthProcess_betaIIDProcess {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2)} (hb : ∀ s, Measurable (b s))
    (w₀ : ℝ) :
    Martingale (twoHorseWealthProcess b w₀ (betaIIDProcess α β) (α / (α + β)))
      (prefixFiltration (betaIIDProcess α β) (measurable_betaIIDProcess α β))
      (betaIIDMeasure α β) := by
  have _ : IsProbabilityMeasure (betaIIDMeasure α β) := isProbabilityMeasure_betaIIDMeasure hα hβ
  exact martingale_twoHorseWealthProcess_of_eq (measurable_betaIIDProcess α β)
    (betaIIDProcess_mem_Icc hα hβ) (div_add_mem_Ioo hα hβ) (condExp_betaIIDProcess hα hβ) hb w₀

/-- Under `betaIIDMeasure α β` (`0 < α`, `0 < β`), for any false candidate mean `m ∈ (0, 1)` with
`m ≠ α / (α + β)` and initial wealth `w₀ > 0`, there exists a measurable causal simplex strategy
under which `twoHorseWealthProcess` is a submartingale with strictly increasing conditional and
unconditional expectations at every round. -/
theorem exists_strictSubmartingale_betaIIDProcess_of_ne {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hm : m ∈ Set.Ioo 0 1) (hne : m ≠ α / (α + β)) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2),
      (∀ s, Measurable (b s)) ∧
        Submartingale (twoHorseWealthProcess b w₀ (betaIIDProcess α β) m)
          (prefixFiltration (betaIIDProcess α β) (measurable_betaIIDProcess α β))
          (betaIIDMeasure α β) ∧
        (∀ t, ∀ᵐ ω ∂betaIIDMeasure α β,
          twoHorseWealthProcess b w₀ (betaIIDProcess α β) m t ω <
            (betaIIDMeasure α β)[twoHorseWealthProcess b w₀ (betaIIDProcess α β) m (t + 1) |
              (prefixFiltration (betaIIDProcess α β) (measurable_betaIIDProcess α β)) t] ω) ∧
        (∀ t, ∫ ω, twoHorseWealthProcess b w₀ (betaIIDProcess α β) m t ω ∂betaIIDMeasure α β <
          ∫ ω, twoHorseWealthProcess b w₀ (betaIIDProcess α β) m (t + 1) ω
            ∂betaIIDMeasure α β) := by
  have _ : IsProbabilityMeasure (betaIIDMeasure α β) := isProbabilityMeasure_betaIIDMeasure hα hβ
  exact exists_strictSubmartingale_twoHorseWealthProcess_of_ne (measurable_betaIIDProcess α β)
    (betaIIDProcess_mem_Icc hα hβ) (div_add_mem_Ioo hα hβ) hm hne
    (condExp_betaIIDProcess hα hβ) hw₀

/-- For `0 < α`, `0 < β`, `w₀ > 0`, and `δ > 0`, the continuous two-horse blueprint confidence set
driven by `betaIIDProcess α β` covers the true mean `α / (α + β)` across all horizons `t ≥ 1` with
probability at least `1 - δ`. -/
theorem blueprintConfidenceSet_coverage_betaIIDProcess {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {b : ℝ → (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2)}
    (hb : ∀ s, Measurable (b (α / (α + β)) s)) {w₀ : ℝ} (hw₀ : 0 < w₀) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (betaIIDMeasure α β).real
      {ω | ∀ t ≥ 1, α / (α + β) ∈
        blueprintConfidenceSet b w₀ (betaIIDProcess α β) t ω δ} := by
  have _ : IsProbabilityMeasure (betaIIDMeasure α β) := isProbabilityMeasure_betaIIDMeasure hα hβ
  exact blueprintConfidenceSet_coverage (measurable_betaIIDProcess α β)
    (betaIIDProcess_mem_Icc hα hβ) (div_add_mem_Ioo hα hβ) (condExp_betaIIDProcess hα hβ)
    hb hw₀ hδ

/-- Time-uniform coverage of the `Beta(a, b)`-mixture confidence intervals `(upLower, upUpper)` for
the true mean `α / (α + β)` on `betaIIDProcess α β` (`0 < α, β, a, b` and `δ ∈ (0, 1)`). -/
theorem betaIIDProcess_up_interval_coverage {α β a b : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (betaIIDMeasure α β).real
      {ω | ∃ t ≥ 1, α / (α + β) ∉ Set.Ioo
        (upLower (betaMeasure a b) t (fun i : Fin t ↦ betaIIDProcess α β i.val ω) δ)
        (upUpper (betaMeasure a b) t (fun i : Fin t ↦ betaIIDProcess α β i.val ω) δ)} ≤ δ := by
  have _ : IsProbabilityMeasure (betaIIDMeasure α β) := isProbabilityMeasure_betaIIDMeasure hα hβ
  have _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  exact up_interval_coverage (betaMeasure a b) (TauCeti.Probability.ae_mem_Ioo_betaMeasure a b)
    (measurable_betaIIDProcess α β) (betaIIDProcess_mem_Icc hα hβ) (div_add_mem_Ioo hα hβ)
    (condExp_betaIIDProcess hα hβ) hδ

/-- Almost-sure single-round inclusion of the sample mean of `betaIIDProcess α β` in the
`Beta(a, b)`-mixture sublevel set `{m ∈ (0, 1) | upNormalizedWealth < 1 / δ}` for `1 ≤ t` and
`δ ∈ (0, 1)`. -/
theorem ae_sampleMean_betaIIDProcess_mem_upSingleStepSet {α β a b : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b) {t : ℕ} (ht : 1 ≤ t) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) :
    ∀ᵐ ω ∂betaIIDMeasure α β,
      sampleMean (fun i : Fin t ↦ betaIIDProcess α β i.val ω) ∈
        {m ∈ Set.Ioo 0 1 | upNormalizedWealth (betaMeasure a b) m
          (fun i : Fin t ↦ betaIIDProcess α β i.val ω) < 1 / δ} := by
  have _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  exact ae_sampleMean_mem_upSingleStepSet (betaMeasure a b)
    (TauCeti.Probability.ae_mem_Ioo_betaMeasure a b) (betaIIDProcess_mem_Icc hα hβ) hδ
    (ae_sampleMean_betaIIDProcess_mem_Ioo hα hβ ht)

/-! ### `Beta(1, 3)` and `Beta(10, 30)` specializations and exact UP coverage -/

/-- Conditional expectation of `betaIIDProcess 1 3 t` given its prefix filtration equals `1 / 4`
almost everywhere under `betaIIDMeasure 1 3`. -/
theorem condExp_betaOneThree (t : ℕ) :
    (betaIIDMeasure 1 3)[betaIIDProcess 1 3 t |
      (prefixFiltration (betaIIDProcess 1 3) (measurable_betaIIDProcess 1 3)) t] =ᵐ[
        betaIIDMeasure 1 3] fun _ ↦ (1 / 4 : ℝ) :=
  (condExp_betaIIDProcess (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3) t).trans
    (Filter.Eventually.of_forall fun _ ↦ by norm_num)

/-- Variance of `betaIIDProcess 1 3 t` under `betaIIDMeasure 1 3` equals `3 / 80`. -/
theorem variance_betaOneThree (t : ℕ) :
    variance (betaIIDProcess 1 3 t) (betaIIDMeasure 1 3) = 3 / 80 := by
  rw [variance_betaIIDProcess (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3) t]
  norm_num

/-- Conditional expectation of `betaIIDProcess 10 30 t` given its prefix filtration equals `1 / 4`
almost everywhere under `betaIIDMeasure 10 30`. -/
theorem condExp_betaTenThirty (t : ℕ) :
    (betaIIDMeasure 10 30)[betaIIDProcess 10 30 t |
      (prefixFiltration (betaIIDProcess 10 30) (measurable_betaIIDProcess 10 30)) t] =ᵐ[
        betaIIDMeasure 10 30] fun _ ↦ (1 / 4 : ℝ) :=
  (condExp_betaIIDProcess (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 30) t).trans
    (Filter.Eventually.of_forall fun _ ↦ by norm_num)

/-- Variance of `betaIIDProcess 10 30 t` under `betaIIDMeasure 10 30` equals `3 / 656`. -/
theorem variance_betaTenThirty (t : ℕ) :
    variance (betaIIDProcess 10 30 t) (betaIIDMeasure 10 30) = 3 / 656 := by
  rw [variance_betaIIDProcess (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 30) t]
  norm_num

/-- Strict numerical ordering `(3 / 656 : ℝ) < 3 / 80 < 3 / 16` among the variances of
`Beta(10, 30)`, `Beta(1, 3)`, and `Bernoulli(1 / 4)` sharing common mean `1 / 4`. -/
theorem beta_variance_strict_chain :
    (3 / 656 : ℝ) < 3 / 80 ∧ (3 / 80 : ℝ) < 3 / 16 := by
  constructor <;> norm_num

/-- Strict variance hierarchy for `betaIIDProcess 10 30` and `betaIIDProcess 1 3` beneath the
maximal binary variance `(1 / 4) * (1 - 1 / 4) = 3 / 16` at common mean `1 / 4`. -/
theorem variance_betaTenThirty_lt_betaOneThree (t : ℕ) :
    variance (betaIIDProcess 10 30 t) (betaIIDMeasure 10 30) <
        variance (betaIIDProcess 1 3 t) (betaIIDMeasure 1 3) ∧
      variance (betaIIDProcess 1 3 t) (betaIIDMeasure 1 3) < (1 / 4 : ℝ) * (1 - 1 / 4) := by
  rw [variance_betaTenThirty t, variance_betaOneThree t]
  exact ⟨beta_variance_strict_chain.1, by linarith [beta_variance_strict_chain.2]⟩

/-- Continuous two-horse blueprint coverage on `Beta(1, 3)` and `Beta(10, 30)` at common mean
`1 / 4`. -/
theorem blueprintConfidenceSet_coverage_betaOneThree_and_betaTenThirty
    {b : ℝ → (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2)}
    (hb : ∀ s, Measurable (b (1 / 4) s)) {w₀ : ℝ} (hw₀ : 0 < w₀) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (betaIIDMeasure 1 3).real
        {ω | ∀ t ≥ 1, (1 / 4 : ℝ) ∈
          blueprintConfidenceSet b w₀ (betaIIDProcess 1 3) t ω δ} ∧
      1 - δ ≤ (betaIIDMeasure 10 30).real
        {ω | ∀ t ≥ 1, (1 / 4 : ℝ) ∈
          blueprintConfidenceSet b w₀ (betaIIDProcess 10 30) t ω δ} := by
  have _ : IsProbabilityMeasure (betaIIDMeasure 1 3) :=
    isProbabilityMeasure_betaIIDMeasure (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure (betaIIDMeasure 10 30) :=
    isProbabilityMeasure_betaIIDMeasure (by norm_num) (by norm_num)
  have hμ : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  exact ⟨blueprintConfidenceSet_coverage (measurable_betaIIDProcess 1 3)
      (betaIIDProcess_mem_Icc (by norm_num) (by norm_num)) hμ condExp_betaOneThree hb hw₀ hδ,
    blueprintConfidenceSet_coverage (measurable_betaIIDProcess 10 30)
      (betaIIDProcess_mem_Icc (by norm_num) (by norm_num)) hμ condExp_betaTenThirty hb hw₀ hδ⟩

/-- **Exact UP coverage and sample-mean inclusion on `Beta(1, 3)`** for both Cover's `Beta(1, 1)`
uniform prior and Cover–Ordentlich's `Beta(1 / 2, 1 / 2)` Jeffreys prior. -/
theorem betaOneThree_up_coverage {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (betaIIDMeasure 1 3).real
        {ω | ∃ t ≥ 1, (1 / 4 : ℝ) ∉ Set.Ioo
          (upLower (betaMeasure 1 1) t (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) δ)
          (upUpper (betaMeasure 1 1) t (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) δ)} ≤ δ ∧
      (betaIIDMeasure 1 3).real
        {ω | ∃ t ≥ 1, (1 / 4 : ℝ) ∉ Set.Ioo
          (upLower (betaMeasure (1 / 2) (1 / 2)) t
            (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) δ)
          (upUpper (betaMeasure (1 / 2) (1 / 2)) t
            (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) δ)} ≤ δ ∧
      (∀ {t : ℕ}, 1 ≤ t → ∀ᵐ ω ∂betaIIDMeasure 1 3,
        sampleMean (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) ∈
          {m ∈ Set.Ioo 0 1 | upNormalizedWealth (betaMeasure 1 1) m
            (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) < 1 / δ}) ∧
      (∀ {t : ℕ}, 1 ≤ t → ∀ᵐ ω ∂betaIIDMeasure 1 3,
        sampleMean (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) ∈
          {m ∈ Set.Ioo 0 1 | upNormalizedWealth (betaMeasure (1 / 2) (1 / 2)) m
            (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) < 1 / δ}) := by
  have h13 : (1 : ℝ) / (1 + 3) = 1 / 4 := by norm_num
  refine ⟨h13 ▸ betaIIDProcess_up_interval_coverage (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one hδ,
    h13 ▸ betaIIDProcess_up_interval_coverage (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hδ,
    fun ht ↦ ae_sampleMean_betaIIDProcess_mem_upSingleStepSet (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one ht hδ,
    fun ht ↦ ae_sampleMean_betaIIDProcess_mem_upSingleStepSet (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht hδ⟩

/-- **Exact UP coverage and sample-mean inclusion on `Beta(10, 30)`** for both Cover's
`Beta(1, 1)` uniform prior and Cover–Ordentlich's `Beta(1 / 2, 1 / 2)` Jeffreys prior. -/
theorem betaTenThirty_up_coverage {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (betaIIDMeasure 10 30).real
        {ω | ∃ t ≥ 1, (1 / 4 : ℝ) ∉ Set.Ioo
          (upLower (betaMeasure 1 1) t (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω) δ)
          (upUpper (betaMeasure 1 1) t (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω) δ)} ≤ δ ∧
      (betaIIDMeasure 10 30).real
        {ω | ∃ t ≥ 1, (1 / 4 : ℝ) ∉ Set.Ioo
          (upLower (betaMeasure (1 / 2) (1 / 2)) t
            (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω) δ)
          (upUpper (betaMeasure (1 / 2) (1 / 2)) t
            (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω) δ)} ≤ δ ∧
      (∀ {t : ℕ}, 1 ≤ t → ∀ᵐ ω ∂betaIIDMeasure 10 30,
        sampleMean (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω) ∈
          {m ∈ Set.Ioo 0 1 | upNormalizedWealth (betaMeasure 1 1) m
            (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω) < 1 / δ}) ∧
      (∀ {t : ℕ}, 1 ≤ t → ∀ᵐ ω ∂betaIIDMeasure 10 30,
        sampleMean (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω) ∈
          {m ∈ Set.Ioo 0 1 | upNormalizedWealth (betaMeasure (1 / 2) (1 / 2)) m
            (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω) < 1 / δ}) := by
  have h1030 : (10 : ℝ) / (10 + 30) = 1 / 4 := by norm_num
  refine ⟨h1030 ▸ betaIIDProcess_up_interval_coverage (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one hδ,
    h1030 ▸ betaIIDProcess_up_interval_coverage (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hδ,
    fun ht ↦ ae_sampleMean_betaIIDProcess_mem_upSingleStepSet (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one ht hδ,
    fun ht ↦ ae_sampleMean_betaIIDProcess_mem_upSingleStepSet (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht hδ⟩

/-- **Time-uniform LBUP confidence-interval coverage and HybridUP maximal inequality on
`Beta(α, β)`**: for any `0 < α, β`, approximation order `1 ≤ n`, hyperparameters with
`-1 < η₀₁, η₀₂`, switching time `t_UP : ℕ`, `Beta(a, b)` initial prior (`0 < a, b`), and
`δ ∈ (0, 1)`, the open LBUP interval `(lbupLower, lbupUpper)` fails to cover the true mean
`α / (α + β)` at some `t ≥ 1` with probability at most `δ`, and `hybridUPWealthBound` crosses
`1 / δ` at some `t ≥ max 1 t_UP` with probability at most `δ`. -/
theorem betaIIDProcess_lbup_and_hybridUP_coverage {α β a b : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) (t_UP : ℕ)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (betaIIDMeasure α β).real
        {ω | ∃ t ≥ 1, α / (α + β) ∉ Set.Ioo
          (lbupLower n (fun i : Fin t ↦ betaIIDProcess α β i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)
          (lbupUpper n (fun i : Fin t ↦ betaIIDProcess α β i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)} ≤ δ ∧
      (betaIIDMeasure α β).real
        {ω | ∃ (t : ℕ) (ht : max 1 t_UP ≤ t),
          1 / δ ≤ hybridUPWealthBound (betaMeasure a b) n (α / (α + β)) 1 t_UP
            ((le_max_right 1 t_UP).trans ht)
            (fun i : Fin t ↦ betaIIDProcess α β i.val ω)} ≤ δ := by
  have _ : IsProbabilityMeasure (betaIIDMeasure α β) := isProbabilityMeasure_betaIIDMeasure hα hβ
  have _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  exact ⟨lbup_interval_coverage hn (measurable_betaIIDProcess α β) (betaIIDProcess_mem_Icc hα hβ)
      (div_add_mem_Ioo hα hβ) (condExp_betaIIDProcess hα hβ)
      (fun _ ht ↦ ae_sampleMean_betaIIDProcess_mem_Ioo hα hβ ht) ρ₀₁ hη₀₁ ρ₀₂ hη₀₂ hδ,
    hybridUP_exists_ge_le (betaMeasure a b) (TauCeti.Probability.ae_mem_Icc_betaMeasure a b)
      hn t_UP (measurable_betaIIDProcess α β) (betaIIDProcess_mem_Icc hα hβ)
      (div_add_mem_Ioo hα hβ) (condExp_betaIIDProcess hα hβ) ⟨hδ.1, hδ.2.le⟩⟩

/-- **Joint three-process evolution witness (`Bern(1 / 4)`, `Beta(1, 3)`, `Beta(10, 30)`)**: the
three infinite-horizon i.i.d. processes share common conditional mean `1 / 4` with strictly
decreasing variances `3 / 656 < 3 / 80 < 3 / 16` while simultaneously satisfying the discrete-horse
KT / Pinsker, exact `Beta(1, 1)` and `Beta(1 / 2, 1 / 2)` UP, all-zero order-`n` LBUP, and
`t_UP = 50` Jeffreys-prior HybridUP time-uniform `1 - δ` guarantees across all `1 ≤ n` and
`δ ∈ (0, 1)`. -/
theorem evolution_three_processes_joint_witness {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) :
    variance (betaIIDProcess 10 30 0) (betaIIDMeasure 10 30) <
        variance (betaIIDProcess 1 3 0) (betaIIDMeasure 1 3) ∧
      variance (betaIIDProcess 1 3 0) (betaIIDMeasure 1 3) <
        variance (bernoulliQuarterIIDProcess 0) bernoulliQuarterIIDMeasure ∧
      (bernoulliQuarterIIDMeasure.real
        {ω | ∃ t ≥ 1, (1 / 4 : ℝ) ∉ Set.Ioo
          (hrLower t (fun i : Fin t ↦ bernoulliQuarterIIDProcess i.val ω) δ)
          (hrUpper t (fun i : Fin t ↦ bernoulliQuarterIIDProcess i.val ω) δ)} ≤ δ) ∧
      ((betaIIDMeasure 1 3).real
        {ω | ∃ t ≥ 1, (1 / 4 : ℝ) ∉ Set.Ioo
          (hrLower t (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) δ)
          (hrUpper t (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) δ)} ≤ δ) ∧
      ((betaIIDMeasure 1 3).real
        {ω | ∃ t ≥ 1, (1 / 4 : ℝ) ∉ Set.Ioo
          (lbupLower n (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) 0 0 0 0 δ)
          (lbupUpper n (fun i : Fin t ↦ betaIIDProcess 1 3 i.val ω) 0 0 0 0 δ)} ≤ δ) ∧
      ((betaIIDMeasure 10 30).real
        {ω | ∃ t ≥ 1, (1 / 4 : ℝ) ∉ Set.Ioo
          (lbupLower n (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω) 0 0 0 0 δ)
          (lbupUpper n (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω) 0 0 0 0 δ)} ≤ δ) ∧
      ((betaIIDMeasure 10 30).real
        {ω | ∃ (t : ℕ) (ht : max 1 50 ≤ t),
          1 / δ ≤ hybridUPWealthBound (betaMeasure (1 / 2) (1 / 2)) n (1 / 4) 1 50
            ((le_max_right 1 50).trans ht)
            (fun i : Fin t ↦ betaIIDProcess 10 30 i.val ω)} ≤ δ) := by
  have _ : IsProbabilityMeasure (betaIIDMeasure 1 3) :=
    isProbabilityMeasure_betaIIDMeasure (by norm_num) (by norm_num)
  have h13 : (1 : ℝ) / (1 + 3) = 1 / 4 := by norm_num
  have h1030 : (10 : ℝ) / (10 + 30) = 1 / 4 := by norm_num
  have hμ : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hlb13 := betaIIDProcess_lbup_and_hybridUP_coverage (α := 1) (β := 3) (a := 1 / 2)
    (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn 50 0 neg_one_lt_zero
    0 neg_one_lt_zero hδ
  have hlb1030 := betaIIDProcess_lbup_and_hybridUP_coverage (α := 10) (β := 30) (a := 1 / 2)
    (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn 50 0 neg_one_lt_zero
    0 neg_one_lt_zero hδ
  rw [h13] at hlb13
  rw [h1030] at hlb1030
  refine ⟨(variance_betaTenThirty_lt_betaOneThree 0).1, ?_,
    (bernoulliQuarterIID_hr_witness.2.2.2.2 ⟨hδ.1, hδ.2.le⟩).1,
    hr_interval_coverage_of_mem_Icc (measurable_betaIIDProcess 1 3)
      (betaIIDProcess_mem_Icc (by norm_num) (by norm_num)) hμ condExp_betaOneThree ⟨hδ.1, hδ.2.le⟩,
    hlb13.1, hlb1030.1, hlb1030.2⟩
  rw [variance_betaOneThree 0, variance_bernoulliQuarterIIDProcess 0]
  exact beta_variance_strict_chain.2

end Papers.arxiv_2207_12382
