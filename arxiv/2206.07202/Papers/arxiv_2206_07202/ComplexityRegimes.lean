module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ruzayqat, Neil K. Chada, Ajay Jasra,
   "Unbiased Estimation Using Underdamped Langevin Dynamics", arXiv:2206.07202,
   https://arxiv.org/abs/2206.07202, DOI: https://doi.org/10.1137/22m1503385. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07202.MainTheorem

import Mathlib.Probability.Independence.InfinitePi

/-!
# Computational Cost, MSE Scaling, and High-Probability Finite-Cost Regimes (`arXiv:2206.07202`)

Formalizes single-replicate and $M$-replicate step-evaluation costs, expected-cost integrability
bounds under `AssumptionA2`, the $\mathcal{O}(\varepsilon^{-2})$ MSE and finite expected-cost
regime ($2\min(\beta_1, \beta_2 / 2) > 1$), and the high-probability finite-cost regime for
arbitrary $\beta_1, \beta_2 > 0$ of Ruzayqat, Chada, and Jasra, *Unbiased Estimation Using
Underdamped Langevin Dynamics* (`arXiv:2206.07202`,
`ub_under_damped_06_10.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_07202.levelStepCost`, `Papers.arxiv_2206_07202.singleReplicateCost`,
  `Papers.arxiv_2206_07202.totalReplicateCost`,
  `Papers.arxiv_2206_07202.levelStepCost_integrable_and_integral_le`:
  step-evaluation costs $\mathcal{C}^{(j)}$ and exponential level-wise expectation bounds.
* `Papers.arxiv_2206_07202.timeAvg_finite_expected_cost_and_variance`,
  `Papers.arxiv_2206_07202.singleTerm_finite_expected_cost_and_variance`,
  `Papers.arxiv_2206_07202.avgTimeAvgEstimator_mse_and_expected_cost_le`,
  `Papers.arxiv_2206_07202.avgSingleTermEstimator_mse_and_expected_cost_le`:
  finite expected cost and $\mathcal{O}(1 + \varepsilon_{\mathrm{tol}}^{-2})$ MSE complexity when
  $2\min(\beta_1, \beta_2 / 2) > 1$.
* `Papers.arxiv_2206_07202.timeAvg_high_prob_finite_cost_and_variance`,
  `Papers.arxiv_2206_07202.singleTerm_high_prob_finite_cost_and_variance`:
  high-probability finite cost and finite variance for arbitrary $\beta_1, \beta_2 > 0$.

## Source correspondence

* `ub_under_damped_06_10.tex:192-193, 518, 628-634, 763-802` (Abstract, Sections 3.3 and 4.4,
  cost formulas and complexity regimes): Sections 1–2.

## Formalization notes

* Inherits the `(A5)` cross-level closeness requirement of Proposition 3.1
  (`ub_under_damped_06_10.tex:611`) and the cross-level `AssumptionA5Cross` repair of
  Discrepancy 2 (`ub_under_damped_06_10.tex:525, 587`).
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

private lemma measurable_base_coords {U : Type*} [MeasurableSpace U] (n : ℕ) :
    Measurable (fun w : ℕ → U × U ↦ (w n).1) ∧
      Measurable (fun w : ℕ → U × U ↦ (w n).2) :=
  ⟨measurable_fst.comp (measurable_pi_apply n), measurable_snd.comp (measurable_pi_apply n)⟩

private lemma measurable_four_coords {U : Type*} [MeasurableSpace U] (n : ℕ) :
    Measurable (fun w : ℕ → (U × U) × (U × U) ↦ (w n).1.1) ∧
      Measurable (fun w : ℕ → (U × U) × (U × U) ↦ (w n).1.2) ∧
      Measurable (fun w : ℕ → (U × U) × (U × U) ↦ (w n).2.1) ∧
      Measurable (fun w : ℕ → (U × U) × (U × U) ↦ (w n).2.2) :=
  ⟨measurable_fst.comp (measurable_fst.comp (measurable_pi_apply n)),
    measurable_snd.comp (measurable_fst.comp (measurable_pi_apply n)),
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n)),
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n))⟩

private lemma integrable_and_integral_pullback {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {π_map : Ω₁ → Ω₂}
    (hπ : Measurable π_map) (hmap : μ₁.map π_map = μ₂) {f : Ω₂ → ℝ} (hf : Integrable f μ₂) :
    Integrable (fun ω ↦ f (π_map ω)) μ₁ ∧ ∫ ω, f (π_map ω) ∂μ₁ = ∫ w, f w ∂μ₂ := by
  have hf_map : Integrable f (μ₁.map π_map) := hmap.symm ▸ hf
  exact ⟨(integrable_map_measure hf_map.aestronglyMeasurable hπ.aemeasurable).mp hf_map,
    by rw [← hmap, integral_map hπ.aemeasurable hf_map.aestronglyMeasurable]⟩

private lemma memLp_two_and_integrals_pullback {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {π_map : Ω₁ → Ω₂} (hπ : Measurable π_map) (hmap : μ₁.map π_map = μ₂) {g : Ω₂ → ℝ}
    (hg : MemLp g 2 μ₂) : MemLp (g ∘ π_map) 2 μ₁ ∧
      (∫ ω, g (π_map ω) ∂μ₁ = ∫ w, g w ∂μ₂) ∧
      (∫ ω, (g (π_map ω)) ^ 2 ∂μ₁ = ∫ w, (g w) ^ 2 ∂μ₂) := by
  have hg_map : MemLp g 2 (μ₁.map π_map) := hmap.symm ▸ hg
  exact ⟨(memLp_map_measure_iff hg_map.aestronglyMeasurable hπ.aemeasurable).mp hg_map,
    (integrable_and_integral_pullback hπ hmap (hg.integrable one_le_two)).2,
    (integrable_and_integral_pullback (f := fun w ↦ (g w) ^ 2) hπ hmap hg.integrable_sq).2⟩

/-! ### 4. Computational Cost, MSE Scaling, and High-Probability Finite-Cost Regimes -/

section CostDefs

/-- Level-$l$ step-evaluation cost: $2^{l_* + 1} \tau_{l_*}$ at $l = l_*$ and
$(2^{l + 1} + 2^l)(\tau_l \vee \tau_{l - 1})$ for $l \ne l_*$. -/
noncomputable def levelStepCost {U : Type*} (lStar l : ℕ) (ω : MultilevelSampleSpace U) : ℝ :=
  if l = lStar then
    (2 ^ (lStar + 1) : ℝ) *
      (coupledMeetingTimeNat (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω.2.1 : ℝ)
  else
    ((2 ^ (l + 1) + 2 ^ l : ℕ) : ℝ) *
      (max (coupledMeetingTimeNat (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2) (ω.2.2 l))
        (coupledMeetingTimeNat (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) (ω.2.2 l)) : ℝ)

lemma levelStepCost_def {U : Type*} (lStar l : ℕ) (ω : MultilevelSampleSpace U) :
    levelStepCost lStar l ω =
      if l = lStar then (2 ^ (lStar + 1) : ℝ) *
        (coupledMeetingTimeNat (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω.2.1 : ℝ)
      else ((2 ^ (l + 1) + 2 ^ l : ℕ) : ℝ) *
        (max (coupledMeetingTimeNat (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2) (ω.2.2 l))
          (coupledMeetingTimeNat (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) (ω.2.2 l)) : ℝ) :=
  by rfl

@[simp] lemma levelStepCost_base {U : Type*} (lStar : ℕ) (ω : MultilevelSampleSpace U) :
    levelStepCost lStar lStar ω = (2 ^ (lStar + 1) : ℝ) *
      (coupledMeetingTimeNat (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω.2.1 : ℝ) := by
  simp [levelStepCost_def]

@[simp] lemma levelStepCost_of_ne {U : Type*} {lStar l : ℕ} (hl : l ≠ lStar)
    (ω : MultilevelSampleSpace U) : levelStepCost lStar l ω = ((2 ^ (l + 1) + 2 ^ l : ℕ) : ℝ) *
      (max (coupledMeetingTimeNat (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2) (ω.2.2 l))
        (coupledMeetingTimeNat (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) (ω.2.2 l)) : ℝ) := by
  simp [levelStepCost_def, hl]

lemma levelStepCost_nonneg {U : Type*} (lStar l : ℕ) (ω : MultilevelSampleSpace U) :
    0 ≤ levelStepCost lStar l ω := by rw [levelStepCost_def]; split_ifs <;> positivity

/-- Single-replicate step-evaluation cost $\mathcal{C}(\omega)$ at random level $L(\omega)$. -/
noncomputable def singleReplicateCost {U : Type*} (lStar : ℕ) : MultilevelSampleSpace U → ℝ :=
  randomizedLevelCost lStar (levelStepCost lStar) Prod.fst

lemma singleReplicateCost_def {U : Type*} (lStar : ℕ) :
    singleReplicateCost (U := U) lStar =
      randomizedLevelCost lStar (levelStepCost lStar) Prod.fst := by rfl

@[simp] lemma singleReplicateCost_apply {U : Type*} (lStar : ℕ) (ω : MultilevelSampleSpace U) :
    singleReplicateCost lStar ω =
      randomizedLevelCost lStar (levelStepCost lStar) Prod.fst ω := by rfl

lemma singleReplicateCost_nonneg {U : Type*} (lStar : ℕ) (ω : MultilevelSampleSpace U) :
    0 ≤ singleReplicateCost lStar ω :=
  randomizedLevelCost_nonneg fun k ↦ levelStepCost_nonneg lStar (lStar + k) ω

/-- Total step-evaluation cost $\mathcal{C}_{\mathrm{ub}} = \sum_{j = 0}^{M - 1}
\mathcal{C}^{(j)}$ across $M$ replicates. -/
noncomputable def totalReplicateCost {U : Type*} (lStar M : ℕ)
    (ω : ℕ → MultilevelSampleSpace U) : ℝ :=
  ∑ j ∈ Finset.range M, singleReplicateCost lStar (ω j)

lemma totalReplicateCost_def {U : Type*} (lStar M : ℕ) :
    totalReplicateCost (U := U) lStar M =
      fun ω ↦ ∑ j ∈ Finset.range M, singleReplicateCost lStar (ω j) := by rfl

@[simp] lemma totalReplicateCost_apply {U : Type*} (lStar M : ℕ)
    (ω : ℕ → MultilevelSampleSpace U) :
    totalReplicateCost lStar M ω = ∑ j ∈ Finset.range M, singleReplicateCost lStar (ω j) := by rfl

theorem measurable_levelStepCost {U : Type*} [MeasurableSpace U] [MeasurableEq U]
    (lStar l : ℕ) : Measurable (levelStepCost (U := U) lStar l) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  by_cases hl : l = lStar
  · rw [hl]
    have hm0 := measurable_coupledMeetingTimeNat
      (fun n ↦ (measurable_base_coords (U := U) n).1)
      (fun n ↦ (measurable_base_coords (U := U) n).2)
    exact (by ext ω; simp : levelStepCost (U := U) lStar lStar = fun ω ↦ (2 ^ (lStar + 1) : ℝ) *
      (coupledMeetingTimeNat (fun n w ↦ (w n).1) (fun n w ↦ (w n).2) ω.2.1 : ℝ)) ▸
      measurable_const.mul ((hcast.comp hm0).comp (measurable_fst.comp measurable_snd))
  · have hmF := measurable_coupledMeetingTimeNat
      (fun n ↦ (measurable_four_coords (U := U) n).1)
      (fun n ↦ (measurable_four_coords (U := U) n).2.1)
    have hmC := measurable_coupledMeetingTimeNat
      (fun n ↦ (measurable_four_coords (U := U) n).2.2.1)
      (fun n ↦ (measurable_four_coords (U := U) n).2.2.2)
    have hmax := hcast.comp (hmF.max hmC)
    exact (by ext ω; simp [hl] : levelStepCost (U := U) lStar l =
      fun ω ↦ ((2 ^ (l + 1) + 2 ^ l : ℕ) : ℝ) * ((max (coupledMeetingTimeNat
        (fun n w ↦ (w n).1.1) (fun n w ↦ (w n).1.2) (ω.2.2 l)) (coupledMeetingTimeNat
        (fun n w ↦ (w n).2.1) (fun n w ↦ (w n).2.2) (ω.2.2 l)) : ℕ) : ℝ)) ▸
      measurable_const.mul
        (hmax.comp ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd)))

theorem indepFun_fst_levelStepCost {U : Type*} [MeasurableSpace U] [MeasurableEq U]
    {lStar : ℕ} {p : ℕ → ℝ} (hp : IsPositiveLevelPMF lStar p)
    (PStar : Measure (ℕ → U × U)) [IsProbabilityMeasure PStar]
    (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) [∀ l, IsProbabilityMeasure (PLevel l)]
    (l : ℕ) : IndepFun Prod.fst (levelStepCost lStar l) (multilevelMeasure p PStar PLevel) := by
  have hg_eq : levelStepCost (U := U) lStar l =
      (fun tr : MultilevelTrajectorySpace U ↦ levelStepCost lStar l (0, tr)) ∘ Prod.snd := by
    ext ⟨_, tr⟩; simp [levelStepCost_def]
  rw [hg_eq]; exact indepFun_fst_comp_snd_multilevelMeasure hp PStar PLevel
    ((measurable_levelStepCost lStar l).comp (measurable_const.prodMk measurable_id))

end CostDefs

section CostAndComplexityRegimes

private lemma coupledMeetingTimeNat_integrable_and_le_of_geom_tail {U Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → U}
    (hτ : Measurable (coupledMeetingTime X Y)) {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (htail : ∀ n : ℕ, 1 ≤ n → P.real {w | (n : ℕ∞) < coupledMeetingTime X Y w} ≤ C * ρ ^ n) :
    Integrable (fun w ↦ (coupledMeetingTimeNat X Y w : ℝ)) P ∧
      ∫ w, (coupledMeetingTimeNat X Y w : ℝ) ∂P ≤ 1 + C * ρ / (1 - ρ) := by
  have hm_real : Measurable (fun w ↦ (coupledMeetingTimeNat X Y w : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_coupledMeetingTimeNat_of_measurable hτ)
  have hfin := ae_coupledMeetingTime_lt_top_of_geom_tail hτ hρ0 hρ1 htail
  let ind : ℕ → Ω → ℝ := fun n w ↦
    {w' | ((n + 1 : ℕ) : ℕ∞) < coupledMeetingTime X Y w'}.indicator (fun _ ↦ (1 : ℝ)) w
  have hind_meas : ∀ n, Measurable (ind n) := fun n ↦
    measurable_const.indicator (measurableSet_natCast_lt_coupledMeetingTime hτ (n + 1))
  have hpt : ∀ᵐ w ∂P, (coupledMeetingTimeNat X Y w : ℝ) ≤ 1 + ∑' n : ℕ, ind n w := by
    filter_upwards [hfin] with w hw
    have hle1 : 1 ≤ coupledMeetingTimeNat X Y w := one_le_coupledMeetingTimeNat hw.ne
    let m : ℕ := coupledMeetingTimeNat X Y w - 1
    have hsum_ind : ∑' n : ℕ, ind n w = (m : ℝ) := by
      have hfin_supp : ∑' n : ℕ, ind n w = ∑ n ∈ Finset.range m, ind n w := by
        refine tsum_eq_sum fun n hn ↦ indicator_of_notMem (fun hlt ↦ ?_) _
        rw [Finset.mem_range, not_lt] at hn
        rw [mem_ofPred_eq, ← natCast_coupledMeetingTimeNat hw.ne, Nat.cast_lt] at hlt; omega
      rw [hfin_supp, Finset.sum_congr rfl fun n hn ↦ indicator_of_mem (by
          rw [mem_ofPred_eq, ← natCast_coupledMeetingTimeNat hw.ne, Nat.cast_lt]
          have := Finset.mem_range.mp hn; omega) _,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum_ind]; exact_mod_cast (show coupledMeetingTimeNat X Y w ≤ 1 + m by omega)
  have hnorm_le : ∀ n : ℕ, ∫⁻ w, ‖ind n w‖ₑ ∂P ≤ ENNReal.ofReal (C * ρ ^ (n + 1)) := fun n ↦ by
    have hS := measurableSet_natCast_lt_coupledMeetingTime hτ (n + 1)
    have heq : (fun w ↦ ‖ind n w‖ₑ) =
        {w | ((n + 1 : ℕ) : ℕ∞) < coupledMeetingTime X Y w}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext w; by_cases hw : ((n + 1 : ℕ) : ℕ∞) < coupledMeetingTime X Y w
      · have hm : w ∈ {w' | ((n + 1 : ℕ) : ℕ∞) < coupledMeetingTime X Y w'} := hw
        dsimp only [ind]; rw [indicator_of_mem hm, indicator_of_mem hm]; simp
      · have hm : w ∉ {w' | ((n + 1 : ℕ) : ℕ∞) < coupledMeetingTime X Y w'} := hw
        dsimp only [ind]; rw [indicator_of_notMem hm, indicator_of_notMem hm]; simp
    rw [heq, lintegral_indicator hS, setLIntegral_const, one_mul, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail (n + 1) (by omega))
  have hgeom : Summable (fun n : ℕ ↦ C * ρ ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (C * ρ)).congr fun n ↦ by
      rw [pow_succ]; ring
  have htsum_ne_top : (∑' n : ℕ, ∫⁻ w, ‖ind n w‖ₑ ∂P) ≠ ⊤ := by
    have hle := (tsum_le_tsum hnorm_le).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hC (pow_nonneg hρ0 _)) hgeom).symm
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have htsum_int_le : (∑' n : ℕ, ∫ w, ind n w ∂P) ≤ C * ρ / (1 - ρ) := by
    have hterm : ∀ n : ℕ, ∫ w, ind n w ∂P ≤ C * ρ ^ (n + 1) := fun n ↦ by
      dsimp only [ind]
      rw [integral_indicator (measurableSet_natCast_lt_coupledMeetingTime hτ (n + 1)),
        setIntegral_const, smul_eq_mul, mul_one]; exact htail (n + 1) (by omega)
    have hsum_eq : (∑' n : ℕ, C * ρ ^ (n + 1)) = C * ρ / (1 - ρ) := by
      rw [show (fun n : ℕ ↦ C * ρ ^ (n + 1)) = fun n : ℕ ↦ (C * ρ) * ρ ^ n from
        funext fun n ↦ by rw [pow_succ]; ring,
        tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
    exact ((Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ indicator_nonneg
      (fun _ _ ↦ zero_le_one) _) hterm hgeom).tsum_le_tsum hterm hgeom).trans_eq hsum_eq
  have hsum_int : Integrable (fun w ↦ ∑' n : ℕ, ind n w) P :=
    ⟨(Measurable.tsum hind_meas).aestronglyMeasurable,
      ((lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_eq
        (lintegral_tsum fun n ↦ (hind_meas n).eNorm.aemeasurable)).trans_lt htsum_ne_top.lt_top⟩
  have hint_dom : Integrable (fun w ↦ 1 + ∑' n : ℕ, ind n w) P := (integrable_const 1).add hsum_int
  have hint_τ : Integrable (fun w ↦ (coupledMeetingTimeNat X Y w : ℝ)) P :=
    hint_dom.mono' hm_real.aestronglyMeasurable (hpt.mono fun w hw ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hw)
  refine ⟨hint_τ, (integral_mono_ae hint_τ hint_dom hpt).trans ?_⟩
  rw [integral_add (integrable_const 1) hsum_int, integral_const, probReal_univ, one_smul,
    integral_tsum (fun n ↦ (hind_meas n).aestronglyMeasurable) htsum_ne_top]; linarith

variable {U : Type*} [MeasurableSpace U] [MeasurableEq U] {lStar : ℕ}
  {K : ℕ → Kernel U U} [∀ s, IsMarkovKernel (K s)] {π_lvl : ℕ → Measure U} {π : Measure U}
  {ν : ℕ → Measure U} [∀ s, IsProbabilityMeasure (ν s)]
  {νCheck : ℕ → Measure (U × U)} [∀ s, IsProbabilityMeasure (νCheck s)]
  {KCheck : ℕ → Kernel (U × U) (U × U)} [∀ s, IsMarkovKernel (KCheck s)]
  {νCheckPair : ℕ → Measure ((U × U) × (U × U))} [∀ l, IsProbabilityMeasure (νCheckPair l)]
  {KBar : ℕ → Kernel (U × U) (U × U)} [∀ l, IsMarkovKernel (KBar l)]
  {KCheckPair : ℕ → Kernel ((U × U) × (U × U)) ((U × U) × (U × U))}
  [∀ l, IsMarkovKernel (KCheckPair l)]
  {PStar : Measure (ℕ → U × U)}
  {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))} [∀ l, IsProbabilityMeasure (PLevel l)]
  {dtilde : U → U → ℝ} {V : U → ℝ} {β₁ β₂ ε : ℝ}

/-- Under `AssumptionA2`, `levelStepCost lStar (lStar + r)` is integrable with expected cost at
most `C_cost * (2 : ℝ) ^ (lStar + r)`, with `C_cost > 0` independent of `p`. -/
theorem levelStepCost_integrable_and_integral_le
    (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2)) :
    ∃ C_cost > 0, ∀ (p : ℕ → ℝ), IsPositiveLevelPMF lStar p →
      let μ := multilevelMeasure p PStar PLevel
      ∀ r : ℕ, Integrable (levelStepCost lStar (lStar + r)) μ ∧
        ∫ ω, levelStepCost lStar (lStar + r) ω ∂μ ≤ C_cost * (2 : ℝ) ^ (lStar + r) := by
  have _ : IsProbabilityMeasure PStar := by rw [hPStar]; infer_instance
  rcases hA2.geom_tails with ⟨C_star, ρ_star, hC_star, hρ_star0, hρ_star1, htail_star, _⟩
  obtain ⟨C_τ, ρ_τ, hC_τ, hρ_τ0, hρ_τ1, htails⟩ :=
    hA2.unconditional_fine_and_coarse_tails hPStar hPLevel hνPair hKBar hKCheckPair
  let B_star : ℝ := 1 + C_star * ρ_star / (1 - ρ_star)
  let B_lvl : ℝ := 1 + C_τ * ρ_τ / (1 - ρ_τ)
  let C_cost : ℝ := max (2 * B_star) (6 * B_lvl)
  have hBs : 0 < B_star := by positivity
  refine ⟨C_cost, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun p hp r ↦ ?_⟩
  let μ := multilevelMeasure p PStar PLevel
  have _ := hp.isProbabilityMeasure_multilevelMeasure PStar PLevel
  rcases r with _ | j
  · rw [Nat.add_zero]
    let X0 : ℕ → (ℕ → U × U) → U := fun n w ↦ (w n).1
    let Y0 : ℕ → (ℕ → U × U) → U := fun n w ↦ (w n).2
    have hτ0 := measurable_coupledMeetingTime
      (fun n ↦ (measurable_base_coords (U := U) n).1)
      (fun n ↦ (measurable_base_coords (U := U) n).2)
    obtain ⟨hi, hle⟩ := coupledMeetingTimeNat_integrable_and_le_of_geom_tail
      hτ0 hC_star.le hρ_star0.le hρ_star1 htail_star
    have hpull := integrable_and_integral_pullback
      (measurable_fst.comp measurable_snd) (multilevelMeasure_map_base hp PStar PLevel) hi
    rw [show levelStepCost (U := U) lStar lStar = fun ω ↦ (2 ^ (lStar + 1) : ℝ) *
        (coupledMeetingTimeNat X0 Y0 ω.2.1 : ℝ) by ext ω; simp [X0, Y0]]
    refine ⟨hpull.1.const_mul _, ?_⟩
    calc ∫ ω, (2 ^ (lStar + 1) : ℝ) * (coupledMeetingTimeNat X0 Y0 ω.2.1 : ℝ) ∂μ
        = (2 ^ (lStar + 1) : ℝ) * ∫ ω, (coupledMeetingTimeNat X0 Y0 ω.2.1 : ℝ) ∂μ :=
          integral_const_mul _ _
      _ = (2 ^ (lStar + 1) : ℝ) * ∫ w, (coupledMeetingTimeNat X0 Y0 w : ℝ) ∂PStar := by
          rw [show ∫ ω, (coupledMeetingTimeNat X0 Y0 ω.2.1 : ℝ) ∂μ =
            ∫ w, (coupledMeetingTimeNat X0 Y0 w : ℝ) ∂PStar from hpull.2]
      _ ≤ (2 ^ (lStar + 1) : ℝ) * B_star := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * B_star) * (2 : ℝ) ^ lStar := by rw [pow_succ]; ring
      _ ≤ C_cost * (2 : ℝ) ^ lStar := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · let l : ℕ := lStar + (j + 1)
    have hl : lStar + 1 ≤ l := by omega
    have hl_ne : l ≠ lStar := by omega
    let XF : ℕ → (ℕ → (U × U) × (U × U)) → U := fun n w ↦ (w n).1.1
    let YF : ℕ → (ℕ → (U × U) × (U × U)) → U := fun n w ↦ (w n).1.2
    let XC : ℕ → (ℕ → (U × U) × (U × U)) → U := fun n w ↦ (w n).2.1
    let YC : ℕ → (ℕ → (U × U) × (U × U)) → U := fun n w ↦ (w n).2.2
    have hτF := measurable_coupledMeetingTime
      (fun n ↦ (measurable_four_coords (U := U) n).1)
      (fun n ↦ (measurable_four_coords (U := U) n).2.1)
    have hτC := measurable_coupledMeetingTime
      (fun n ↦ (measurable_four_coords (U := U) n).2.2.1)
      (fun n ↦ (measurable_four_coords (U := U) n).2.2.2)
    obtain ⟨hiF, hleF⟩ := coupledMeetingTimeNat_integrable_and_le_of_geom_tail
      hτF hC_τ.le hρ_τ0.le hρ_τ1 (fun n hn ↦ (htails l n hl hn).1)
    obtain ⟨hiC, hleC⟩ := coupledMeetingTimeNat_integrable_and_le_of_geom_tail
      hτC hC_τ.le hρ_τ0.le hρ_τ1 (fun n hn ↦ (htails l n hl hn).2.1)
    let g : (ℕ → (U × U) × (U × U)) → ℝ := fun w ↦
      ((max (coupledMeetingTimeNat XF YF w) (coupledMeetingTimeNat XC YC w) : ℕ) : ℝ)
    have hg_eq : g = fun w ↦ max (coupledMeetingTimeNat XF YF w : ℝ)
        (coupledMeetingTimeNat XC YC w : ℝ) := funext fun _ ↦ Nat.mono_cast.map_max
    have hg_int : Integrable g (PLevel l) := by rw [hg_eq]; exact hiF.sup hiC
    have hg_le : ∫ w, g w ∂(PLevel l) ≤ 2 * B_lvl := by
      have hpt : ∀ w, g w ≤ (coupledMeetingTimeNat XF YF w : ℝ) +
          (coupledMeetingTimeNat XC YC w : ℝ) := fun w ↦ by
        rw [hg_eq]; exact max_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
          (le_add_of_nonneg_left (Nat.cast_nonneg _))
      calc ∫ w, g w ∂(PLevel l)
          ≤ ∫ w, ((coupledMeetingTimeNat XF YF w : ℝ) +
              (coupledMeetingTimeNat XC YC w : ℝ)) ∂(PLevel l) :=
            integral_mono hg_int (hiF.add hiC) hpt
        _ = (∫ w, (coupledMeetingTimeNat XF YF w : ℝ) ∂(PLevel l)) +
              ∫ w, (coupledMeetingTimeNat XC YC w : ℝ) ∂(PLevel l) := integral_add hiF hiC
        _ ≤ B_lvl + B_lvl := add_le_add hleF hleC
        _ = 2 * B_lvl := by ring
    have hpull := integrable_and_integral_pullback
      ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))
      (multilevelMeasure_map_level hp PStar PLevel l) hg_int
    change Integrable (levelStepCost lStar l) μ ∧
      ∫ ω, levelStepCost lStar l ω ∂μ ≤ C_cost * (2 : ℝ) ^ l
    rw [show levelStepCost (U := U) lStar l =
        fun ω ↦ ((2 ^ (l + 1) + 2 ^ l : ℕ) : ℝ) * g (ω.2.2 l) by
      ext ω; simp [levelStepCost_of_ne hl_ne, g, XF, YF, XC, YC]]
    refine ⟨hpull.1.const_mul _, ?_⟩
    have h2 : ((2 ^ (l + 1) + 2 ^ l : ℕ) : ℝ) = 3 * (2 : ℝ) ^ l := by
      push_cast; rw [pow_succ]; ring
    calc ∫ ω, ((2 ^ (l + 1) + 2 ^ l : ℕ) : ℝ) * g (ω.2.2 l) ∂μ
        = ((2 ^ (l + 1) + 2 ^ l : ℕ) : ℝ) * ∫ ω, g (ω.2.2 l) ∂μ := integral_const_mul _ _
      _ = ((2 ^ (l + 1) + 2 ^ l : ℕ) : ℝ) * ∫ w, g w ∂(PLevel l) := by
          rw [show ∫ ω, g (ω.2.2 l) ∂μ = ∫ w, g w ∂(PLevel l) from hpull.2]
      _ ≤ (3 * (2 : ℝ) ^ l) * (2 * B_lvl) := by
          rw [h2]; exact mul_le_mul_of_nonneg_left hg_le (by positivity)
      _ = (6 * B_lvl) * (2 : ℝ) ^ l := by ring
      _ ≤ C_cost * (2 : ℝ) ^ l := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Finite expected cost and finite variance regime** ($1 < \mathrm{rate} < 2\min(\beta_1,
\beta_2 / 2)$): under `1 < 2 * min β₁ (β₂ / 2)`, `timeAvgSingleTermEstimator` is unbiased with
finite variance `≤ V_var` AND `singleReplicateCost` is integrable with expected cost `≤ B_cost`. -/
theorem timeAvg_finite_expected_cost_and_variance {rate : ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀)
    (hrate1 : 1 < rate) (hrate_lt : rate < 2 * min β₁ (β₂ / 2)) :
    let p := geometricLevelPMF lStar rate
    let μ := multilevelMeasure p PStar PLevel
    IsPositiveLevelPMF lStar p ∧ IsProbabilityMeasure μ ∧
      (∃ B_cost > 0, Integrable (singleReplicateCost lStar) μ ∧
        ∫ ω, singleReplicateCost lStar ω ∂μ ≤ B_cost) ∧
      ∀ (φ : U → ℝ), IsBoundedLipschitz dtilde φ → ∀ {k m : ℕ}, k ≤ m →
        Integrable (timeAvgSingleTermEstimator lStar p φ k m) μ ∧
        ∫ ω, timeAvgSingleTermEstimator lStar p φ k m ω ∂μ = measureEval π φ ∧
        estimatorBias (timeAvgSingleTermEstimator lStar p φ k m) (measureEval π φ) μ = 0 ∧
        MemLp (timeAvgSingleTermEstimator lStar p φ k m) 2 μ ∧
        ∃ V_var > 0, variance (timeAvgSingleTermEstimator lStar p φ k m) μ ≤ V_var := by
  have _ : IsProbabilityMeasure PStar := by rw [hPStar]; infer_instance
  have hrate0 : 0 < rate := lt_trans zero_lt_one hrate1
  let p := geometricLevelPMF lStar rate
  let μ := multilevelMeasure p PStar PLevel
  have hp : IsPositiveLevelPMF lStar p := isPositiveLevelPMF_geometricLevelPMF lStar hrate0
  have _ := hp.isProbabilityMeasure_multilevelMeasure PStar PLevel
  obtain ⟨C_cost, hC_cost, hcost⟩ :=
    levelStepCost_integrable_and_integral_le hA2 hPStar hPLevel hνPair hKBar hKCheckPair
  obtain ⟨_, _, hall⟩ := remark_time_avg_geometricLevelPMF hA1 hA2 hA3 hA4 hA5 hPStar hPLevel
    hν hνPair hKBar hKCheck hKCheck_diag hKCheckPair hν_mom hrate0 hrate_lt
  let B_cost : ℝ := C_cost * (2 : ℝ) ^ lStar * (1 - (2 : ℝ) ^ (-rate)) /
    (1 - (2 : ℝ) ^ (1 - rate))
  have hB_pos : 0 < B_cost := div_pos (mul_pos (mul_pos hC_cost (pow_pos zero_lt_two _))
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hrate0))))
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
  have hprob := multilevelMeasure_real_preimage_fst hp PStar PLevel
  exact ⟨hp, inferInstance, ⟨B_cost, hB_pos,
    integrable_randomizedLevelCost_geometricLevelPMF hrate1 measurable_fst hprob
      (fun r ↦ indepFun_fst_levelStepCost hp PStar PLevel (lStar + r))
      (fun r ↦ (hcost p hp r).1)
      (fun r ↦ Filter.Eventually.of_forall fun ω ↦ levelStepCost_nonneg lStar (lStar + r) ω)
      (fun r ↦ (hcost p hp r).2),
    integral_randomizedLevelCost_geometricLevelPMF_le hrate1 measurable_fst hprob
      (fun r ↦ indepFun_fst_levelStepCost hp PStar PLevel (lStar + r))
      (fun r ↦ (hcost p hp r).1)
      (fun r ↦ Filter.Eventually.of_forall fun ω ↦ levelStepCost_nonneg lStar (lStar + r) ω)
      (fun r ↦ (hcost p hp r).2)⟩, hall⟩

/-- **Finite expected cost and finite variance for `singleTermEstimator`** when
$1 < \mathrm{rate} < 2 \min(\beta_1, \beta_2 / 2)$. -/
theorem singleTerm_finite_expected_cost_and_variance {rate : ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀)
    (hrate1 : 1 < rate) (hrate_lt : rate < 2 * min β₁ (β₂ / 2)) :
    let p := geometricLevelPMF lStar rate
    let μ := multilevelMeasure p PStar PLevel
    IsPositiveLevelPMF lStar p ∧ IsProbabilityMeasure μ ∧
      (∃ B_cost > 0, Integrable (singleReplicateCost lStar) μ ∧
        ∫ ω, singleReplicateCost lStar ω ∂μ ≤ B_cost) ∧
      ∀ (φ : U → ℝ), IsBoundedLipschitz dtilde φ → ∀ k : ℕ,
        Integrable (singleTermEstimator lStar p φ k) μ ∧
        ∫ ω, singleTermEstimator lStar p φ k ω ∂μ = measureEval π φ ∧
        estimatorBias (singleTermEstimator lStar p φ k) (measureEval π φ) μ = 0 ∧
        MemLp (singleTermEstimator lStar p φ k) 2 μ ∧
        ∃ V_var > 0, variance (singleTermEstimator lStar p φ k) μ ≤ V_var := by
  obtain ⟨hp, hprob_μ, hcost, hall⟩ := timeAvg_finite_expected_cost_and_variance
    hA1 hA2 hA3 hA4 hA5 hPStar hPLevel hν hνPair hKBar hKCheck hKCheck_diag hKCheckPair hν_mom
    hrate1 hrate_lt
  exact ⟨hp, hprob_μ, hcost, fun φ hφ k ↦ by
    simpa only [timeAvgSingleTermEstimator_self] using hall φ hφ (le_rfl : k ≤ k)⟩

/-- **$\mathcal{O}(1 + \varepsilon_{\mathrm{tol}}^{-2})$ MSE and expected-cost complexity**
for `avgTimeAvgEstimator` across i.i.d. replicates under `multilevelIIDMeasure` when
$1 < \mathrm{rate} < 2\min(\beta_1, \beta_2 / 2)$. -/
theorem avgTimeAvgEstimator_mse_and_expected_cost_le {rate tol : ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀)
    (hrate1 : 1 < rate) (hrate_lt : rate < 2 * min β₁ (β₂ / 2)) (htol : 0 < tol)
    {φ : U → ℝ} (hφ : IsBoundedLipschitz dtilde φ) {k m : ℕ} (hk : k ≤ m) :
    let p := geometricLevelPMF lStar rate
    let μ_iid := multilevelIIDMeasure p PStar PLevel
    ∃ (M : ℕ) (B_tot : ℝ), 1 ≤ M ∧ 0 < B_tot ∧
      estimatorBias (avgTimeAvgEstimator lStar p φ k m M) (measureEval π φ) μ_iid = 0 ∧
      meanSquaredError (avgTimeAvgEstimator lStar p φ k m M) (measureEval π φ) μ_iid ≤
        tol ^ 2 ∧
      Integrable (totalReplicateCost lStar M) μ_iid ∧
      ∫ ω, totalReplicateCost lStar M ω ∂μ_iid ≤ B_tot * (1 + 1 / tol ^ 2) := by
  obtain ⟨_, hprob_μ, ⟨B_cost, hB_pos, hcost_int, hcost_le⟩, hall⟩ :=
    timeAvg_finite_expected_cost_and_variance hA1 hA2 hA3 hA4 hA5 hPStar hPLevel hν hνPair hKBar
      hKCheck hKCheck_diag hKCheckPair hν_mom hrate1 hrate_lt
  obtain ⟨_, hmean, _, hmem2, V_var, hV_pos, hvar⟩ := hall φ hφ hk
  let p := geometricLevelPMF lStar rate
  let μ := multilevelMeasure p PStar PLevel
  let μ_iid := multilevelIIDMeasure p PStar PLevel
  have _ := hprob_μ
  have hm_est : Measurable (timeAvgSingleTermEstimator lStar p φ k m) := by
    rw [timeAvgSingleTermEstimator_def]; exact measurable_rheeGlynnSingleTerm measurable_fst
      fun r ↦ measurable_multilevelTimeAvgIncrement lStar
        (isBoundedLipschitz_iff.mp hφ).1.measurable k m (lStar + r)
  have hmap : ∀ j : ℕ, μ_iid.map (fun ω ↦ ω j) = μ := fun j ↦ by
    dsimp only [μ_iid]; rw [multilevelIIDMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) j
  have hprob_iid : IsProbabilityMeasure μ_iid := ⟨by
    have h0 := congrArg (fun ν : Measure (MultilevelSampleSpace U) ↦ ν Set.univ) (hmap 0)
    rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, Set.preimage_univ] at h0
    exact h0.trans measure_univ⟩
  let M : ℕ := ⌈V_var / tol ^ 2⌉₊
  obtain ⟨hM1, _⟩ := div_ceil_div_sq_le hV_pos htol
  have hθ_j : ∀ j : ℕ, rheeGlynnSingleTerm lStar p (fun ω : ℕ → MultilevelSampleSpace U ↦ (ω j).1)
      (fun l ω ↦ multilevelTimeAvgIncrement lStar φ k m l (ω j)) =
        timeAvgSingleTermEstimator lStar p φ k m ∘ (fun ω ↦ ω j) := fun j ↦ by
    ext ω; simp [timeAvgSingleTermEstimator_def, rheeGlynnSingleTerm_def]
  have hp_j : ∀ j : ℕ, MemLp (rheeGlynnSingleTerm lStar p
        (fun ω : ℕ → MultilevelSampleSpace U ↦ (ω j).1)
        (fun l ω ↦ multilevelTimeAvgIncrement lStar φ k m l (ω j))) 2 μ_iid ∧
      (∫ ω, rheeGlynnSingleTerm lStar p (fun ω : ℕ → MultilevelSampleSpace U ↦ (ω j).1)
          (fun l ω ↦ multilevelTimeAvgIncrement lStar φ k m l (ω j)) ω ∂μ_iid =
        measureEval π φ) ∧
      variance (rheeGlynnSingleTerm lStar p (fun ω : ℕ → MultilevelSampleSpace U ↦ (ω j).1)
          (fun l ω ↦ multilevelTimeAvgIncrement lStar φ k m l (ω j))) μ_iid ≤ V_var :=
    fun j ↦ by
      rw [hθ_j j]
      have hpull := memLp_two_and_integrals_pullback (measurable_pi_apply j) (hmap j) hmem2
      have hvar_eq : variance (timeAvgSingleTermEstimator lStar p φ k m ∘ (fun ω ↦ ω j)) μ_iid =
          variance (timeAvgSingleTermEstimator lStar p φ k m) μ := by
        rw [← hmap j, variance_map hm_est.aemeasurable (measurable_pi_apply j).aemeasurable]
      exact ⟨hpull.1, hpull.2.1.trans hmean, hvar_eq ▸ hvar⟩
  have hindep_j : iIndepFun (fun j (ω : ℕ → MultilevelSampleSpace U) ↦
      timeAvgSingleTermEstimator lStar p φ k m (ω j)) μ_iid := by
    dsimp only [μ_iid]; rw [multilevelIIDMeasure_def]; exact iIndepFun_infinitePi fun _ ↦ hm_est
  let E_cost : ℝ := ∫ ω, singleReplicateCost lStar ω ∂μ
  have hcomp := meanSquaredError_mcSampleMean_ceil_le_and_cost_le hV_pos htol
    (integral_nonneg (singleReplicateCost_nonneg lStar)) hcost_le (fun j _ ↦ (hp_j j).1)
    (fun j _ ↦ (hp_j j).2.1) (fun j _ ↦ (hp_j j).2.2) fun i _ j _ hij ↦ by
      rw [hθ_j i, hθ_j j]; exact hindep_j.indepFun hij
  have havg_eq : avgTimeAvgEstimator lStar p φ k m M = fun ω ↦ mcSampleMean M (fun j ↦
      rheeGlynnSingleTerm lStar p (fun ω : ℕ → MultilevelSampleSpace U ↦ (ω j).1)
        (fun l ω ↦ multilevelTimeAvgIncrement lStar φ k m l (ω j)) ω) := by
    ext ω; simp only [avgTimeAvgEstimator_apply, timeAvgSingleTermEstimator_apply,
      rheeGlynnSingleTerm_def]
  have hcost_j := fun j ↦
    integrable_and_integral_pullback (measurable_pi_apply j) (hmap j) hcost_int
  have htot_eq : ∫ ω, totalReplicateCost lStar M ω ∂μ_iid = (M : ℝ) * E_cost := by
    rw [totalReplicateCost_def, integral_finsetSum (Finset.range M) fun j _ ↦ (hcost_j j).1,
      Finset.sum_congr rfl fun j _ ↦ (hcost_j j).2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  refine ⟨M, B_cost * max 1 V_var, hM1, mul_pos hB_pos (lt_of_lt_of_le zero_lt_one
      (le_max_left _ _)),
    havg_eq ▸ estimatorBias_mcSampleMean_rheeGlynnSingleTerm_eq_zero hM1
      (fun j _ ↦ (hp_j j).1.integrable one_le_two) (fun j _ ↦ (hp_j j).2.1),
    havg_eq ▸ hcomp.1, totalReplicateCost_def lStar M ▸
      integrable_finsetSum (Finset.range M) fun j _ ↦ (hcost_j j).1, htot_eq ▸ hcomp.2⟩

/-- **$\mathcal{O}(1 + \varepsilon_{\mathrm{tol}}^{-2})$ MSE and expected-cost complexity**
for `avgSingleTermEstimator`. -/
theorem avgSingleTermEstimator_mse_and_expected_cost_le {rate tol : ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀)
    (hrate1 : 1 < rate) (hrate_lt : rate < 2 * min β₁ (β₂ / 2)) (htol : 0 < tol)
    {φ : U → ℝ} (hφ : IsBoundedLipschitz dtilde φ) (k : ℕ) :
    let p := geometricLevelPMF lStar rate
    let μ_iid := multilevelIIDMeasure p PStar PLevel
    ∃ (M : ℕ) (B_tot : ℝ), 1 ≤ M ∧ 0 < B_tot ∧
      estimatorBias (avgSingleTermEstimator lStar p φ k M) (measureEval π φ) μ_iid = 0 ∧
      meanSquaredError (avgSingleTermEstimator lStar p φ k M) (measureEval π φ) μ_iid ≤ tol ^ 2 ∧
      Integrable (totalReplicateCost lStar M) μ_iid ∧
      ∫ ω, totalReplicateCost lStar M ω ∂μ_iid ≤ B_tot * (1 + 1 / tol ^ 2) := by
  simpa only [avgTimeAvgEstimator_self] using
    avgTimeAvgEstimator_mse_and_expected_cost_le hA1 hA2 hA3 hA4 hA5 hPStar hPLevel hν hνPair hKBar
      hKCheck hKCheck_diag hKCheckPair hν_mom hrate1 hrate_lt htol hφ (le_rfl : k ≤ k)

/-- **High-probability finite cost and finite variance regime** for arbitrary
$\beta_1, \beta_2 > 0$: using `p = geometricLevelPMF lStar (min β₁ (β₂ / 2))`,
`timeAvgSingleTermEstimator` is unbiased with finite variance and `singleReplicateCost` is finite
with arbitrarily high probability: $\forall \delta > 0, \exists K > 0, \mu(\{\mathcal{C} > K\})
\le \delta$. -/
theorem timeAvg_high_prob_finite_cost_and_variance
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀) :
    let rate : ℝ := min β₁ (β₂ / 2)
    let p := geometricLevelPMF lStar rate
    let μ := multilevelMeasure p PStar PLevel
    IsPositiveLevelPMF lStar p ∧ IsProbabilityMeasure μ ∧
      (∀ δ > 0, ∃ K_bd > 0, μ.real {ω | K_bd < singleReplicateCost lStar ω} ≤ δ) ∧
      ∀ (φ : U → ℝ), IsBoundedLipschitz dtilde φ → ∀ {k m : ℕ}, k ≤ m →
        Integrable (timeAvgSingleTermEstimator lStar p φ k m) μ ∧
        ∫ ω, timeAvgSingleTermEstimator lStar p φ k m ω ∂μ = measureEval π φ ∧
        estimatorBias (timeAvgSingleTermEstimator lStar p φ k m) (measureEval π φ) μ = 0 ∧
        MemLp (timeAvgSingleTermEstimator lStar p φ k m) 2 μ := by
  have _ : IsProbabilityMeasure PStar := by rw [hPStar]; infer_instance
  have hrate : 0 < min β₁ (β₂ / 2) := lt_min hA4.β₁_pos (half_pos hA5.β₂_pos)
  obtain ⟨hp, hprob_μ, hall⟩ := remark_time_avg_geometricLevelPMF hA1 hA2 hA3 hA4 hA5
    hPStar hPLevel hν hνPair hKBar hKCheck hKCheck_diag hKCheckPair hν_mom hrate (by linarith)
  obtain ⟨_, _, hcost⟩ :=
    levelStepCost_integrable_and_integral_le hA2 hPStar hPLevel hνPair hKBar hKCheckPair
  let p := geometricLevelPMF lStar (min β₁ (β₂ / 2))
  have _ := hprob_μ
  refine ⟨hp, hprob_μ, fun δ hδ ↦ ?_, fun φ hφ {k m} hk ↦
    let ⟨h1, h2, h3, h4, _⟩ := hall φ hφ hk; ⟨h1, h2, h3, h4⟩⟩
  simpa only [← singleReplicateCost_def] using
    exists_measureReal_gt_randomizedLevelCost_le hrate hδ measurable_fst
      (multilevelMeasure_real_preimage_fst hp PStar PLevel)
      (fun r ↦ indepFun_fst_levelStepCost hp PStar PLevel (lStar + r))
      (fun r ↦ (hcost p hp r).1)
      (fun r ↦ Filter.Eventually.of_forall fun ω ↦ levelStepCost_nonneg lStar (lStar + r) ω)
      (fun r ↦ (hcost p hp r).2)

/-- **High-probability finite cost and finite variance for `singleTermEstimator`** for arbitrary
$\beta_1, \beta_2 > 0$. -/
theorem singleTerm_high_prob_finite_cost_and_variance
    (hA1 : AssumptionA1 lStar K π_lvl V) (hA2 : AssumptionA2 lStar PStar KCheckPair)
    (hA3 : AssumptionA3 lStar K dtilde) (hA4 : AssumptionA4 lStar K π_lvl π β₁)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hPStar : PStar = markovChainLaw (laggedCoupledInit (νCheck lStar) (K lStar)) (KCheck lStar))
    (hPLevel : ∀ l, lStar + 1 ≤ l →
      PLevel l = markovChainLaw (fourChainLaggedInit (νCheckPair l) (KBar l)) (KCheckPair l))
    (hν : ∀ s, lStar ≤ s → IsCoupling (νCheck s) (ν s) (ν s))
    (hνPair : ∀ l, lStar + 1 ≤ l → IsCoupling (νCheckPair l) (νCheck l) (νCheck (l - 1)))
    (hKBar : ∀ l, lStar + 1 ≤ l → ∀ q, IsCoupling (KBar l q) (K l q.1) (K (l - 1) q.2))
    (hKCheck : ∀ s, lStar ≤ s → ∀ p, IsCoupling (KCheck s p) (K s p.1) (K s p.2))
    (hKCheck_diag : ∀ s, lStar ≤ s → ∀ u, KCheck s (u, u) {p | p.1 ≠ p.2} = 0)
    (hKCheckPair : ∀ l, lStar + 1 ≤ l → ∀ z,
      IsCoupling (KCheckPair l z) (KCheck l z.1) (KCheck (l - 1) z.2))
    (hν_mom : ∃ M₀ : ℝ, ∀ s, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀) :
    let rate : ℝ := min β₁ (β₂ / 2)
    let p := geometricLevelPMF lStar rate
    let μ := multilevelMeasure p PStar PLevel
    IsPositiveLevelPMF lStar p ∧ IsProbabilityMeasure μ ∧
      (∀ δ > 0, ∃ K_bd > 0, μ.real {ω | K_bd < singleReplicateCost lStar ω} ≤ δ) ∧
      ∀ (φ : U → ℝ), IsBoundedLipschitz dtilde φ → ∀ k : ℕ,
        Integrable (singleTermEstimator lStar p φ k) μ ∧
        ∫ ω, singleTermEstimator lStar p φ k ω ∂μ = measureEval π φ ∧
        estimatorBias (singleTermEstimator lStar p φ k) (measureEval π φ) μ = 0 ∧
        MemLp (singleTermEstimator lStar p φ k) 2 μ := by
  obtain ⟨hp, hprob_μ, hcost, hall⟩ := timeAvg_high_prob_finite_cost_and_variance
    hA1 hA2 hA3 hA4 hA5 hPStar hPLevel hν hνPair hKBar hKCheck hKCheck_diag hKCheckPair hν_mom
  exact ⟨hp, hprob_μ, hcost, fun φ hφ k ↦ by
    simpa only [timeAvgSingleTermEstimator_self] using hall φ hφ (le_rfl : k ≤ k)⟩

end CostAndComplexityRegimes

end Papers.arxiv_2206_07202
