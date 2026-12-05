module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Baichuan Mo, Haris N.
   Koutsopoulos, Shenhao Wang, Jinhua Zhao, "Transit Frequency Setting Problem with Demand
   Uncertainty", arXiv:2204.12666 (v1), https://arxiv.org/abs/2204.12666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Field
public import Papers.arxiv_2204_12666.RobustCounterpart

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.Tendsto

/-!
# Transit Downsizing (TD), Suboptimality Bounds, and CTA Route 49 / X49 Instantiation

Formalization of Section 3.5 (robust sparsity extension of Proposition 1, Lemma 2, Definition of
the dimensionality reduction function, and Proposition 2) and Section 4.1 (CTA Route 49 / X49
parameters and joint intended-domain non-vacuity) of `arXiv:2204.12666v1`:

1. **Exact sparsity reduction for `(RO')`** (`prop:sparsity`, line 424):
   `TransitLine.adaptiveRobustOptVal_eq_posFlowSet`, proving that removing zero-mean,
   zero-deviation flows preserves the exact optimal objective value of `(RO')`.
2. **Heuristic Transit Downsizing `\tilde{\mathcal{F}}(\epsilon)` and Dimensionality Reduction
   Function `f(\epsilon)`**: `TransitLine.heuristicReducedFlows`, `TransitLine.dimReductionCount`,
   together with all defining properties (`dimReductionCount_zero_of_pos`,
   `tendsto_dimReductionCount_atTop`, `dimReductionCount_mono`, `dimReductionCount_le_card`).
3. **Unit-loss bound (Lemma 2, `lemma:unit_loss_bound`)**:
   `TransitLine.adaptiveRobustOptVal_sub_le_sharp` (`Z^*(F_1) - Z^*(F_2) \le M \ell`) and
   `TransitLine.unit_loss_bound` (`Z^*(F_1) - Z^*(F_2) \le 2 M \ell`).
4. **Finite-loss bound (Proposition 2, `prop:finite_loss_bound`)**:
   `TransitLine.downsizingLossBound` (`\Lambda(\epsilon) = 2 M \ell f(\epsilon)`),
   `TransitLine.finite_loss_bound`
   (`Z^*(F) - Z^*(\tilde{\mathcal{F}}(\epsilon)) \le \Lambda(\epsilon)`),
   `TransitLine.downsizingLossBound_zero`, and `TransitLine.downsizingLossBound_mono`.
5. **CTA Route 49 / X49 Instantiation (`tab:model_parameter`) & Joint Non-Vacuity**:
   `ctaRoute49X49`, `ctaRoute49X49_isPhysical`, `ctaRoute49X49_stop_counts`, and
   `joint_intended_domain_nonvacuity`.

## Main declarations

- `Papers.«arxiv-2204.12666».TransitLine.adaptiveRobustOptVal_eq_posFlowSet`.
- `Papers.«arxiv-2204.12666».TransitLine.heuristicReducedFlows`,
  `Papers.«arxiv-2204.12666».TransitLine.dimReductionCount`,
  `Papers.«arxiv-2204.12666».TransitLine.dimReductionCount_zero_of_pos`,
  `Papers.«arxiv-2204.12666».TransitLine.tendsto_dimReductionCount_atTop`,
  `Papers.«arxiv-2204.12666».TransitLine.dimReductionCount_mono`,
  `Papers.«arxiv-2204.12666».TransitLine.dimReductionCount_le_card`.
- `Papers.«arxiv-2204.12666».TransitLine.maxUpperDemand`,
  `Papers.«arxiv-2204.12666».TransitLine.adaptiveRobustOptVal_sub_le_sharp`,
  `Papers.«arxiv-2204.12666».TransitLine.unit_loss_bound`.
- `Papers.«arxiv-2204.12666».TransitLine.downsizingLossBound`,
  `Papers.«arxiv-2204.12666».TransitLine.finite_loss_bound`,
  `Papers.«arxiv-2204.12666».TransitLine.downsizingLossBound_zero`,
  `Papers.«arxiv-2204.12666».TransitLine.downsizingLossBound_mono`.
- `Papers.«arxiv-2204.12666».ctaRoute49X49`,
  `Papers.«arxiv-2204.12666».ctaRoute49X49_isPhysical`,
  `Papers.«arxiv-2204.12666».ctaRoute49X49_stop_counts`,
  `Papers.«arxiv-2204.12666».joint_intended_domain_nonvacuity`.

## Source correspondence

Corresponds to Section 3.5 (`\label{prop:sparsity}`, `\label{lemma:unit_loss_bound}`,
`\label{prop:finite_loss_bound}`) and Section 4.1 (`\label{tab:model_parameter}`) of
`main.tex` (`arXiv:2204.12666v1`).

## Formalization notes

See `README.md#formalization-notes` regarding the citation of `(RO)` vs. `(RO')` in
Section 3.5 (`lemma:unit_loss_bound` and `prop:finite_loss_bound`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12666

namespace TransitLine

/-! ### Exact Sparsity Reduction for Adaptive `(RO')` (`prop:sparsity`, line 424) -/

/-- **Proposition 1 (`prop:sparsity`) for `(RO')`**: if every flow in `F` with nonpositive mean
demand `\mu_f \le 0` has `\mu_f = 0` and `\sigma_f = 0`, then solving `(RO')` on `F` yields the
exact same optimal objective value as solving `(RO')` on
`\bar{\mathcal{F}} = \{f \in F : \mu_f > 0\}`. -/
theorem adaptiveRobustOptVal_eq_posFlowSet (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ)
    (hμ : ∀ f ∈ F, 0 ≤ μ f) (hσ0 : ∀ f ∈ F, μ f = 0 → σ f = 0) :
    net.adaptiveRobustOptVal F budget maxPatterns gamma penaltyM μ σ Γ =
      net.adaptiveRobustOptVal (net.posFlowSet F μ) budget maxPatterns gamma penaltyM μ σ Γ := by
  classical
  rw [adaptiveRobustOptVal_def, adaptiveRobustOptVal_def]
  congr 1
  ext α
  simp only [Set.mem_ofPred_eq]
  have hzero_outside : ∀ f ∈ F, f ∉ net.posFlowSet F μ → μ f = 0 ∧ σ f = 0 := by
    intro f hfF hfpos
    have hle : μ f ≤ 0 := by
      by_contra hgt
      exact hfpos (mem_posFlowSet_iff.mpr ⟨hfF, not_le.mp hgt⟩)
    have hμ0 : μ f = 0 := le_antisymm hle (hμ f hfF)
    exact ⟨hμ0, hσ0 f hfF hμ0⟩
  constructor
  · rintro ⟨x, boarding, hfeas⟩
    refine ⟨x, boarding, ⟨hfeas.1, fun ζ hζ ↦ ?_,
      fun p v s hs τ ↦ (net.vehicleLoad_mono_subset (posFlowSet_subset _ _ _)
        hfeas.2.2.2.2 p v s τ).trans (hfeas.2.2.1 p v s hs τ),
      fun f hf ζ hζ ↦ hfeas.2.2.2.1 f (posFlowSet_subset _ _ _ hf) _
        (extend_zero_mem_zetaUncertaintySet (posFlowSet_subset _ _ _) hζ) |>.trans_eq (by
          simp [hf]),
      fun f hf ↦ hfeas.2.2.2.2 f (posFlowSet_subset _ _ _ hf)⟩⟩
    let ζ' : PassengerFlow net.numStops net.horizon → ℝ :=
      fun f ↦ if f ∈ net.posFlowSet F μ then ζ f else 0
    have hζ' : ζ' ∈ zetaUncertaintySet F Γ :=
      extend_zero_mem_zetaUncertaintySet (posFlowSet_subset _ _ _) hζ
    have hle := hfeas.2.1 ζ' hζ'
    have hobj_eq : net.adaptiveScenarioObj F gamma penaltyM μ σ boarding ζ' =
        net.adaptiveScenarioObj (net.posFlowSet F μ) gamma penaltyM μ σ boarding ζ := by
      rw [adaptiveScenarioObj_def, adaptiveScenarioObj_def, nominalObj_def, nominalObj_def]
      have hs1 :
          ∑ f ∈ F, ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
            ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
              (net.waitTime f.period τ f.origin f.dest p v +
                gamma * net.inVehicleTime f.origin f.dest p) * boarding f τ p v =
          ∑ f ∈ net.posFlowSet F μ, ∑ v : net.Vehicle,
            ∑ p ∈ net.patternsServing f.origin f.dest,
              ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
                (net.waitTime f.period τ f.origin f.dest p v +
                  gamma * net.inVehicleTime f.origin f.dest p) * boarding f τ p v := by
        refine (Finset.sum_subset (posFlowSet_subset _ _ _) fun f hfF hfpos ↦ ?_).symm
        obtain ⟨hμ0, hσ0'⟩ := hzero_outside f hfF hfpos
        have hcons0 := hfeas.2.2.2.1 f hfF ζ' hζ'
        have hserved0 : net.servedFlow boarding f = 0 :=
          le_antisymm (by simpa [hμ0, hσ0'] using hcons0)
            (net.servedFlow_nonneg (hfeas.2.2.2.2 f hfF))
        rw [servedFlow_def] at hserved0
        have hb0 : ∀ v : net.Vehicle, ∀ p ∈ net.patternsServing f.origin f.dest,
            ∀ τ ∈ net.eligibleDepartures f.origin f.dest p f.period, boarding f τ p v = 0 := by
          intro v p hp τ hτ
          have hv := (Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦
            Finset.sum_nonneg fun p' _ ↦ Finset.sum_nonneg fun τ' _ ↦
              hfeas.2.2.2.2 f hfF τ' p' v').mp hserved0 v (Finset.mem_univ v)
          have hp' := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦
            Finset.sum_nonneg fun τ' _ ↦
              hfeas.2.2.2.2 f hfF τ' p' v).mp hv p hp
          exact (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ ↦
            hfeas.2.2.2.2 f hfF τ' p v).mp hp' τ hτ
        exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun p hp ↦
          Finset.sum_eq_zero fun τ hτ ↦ mul_eq_zero_of_right _ (hb0 v p hp τ hτ)
      have hs2 :
          ∑ f ∈ F, (μ f + σ f * ζ' f - net.servedFlow boarding f) =
          ∑ f ∈ net.posFlowSet F μ, (μ f + σ f * ζ f - net.servedFlow boarding f) := by
        rw [← Finset.sum_subset (posFlowSet_subset _ _ _)]
        · refine Finset.sum_congr rfl fun f hf ↦ ?_
          simp only [ζ', hf, ↓reduceIte]
        · intro f hfF hfpos
          obtain ⟨hμ0, hσ0'⟩ := hzero_outside f hfF hfpos
          have hcons0 := hfeas.2.2.2.1 f hfF ζ' hζ'
          have hserved0 : net.servedFlow boarding f = 0 :=
            le_antisymm (by simpa [hμ0, hσ0'] using hcons0)
              (net.servedFlow_nonneg (hfeas.2.2.2.2 f hfF))
          simp only [hμ0, hσ0', hserved0, zero_mul, add_zero, sub_self]
      rw [hs1, hs2]
    linarith
  · rintro ⟨x, boarding, hfeas⟩
    let boarding' : PassengerFlow net.numStops net.horizon →
        Fin net.horizon → net.Pattern → net.Vehicle → ℝ :=
      fun f τ p v ↦ if f ∈ net.posFlowSet F μ then boarding f τ p v else 0
    have hserved_eq : ∀ f, net.servedFlow boarding' f =
        if f ∈ net.posFlowSet F μ then net.servedFlow boarding f else 0 := by
      intro f
      by_cases hf : f ∈ net.posFlowSet F μ <;>
        simp only [boarding', hf, ↓reduceIte, servedFlow_def, Finset.sum_const_zero]
    refine ⟨x, boarding', ⟨hfeas.1, fun ζ hζ ↦ ?_, fun p v s hs τ ↦ ?_,
      fun f hfF ζ hζ ↦ ?_, fun f _ τ p v ↦ ?_⟩⟩
    · have hζ_sub : ζ ∈ zetaUncertaintySet (net.posFlowSet F μ) Γ :=
        zetaUncertaintySet_anti_flows (posFlowSet_subset _ _ _) Γ hζ
      have hle := hfeas.2.1 ζ hζ_sub
      have hobj_eq : net.adaptiveScenarioObj F gamma penaltyM μ σ boarding' ζ =
          net.adaptiveScenarioObj (net.posFlowSet F μ) gamma penaltyM μ σ boarding ζ := by
        rw [adaptiveScenarioObj_def, adaptiveScenarioObj_def, nominalObj_def, nominalObj_def]
        have hs1 :
            ∑ f ∈ F, ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
              ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
                (net.waitTime f.period τ f.origin f.dest p v +
                  gamma * net.inVehicleTime f.origin f.dest p) * boarding' f τ p v =
            ∑ f ∈ net.posFlowSet F μ, ∑ v : net.Vehicle,
              ∑ p ∈ net.patternsServing f.origin f.dest,
                ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
                  (net.waitTime f.period τ f.origin f.dest p v +
                    gamma * net.inVehicleTime f.origin f.dest p) * boarding f τ p v := by
          rw [← Finset.sum_subset (posFlowSet_subset _ _ _)]
          · refine Finset.sum_congr rfl fun f hf ↦ Finset.sum_congr rfl fun v _ ↦
              Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
            simp only [boarding', hf, ↓reduceIte]
          · intro f _ hfpos
            simp only [boarding', hfpos, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        have hs2 :
            ∑ f ∈ F, (μ f + σ f * ζ f - net.servedFlow boarding' f) =
            ∑ f ∈ net.posFlowSet F μ, (μ f + σ f * ζ f - net.servedFlow boarding f) := by
          rw [← Finset.sum_subset (posFlowSet_subset _ _ _)]
          · refine Finset.sum_congr rfl fun f hf ↦ ?_
            simp only [hserved_eq f, hf, ↓reduceIte]
          · intro f hfF hfpos
            obtain ⟨hμ0, hσ0'⟩ := hzero_outside f hfF hfpos
            simp only [hμ0, hσ0', hserved_eq f, hfpos, ↓reduceIte, zero_mul, add_zero, sub_self]
        rw [hs1, hs2]
      linarith
    · have hload : net.vehicleLoad F boarding' p v s τ =
          net.vehicleLoad (net.posFlowSet F μ) boarding p v s τ := by
        rw [net.vehicleLoad_eq_of_subset_of_zero (posFlowSet_subset net F μ)
          (fun f _ hfpos _ _ _ ↦ by simp only [boarding', hfpos, ↓reduceIte]) p v s τ,
          vehicleLoad_def, vehicleLoad_def]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hfpos : f ∈ net.posFlowSet F μ := (mem_eligibleFlows_iff.mp hf).1
        simp only [boarding', hfpos, ↓reduceIte]
      rw [hload]
      exact hfeas.2.2.1 p v s hs τ
    · by_cases hfpos : f ∈ net.posFlowSet F μ
      · simp only [hserved_eq f, hfpos, ↓reduceIte]
        exact hfeas.2.2.2.1 f hfpos ζ
          (zetaUncertaintySet_anti_flows (posFlowSet_subset _ _ _) Γ hζ)
      · obtain ⟨hμ0, hσ0'⟩ := hzero_outside f hfF hfpos
        simp only [hserved_eq f, hfpos, ↓reduceIte, hμ0, hσ0']
        norm_num
    · by_cases hfpos : f ∈ net.posFlowSet F μ
      · simp only [boarding', hfpos, ↓reduceIte]
        exact hfeas.2.2.2.2 f hfpos τ p v
      · simp only [boarding', hfpos, ↓reduceIte, le_rfl]

/-! ### Heuristic Transit Downsizing and Dimensionality Reduction Function `f(ε)` -/

/-- Heuristic-reduced passenger flow set
`\tilde{\mathcal{F}}(\epsilon) = \{(o, d, t) \in \mathcal{F} : \mu_t^{o, d} > \epsilon\}`
(Section 3.5). -/
noncomputable def heuristicReducedFlows (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (μ : PassengerFlow net.numStops net.horizon → ℝ) (ε : ℝ) :
    Finset (PassengerFlow net.numStops net.horizon) :=
  F.filter fun f ↦ ε < μ f

lemma heuristicReducedFlows_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (μ : PassengerFlow net.numStops net.horizon → ℝ) (ε : ℝ) :
    net.heuristicReducedFlows F μ ε = F.filter fun f ↦ ε < μ f := rfl

@[simp, grind =]
lemma mem_heuristicReducedFlows_iff {net : TransitLine}
    {F : Finset (PassengerFlow net.numStops net.horizon)}
    {μ : PassengerFlow net.numStops net.horizon → ℝ} {ε : ℝ}
    {f : PassengerFlow net.numStops net.horizon} :
    f ∈ net.heuristicReducedFlows F μ ε ↔ f ∈ F ∧ ε < μ f := by
  simp [heuristicReducedFlows_def]

/-- The heuristic-reduced passenger flow set `heuristicReducedFlows F μ ε` is a subset of `F`. -/
lemma heuristicReducedFlows_subset (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (μ : PassengerFlow net.numStops net.horizon → ℝ) (ε : ℝ) :
    net.heuristicReducedFlows F μ ε ⊆ F :=
  Finset.filter_subset _ _

/-- At `\epsilon = 0`, `\tilde{\mathcal{F}}(0)` coincides with
`\bar{\mathcal{F}} = \mathrm{posFlowSet}(F, \mu)`. -/
@[simp]
lemma heuristicReducedFlows_zero (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (μ : PassengerFlow net.numStops net.horizon → ℝ) :
    net.heuristicReducedFlows F μ 0 = net.posFlowSet F μ := by
  ext f; simp

/-- Dimensionality reduction function
`f(\epsilon) = |\{(o, d, t) \in \mathcal{F} : \mu_t^{o, d} \le \epsilon\}|`
counting the number of flows excluded from `\mathcal{F}` (Definition in Section 3.5). -/
noncomputable def dimReductionCount (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (μ : PassengerFlow net.numStops net.horizon → ℝ) (ε : ℝ) : ℕ :=
  (F.filter fun f ↦ μ f ≤ ε).card

lemma dimReductionCount_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (μ : PassengerFlow net.numStops net.horizon → ℝ) (ε : ℝ) :
    net.dimReductionCount F μ ε = (F.filter fun f ↦ μ f ≤ ε).card := rfl

/-- Exact complement identity `(F \ \tilde{\mathcal{F}}(\epsilon)).card = f(\epsilon)`. -/
lemma card_sdiff_heuristicReducedFlows (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (μ : PassengerFlow net.numStops net.horizon → ℝ) (ε : ℝ) :
    (F \ net.heuristicReducedFlows F μ ε).card = net.dimReductionCount F μ ε := by
  rw [dimReductionCount_def]
  congr 1
  ext f
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_heuristicReducedFlows_iff, not_and, not_lt]
  exact ⟨fun ⟨hf, h⟩ ↦ ⟨hf, h hf⟩, fun ⟨hf, h⟩ ↦ ⟨hf, fun _ ↦ h⟩⟩

/-- **Definition Property 1a**: `f(0) = 0` whenever all flows in `F` have strictly positive mean
demand `\mu_t^{o, d} > 0`. -/
theorem dimReductionCount_zero_of_pos (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    {μ : PassengerFlow net.numStops net.horizon → ℝ} (hμ : ∀ f ∈ F, 0 < μ f) :
    net.dimReductionCount F μ 0 = 0 := by
  rw [dimReductionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf
  exact not_le.mpr (hμ f hf)

/-- **Definition Property 1b**: `f(\epsilon) = |F|` once `\epsilon` dominates
`\max_{f \in F} \mu_f`, and `\lim_{\epsilon \to \infty} f(\epsilon) = |F|`. -/
theorem tendsto_dimReductionCount_atTop (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (μ : PassengerFlow net.numStops net.horizon → ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ (net.dimReductionCount F μ ε : ℝ))
      Filter.atTop (nhds (F.card : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hF : F.Nonempty
  · refine Filter.eventually_atTop.mpr ⟨F.sup' hF μ, fun ε hε ↦ ?_⟩
    have hfilt : F.filter (fun f ↦ μ f ≤ ε) = F :=
      Finset.filter_true_of_mem fun f hf ↦ (Finset.le_sup' μ hf).trans hε
    simp [dimReductionCount_def, hfilt]
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    exact Filter.Eventually.of_forall fun _ ↦ by simp [dimReductionCount_def]

/-- **Definition Property 2**: `f(\epsilon)` is monotonically increasing in `\epsilon`. -/
theorem dimReductionCount_mono (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (μ : PassengerFlow net.numStops net.horizon → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    net.dimReductionCount F μ ε₁ ≤ net.dimReductionCount F μ ε₂ := by
  refine Finset.card_le_card fun f hf ↦ ?_
  rw [Finset.mem_filter] at hf ⊢
  exact ⟨hf.1, hf.2.trans hε⟩

/-- **Definition Property 3**: `0 \le f(\epsilon) \le |F|`. -/
theorem dimReductionCount_le_card (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (μ : PassengerFlow net.numStops net.horizon → ℝ) (ε : ℝ) :
    net.dimReductionCount F μ ε ≤ F.card :=
  Finset.card_filter_le F _

/-! ### Lemma 2 (`lemma:unit_loss_bound`) and Proposition 2 (`prop:finite_loss_bound`) -/

/-- Worst-case single-flow demand upper bound
`\ell = \max_{(o, d, t) \in \mathcal{F}} (\mu_t^{o, d} + \sigma_t^{o, d})`
(`lemma:unit_loss_bound`). -/
def maxUpperDemand (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (hF : F.Nonempty)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) : ℝ :=
  F.sup' hF fun f ↦ μ f + σ f

lemma maxUpperDemand_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (hF : F.Nonempty)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) :
    net.maxUpperDemand F hF μ σ = F.sup' hF fun f ↦ μ f + σ f := rfl

/-- Upper bound on `\mu f + \sigma f` by `maxUpperDemand F hF \mu \sigma` for `f \in F`. -/
lemma le_maxUpperDemand {net : TransitLine}
    {F : Finset (PassengerFlow net.numStops net.horizon)} (hF : F.Nonempty)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ)
    {f : PassengerFlow net.numStops net.horizon} (hf : f ∈ F) :
    μ f + σ f ≤ net.maxUpperDemand F hF μ σ :=
  Finset.le_sup' (fun g ↦ μ g + σ g) hf

/-- **Sharper unit-loss bound**: eliminating one passenger flow `(o, d, t)` from `F_1 \subseteq F`
increases the optimal objective of `(RO')` by at most `M \cdot \ell`, by keeping the `F_2`
dispatch and boarding variables unchanged and leaving only the eliminated flow unserved. -/
theorem adaptiveRobustOptVal_sub_le_sharp {net : TransitLine} (hphys : net.IsPhysical)
    (F F₁ F₂ : Finset (PassengerFlow net.numStops net.horizon))
    (hF₁ : F₁ ⊆ F) (hF₂ : F₂ ⊆ F₁) (hcard : F₁.card - F₂.card = 1)
    (budget : ℝ) (hB : 0 ≤ budget) (maxPatterns : ℕ)
    {gamma penaltyM : ℝ} (hγ : 0 ≤ gamma) (hM : 0 ≤ penaltyM)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hσ : ∀ f ∈ F, 0 ≤ σ f)
    (hd : ∀ f ∈ F, ∀ ζ ∈ zetaUncertaintySet F Γ, 0 ≤ μ f + σ f * ζ f) :
    have hF : F.Nonempty := by
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < F₁.card)
      exact ⟨f, hF₁ hf⟩
    net.adaptiveRobustOptVal F₁ budget maxPatterns gamma penaltyM μ σ Γ -
      net.adaptiveRobustOptVal F₂ budget maxPatterns gamma penaltyM μ σ Γ ≤
      penaltyM * net.maxUpperDemand F hF μ σ := by
  classical
  have hF : F.Nonempty := ⟨_, hF₁ (Finset.card_pos.mp (by omega : 0 < F₁.card)).choose_spec⟩
  have hsdiff_card : (F₁ \ F₂).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF₂, hcard]
  obtain ⟨f₀, hf₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hf₀_sdiff : f₀ ∈ F₁ \ F₂ := hf₀_eq ▸ Finset.mem_singleton_self f₀
  have hf₀_F₁ : f₀ ∈ F₁ := (Finset.mem_sdiff.mp hf₀_sdiff).1
  have hf₀_not_F₂ : f₀ ∉ F₂ := (Finset.mem_sdiff.mp hf₀_sdiff).2
  have hf₀_F : f₀ ∈ F := hF₁ hf₀_F₁
  have hF₁_eq : F₁ = insert f₀ F₂ := by
    ext f
    rw [Finset.mem_insert]
    constructor
    · intro hf
      by_cases h : f ∈ F₂
      · exact Or.inr h
      · exact Or.inl (Finset.mem_singleton.mp (hf₀_eq ▸ Finset.mem_sdiff.mpr ⟨hf, h⟩))
    · rintro (rfl | hf)
      · exact hf₀_F₁
      · exact hF₂ hf
  let S₁ : Set ℝ := {α : ℝ | ∃ x boarding,
    net.IsAdaptiveRobustFeasible F₁ budget maxPatterns gamma penaltyM μ σ Γ x boarding α}
  let S₂ : Set ℝ := {α : ℝ | ∃ x boarding,
    net.IsAdaptiveRobustFeasible F₂ budget maxPatterns gamma penaltyM μ σ Γ x boarding α}
  have hS₁_bdd : BddBelow S₁ :=
    net.adaptiveRobustTFSP_bddBelow hphys F₁ budget maxPatterns hγ hM μ σ hΓ
  have hS₂_ne : S₂.Nonempty :=
    ⟨_, ⟨0, 0, net.adaptiveRobustTFSP_feasible_of_nonneg F₂ hB maxPatterns gamma hM μ σ
      fun f hf ζ hζ ↦ by
        have hζF := extend_zero_mem_zetaUncertaintySet (hF₂.trans hF₁) hζ
        have h1 := hd f (hF₁ (hF₂ hf)) _ hζF
        simp only [hf, ↓reduceIte] at h1
        exact h1⟩⟩
  let ℓ : ℝ := net.maxUpperDemand F hF μ σ
  have hstep : ∀ α₂ ∈ S₂, net.adaptiveRobustOptVal F₁ budget maxPatterns gamma penaltyM μ σ Γ ≤
      α₂ + penaltyM * ℓ := by
    rintro α₂ ⟨x, boarding₂, hfeas₂⟩
    let boarding₁ : PassengerFlow net.numStops net.horizon →
        Fin net.horizon → net.Pattern → net.Vehicle → ℝ :=
      fun f τ p v ↦ if f ∈ F₂ then boarding₂ f τ p v else 0
    have hfeas₁ : net.IsAdaptiveRobustFeasible F₁ budget maxPatterns gamma penaltyM μ σ Γ
        x boarding₁ (α₂ + penaltyM * (μ f₀ + σ f₀)) := by
      refine ⟨hfeas₂.1, fun ζ hζ₁ ↦ ?_, fun p v s hs τ ↦ ?_,
        fun f hf₁ ζ hζ₁ ↦ ?_, fun f _ τ p v ↦ ?_⟩
      · have hζ₂ : ζ ∈ zetaUncertaintySet F₂ Γ := zetaUncertaintySet_anti_flows hF₂ Γ hζ₁
        let term : PassengerFlow net.numStops net.horizon → ℝ := fun f ↦
          (∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
            ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
              (net.waitTime f.period τ f.origin f.dest p v +
                gamma * net.inVehicleTime f.origin f.dest p) * boarding₁ f τ p v) +
          penaltyM * (μ f + σ f * ζ f - net.servedFlow boarding₁ f)
        have hobj_sum : ∀ G : Finset (PassengerFlow net.numStops net.horizon),
            net.adaptiveScenarioObj G gamma penaltyM μ σ boarding₁ ζ = ∑ f ∈ G, term f := by
          intro G
          rw [adaptiveScenarioObj_def, nominalObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hobj_F₂ : ∑ f ∈ F₂, term f =
            net.adaptiveScenarioObj F₂ gamma penaltyM μ σ boarding₂ ζ := by
          rw [adaptiveScenarioObj_def, nominalObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          have hb_eq : ∀ τ p v, boarding₁ f τ p v = boarding₂ f τ p v :=
            fun τ p v ↦ by simp only [boarding₁, hf, ↓reduceIte]
          simp only [term, servedFlow_def, hb_eq]
        have hterm_f₀ : term f₀ = penaltyM * (μ f₀ + σ f₀ * ζ f₀) := by
          simp [term, boarding₁, hf₀_not_F₂, servedFlow_def]
        have hζ_f₀ : ζ f₀ ≤ 1 := (abs_le.mp (hζ₁.1 f₀ hf₀_F₁)).2
        have hf₀_le : penaltyM * (μ f₀ + σ f₀ * ζ f₀) ≤ penaltyM * (μ f₀ + σ f₀) := by
          have h1 : σ f₀ * ζ f₀ ≤ σ f₀ := mul_le_of_le_one_right (hσ f₀ hf₀_F) hζ_f₀
          nlinarith
        rw [hobj_sum F₁, hF₁_eq, Finset.sum_insert hf₀_not_F₂, hobj_F₂, hterm_f₀]
        linarith [hfeas₂.2.1 ζ hζ₂]
      · have hload : net.vehicleLoad F₁ boarding₁ p v s τ =
            net.vehicleLoad F₂ boarding₂ p v s τ := by
          rw [net.vehicleLoad_eq_of_subset_of_zero hF₂
            (fun f _ hf _ _ _ ↦ by simp [boarding₁, hf]) p v s τ,
            vehicleLoad_def, vehicleLoad_def]
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          have hf₂ : f ∈ F₂ := (mem_eligibleFlows_iff.mp hf).1
          simp only [boarding₁, hf₂, ↓reduceIte]
        rw [hload]
        exact hfeas₂.2.2.1 p v s hs τ
      · by_cases hf₂ : f ∈ F₂
        · have hserv : net.servedFlow boarding₁ f = net.servedFlow boarding₂ f := by
            simp [servedFlow_def, boarding₁, hf₂]
          rw [hserv]
          exact hfeas₂.2.2.2.1 f hf₂ ζ (zetaUncertaintySet_anti_flows hF₂ Γ hζ₁)
        · have hserv : net.servedFlow boarding₁ f = 0 := by
            simp [servedFlow_def, boarding₁, hf₂]
          rw [hserv]
          have hζF := extend_zero_mem_zetaUncertaintySet hF₁ hζ₁
          have h1 := hd f (hF₁ hf₁) _ hζF
          simp only [hf₁, ↓reduceIte] at h1
          exact h1
      · by_cases hf₂ : f ∈ F₂
        · simp only [boarding₁, hf₂, ↓reduceIte]
          exact hfeas₂.2.2.2.2 f hf₂ τ p v
        · simp [boarding₁, hf₂]
    have hα₁ : net.adaptiveRobustOptVal F₁ budget maxPatterns gamma penaltyM μ σ Γ ≤
        α₂ + penaltyM * (μ f₀ + σ f₀) :=
      csInf_le hS₁_bdd ⟨x, boarding₁, hfeas₁⟩
    have hell : penaltyM * (μ f₀ + σ f₀) ≤ penaltyM * ℓ :=
      mul_le_mul_of_nonneg_left (le_maxUpperDemand hF μ σ hf₀_F) hM
    linarith
  have hle_sInf : net.adaptiveRobustOptVal F₁ budget maxPatterns gamma penaltyM μ σ Γ -
      penaltyM * ℓ ≤ net.adaptiveRobustOptVal F₂ budget maxPatterns gamma penaltyM μ σ Γ := by
    change net.adaptiveRobustOptVal F₁ budget maxPatterns gamma penaltyM μ σ Γ - penaltyM * ℓ ≤
      sInf S₂
    refine le_csInf hS₂_ne fun α₂ hα₂ ↦ ?_
    linarith [hstep α₂ hα₂]
  linarith

/-- **Lemma 2 (`lemma:unit_loss_bound`)**: eliminating one passenger flow `(o, d, t)` from
`F_1 \subseteq F` reduces the optimal objective value of `(RO')` by at most `2 M \cdot \ell`, where
`\ell = \max_{(o, d, t) \in F} (\mu_t^{o, d} + \sigma_t^{o, d})`. -/
theorem unit_loss_bound {net : TransitLine} (hphys : net.IsPhysical)
    (F F₁ F₂ : Finset (PassengerFlow net.numStops net.horizon))
    (hF₁ : F₁ ⊆ F) (hF₂ : F₂ ⊆ F₁) (hcard : F₁.card - F₂.card = 1)
    (budget : ℝ) (hB : 0 ≤ budget) (maxPatterns : ℕ)
    {gamma penaltyM : ℝ} (hγ : 0 ≤ gamma) (hM : 0 ≤ penaltyM)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hσ : ∀ f ∈ F, 0 ≤ σ f)
    (hd : ∀ f ∈ F, ∀ ζ ∈ zetaUncertaintySet F Γ, 0 ≤ μ f + σ f * ζ f) :
    have hF : F.Nonempty := by
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < F₁.card)
      exact ⟨f, hF₁ hf⟩
    net.adaptiveRobustOptVal F₁ budget maxPatterns gamma penaltyM μ σ Γ -
      net.adaptiveRobustOptVal F₂ budget maxPatterns gamma penaltyM μ σ Γ ≤
      2 * penaltyM * net.maxUpperDemand F hF μ σ := by
  have hF : F.Nonempty := ⟨_, hF₁ (Finset.card_pos.mp (by omega : 0 < F₁.card)).choose_spec⟩
  have hsharp := net.adaptiveRobustOptVal_sub_le_sharp hphys F F₁ F₂ hF₁ hF₂ hcard budget hB
    maxPatterns hγ hM μ σ hΓ hσ hd
  let f₀ := hF.choose
  have hf₀ : f₀ ∈ F := hF.choose_spec
  have h0_mem : (0 : PassengerFlow net.numStops net.horizon → ℝ) ∈ zetaUncertaintySet F Γ :=
    zero_mem_zetaUncertaintySet F hΓ
  have hμ0 : 0 ≤ μ f₀ := by
    have h := hd f₀ hf₀ 0 h0_mem
    simpa using h
  have hℓ_nonneg : 0 ≤ net.maxUpperDemand F hF μ σ := by
    have h1 : 0 ≤ μ f₀ + σ f₀ := add_nonneg hμ0 (hσ f₀ hf₀)
    exact h1.trans (le_maxUpperDemand hF μ σ hf₀)
  have hprod_nonneg : 0 ≤ penaltyM * net.maxUpperDemand F hF μ σ := mul_nonneg hM hℓ_nonneg
  linarith

/-- Objective reduction bound `\Lambda(\epsilon) = 2 M \cdot \ell \cdot f(\epsilon)`
(`prop:finite_loss_bound`). -/
noncomputable def downsizingLossBound (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (hF : F.Nonempty)
    (penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (ε : ℝ) : ℝ :=
  2 * penaltyM * net.maxUpperDemand F hF μ σ * (net.dimReductionCount F μ ε : ℝ)

lemma downsizingLossBound_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (hF : F.Nonempty)
    (penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (ε : ℝ) :
    net.downsizingLossBound F hF penaltyM μ σ ε =
      2 * penaltyM * net.maxUpperDemand F hF μ σ * (net.dimReductionCount F μ ε : ℝ) := rfl

private lemma adaptiveRobustOptVal_sdiff_le_sharp {net : TransitLine} (hphys : net.IsPhysical)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (hF : F.Nonempty)
    (budget : ℝ) (hB : 0 ≤ budget) (maxPatterns : ℕ)
    {gamma penaltyM : ℝ} (hγ : 0 ≤ gamma) (hM : 0 ≤ penaltyM)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hσ : ∀ f ∈ F, 0 ≤ σ f)
    (hd : ∀ f ∈ F, ∀ ζ ∈ zetaUncertaintySet F Γ, 0 ≤ μ f + σ f * ζ f) :
    ∀ k : ℕ, ∀ F₁ F₂ : Finset (PassengerFlow net.numStops net.horizon),
      F₁ ⊆ F → F₂ ⊆ F₁ → (F₁ \ F₂).card = k →
      net.adaptiveRobustOptVal F₁ budget maxPatterns gamma penaltyM μ σ Γ -
        net.adaptiveRobustOptVal F₂ budget maxPatterns gamma penaltyM μ σ Γ ≤
        penaltyM * net.maxUpperDemand F hF μ σ * (k : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro F₁ F₂ _ hsub hcard
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
    have heq : F₁ = F₂ := Finset.Subset.antisymm hcard hsub
    subst heq
    simp
  | succ m ih =>
    intro F₁ F₂ hF₁ hF₂ hcard
    obtain ⟨f₀, hf₀_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (F₁ \ F₂).card)
    have hf₀_F₁ : f₀ ∈ F₁ := (Finset.mem_sdiff.mp hf₀_sdiff).1
    have hf₀_not_F₂ : f₀ ∉ F₂ := (Finset.mem_sdiff.mp hf₀_sdiff).2
    let Fmid : Finset (PassengerFlow net.numStops net.horizon) := F₁.erase f₀
    have hFmid_sub : Fmid ⊆ F₁ := Finset.erase_subset f₀ F₁
    have hF₂_sub : F₂ ⊆ Fmid := fun f hf ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hf₀_not_F₂ (heq ▸ hf), hF₂ hf⟩
    have hcard₁ : F₁.card - Fmid.card = 1 := by
      have hpos : 0 < F₁.card := Finset.card_pos.mpr ⟨f₀, hf₀_F₁⟩
      rw [Finset.card_erase_of_mem hf₀_F₁]
      omega
    have hcard₂ : (Fmid \ F₂).card = m := by
      have hsdiff_eq : Fmid \ F₂ = (F₁ \ F₂).erase f₀ := by
        ext f
        simp only [Fmid, Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [hsdiff_eq, Finset.card_erase_of_mem hf₀_sdiff, hcard]
      omega
    have hstep := net.adaptiveRobustOptVal_sub_le_sharp hphys F F₁ Fmid hF₁ hFmid_sub hcard₁
      budget hB maxPatterns hγ hM μ σ hΓ hσ hd
    have hrest := ih Fmid F₂ (hFmid_sub.trans hF₁) hF₂_sub hcard₂
    push_cast
    linarith

/-- **Proposition 2 (`prop:finite_loss_bound`)**: applying heuristic Transit Downsizing with
threshold `\epsilon` increases the optimal objective value of `(RO')` by at most
`\Lambda(\epsilon) = 2 M \cdot \ell \cdot f(\epsilon)`. -/
theorem finite_loss_bound {net : TransitLine} (hphys : net.IsPhysical)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (hF : F.Nonempty)
    (budget : ℝ) (hB : 0 ≤ budget) (maxPatterns : ℕ)
    {gamma penaltyM : ℝ} (hγ : 0 ≤ gamma) (hM : 0 ≤ penaltyM)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hσ : ∀ f ∈ F, 0 ≤ σ f)
    (hd : ∀ f ∈ F, ∀ ζ ∈ zetaUncertaintySet F Γ, 0 ≤ μ f + σ f * ζ f)
    (ε : ℝ) :
    net.adaptiveRobustOptVal F budget maxPatterns gamma penaltyM μ σ Γ -
      net.adaptiveRobustOptVal (net.heuristicReducedFlows F μ ε)
        budget maxPatterns gamma penaltyM μ σ Γ ≤
      net.downsizingLossBound F hF penaltyM μ σ ε := by
  have hsharp := net.adaptiveRobustOptVal_sdiff_le_sharp hphys F hF budget hB maxPatterns
    hγ hM μ σ hΓ hσ hd (net.dimReductionCount F μ ε) F (net.heuristicReducedFlows F μ ε)
    Finset.Subset.rfl (net.heuristicReducedFlows_subset F μ ε)
    (net.card_sdiff_heuristicReducedFlows F μ ε)
  let f₀ := hF.choose
  have hf₀ : f₀ ∈ F := hF.choose_spec
  have h0_mem : (0 : PassengerFlow net.numStops net.horizon → ℝ) ∈ zetaUncertaintySet F Γ :=
    zero_mem_zetaUncertaintySet F hΓ
  have hμ0 : 0 ≤ μ f₀ := by simpa using hd f₀ hf₀ 0 h0_mem
  have hℓ_nonneg : 0 ≤ net.maxUpperDemand F hF μ σ :=
    (add_nonneg hμ0 (hσ f₀ hf₀)).trans (le_maxUpperDemand hF μ σ hf₀)
  have hnonneg : 0 ≤ penaltyM * net.maxUpperDemand F hF μ σ *
      (net.dimReductionCount F μ ε : ℝ) :=
    mul_nonneg (mul_nonneg hM hℓ_nonneg) (Nat.cast_nonneg _)
  rw [downsizingLossBound_def]
  linarith

/-- **Proposition 2 Property 1**: `\Lambda(0) = 0` whenever all flows in `F` have strictly
positive mean demand `\mu_t^{o, d} > 0`. -/
theorem downsizingLossBound_zero (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (hF : F.Nonempty)
    (penaltyM : ℝ) {μ : PassengerFlow net.numStops net.horizon → ℝ}
    (hμ : ∀ f ∈ F, 0 < μ f) (σ : PassengerFlow net.numStops net.horizon → ℝ) :
    net.downsizingLossBound F hF penaltyM μ σ 0 = 0 := by
  simp [downsizingLossBound_def, net.dimReductionCount_zero_of_pos F hμ]

/-- **Proposition 2 Property 2**: `\Lambda(\epsilon)` is monotonically increasing in `\epsilon`
under nonnegative penalty `M \ge 0` and nonnegative worst-case demand `\ell \ge 0`. -/
theorem downsizingLossBound_mono (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (hF : F.Nonempty)
    {penaltyM : ℝ} (hM : 0 ≤ penaltyM)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ)
    (hℓ : 0 ≤ net.maxUpperDemand F hF μ σ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    net.downsizingLossBound F hF penaltyM μ σ ε₁ ≤
      net.downsizingLossBound F hF penaltyM μ σ ε₂ := by
  rw [downsizingLossBound_def, downsizingLossBound_def]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (net.dimReductionCount_mono F μ hε)) ?_
  exact mul_nonneg (mul_nonneg (by norm_num) hM) hℓ

end TransitLine

/-! ### CTA Route 49 / X49 Instantiation (`tab:model_parameter`) & Joint Non-Vacuity -/

/-- Two service patterns for the Western Avenue CTA corridor (`Section 4.1`): local Route 49 and
limited-stop express Route X49. -/
inductive CTAPattern
  | route49
  | routeX49
  deriving DecidableEq

/-- `Fintype` instance enumerating the two CTA Route 49 / X49 service patterns. -/
instance : Fintype CTAPattern where
  elems := {.route49, .routeX49}
  complete x := by cases x <;> decide

/-- Two vehicle types in the CTA fleet (`tab:model_parameter`): standard 37-seat (70 max) bus
and articulated 58-seat (107 max) bus. -/
inductive CTAVehicle
  | standard
  | articulated
  deriving DecidableEq

/-- `Fintype` instance enumerating the two CTA fleet vehicle types. -/
instance : Fintype CTAVehicle where
  elems := {.standard, .articulated}
  complete x := by cases x <;> decide

/-- Real-world CTA Route 49 / X49 northbound corridor instantiation (`tab:model_parameter`,
Section 4.1): 82 stops (`Fin 82`), 24 five-minute periods (`Fin 24`, 07:00--09:00), Route 49
serving all 82 stops, Route X49 serving 35 express stops sharing both terminals `0` and `81`,
seated capacities `(37, 58)`, maximum capacities `(70, 107)`, and unit operating cost `1`. -/
@[reducible] noncomputable def ctaRoute49X49 : TransitLine where
  numStops := 82
  horizon := 24
  Pattern := CTAPattern
  Vehicle := CTAVehicle
  patternStops
    | .route49 => Finset.univ
    | .routeX49 => Finset.univ.filter fun s : Fin 82 ↦ s.val = 81 ∨ (s.val % 2 = 0 ∧ s.val ≤ 66)
  seatedCap
    | .standard => 37
    | .articulated => 58
  maxCap
    | .standard => 70
    | .articulated => 107
  operatingCost := fun _ _ ↦ 1
  waitTime := fun t τ _ _ p _ ↦
    if t.val ≤ τ.val then (τ.val - t.val : ℝ) * 5 + (match p with | .route49 => 2 | .routeX49 => 3)
    else 60
  inVehicleTime := fun o d p ↦
    if o.val ≤ d.val then (d.val - o.val : ℝ) * (match p with | .route49 => 1 | .routeX49 => 1 / 2)
    else 0
  segmentTime := fun p _ ↦ match p with | .route49 => 1 | .routeX49 => 1 / 2
  earliestDep := fun _ _ _ t ↦ t.val + 1
  latestArr := fun τ _ _ _ ↦ τ.val + 1

/-- The CTA Route 49 / X49 transit network satisfies every physical parameter condition. -/
theorem ctaRoute49X49_isPhysical : ctaRoute49X49.IsPhysical := by
  refine ⟨fun v ↦ ?_, fun _ _ ↦ by dsimp [ctaRoute49X49]; norm_num,
    fun t τ _ _ p _ ↦ ?_, fun o d p ↦ ?_, fun p _ ↦ ?_⟩
  · cases v <;> dsimp [ctaRoute49X49] <;> norm_num
  · dsimp [ctaRoute49X49]
    split_ifs with ht
    · have hsub : (0 : ℝ) ≤ (τ.val : ℝ) - (t.val : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr ht)
      cases p <;> dsimp <;> linarith
    · norm_num
  · dsimp [ctaRoute49X49]
    split_ifs with ho
    · have hsub : (0 : ℝ) ≤ (d.val : ℝ) - (o.val : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr ho)
      cases p <;> dsimp <;> positivity
    · norm_num
  · dsimp [ctaRoute49X49]
    cases p <;> norm_num

/-- Stop counts and shared-terminal verification for CTA Route 49 (82 stops) and Route X49
(35 express stops, sharing terminals `0` and `81`). -/
theorem ctaRoute49X49_stop_counts :
    (ctaRoute49X49.patternStops .route49).card = 82 ∧
    (ctaRoute49X49.patternStops .routeX49).card = 35 ∧
    (0 : Fin 82) ∈ ctaRoute49X49.patternStops .routeX49 ∧
    (81 : Fin 82) ∈ ctaRoute49X49.patternStops .routeX49 := by
  dsimp only [ctaRoute49X49]
  decide

/-- **Joint intended-domain non-vacuity certificate**: on the CTA Route 49 / X49 network (`B = 20`,
`M = 10^5`, `\gamma = 1`, `\Gamma = 3 / 2`, `\epsilon = 1 / 20`) with a non-degenerate multi-flow
OD demand matrix (combining positive flows above `\epsilon`, small flows below `\epsilon` pruned by
TD, and zero-demand flows pruned by Proposition 1), all hypotheses of `ctaRoute49X49_isPhysical`,
`nominalOptVal_eq_posFlowSet`, `crowdingOptVal_eq_posFlowSet`,
`adaptiveRobustTFSP_feasible_of_nonneg`, `adaptiveRobustTFSP_bddBelow`,
`adaptiveRobustFeasible_iff_repairedRobustCounterpart`,
`adaptiveRobustOptVal_eq_repairedRobustCounterpartOptVal`, `unit_loss_bound`, and
`finite_loss_bound` are jointly satisfied and non-vacuous. -/
theorem joint_intended_domain_nonvacuity :
    let net := ctaRoute49X49
    let f₁ : PassengerFlow 82 24 := ⟨0, 81, 0⟩
    let f₂ : PassengerFlow 82 24 := ⟨0, 20, 2⟩
    let f₃ : PassengerFlow 82 24 := ⟨10, 40, 4⟩
    let F : Finset (PassengerFlow 82 24) := {f₁, f₂, f₃}
    let μ : PassengerFlow 82 24 → ℝ := fun f ↦
      if f = f₁ then 25 else if f = f₂ then 1 / 25 else 0
    let σ : PassengerFlow 82 24 → ℝ := fun f ↦
      if f = f₁ then 4 else if f = f₂ then 1 / 50 else 0
    net.IsPhysical ∧
    F.Nonempty ∧
    (∀ f ∈ F, 0 ≤ μ f) ∧
    (∀ f ∈ F, 0 ≤ σ f) ∧
    (∀ f ∈ F, μ f = 0 → σ f = 0) ∧
    (∀ f ∈ F, ∀ ζ ∈ zetaUncertaintySet F (3 / 2), 0 ≤ μ f + σ f * ζ f) ∧
    (∃ x boarding α,
      net.IsAdaptiveRobustFeasible F 20 2 1 100000 μ σ (3 / 2) x boarding α) ∧
    (net.dimReductionCount F μ (1 / 20) = 2) ∧
    (net.heuristicReducedFlows F μ (1 / 20) = {f₁}) := by
  dsimp only
  let f₁ : PassengerFlow 82 24 := ⟨0, 81, 0⟩
  let f₂ : PassengerFlow 82 24 := ⟨0, 20, 2⟩
  let f₃ : PassengerFlow 82 24 := ⟨10, 40, 4⟩
  have hf₁₂ : f₁ ≠ f₂ := by decide
  have hf₁₃ : f₁ ≠ f₃ := by decide
  have hf₂₃ : f₂ ≠ f₃ := by decide
  let F : Finset (PassengerFlow 82 24) := {f₁, f₂, f₃}
  let μ : PassengerFlow 82 24 → ℝ := fun f ↦
    if f = f₁ then 25 else if f = f₂ then 1 / 25 else 0
  let σ : PassengerFlow 82 24 → ℝ := fun f ↦
    if f = f₁ then 4 else if f = f₂ then 1 / 50 else 0
  have hphys : ctaRoute49X49.IsPhysical := ctaRoute49X49_isPhysical
  have hF : F.Nonempty := ⟨f₁, Finset.mem_insert_self f₁ _⟩
  have hμ : ∀ f ∈ F, 0 ≤ μ f := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · norm_num [μ]
    · rcases Finset.mem_insert.mp hf' with rfl | hf''
      · norm_num [μ, hf₁₂.symm]
      · rw [Finset.mem_singleton.mp hf'']
        norm_num [μ, hf₁₃.symm, hf₂₃.symm]
  have hσ : ∀ f ∈ F, 0 ≤ σ f := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · norm_num [σ]
    · rcases Finset.mem_insert.mp hf' with rfl | hf''
      · norm_num [σ, hf₁₂.symm]
      · rw [Finset.mem_singleton.mp hf'']
        norm_num [σ, hf₁₃.symm, hf₂₃.symm]
  have hσ0 : ∀ f ∈ F, μ f = 0 → σ f = 0 := by
    intro f hf hμf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · norm_num [μ] at hμf
    · rcases Finset.mem_insert.mp hf' with rfl | hf''
      · norm_num [μ, hf₁₂.symm] at hμf
      · rw [Finset.mem_singleton.mp hf'']
        norm_num [σ, hf₁₃.symm, hf₂₃.symm]
  have hd : ∀ f ∈ F, ∀ ζ ∈ zetaUncertaintySet F (3 / 2), 0 ≤ μ f + σ f * ζ f := by
    intro f hf ζ hζ
    have h1 : -1 ≤ ζ f := (abs_le.mp (hζ.1 f hf)).1
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · have hμ1 : μ f₁ = 25 := rfl
      have hσ1 : σ f₁ = 4 := rfl
      nlinarith
    · rcases Finset.mem_insert.mp hf' with rfl | hf''
      · have hμ2 : μ f₂ = 1 / 25 := by simp [μ, hf₁₂.symm]
        have hσ2 : σ f₂ = 1 / 50 := by simp [σ, hf₁₂.symm]
        nlinarith
      · rw [Finset.mem_singleton.mp hf'']
        have hμ3 : μ f₃ = 0 := by simp [μ, hf₁₃.symm, hf₂₃.symm]
        have hσ3 : σ f₃ = 0 := by simp [σ, hf₁₃.symm, hf₂₃.symm]
        rw [hμ3, hσ3]
        norm_num
  have hfeas : ∃ x boarding α,
      ctaRoute49X49.IsAdaptiveRobustFeasible F 20 2 1 100000 μ σ (3 / 2) x boarding α :=
    ⟨0, 0, _, ctaRoute49X49.adaptiveRobustTFSP_feasible_of_nonneg F (by norm_num) 2 1
      (by norm_num) μ σ hd⟩
  have hred : ctaRoute49X49.heuristicReducedFlows F μ (1 / 20) = {f₁} := by
    ext f
    rw [TransitLine.mem_heuristicReducedFlows_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hf, hgt⟩
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · rfl
      · rcases Finset.mem_insert.mp hf' with rfl | hf''
        · norm_num [μ, hf₁₂.symm] at hgt
        · rw [Finset.mem_singleton.mp hf''] at hgt
          norm_num [μ, hf₁₃.symm, hf₂₃.symm] at hgt
    · rintro rfl
      exact ⟨Finset.mem_insert_self f₁ _, by norm_num [μ]⟩
  have hdim : ctaRoute49X49.dimReductionCount F μ (1 / 20) = 2 := by
    have hcard_F : F.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hf₂₃]
      simp [hf₁₂, hf₁₃]
    have hsub : ctaRoute49X49.heuristicReducedFlows F μ (1 / 20) ⊆ F :=
      ctaRoute49X49.heuristicReducedFlows_subset F μ (1 / 20)
    have hsdiff := ctaRoute49X49.card_sdiff_heuristicReducedFlows F μ (1 / 20)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hred, Finset.card_singleton,
      hcard_F] at hsdiff
    omega
  exact ⟨hphys, hF, hμ, hσ, hσ0, hd, hfeas, hdim, hred⟩

end Papers.arxiv_2204_12666
