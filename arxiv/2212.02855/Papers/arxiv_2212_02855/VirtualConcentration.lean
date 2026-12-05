module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang and Wang Chi Cheung,
   "Online Resource Allocation for Reusable Resources", arXiv:2212.02855 (v1, iMWU_v7.tex),
   https://arxiv.org/abs/2212.02855.
   Original paper copyright (c) 2022 Xilin Zhang and Wang Chi Cheung, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2212_02855.AppendixBridges
public import Papers.arxiv_2212_02855.SamplePathBridges

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Virtual MWU Martingale Concentration (`lem:iMWU` Helpers)

This module formalizes the adaptive Hoeffding concentration bounds along the virtual-MWU prefix
filtration `virtualPrefixFiltration` needed for Lemma `lem:iMWU` of Zhang and Cheung
(`arXiv:2212.02855v1`, Section 4.2, Appendix C.4):

- `AllocationInstance.phiOracleFun` and `AllocationInstance.phiExpFun`: realized and expected
  virtual MWU saddle-point step sums.
- `AllocationInstance.conc_Phi_event_prob`: one-sided conditional Hoeffding lower tail for the
  saddle-point objective difference.
- `AllocationInstance.conc_virtualAction_avg_upper` and
  `AllocationInstance.conc_virtualAction_avg_lower`: adaptive Hoeffding tail bounds for bounded
  virtual-action functionals `g : J → K → ℝ` over `[0, phaseHalf q)`.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Appendix C.4 (`lines 960–986`): martingale-difference concentration
    with respect to the filtration `\mathcal{F}(s)`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

namespace AllocationInstance

section VirtualConcentration

private lemma measurable_arrivalRV_virtualPrefix_succ {I_r I_c J K : Type*}
    [MeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) (q s : ℕ) (hs : s < inst.phaseHalf q) :
    Measurable[inst.virtualPrefixFiltrationObj q (s + 1)]
      (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) s) := by
  rw [virtualPrefixFiltrationObj_def, virtualPrefixFiltration_def]
  exact TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun r (ω : SamplePath I_r I_c J K) ↦ arrivalRV r ω)
    (Set.mem_union_left _ (Set.mem_Iio.mpr (lt_min (Nat.lt_succ_self s) hs)))

variable {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
  [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)

/-- Realized average virtual MWU primal–dual objective `Φ_oracle(y)` over `[0, phaseHalf q)`. -/
noncomputable def phiOracleFun (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (y : J → K → ℝ) (ω : SamplePath I_r I_c J K) : ℝ :=
  (∑ s ∈ Finset.range (inst.phaseHalf q),
    (∑ ι : I_r, (inst.virtualWeight κ δ q ω s (.inl ι)).toReal *
        (∑ k : K, inst.expectedReward ι (arrivalRV s ω) k * y (arrivalRV s ω) k) -
      ∑ ι : I_c, (inst.virtualWeight κ δ q ω s (.inr ι)).toReal *
        (∑ k : K, inst.expectedVolume ι (arrivalRV s ω) k * y (arrivalRV s ω) k))) /
    (inst.phaseHalf q : ℝ)

theorem phiOracleFun_def (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (y : J → K → ℝ) (ω : SamplePath I_r I_c J K) :
    inst.phiOracleFun κ δ q y ω =
      (∑ s ∈ Finset.range (inst.phaseHalf q),
        (∑ ι : I_r, (inst.virtualWeight κ δ q ω s (.inl ι)).toReal *
            (∑ k : K, inst.expectedReward ι (arrivalRV s ω) k * y (arrivalRV s ω) k) -
          ∑ ι : I_c, (inst.virtualWeight κ δ q ω s (.inr ι)).toReal *
            (∑ k : K, inst.expectedVolume ι (arrivalRV s ω) k * y (arrivalRV s ω) k))) /
        (inst.phaseHalf q : ℝ) := rfl

/-- Conditional expected virtual MWU primal–dual objective `Φ_exp(y)` over `[0, phaseHalf q)`. -/
noncomputable def phiExpFun (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (y : J → K → ℝ) (ω : SamplePath I_r I_c J K) : ℝ :=
  (∑ s ∈ Finset.range (inst.phaseHalf q),
    (∑ ι : I_r, (inst.virtualWeight κ δ q ω s (.inl ι)).toReal *
        (∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedReward ι j k * y j k) -
      ∑ ι : I_c, (inst.virtualWeight κ δ q ω s (.inr ι)).toReal *
        (∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedVolume ι j k * y j k))) /
    (inst.phaseHalf q : ℝ)

theorem phiExpFun_def (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (y : J → K → ℝ) (ω : SamplePath I_r I_c J K) :
    inst.phiExpFun κ δ q y ω =
      (∑ s ∈ Finset.range (inst.phaseHalf q),
        (∑ ι : I_r, (inst.virtualWeight κ δ q ω s (.inl ι)).toReal *
            (∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedReward ι j k * y j k) -
          ∑ ι : I_c, (inst.virtualWeight κ δ q ω s (.inr ι)).toReal *
            (∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedVolume ι j k * y j k))) /
        (inst.phaseHalf q : ℝ) := rfl

omit [Nonempty I_r] in
private lemma phiStep_bounds [inst.IsRegular] (θ : PMF (I_r ⊕ I_c)) (j : J)
    {y : J → K → ℝ} (hy : inst.IsLPSFeasible y) :
    -inst.gamma * ∑ ι : I_c, (θ (.inr ι)).toReal ≤
        ∑ ι : I_r, (θ (.inl ι)).toReal * (∑ k : K, inst.expectedReward ι j k * y j k) -
          ∑ ι : I_c, (θ (.inr ι)).toReal * (∑ k : K, inst.expectedVolume ι j k * y j k) ∧
      ∑ ι : I_r, (θ (.inl ι)).toReal * (∑ k : K, inst.expectedReward ι j k * y j k) -
          ∑ ι : I_c, (θ (.inr ι)).toReal * (∑ k : K, inst.expectedVolume ι j k * y j k) ≤
        inst.gamma * ∑ ι : I_r, (θ (.inl ι)).toReal := by
  have h1 : 0 ≤ ∑ ι : I_r, (θ (.inl ι)).toReal * (∑ k : K, inst.expectedReward ι j k * y j k) :=
    Finset.sum_nonneg fun ι _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inst.expectedReward_nonneg ι j k) (hy.1 j k))
  have h2 : 0 ≤ ∑ ι : I_c, (θ (.inr ι)).toReal * (∑ k : K, inst.expectedVolume ι j k * y j k) :=
    Finset.sum_nonneg fun ι _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (inst.expectedVolume_nonneg ι j k) (hy.1 j k))
  have h1u : ∑ ι : I_r, (θ (.inl ι)).toReal * (∑ k : K, inst.expectedReward ι j k * y j k) ≤
      inst.gamma * ∑ ι : I_r, (θ (.inl ι)).toReal := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ι _ ↦ ?_
    rw [mul_comm inst.gamma]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc
      ∑ k : K, inst.expectedReward ι j k * y j k ≤ ∑ k : K, inst.gamma * y j k :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (inst.expectedReward_le_gamma ι j k) (hy.1 j k)
      _ = inst.gamma * ∑ k : K, y j k := (Finset.mul_sum _ _ _).symm
      _ ≤ inst.gamma := by simpa using mul_le_mul_of_nonneg_left (hy.2.1 j) inst.gamma_nonneg
  have h2u : ∑ ι : I_c, (θ (.inr ι)).toReal * (∑ k : K, inst.expectedVolume ι j k * y j k) ≤
      inst.gamma * ∑ ι : I_c, (θ (.inr ι)).toReal := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ι _ ↦ ?_
    rw [mul_comm inst.gamma]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc
      ∑ k : K, inst.expectedVolume ι j k * y j k ≤ ∑ k : K, inst.gamma * y j k :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (inst.expectedVolume_le_gamma ι j k) (hy.1 j k)
      _ = inst.gamma * ∑ k : K, y j k := (Finset.mul_sum _ _ _).symm
      _ ≤ inst.gamma := by simpa using mul_le_mul_of_nonneg_left (hy.2.1 j) inst.gamma_nonneg
  exact ⟨by linarith, by linarith⟩

variable [MeasurableSpace J] [DiscreteMeasurableSpace J]

/-- Conditional Hoeffding lower-tail bound for `phiOracleFun - phiExpFun`. -/
theorem conc_Phi_event_prob [inst.IsRegular] (κ : PMF (I_r ⊕ I_c) → J → K) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) (y : J → K → ℝ) (hy : inst.IsLPSFeasible y) :
    inst.pathMeasure.real {ω | inst.phiOracleFun κ δ q y ω < inst.phiExpFun κ δ q y ω -
      inst.gamma * Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ))} ≤ δ := by
  let N : ℕ := inst.phaseHalf q
  have hNpos : 0 < N := inst.one_le_phaseHalf q
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let α : ℕ → Type _ := fun s ↦ (Fin s → J) × (Fin (inst.phaseStart q - inst.phaseHalf q) → J)
  let X : ∀ s, SamplePath I_r I_c J K → α s := fun s ω ↦ inst.virtualPrefixPair q s ω
  let Y : ℕ → SamplePath I_r I_c J K → J := arrivalRV
  let θ : ∀ s, α s → PMF (I_r ⊕ I_c) := fun s p ↦
    inst.virtualWeight κ δ q (inst.virtualPrefixPad q s p) s
  let f : ∀ s, α s × J → ℝ := fun s (p, j) ↦
    ∑ ι : I_r, (θ s p (.inl ι)).toReal * (∑ k : K, inst.expectedReward ι j k * y j k) -
      ∑ ι : I_c, (θ s p (.inr ι)).toReal * (∑ k : K, inst.expectedVolume ι j k * y j k)
  have hf_bdd : ∀ s < N, ∃ B : ℝ, ∀ x j, |f s (x, j)| ≤ B := fun s _ ↦ ⟨inst.gamma, fun x j ↦ by
    have hb := inst.phiStep_bounds (θ s x) j hy
    have hsum1 : ∑ ι : I_r, (θ s x (.inl ι)).toReal + ∑ ι : I_c, (θ s x (.inr ι)).toReal = 1 := by
      simpa only [Fintype.sum_sum_type] using (θ s x).sum_toReal_eq_one
    have hr_le : ∑ ι : I_r, (θ s x (.inl ι)).toReal ≤ 1 := by
      have : 0 ≤ ∑ ι : I_c, (θ s x (.inr ι)).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      linarith
    have hc_le : ∑ ι : I_c, (θ s x (.inr ι)).toReal ≤ 1 := by
      have : 0 ≤ ∑ ι : I_r, (θ s x (.inl ι)).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      linarith
    exact abs_le.mpr ⟨by nlinarith [inst.gamma_nonneg], by nlinarith [inst.gamma_nonneg]⟩⟩
  have hf_osc : ∀ s < N, ∀ x j₁ j₂, |f s (x, j₁) - f s (x, j₂)| ≤ inst.gamma := fun s _ x j₁ j₂ ↦ by
    have h1 := inst.phiStep_bounds (θ s x) j₁ hy
    have h2 := inst.phiStep_bounds (θ s x) j₂ hy
    have hsum1 : ∑ ι : I_r, (θ s x (.inl ι)).toReal + ∑ ι : I_c, (θ s x (.inr ι)).toReal = 1 := by
      simpa only [Fintype.sum_sum_type] using (θ s x).sum_toReal_eq_one
    have hgam : inst.gamma * ∑ ι : I_r, (θ s x (.inl ι)).toReal +
        inst.gamma * ∑ ι : I_c, (θ s x (.inr ι)).toReal = inst.gamma := by
      rw [← mul_add, hsum1, mul_one]
    rw [neg_mul] at h1 h2
    dsimp only [f]
    exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1, hgam], by linarith [h2.2, h1.1, hgam]⟩
  have htail := oscillation_condHoeffding_indep_le_neg_le inst.gamma_nonneg N
    (fun s hs ↦ inst.measurable_virtualPrefixPair hs.le)
    (fun s hs ↦ inst.measurable_arrivalRV_virtualPrefix_succ q s hs)
    (fun s hs ↦ inst.indep_arrivalRV_virtualPrefixFiltration q s hs)
    (fun s _ ↦ (Measurable.of_discrete (f := f s)).stronglyMeasurable) hf_bdd hf_osc hδ0 hδ1
  have hsub : {ω | inst.phiOracleFun κ δ q y ω < inst.phiExpFun κ δ q y ω -
        inst.gamma * Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ))} ⊆
      {ω | ∑ s ∈ Finset.range N, (f s (X s ω, Y s ω) -
          ∫ j, f s (X s ω, j) ∂(inst.pathMeasure.map (Y s))) <
        -((N : ℝ) * (inst.gamma * Real.sqrt (Real.log (1 / δ) / (2 * (N : ℝ)))))} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hL : ∑ s ∈ Finset.range N, f s (X s ω, Y s ω) = (N : ℝ) * inst.phiOracleFun κ δ q y ω := by
      dsimp only [phiOracleFun]; rw [mul_div_cancel₀ _ hNr.ne']
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hθ : θ s (X s ω) = inst.virtualWeight κ δ q ω s :=
        (inst.virtualWeight_eq_virtualPrefixPad κ δ q s s (Finset.mem_range.mp hs).le le_rfl ω).symm
      simp [f, hθ, Y]
    have hR : ∑ s ∈ Finset.range N, ∫ j, f s (X s ω, j) ∂(inst.pathMeasure.map (Y s)) =
        (N : ℝ) * inst.phiExpFun κ δ q y ω := by
      dsimp only [phiExpFun]; rw [mul_div_cancel₀ _ hNr.ne']
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hθ : θ s (X s ω) = inst.virtualWeight κ δ q ω s :=
        (inst.virtualWeight_eq_virtualPrefixPad κ δ q s s (Finset.mem_range.mp hs).le le_rfl ω).symm
      have hint : ∫ j : J, f s (X s ω, j) ∂inst.arrivalProb.toMeasure =
          ∑ j : J, (inst.arrivalProb j).toReal * f s (X s ω, j) := by
        have hcomp := inst.integral_comp_arrivalRV s (fun j ↦ f s (X s ω, j))
        rwa [← integral_map (measurable_arrivalRV s).aemeasurable
          (Measurable.of_discrete (f := fun j ↦ f s (X s ω, j))).aestronglyMeasurable,
          inst.map_arrivalRV s] at hcomp
      rw [inst.map_arrivalRV s, hint]
      dsimp only [f]
      rw [hθ]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> [rw [Finset.sum_comm]; rw [Finset.sum_comm]] <;>
        exact Finset.sum_congr rfl fun ι _ ↦
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_sub_distrib, hL, hR]
    have h2N : (2 : ℝ) * (N : ℝ) = (inst.phaseStart q : ℝ) := by
      exact_mod_cast inst.two_mul_phaseHalf q
    rw [h2N]
    have := mul_lt_mul_of_pos_left hω hNr
    linarith
  exact (measureReal_mono hsub).trans htail

/-- Upper-tail adaptive Hoeffding bound for a `[0, gamma]`-valued virtual-action functional. -/
theorem conc_virtualAction_avg_upper [inst.IsRegular] (κ : PMF (I_r ⊕ I_c) → J → K)
    (δ : ℝ) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) (q : ℕ) (g : J → K → ℝ)
    (hg_mem : ∀ j k, g j k ∈ Set.Icc 0 inst.gamma) :
    inst.pathMeasure.real
      {ω : SamplePath I_r I_c J K |
        (∑ s ∈ Finset.range (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
            g j (κ (inst.virtualWeight κ δ q ω s) j)) / (inst.phaseHalf q : ℝ) +
          inst.gamma * Real.sqrt (Real.log (1 / δ') / (inst.phaseStart q : ℝ)) <
          (∑ s ∈ Finset.range (inst.phaseHalf q),
            g (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) / (inst.phaseHalf q : ℝ)} ≤ δ' := by
  let N : ℕ := inst.phaseHalf q
  have hNpos : 0 < N := inst.one_le_phaseHalf q
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let α : ℕ → Type _ := fun s ↦ (Fin s → J) × (Fin (inst.phaseStart q - inst.phaseHalf q) → J)
  let X : ∀ s, SamplePath I_r I_c J K → α s := fun s ω ↦ inst.virtualPrefixPair q s ω
  let Y : ℕ → SamplePath I_r I_c J K → J := arrivalRV
  let θ : ∀ s, α s → PMF (I_r ⊕ I_c) := fun s p ↦
    inst.virtualWeight κ δ q (inst.virtualPrefixPad q s p) s
  let f : ∀ s, α s × J → ℝ := fun s (p, j) ↦ g j (κ (θ s p) j)
  have htail := oscillation_condHoeffding_indep_ge_le inst.gamma_nonneg N
    (fun s hs ↦ inst.measurable_virtualPrefixPair hs.le)
    (fun s hs ↦ inst.measurable_arrivalRV_virtualPrefix_succ q s hs)
    (fun s hs ↦ inst.indep_arrivalRV_virtualPrefixFiltration q s hs)
    (fun s _ ↦ (Measurable.of_discrete (f := f s)).stronglyMeasurable)
    (fun s _ ↦ ⟨inst.gamma, fun p j ↦ by
      dsimp only [f]
      exact abs_le.mpr
        ⟨by linarith [(hg_mem j (κ (θ s p) j)).1, inst.gamma_nonneg], (hg_mem j _).2⟩⟩)
    (fun s _ p j₁ j₂ ↦ by
      dsimp only [f]
      exact abs_sub_le_iff.mpr
        ⟨by linarith [(hg_mem j₁ (κ (θ s p) j₁)).2, (hg_mem j₂ (κ (θ s p) j₂)).1],
         by linarith [(hg_mem j₂ (κ (θ s p) j₂)).2, (hg_mem j₁ (κ (θ s p) j₁)).1]⟩) hδ0 hδ1
  have hsub : {ω : SamplePath I_r I_c J K |
        (∑ s ∈ Finset.range N, ∑ j : J, (inst.arrivalProb j).toReal *
            g j (κ (inst.virtualWeight κ δ q ω s) j)) / (N : ℝ) +
          inst.gamma * Real.sqrt (Real.log (1 / δ') / (inst.phaseStart q : ℝ)) <
          (∑ s ∈ Finset.range N, g (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) / (N : ℝ)} ⊆
      {ω | (N : ℝ) * (inst.gamma * Real.sqrt (Real.log (1 / δ') / (2 * (N : ℝ)))) <
        ∑ s ∈ Finset.range N, (f s (X s ω, Y s ω) -
          ∫ j, f s (X s ω, j) ∂(inst.pathMeasure.map (Y s)))} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hL : ∑ s ∈ Finset.range N, f s (X s ω, Y s ω) =
        ∑ s ∈ Finset.range N, g (arrivalRV s ω) (inst.virtualAction κ δ q ω s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hθ : θ s (X s ω) = inst.virtualWeight κ δ q ω s :=
        (inst.virtualWeight_eq_virtualPrefixPad κ δ q s s (Finset.mem_range.mp hs).le le_rfl ω).symm
      simp [f, hθ, Y, virtualAction_def]
    have hR : ∑ s ∈ Finset.range N, ∫ j, f s (X s ω, j) ∂(inst.pathMeasure.map (Y s)) =
        ∑ s ∈ Finset.range N, ∑ j : J, (inst.arrivalProb j).toReal *
          g j (κ (inst.virtualWeight κ δ q ω s) j) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hθ : θ s (X s ω) = inst.virtualWeight κ δ q ω s :=
        (inst.virtualWeight_eq_virtualPrefixPad κ δ q s s (Finset.mem_range.mp hs).le le_rfl ω).symm
      have hint : ∫ j : J, f s (X s ω, j) ∂inst.arrivalProb.toMeasure =
          ∑ j : J, (inst.arrivalProb j).toReal * f s (X s ω, j) := by
        have hcomp := inst.integral_comp_arrivalRV s (fun j ↦ f s (X s ω, j))
        rwa [← integral_map (measurable_arrivalRV s).aemeasurable
          (Measurable.of_discrete (f := fun j ↦ f s (X s ω, j))).aestronglyMeasurable,
          inst.map_arrivalRV s] at hcomp
      rw [inst.map_arrivalRV s, hint]; simp [f, hθ]
    rw [Finset.sum_sub_distrib, hL, hR]
    have h2N : (2 : ℝ) * (N : ℝ) = (inst.phaseStart q : ℝ) := by
      exact_mod_cast inst.two_mul_phaseHalf q
    rw [h2N]
    have hmul := mul_lt_mul_of_pos_left hω hNr
    rw [mul_add, mul_div_cancel₀ _ hNr.ne', mul_div_cancel₀ _ hNr.ne'] at hmul
    linarith
  exact (measureReal_mono hsub).trans htail

/-- Lower-tail adaptive Hoeffding bound for a `[0, gamma]`-valued virtual-action functional. -/
theorem conc_virtualAction_avg_lower [inst.IsRegular] (κ : PMF (I_r ⊕ I_c) → J → K)
    (δ : ℝ) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) (q : ℕ) (g : J → K → ℝ)
    (hg_mem : ∀ j k, g j k ∈ Set.Icc 0 inst.gamma) :
    inst.pathMeasure.real
      {ω : SamplePath I_r I_c J K |
        (∑ s ∈ Finset.range (inst.phaseHalf q),
            g (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) / (inst.phaseHalf q : ℝ) <
          (∑ s ∈ Finset.range (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
            g j (κ (inst.virtualWeight κ δ q ω s) j)) / (inst.phaseHalf q : ℝ) -
          inst.gamma * Real.sqrt (Real.log (1 / δ') / (inst.phaseStart q : ℝ))} ≤ δ' := by
  let N : ℕ := inst.phaseHalf q
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (inst.one_le_phaseHalf q)
  have hup := inst.conc_virtualAction_avg_upper κ δ hδ0 hδ1 q (fun j k ↦ inst.gamma - g j k)
    (fun j k ↦ ⟨sub_nonneg.mpr (hg_mem j k).2, sub_le_self _ (hg_mem j k).1⟩)
  refine (measureReal_mono fun ω hω ↦ ?_).trans hup
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hprob : ∀ s : ℕ, ∑ j : J, (inst.arrivalProb j).toReal *
      (inst.gamma - g j (κ (inst.virtualWeight κ δ q ω s) j)) =
      inst.gamma - ∑ j : J, (inst.arrivalProb j).toReal *
        g j (κ (inst.virtualWeight κ δ q ω s) j) := fun s ↦ by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      inst.arrivalProb.sum_toReal_eq_one, one_mul]
  have hL : (∑ s ∈ Finset.range N, ∑ j : J, (inst.arrivalProb j).toReal *
        (inst.gamma - g j (κ (inst.virtualWeight κ δ q ω s) j))) / (N : ℝ) =
      inst.gamma - (∑ s ∈ Finset.range N, ∑ j : J, (inst.arrivalProb j).toReal *
        g j (κ (inst.virtualWeight κ δ q ω s) j)) / (N : ℝ) := by
    simp_rw [hprob, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hNr.ne']
  have hR : (∑ s ∈ Finset.range N, (inst.gamma -
        g (arrivalRV s ω) (inst.virtualAction κ δ q ω s))) / (N : ℝ) =
      inst.gamma - (∑ s ∈ Finset.range N,
        g (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) / (N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hNr.ne']
  rw [hL, hR]; linarith

end VirtualConcentration

end AllocationInstance

end Papers.arxiv_2212_02855
