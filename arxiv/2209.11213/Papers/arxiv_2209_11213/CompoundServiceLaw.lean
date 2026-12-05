module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11213.SpecialFunctions
public import Papers.arxiv_2209_11213.ThresholdFunctions
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

/-!
# Compound Negative-Binomial–Exponential Service Law

This module provides the stochastic compound-distribution bridge justifying Section IV (lines 201
and 265) of Banawan, Arafa, and Seddik, *"Timely Multi-Process Estimation with Erasures"*
(`arXiv:2209.11213v1`), showing that the total epoch service time
$\tilde{Y} = \sum_{k=1}^K \sum_{m=1}^{M^{[k]}} Y^{[k]}(m)$—a random sum of independent
$\mathrm{Exp}(\mu)$ service times indexed by $K$ independent shifted-geometric transmission counts
with erasure probability $\epsilon \in [0, 1)$—has law `epochServiceMeasure K μ ε`:

1. **Sum of i.i.d. Geometric Variables (`hasLaw_sum_iid_geometricMeasure`)**:
   The sum of $K$ independent `geometricMeasure p` excess-attempt counts has law
   `TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (p : ℝ)`, yielding exact trial-count
   probabilities `negBinomWeight K ε n` (`measure_sum_iid_geometric_eq_negBinomWeight` and
   `measureReal_sum_iid_geometric_eq_negBinomWeight`).
2. **Compound Exponential Sum (`hasLaw_compound_sum_expMeasure_epochServiceMeasure` and
   `hasLaw_multiProcess_totalService_epochServiceMeasure`)**:
   Summing $\sum_{k=1}^K (N_k + 1)$ independent `expMeasure μ` service times produces a random
   variable whose law equals `epochServiceMeasure K μ ε`.
3. **Laplace Transform Form of $G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(\tau)$
   (`marginalMSEG_eq_sum_expMeasure`)**:
   Direct identification of $\frac{\mu}{2\theta_k + \mu}$ in `marginalMSEG` with
   $\mathbb{E}[e^{-2\theta_k Y}]$ under `ProbabilityTheory.expMeasure μ`.

## Main declarations

* `Papers.arxiv_2209_11213.hasLaw_sum_iid_geometricMeasure`: sum of $K$ i.i.d. geometric excess
  counts follows `TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (p : ℝ)`.
* `Papers.arxiv_2209_11213.measure_sum_iid_geometric_eq_negBinomWeight`,
  `Papers.arxiv_2209_11213.measureReal_sum_iid_geometric_eq_negBinomWeight`: exact shifted
  negative-binomial probabilities for total trial counts $\sum_{k=1}^K (N_k + 1) = n + K$.
* `Papers.arxiv_2209_11213.hasLaw_compound_sum_expMeasure_epochServiceMeasure`: compound
  negative-binomial sum of i.i.d. exponential service times has law `epochServiceMeasure K μ ε`.
* `Papers.arxiv_2209_11213.hasLaw_multiProcess_totalService_epochServiceMeasure`: full
  multi-process total epoch service time $\sum_{j < \sum_{k=1}^K (N_k + 1)} Y_j$ has law
  `epochServiceMeasure K μ ε`.
* `Papers.arxiv_2209_11213.marginalMSEG_eq_sum_expMeasure`: identification of
  `marginalMSEG` with the exponential Laplace expectation $\mathbb{E}[e^{-2\theta_k Y}]$.

## Source correspondence

* Section IV, lines 201 & 265: `hasLaw_sum_iid_geometricMeasure`,
  `measure_sum_iid_geometric_eq_negBinomWeight`,
  `hasLaw_compound_sum_expMeasure_epochServiceMeasure`,
  `hasLaw_multiProcess_totalService_epochServiceMeasure`.
* Section IV, Theorem 1 & Eq. (33) (lines 219, 259–263): `marginalMSEG_eq_sum_expMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The sum of `K` independent `ProbabilityTheory.geometricMeasure p` random variables (`p ≠ 0`)
has law `TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (p : ℝ)`. -/
theorem hasLaw_sum_iid_geometricMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : ℕ) {p : unitInterval} (hp : p ≠ 0)
    {N : Fin K → Ω → ℕ} (hind : iIndepFun N P)
    (hlaw : ∀ k : Fin K, HasLaw (N k) (ProbabilityTheory.geometricMeasure p) P) :
    HasLaw (fun ω ↦ ∑ k : Fin K, N k ω)
      (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (p : ℝ)) P := by
  have hp_pos : (0 : ℝ) < (p : ℝ) :=
    lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  induction K with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
    rw [TauCeti.Probability.negativeBinomialMeasure_zero hp_pos hp1]
    exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  | succ k ih =>
    let N' : Fin k → Ω → ℕ := fun i ↦ N (Fin.castSucc i)
    have hind' : iIndepFun N' P := hind.precomp (Fin.castSucc_injective k)
    have hlaw' : ∀ i : Fin k, HasLaw (N' i) (ProbabilityTheory.geometricMeasure p) P :=
      fun i ↦ hlaw (Fin.castSucc i)
    have ih_sum := ih hind' hlaw'
    have hfun_eq : (fun ω ↦ ∑ i : Fin (k + 1), N i ω) =
        (fun ω ↦ ∑ i : Fin k, N' i ω) + N (Fin.last k) := by
      ext ω
      simp only [Pi.add_apply, Fin.sum_univ_castSucc, N']
    have herase_eq : (∑ i ∈ Finset.univ.erase (Fin.last k), N i) =
        fun ω ↦ ∑ i : Fin k, N' i ω := by
      ext ω
      simp only [Finset.sum_apply]
      apply Nat.add_right_cancel (m := N (Fin.last k) ω)
      dsimp only [N']
      rw [add_comm, Finset.add_sum_erase Finset.univ (fun i ↦ N i ω) (Finset.mem_univ _),
        Fin.sum_univ_castSucc]
    have hind_step : IndepFun (fun ω ↦ ∑ i : Fin k, N' i ω) (N (Fin.last k)) P := by
      rw [← herase_eq]
      exact hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hlaw i).aemeasurable)
        (Finset.notMem_erase (Fin.last k) Finset.univ)
    have _ : IsProbabilityMeasure
        (TauCeti.Probability.negativeBinomialMeasure (k : ℝ) (p : ℝ)) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
        (Nat.cast_nonneg k) hp_pos hp1
    have hadd := hind_step.hasLaw_add ih_sum (hlaw (Fin.last k))
    rw [TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp,
      TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
        (Nat.cast_nonneg k) zero_le_one] at hadd
    simpa only [← hfun_eq, Nat.cast_succ] using hadd

/-- For `K ≥ 1` independent `geometricMeasure (1 - ε)` excess-attempt counts `N k`, the total
shifted trial count `∑ k, (N k + 1)` takes value `n + K` with `P`-measure
`ENNReal.ofReal (negBinomWeight K ε n)`. -/
theorem measure_sum_iid_geometric_eq_negBinomWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {N : Fin K → Ω → ℕ} (hind : iIndepFun N P)
    (hlaw : ∀ k : Fin K, HasLaw (N k)
      (ProbabilityTheory.geometricMeasure
        ⟨1 - ε, sub_nonneg.mpr hε₁.le, sub_le_self 1 hε₀⟩) P)
    (n : ℕ) :
    P {ω | ∑ k : Fin K, (N k ω + 1) = n + K} = ENNReal.ofReal (negBinomWeight K ε n) := by
  let p : unitInterval := ⟨1 - ε, sub_nonneg.mpr hε₁.le, sub_le_self 1 hε₀⟩
  have hp : p ≠ 0 := by
    intro h
    have hval : (p : ℝ) = 0 := congrArg Subtype.val h
    change 1 - ε = 0 at hval
    linarith
  have hsum := hasLaw_sum_iid_geometricMeasure K hp hind hlaw
  have hevent : {ω | ∑ k : Fin K, (N k ω + 1) = n + K} =
      (fun ω ↦ ∑ k : Fin K, N k ω) ⁻¹' {n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Nat.add_right_cancel_iff]
  rw [hevent, ← Measure.map_apply_of_aemeasurable hsum.aemeasurable (measurableSet_singleton n),
    hsum.map_eq]
  change TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (1 - ε) {n} =
    ENNReal.ofReal (negBinomWeight K ε n)
  rw [TauCeti.Probability.negativeBinomialMeasure_singleton
      (Nat.cast_nonneg K) (sub_pos.mpr hε₁) (sub_le_self 1 hε₀) n,
    negativeBinomialWeight_eq_ofReal hK hε₀ hε₁ n]

/-- Real-valued probability `P.real {ω | ∑ k, (N k ω + 1) = n + K} = negBinomWeight K ε n`. -/
theorem measureReal_sum_iid_geometric_eq_negBinomWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {N : Fin K → Ω → ℕ} (hind : iIndepFun N P)
    (hlaw : ∀ k : Fin K, HasLaw (N k)
      (ProbabilityTheory.geometricMeasure
        ⟨1 - ε, sub_nonneg.mpr hε₁.le, sub_le_self 1 hε₀⟩) P)
    (n : ℕ) :
    P.real {ω | ∑ k : Fin K, (N k ω + 1) = n + K} = negBinomWeight K ε n := by
  rw [measureReal_def, measure_sum_iid_geometric_eq_negBinomWeight hK hε₀ hε₁ hind hlaw n,
    ENNReal.toReal_ofReal (negBinomWeight_nonneg hε₀ hε₁ n)]

private theorem hasLaw_sum_iid_expMeasure_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hlaw : ∀ j < d, HasLaw (Y j) (ProbabilityTheory.expMeasure α) P) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range d, Y j ω)
      (ProbabilityTheory.gammaMeasure (d : ℝ) α) P := by
  have _ : SigmaFinite (ProbabilityTheory.expMeasure α) := by
    rw [ProbabilityTheory.expMeasure]
    infer_instance
  let Y' : Fin d → Ω → ℝ := fun j ↦ Y j.1
  have hind' : iIndepFun Y' P := hind.precomp (Fin.val_injective (n := d))
  have hmeas' : ∀ j : Fin d, AEMeasurable (Y' j) P := fun j ↦ (hlaw j.1 j.2).aemeasurable
  have hrec : ∀ k : ℕ, k < d →
      HasLaw (fun ω ↦ ∑ j ∈ Finset.range (k + 1), Y j ω)
        (ProbabilityTheory.gammaMeasure ((k + 1 : ℕ) : ℝ) α) P := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 : (fun ω ↦ ∑ j ∈ Finset.range 1, Y j ω) = Y 0 := by
        ext ω
        simp only [Finset.range_one, Finset.sum_singleton]
      rw [h1, Nat.cast_one]
      exact hlaw 0 hk
    | succ k ih =>
      intro hk
      let s : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.1 < k + 1
      let idx : Fin d := ⟨k + 1, hk⟩
      have hind_step : IndepFun (∑ j ∈ s, Y' j) (Y' idx) P :=
        hind'.indepFun_finsetSum_of_notMem₀ hmeas' (by simp [s, idx])
      have hsum_eq : (∑ j ∈ s, Y' j) = fun ω ↦ ∑ j ∈ Finset.range (k + 1), Y j ω := by
        ext ω
        simp only [Finset.sum_apply, s, Y']
        refine Finset.sum_nbij' (fun j : Fin d ↦ j.1)
          (fun m ↦ if hm : m < d then ⟨m, hm⟩ else ⟨0, by omega⟩)
          (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun m hm ↦ by
            have hm' : m < d := Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.le_of_lt hk)
            simp only [Finset.mem_filter, Finset.mem_univ, hm', ↓reduceDIte, true_and]
            exact Finset.mem_range.mp hm)
          (fun j _ ↦ by simp)
          (fun m hm ↦ by
            have hm' : m < d := Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.le_of_lt hk)
            simp [hm'])
          (fun _ _ ↦ rfl)
      rw [hsum_eq] at hind_step
      have hadd := hind_step.hasLaw_add (ih (Nat.lt_of_succ_lt hk)) (hlaw (k + 1) hk)
      rw [ProbabilityTheory.expMeasure,
        TauCeti.Probability.gammaMeasure_conv_gammaMeasure
          (by positivity) zero_lt_one hα] at hadd
      have hcast : (((k + 1 : ℕ) : ℝ) + 1) = ((k + 1 + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have hfun_eq : (fun ω ↦ ∑ j ∈ Finset.range (k + 1), Y j ω) + Y (k + 1) =
          fun ω ↦ ∑ j ∈ Finset.range (k + 1 + 1), Y j ω := by
        ext ω
        simp only [Pi.add_apply, Finset.sum_range_succ]
      rwa [hcast, hfun_eq] at hadd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact hrec k (Nat.lt_succ_self k)

/-- Compound negative-binomial–exponential service law: if `N` has the `negativeBinomialMeasure`
excess-attempt law `negativeBinomialMeasure (K : ℝ) (1 - ε)` independently of i.i.d.
`expMeasure μ` service times `Y : ℕ → Ω → ℝ`, then the compound total epoch service time
`∑ j ∈ Finset.range (N ω + K), Y j ω` has law `epochServiceMeasure K μ ε`. -/
theorem hasLaw_compound_sum_expMeasure_epochServiceMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} (hK : 1 ≤ K) {μ ε : ℝ}
    (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {N : Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hN : HasLaw N (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (1 - ε)) P)
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j : ℕ, HasLaw (Y j) (ProbabilityTheory.expMeasure μ) P)
    (hNY : IndepFun N (fun ω j ↦ Y j ω) P) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range (N ω + K), Y j ω) (epochServiceMeasure K μ ε) P := by
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (N ω + K), Y j ω
  let N_m : Ω → ℕ := hN.aemeasurable.mk N
  let Y_m : ℕ → Ω → ℝ := fun j ↦ (hY_law j).aemeasurable.mk (Y j)
  let S_m : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (N_m ω + K), Y_m j ω
  have hN_meas : Measurable N_m := hN.aemeasurable.measurable_mk
  have hN_ae : N =ᵐ[P] N_m := hN.aemeasurable.ae_eq_mk
  have hY_meas : ∀ j : ℕ, Measurable (Y_m j) := fun j ↦ (hY_law j).aemeasurable.measurable_mk
  have hY_ae : ∀ j : ℕ, Y j =ᵐ[P] Y_m j := fun j ↦ (hY_law j).aemeasurable.ae_eq_mk
  have hY_all_ae : ∀ᵐ ω ∂P, ∀ j : ℕ, Y j ω = Y_m j ω := ae_all_iff.mpr hY_ae
  have hS_ae : S =ᵐ[P] S_m := by
    filter_upwards [hN_ae, hY_all_ae] with ω hNω hYω
    change (∑ j ∈ Finset.range (N ω + K), Y j ω) = ∑ j ∈ Finset.range (N_m ω + K), Y_m j ω
    rw [hNω]
    exact Finset.sum_congr rfl fun j _ ↦ hYω j
  have hpre_m : ∀ s : Set ℝ, S_m ⁻¹' s =
      ⋃ n : ℕ, N_m ⁻¹' {n} ∩ (fun ω ↦ ∑ j ∈ Finset.range (n + K), Y_m j ω) ⁻¹' s := by
    intro s
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, S_m]
    constructor
    · intro hω
      exact ⟨N_m ω, rfl, hω⟩
    · rintro ⟨n, rfl, hω⟩
      exact hω
  have hS_m_meas : Measurable S_m := by
    intro s hs
    rw [hpre_m s]
    refine MeasurableSet.iUnion fun n ↦ ?_
    exact (hN_meas (measurableSet_singleton n)).inter
      ((Finset.measurable_sum _ fun j _ ↦ hY_meas j) hs)
  have hS_aemeas : AEMeasurable S P := hS_m_meas.aemeasurable.congr hS_ae.symm
  refine ⟨hS_aemeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hS_aemeas hs]
  have hmeas_congr_S : P (S ⁻¹' s) = P (S_m ⁻¹' s) := by
    refine measure_congr ?_
    filter_upwards [hS_ae] with ω hω
    change (S ω ∈ s) ↔ (S_m ω ∈ s)
    rw [hω]
  rw [hmeas_congr_S, hpre_m s]
  let A : ℕ → Set Ω :=
    fun n ↦ N_m ⁻¹' {n} ∩ (fun ω ↦ ∑ j ∈ Finset.range (n + K), Y_m j ω) ⁻¹' s
  have hdisj : Pairwise fun m n ↦ Disjoint (A m) (A n) := fun m n hmn ↦
    Set.disjoint_left.mpr fun ω hm hn ↦ hmn (hm.1.symm.trans hn.1)
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    (hN_meas (measurableSet_singleton n)).inter
      ((Finset.measurable_sum _ fun j _ ↦ hY_meas j) hs)
  rw [measure_iUnion hdisj hA_meas]
  have hterm : ∀ n : ℕ, P (A n) =
      TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n *
        ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ s := by
    intro n
    let B : Set Ω := N ⁻¹' {n} ∩ (fun ω ↦ ∑ j ∈ Finset.range (n + K), Y j ω) ⁻¹' s
    have hAB : P (A n) = P B := by
      refine measure_congr ?_
      filter_upwards [hN_ae, hY_all_ae] with ω hNω hYω
      have hsumω : (∑ j ∈ Finset.range (n + K), Y j ω) =
          ∑ j ∈ Finset.range (n + K), Y_m j ω :=
        Finset.sum_congr rfl fun j _ ↦ hYω j
      change (N_m ω ∈ ({n} : Set ℕ) ∧ (∑ j ∈ Finset.range (n + K), Y_m j ω) ∈ s) ↔
        (N ω ∈ ({n} : Set ℕ) ∧ (∑ j ∈ Finset.range (n + K), Y j ω) ∈ s)
      rw [hNω, hsumω]
    have hNY_n : IndepFun N (fun ω ↦ ∑ j ∈ Finset.range (n + K), Y j ω) P :=
      hNY.comp measurable_id (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    have hmul : P B = P (N ⁻¹' {n}) * P ((fun ω ↦ ∑ j ∈ Finset.range (n + K), Y j ω) ⁻¹' s) :=
      hNY_n.measure_inter_preimage_eq_mul {n} s (measurableSet_singleton n) hs
    have hN_mass : P (N ⁻¹' {n}) =
        TauCeti.Probability.negativeBinomialWeight (K : ℝ) (1 - ε) n := by
      rw [← Measure.map_apply_of_aemeasurable hN.aemeasurable (measurableSet_singleton n),
        hN.map_eq, TauCeti.Probability.negativeBinomialMeasure_singleton
          (Nat.cast_nonneg K) (sub_pos.mpr hε₁) (sub_le_self 1 hε₀) n]
    have hY_sum_law : HasLaw (fun ω ↦ ∑ j ∈ Finset.range (n + K), Y j ω)
        (ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ) P :=
      hasLaw_sum_iid_expMeasure_gammaMeasure
        (Nat.le_add_left_of_le hK) hμ hY_indep (fun j _ ↦ hY_law j)
    have hY_mass : P ((fun ω ↦ ∑ j ∈ Finset.range (n + K), Y j ω) ⁻¹' s) =
        ProbabilityTheory.gammaMeasure ((n + K : ℕ) : ℝ) μ s := by
      rw [← Measure.map_apply_of_aemeasurable hY_sum_law.aemeasurable hs, hY_sum_law.map_eq]
    rw [hAB, hmul, hN_mass, hY_mass]
  simp_rw [hterm]
  rw [epochServiceMeasure_def, Measure.sum_apply _ hs]
  rfl

/-- Full multi-process total epoch service law: for `K ≥ 1` independent geometric excess-attempt
counts `N : Fin K → Ω → ℕ` (with `M k ω = N k ω + 1`) independent of i.i.d. `expMeasure μ`
service times `Y : ℕ → Ω → ℝ`, the compound sum `∑ j ∈ Finset.range (∑ k, (N k ω + 1)), Y j ω`
has law `epochServiceMeasure K μ ε`. -/
theorem hasLaw_multiProcess_totalService_epochServiceMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K) {μ ε : ℝ}
    (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {N : Fin K → Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hN_indep : iIndepFun N P)
    (hN_law : ∀ k : Fin K, HasLaw (N k)
      (ProbabilityTheory.geometricMeasure
        ⟨1 - ε, sub_nonneg.mpr hε₁.le, sub_le_self 1 hε₀⟩) P)
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j : ℕ, HasLaw (Y j) (ProbabilityTheory.expMeasure μ) P)
    (hNY : IndepFun (fun ω k ↦ N k ω) (fun ω j ↦ Y j ω) P) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range (∑ k : Fin K, (N k ω + 1)), Y j ω)
      (epochServiceMeasure K μ ε) P := by
  let p : unitInterval := ⟨1 - ε, sub_nonneg.mpr hε₁.le, sub_le_self 1 hε₀⟩
  have hp : p ≠ 0 := by
    intro h
    have hval : (p : ℝ) = 0 := congrArg Subtype.val h
    change 1 - ε = 0 at hval
    linarith
  have hN_sum : HasLaw (fun ω ↦ ∑ k : Fin K, N k ω)
      (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (1 - ε)) P :=
    hasLaw_sum_iid_geometricMeasure K hp hN_indep hN_law
  have hNY_sum : IndepFun (fun ω ↦ ∑ k : Fin K, N k ω) (fun ω j ↦ Y j ω) P :=
    hNY.comp (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) measurable_id
  have hlaw := hasLaw_compound_sum_expMeasure_epochServiceMeasure hK hμ hε₀ hε₁
    hN_sum hY_indep hY_law hNY_sum
  have hcongr : (fun ω ↦ ∑ j ∈ Finset.range (∑ k : Fin K, (N k ω + 1)), Y j ω) =
      fun ω ↦ ∑ j ∈ Finset.range ((∑ k : Fin K, N k ω) + K), Y j ω := by
    ext ω
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  rwa [hcongr]

/-- Identification of `marginalMSEG θ σ μ τ` with its exponential Laplace expectation form
`∑ k, (σ k ^ 2 / (2 * θ k)) * (1 - E[exp (-2 * θ k * Y)] * exp (-2 * θ k * τ))` under
`ProbabilityTheory.expMeasure μ`. -/
theorem marginalMSEG_eq_sum_expMeasure {K : ℕ} (θ σ : Fin K → ℝ) {μ : ℝ}
    (hμ : 0 < μ) (hθ : ∀ k, 0 < θ k) (τ : ℝ) :
    marginalMSEG θ σ μ τ =
      ∑ k : Fin K, (σ k ^ 2 / (2 * θ k)) *
        (1 - (∫ y, Real.exp (-2 * θ k * y) ∂(ProbabilityTheory.expMeasure μ)) *
          Real.exp (-2 * θ k * τ)) := by
  rw [marginalMSEG_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hμ (t := -2 * θ k) (by linarith [hθ k])
  simp only [ProbabilityTheory.mgf, id_eq] at hmgf
  have hexp : ∫ y, Real.exp (-2 * θ k * y) ∂(ProbabilityTheory.expMeasure μ) =
      μ / (2 * θ k + μ) := by
    rw [hmgf]
    ring
  rw [hexp]

end Papers.arxiv_2209_11213

end
