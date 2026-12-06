module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "Compress-Forward Schemes
   for General Networks", arXiv:2209.10017 (v1), https://arxiv.org/abs/2209.10017. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.LayeredCompressForward
public import Papers.arxiv_2209_10017.Compactification
public import Papers.arxiv_2209_10017.Convergence
public import Papers.arxiv_2209_10017.CutSetEquivalence

/-!
# Main Compress-Forward Achievability Results (Corollary 1)

This module combines Theorem 1 (`exists_layering_mem_layerRateRegion`), empty-layer compactification
(`layerRateRegion_subset_orderedPartitionRateRegion`), cut-set rate-region equivalence
(`exists_mem_compositeRateRegion_of_cutSet`), and the Yassaee–Aref ordered-partition
compress-forward achievability theorem (`yassaee_aref_ordered_partition_cf_achievable`, proved
unconditionally under standard Lean axioms in `PaperLib`) to prove **Corollary 1**
(`\label{maincorollary}`) of `arXiv:2209.10017v1` under both average and maximum block decoding
error.

## Main declarations

- `Papers.arxiv_2209_10017.exists_orderedRelayPartition_mem_of_compositeRateRegion`: every
  compression rate vector in $\hat{\mathcal{R}}_d$ lies in `orderedPartitionRateRegion` for some
  nonempty-stage `OrderedRelayPartition d`.
- `Papers.arxiv_2209_10017.isAchievableRelayAvgRate_of_cutSet`,
  `Papers.arxiv_2209_10017.isAchievableRelayMaxRate_of_cutSet`: **Corollary 1** for a fixed
  factored single-letter distribution `cfJointPMF hd pX1 pX pYhat W`.
- `Papers.arxiv_2209_10017.cutSetAdmissibleSourceRates`,
  `Papers.arxiv_2209_10017.isAchievableRelayAvgRate_of_lt_sSup_cutSet`,
  `Papers.arxiv_2209_10017.isAchievableRelayMaxRate_of_lt_sSup_cutSet`: **Corollary 1** in
  supremum (`max_p`) form (`mainresult.tex:30`).

## Source correspondence

In `arXiv:2209.10017`:
- `mainresult.tex:11-14` (`\label{theoremone}`) + `layerings.tex:31`:
  `exists_orderedRelayPartition_mem_of_compositeRateRegion`.
- `mainresult.tex:25-86` (`\label{maincorollary}`, `\label{cor9}`):
  `cutSetAdmissibleSourceRates`, `isAchievableRelayAvgRate_of_cutSet`,
  `isAchievableRelayMaxRate_of_cutSet`, `isAchievableRelayAvgRate_of_lt_sSup_cutSet`,
  `isAchievableRelayMaxRate_of_lt_sSup_cutSet`.

## Formalization notes

- In `mainresult.tex:37` (`\label{achievability}`), the right-hand side is printed as
  $I(X_S; \hat{Y}_{\mathcal{S}(d)\setminus S} \mid X_{\mathcal{S}(d)\setminus S} Y_d)$ instead of
  the derived inequality (`mainresult.tex:83`, `\label{cor9}`)
  $I(X_S; \hat{Y}_{\mathcal{S}(d)\setminus S} Y_d \mid X_{\mathcal{S}(d)\setminus S})$;
  Corollary 1 is formalized here with the true derived cut-set condition (`cor9`).
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2209_10017

open InformationTheory

section MainCorollaries

/-- Every compression rate vector $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$ lies in the
ordered-partition compress-forward region `orderedPartitionRateRegion` for some nonempty-stage
`OrderedRelayPartition d`, obtained by compactifying the layering from Theorem 1. -/
theorem exists_orderedRelayPartition_mem_of_compositeRateRegion
    {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {Rhat : relayNodes d → ℝ} (hRhat : Rhat ∈ compositeRateRegion hd P) :
    ∃ Pord : OrderedRelayPartition d, Rhat ∈ orderedPartitionRateRegion P Pord := by
  obtain ⟨L, hL⟩ := exists_layering_mem_layerRateRegion P hRhat
  exact ⟨L.toOrderedRelayPartition, layerRateRegion_subset_orderedPartitionRateRegion P L hL⟩

/-- **Corollary 1 (`mainresult.tex:25-86`, maximum block error, fixed single-letter law)**:
under the factored distribution `cfJointPMF hd pX1 pX pYhat W` satisfying the strict cut-set
condition (`\label{cor9}`) for all nonempty relay subsets $S \subseteq \mathcal{S}(d)$, every
nonnegative rate $R < I(X_0; \hat{Y}_{\mathcal{S}(d)} Y_{d-1} \mid X_{\mathcal{S}(d)})$ is
achievable under maximum block decoding error. -/
theorem isAchievableRelayMaxRate_of_cutSet
    {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    {R : ℝ} (hR0 : 0 ≤ R)
    (hcut : ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (yhatSubRV S) (ySubRV S)
        (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)) <
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
        (xSubRV (relayNodes d \ S)))
    (hR : R < condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
      (fun ω ↦ ω.1 (sourceNode d hd))
      (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
      (xSubRV (relayNodes d))) :
    IsAchievableRelayMaxRate hd W R := by
  obtain ⟨Rhat, hcomp, hcov⟩ := exists_mem_compositeRateRegion_of_cutSet hd pX1 pX pYhat W hcut
  obtain ⟨Pord, hdec⟩ :=
    exists_orderedRelayPartition_mem_of_compositeRateRegion hd (cfJointPMF hd pX1 pX pYhat W) hcomp
  exact yassaee_aref_ordered_partition_cf_achievable_max hd pX1 pX pYhat W Pord Rhat hR0 hcov
    hdec hR

/-- **Corollary 1 (`mainresult.tex:25-86`, average block error, fixed single-letter law)**:
under the factored distribution `cfJointPMF hd pX1 pX pYhat W` satisfying the strict cut-set
condition (`\label{cor9}`) for all nonempty relay subsets $S \subseteq \mathcal{S}(d)$, every
nonnegative rate $R < I(X_0; \hat{Y}_{\mathcal{S}(d)} Y_{d-1} \mid X_{\mathcal{S}(d)})$ is
achievable under average block decoding error. -/
theorem isAchievableRelayAvgRate_of_cutSet
    {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    {R : ℝ} (hR0 : 0 ≤ R)
    (hcut : ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (yhatSubRV S) (ySubRV S)
        (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)) <
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
        (xSubRV (relayNodes d \ S)))
    (hR : R < condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
      (fun ω ↦ ω.1 (sourceNode d hd))
      (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
      (xSubRV (relayNodes d))) :
    IsAchievableRelayAvgRate hd W R :=
  (isAchievableRelayMaxRate_of_cutSet hd pX1 pX pYhat W hR0 hcut hR).isAchievableRelayAvgRate

/-- Set of source mutual-information rates $I(X_0; \hat{Y}_{\mathcal{S}(d)} Y_{d-1} \mid
X_{\mathcal{S}(d)})$ realized by factored single-letter distributions `cfJointPMF hd pX1 pX pYhat W`
satisfying the strict cut-set condition (`\label{cor9}`) for all nonempty $S \subseteq
\mathcal{S}(d)$. -/
def cutSetAdmissibleSourceRates {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))]
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)) : Set ℝ :=
  { r : ℝ | ∃ (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.1))
      (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1)),
      (∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
        condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
          (yhatSubRV S) (ySubRV S)
          (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)) <
        condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
          (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
          (xSubRV (relayNodes d \ S))) ∧
      r = condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (fun ω ↦ ω.1 (sourceNode d hd))
        (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
        (xSubRV (relayNodes d)) }

/-- Membership characterization of `cutSetAdmissibleSourceRates`. -/
@[simp] theorem mem_cutSetAdmissibleSourceRates_iff {d : ℕ} (hd : 3 ≤ d)
    {X Y Yhat : Fin d → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))]
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)) {r : ℝ} :
    r ∈ cutSetAdmissibleSourceRates hd (Yhat := Yhat) W ↔
      ∃ (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.1))
        (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1)),
        (∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
          condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
            (yhatSubRV S) (ySubRV S)
            (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)) <
          condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
            (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
            (xSubRV (relayNodes d \ S))) ∧
        r = condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
          (fun ω ↦ ω.1 (sourceNode d hd))
          (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
          (xSubRV (relayNodes d)) := by
  rfl

private lemma bddAbove_cutSetAdmissibleSourceRates {d : ℕ} (hd : 3 ≤ d)
    {X Y Yhat : Fin d → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))]
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)) :
    BddAbove (cutSetAdmissibleSourceRates hd (Yhat := Yhat) W) := by
  refine ⟨Real.logb 2 (Fintype.card (X (sourceNode d hd))), fun r hr ↦ ?_⟩
  rw [mem_cutSetAdmissibleSourceRates_iff] at hr
  obtain ⟨pX1, pX, pYhat, _, rfl⟩ := hr
  set Q := cfJointPMF hd pX1 pX pYhat W
  rw [condMutualInfoRVBits_eq_cond_sub]
  have hnn : 0 ≤ condEntropyRVBits Q (fun ω ↦ ω.1 (sourceNode d hd))
      (fun ω ↦ ((yhatSubRV (relayNodes d) ω, yDestRV hd ω), xSubRV (relayNodes d) ω)) :=
    condEntropyRVBits_nonneg _ _ _
  have hle1 := condEntropyRVBits_le_entropyRVBits Q
    (fun ω ↦ ω.1 (sourceNode d hd)) (xSubRV (relayNodes d))
  have hle2 := entropyRVBits_le_logb_card Q (fun ω ↦ ω.1 (sourceNode d hd))
  linarith

/-- **Corollary 1 (`mainresult.tex:26-39`, supremum form, maximum block error)**:
any nonnegative rate strictly below `sSup (cutSetAdmissibleSourceRates hd W)` is achievable under
maximum block decoding error. -/
theorem isAchievableRelayMaxRate_of_lt_sSup_cutSet
    {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))]
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < sSup (cutSetAdmissibleSourceRates hd (Yhat := Yhat) W)) :
    IsAchievableRelayMaxRate hd W R := by
  have hne : (cutSetAdmissibleSourceRates hd (Yhat := Yhat) W).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hR
    linarith
  obtain ⟨r, hr_mem, hRr⟩ :=
    (lt_csSup_iff (bddAbove_cutSetAdmissibleSourceRates hd W) hne).mp hR
  rw [mem_cutSetAdmissibleSourceRates_iff] at hr_mem
  obtain ⟨pX1, pX, pYhat, hcut, rfl⟩ := hr_mem
  exact isAchievableRelayMaxRate_of_cutSet hd pX1 pX pYhat W hR0 hcut hRr

/-- **Corollary 1 (`mainresult.tex:26-39`, supremum form, average block error)**:
any nonnegative rate strictly below `sSup (cutSetAdmissibleSourceRates hd W)` is achievable under
average block decoding error. -/
theorem isAchievableRelayAvgRate_of_lt_sSup_cutSet
    {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))]
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < sSup (cutSetAdmissibleSourceRates hd (Yhat := Yhat) W)) :
    IsAchievableRelayAvgRate hd W R :=
  (isAchievableRelayMaxRate_of_lt_sSup_cutSet hd W hR0 hR).isAchievableRelayAvgRate

end MainCorollaries

end Papers.arxiv_2209_10017
