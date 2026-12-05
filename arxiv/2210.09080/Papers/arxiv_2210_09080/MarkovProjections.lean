module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09080.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.DirichletMultinomial.Aggregation
import TauCeti.Probability.Distributions.Multinomial.Poisson

/-!
# Markov Droplet Likelihoods, Product Factorizations, and Projected Estimands

This module formalizes the quadratic pairwise-screening replicate count (Ch. 1), multi-batch
discrete-time Markov droplet likelihoods and generalized Lotka-Volterra support invariance (Ch. 2),
hierarchical count-categorical disintegration and independent-marginal product factorizations of
`hPoMu` and `hNBDM` (Ch. 2–3), and working-submodel retraction projections with all twelve `hPoMu`,
`hNBDM`, and `ghNBDM` projected support-group estimand formulas (`arXiv:2210.09080v1`).

## Main declarations

* `choose_two_add_self`, `screeningAssaySubsetsEquiv`, `card_screeningAssaySubsets_eq`
  (`motivation/how.tex:25`).
* `eq_hierarchicalCountMeasure_map_totalCount_cond`, `hierarchicalCountMeasure_unique`,
  `map_totalCount_hierarchicalCountMeasure` (`initial_droplet/hierarchical.tex:4–30`).
* `globalDropletIndexEquiv`, `dropletFullLikelihood`, `batchObservedLikelihood_eq_prod`,
  `experimentObservedLikelihood_eq_prod`, `experimentObservedLikelihoodReal_eq_prod`,
  `glvDiscreteStep`, `realSupport_glvTrajectory` (`introduction/likelihoods.tex:33, 58–305`).
* `hPoMuMeasure_eq_hPoMuIndepMeasure`, `hNBDMMeasure_eq_hNBDMIndepMeasure`
  (`introduction/{hpomu,hnbdm}.tex`, `initial_droplet/{hpomu,dens_het}.tex`).
* `submodelRetraction_idempotent`, `gluttonousTreatmentProb_hPoMuMeasure`–
  `pickyControlProb_ghNBDMMeasure`, `tendsto_hNBDM_zeroProb_atTop`,
  `dirichletMultinomialMeasure_real_strainSupport_subset`
  (`introduction/hpomu.tex:38–114`, `introduction/projections.tex:13–445`).
-/

public section

namespace Papers.arxiv_2210_09080

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Quadratic Pairwise Interaction Screening Count -/

section ScreeningCount

/-- Sum of `n.choose 2` pairs and `n` controls (`motivation/how.tex:25`). -/
theorem choose_two_add_self (n : ℕ) : n.choose 2 + n = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdvd : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    calc (n + 1).choose 2 + (n + 1)
        = (n.choose 2 + n) + (n + 1) := by rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      _ = n * (n + 1) / 2 + 2 * (n + 1) / 2 := by rw [ih, Nat.mul_div_right (n + 1) (by positivity)]
      _ = (n * (n + 1) + 2 * (n + 1)) / 2 := (Nat.add_div_of_dvd_right hdvd).symm
      _ = (n + 1) * (n + 2) / 2 := by
          rw [show n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 2) by ring]

/-- Unordered pairs plus singleton controls on `ι` (`motivation/how.tex:25`). -/
theorem card_choose_two_add_card (ι : Type*) [Fintype ι] :
    (Fintype.card ι).choose 2 + Fintype.card ι = Fintype.card ι * (Fintype.card ι + 1) / 2 :=
  choose_two_add_self (Fintype.card ι)

/-- Unordered nonempty strain subsets of cardinality at most `2` (`motivation/how.tex:25`). -/
def screeningAssaySubsets (ι : Type*) [Fintype ι] : Finset (Finset ι) :=
  (Finset.powersetCard 2 (Finset.univ : Finset ι)).disjUnion
    (Finset.powersetCard 1 (Finset.univ : Finset ι))
    (Finset.disjoint_left.mpr fun _ h2 h1 ↦ by
      have hc2 := (Finset.mem_powersetCard.mp h2).2
      have hc1 := (Finset.mem_powersetCard.mp h1).2; omega)

theorem screeningAssaySubsets_def (ι : Type*) [Fintype ι] :
    screeningAssaySubsets ι =
      (Finset.powersetCard 2 (Finset.univ : Finset ι)).disjUnion
        (Finset.powersetCard 1 (Finset.univ : Finset ι))
        (Finset.disjoint_left.mpr fun _ h2 h1 ↦ by
          have hc2 := (Finset.mem_powersetCard.mp h2).2
          have hc1 := (Finset.mem_powersetCard.mp h1).2; omega) := (rfl)

@[simp]
theorem mem_screeningAssaySubsets {ι : Type*} [Fintype ι] {A : Finset ι} :
    A ∈ screeningAssaySubsets ι ↔ A.Nonempty ∧ A.card ≤ 2 := by
  rw [screeningAssaySubsets_def, Finset.mem_disjUnion, Finset.mem_powersetCard,
    Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and, ← Finset.card_pos]; omega

/-- Bijection between two-strain pairs `⊕` single-strain controls and `screeningAssaySubsets ι`
(`motivation/how.tex:25`). -/
def screeningAssaySubsetsEquiv (ι : Type*) [Fintype ι] :
    (Finset.powersetCard 2 (Finset.univ : Finset ι) ⊕ ι) ≃ screeningAssaySubsets ι :=
  Equiv.ofBijective
    (Sum.elim
      (fun A ↦ ⟨A.1, by
        rw [mem_screeningAssaySubsets, ← Finset.card_pos, (Finset.mem_powersetCard.mp A.2).2]
        omega⟩)
      (fun s ↦ ⟨{s}, by simp⟩))
    ⟨by
      rintro (A | s₁) (B | s₂) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : screeningAssaySubsets ι ↦ x.1) h))
      · have hc := congrArg (fun x : screeningAssaySubsets ι ↦ x.1.card) h
        simp [(Finset.mem_powersetCard.mp A.2).2] at hc
      · have hc := congrArg (fun x : screeningAssaySubsets ι ↦ x.1.card) h
        simp [(Finset.mem_powersetCard.mp B.2).2] at hc
      · exact congrArg Sum.inr
          (Finset.singleton_injective (congrArg (fun x : screeningAssaySubsets ι ↦ x.1) h)),
     fun ⟨A, hA⟩ ↦ by
      rw [mem_screeningAssaySubsets, ← Finset.card_pos] at hA
      rcases (by omega : A.card = 2 ∨ A.card = 1) with h2 | h1
      · exact ⟨Sum.inl ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩⟩, rfl⟩
      · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1; exact ⟨Sum.inr s, rfl⟩⟩

/-- Cardinality of `screeningAssaySubsets ι` as `S.choose 2 + S` (`motivation/how.tex:25`). -/
theorem card_screeningAssaySubsets (ι : Type*) [Fintype ι] :
    (screeningAssaySubsets ι).card = (Fintype.card ι).choose 2 + Fintype.card ι := by
  rw [screeningAssaySubsets_def, Finset.card_disjUnion, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_univ, Nat.choose_one_right]

/-- Quadratic replicate formula `(screeningAssaySubsets ι).card = S * (S + 1) / 2`
(`motivation/how.tex:25`). -/
theorem card_screeningAssaySubsets_eq (ι : Type*) [Fintype ι] :
    (screeningAssaySubsets ι).card = Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  rw [card_screeningAssaySubsets, card_choose_two_add_card]

end ScreeningCount

/-! ### 2. Hierarchical Count-Categorical Disintegration -/

section HierarchicalProb

/-- `hierarchicalCountMeasure μ κ` is a probability measure when `μ` and each `κ n` are
probability measures (`initial_droplet/hierarchical.tex:26`). -/
theorem isProbabilityMeasure_hierarchicalCountMeasure {ι : Type*} {μ : Measure ℕ}
    {κ : ℕ → Measure (ι → ℕ)} [IsProbabilityMeasure μ] (hκ : ∀ n, IsProbabilityMeasure (κ n)) :
    IsProbabilityMeasure (hierarchicalCountMeasure μ κ) := by
  rw [hierarchicalCountMeasure_def]; exact isProbabilityMeasure_bind (.of_discrete) (.of_forall hκ)

end HierarchicalProb

section HierarchicalDisintegration

variable {ι : Type*} [Fintype ι]

private lemma categorical_singleton_eq_zero {ν : Measure (ι → ℕ)} [IsProbabilityMeasure ν]
    {n : ℕ} (hsupp : ν {k | totalCount k = n} = 1) {k : ι → ℕ} (hk : totalCount k ≠ n) :
    ν {k} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr hk)
    ((prob_compl_eq_zero_iff (.of_discrete)).mpr hsupp)

/-- Point mass of `hierarchicalCountMeasure μ κ` (`initial_droplet/hierarchical.tex:26`). -/
theorem hierarchicalCountMeasure_singleton (μ : Measure ℕ) {κ : ℕ → Measure (ι → ℕ)}
    (hκ_prob : ∀ n, IsProbabilityMeasure (κ n))
    (hκ_supp : ∀ n, κ n {k | totalCount k = n} = 1) (k : ι → ℕ) :
    hierarchicalCountMeasure μ κ {k} = μ {totalCount k} * κ (totalCount k) {k} := by
  rw [hierarchicalCountMeasure_def, Measure.bind_apply (.of_discrete) (.of_discrete),
    lintegral_countable', tsum_eq_single (totalCount k)]
  · exact mul_comm _ _
  · intro n hn; let _ := hκ_prob n
    rw [categorical_singleton_eq_zero (hκ_supp n) (Ne.symm hn), zero_mul]

/-- Real point mass factorization (`initial_droplet/hierarchical.tex:26`). -/
theorem hierarchicalCountMeasure_real_singleton (μ : Measure ℕ) {κ : ℕ → Measure (ι → ℕ)}
    (hκ_prob : ∀ n, IsProbabilityMeasure (κ n))
    (hκ_supp : ∀ n, κ n {k | totalCount k = n} = 1) (k : ι → ℕ) :
    (hierarchicalCountMeasure μ κ).real {k} =
      μ.real {totalCount k} * (κ (totalCount k)).real {k} := by
  simp only [measureReal_def, hierarchicalCountMeasure_singleton μ hκ_prob hκ_supp k,
    ENNReal.toReal_mul]

/-- Pushing forward `hierarchicalCountMeasure μ κ` along `totalCount` recovers `μ`
(`initial_droplet/hierarchical.tex:26`). -/
theorem map_totalCount_hierarchicalCountMeasure (μ : Measure ℕ) {κ : ℕ → Measure (ι → ℕ)}
    (hκ_prob : ∀ n, IsProbabilityMeasure (κ n))
    (hκ_supp : ∀ n, κ n {k | totalCount k = n} = 1) :
    (hierarchicalCountMeasure μ κ).map totalCount = μ := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [Measure.map_apply (.of_discrete) (.of_discrete), hierarchicalCountMeasure_def,
    Measure.bind_apply (.of_discrete) (.of_discrete), lintegral_countable']
  change (∑' n : ℕ, κ n {k : ι → ℕ | totalCount k = m} * μ {n}) = μ {m}
  rw [tsum_eq_single m]
  · rw [hκ_supp m, one_mul]
  · intro n hn; let _ := hκ_prob n
    have hsub : {k : ι → ℕ | totalCount k = m} ⊆ {k : ι → ℕ | totalCount k = n}ᶜ :=
      fun _ hk hkn ↦ hn (hkn.symm.trans hk)
    rw [measure_mono_null hsub ((prob_compl_eq_zero_iff (.of_discrete)).mpr (hκ_supp n)), zero_mul]

/-- Conditioning `hierarchicalCountMeasure μ κ` on `{k | totalCount k = n}` recovers `κ n`
(`initial_droplet/hierarchical.tex:26`). -/
theorem cond_hierarchicalCountMeasure_totalCount {μ : Measure ℕ} {κ : ℕ → Measure (ι → ℕ)}
    [IsProbabilityMeasure μ] (hκ_prob : ∀ n, IsProbabilityMeasure (κ n))
    (hκ_supp : ∀ n, κ n {k | totalCount k = n} = 1) {n : ℕ} (hn : μ {n} ≠ 0) :
    (hierarchicalCountMeasure μ κ)[|{k | totalCount k = n}] = κ n := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  have htot : hierarchicalCountMeasure μ κ {k' | totalCount k' = n} = μ {n} := by
    have hmap := congrArg (fun ν : Measure ℕ ↦ ν {n})
      (map_totalCount_hierarchicalCountMeasure μ hκ_prob hκ_supp)
    rwa [Measure.map_apply (.of_discrete) (.of_discrete)] at hmap
  rw [cond_apply' (.of_discrete), htot]
  by_cases hkn : totalCount k = n
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hkn),
      hierarchicalCountMeasure_singleton μ hκ_prob hκ_supp k, hkn, ← mul_assoc,
      ENNReal.inv_mul_cancel hn (measure_ne_top μ {n}), one_mul]
  · let _ := hκ_prob n
    rw [Set.inter_singleton_eq_empty.mpr hkn, measure_empty, mul_zero,
      categorical_singleton_eq_zero (hκ_supp n) hkn]

/-- Existence of the hierarchical count-categorical disintegration
(`initial_droplet/hierarchical.tex:14–26`). -/
theorem eq_hierarchicalCountMeasure_map_totalCount_cond (P : Measure (ι → ℕ))
    [IsProbabilityMeasure P] :
    P = hierarchicalCountMeasure (P.map totalCount) (fun n ↦ P[|{k | totalCount k = n}]) := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [hierarchicalCountMeasure_def, Measure.bind_apply (.of_discrete) (.of_discrete),
    lintegral_countable', tsum_eq_single (totalCount k)]
  · rw [Measure.map_apply (.of_discrete) (.of_discrete), cond_apply' (.of_discrete)]
    set s₀ : Set (ι → ℕ) := {k' | totalCount k' = totalCount k}
    rw [show totalCount ⁻¹' ({totalCount k} : Set ℕ) = s₀ from rfl,
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (rfl : totalCount k = _))]
    by_cases hs₀ : P s₀ = 0
    · simp [hs₀, measure_mono_null (Set.singleton_subset_iff.mpr (rfl : k ∈ s₀)) hs₀]
    · rw [mul_comm, ← mul_assoc, mul_comm (P s₀),
        ENNReal.inv_mul_cancel hs₀ (measure_ne_top P s₀), one_mul]
  · intro n hn
    rw [cond_apply' (.of_discrete), Set.inter_singleton_eq_empty.mpr (Ne.symm hn)]; simp

/-- Uniqueness of the hierarchical count-categorical disintegration
(`initial_droplet/hierarchical.tex:20–27`). -/
theorem hierarchicalCountMeasure_unique {P : Measure (ι → ℕ)} {μ : Measure ℕ}
    {κ : ℕ → Measure (ι → ℕ)} [IsProbabilityMeasure μ]
    (hκ_prob : ∀ n, IsProbabilityMeasure (κ n))
    (hκ_supp : ∀ n, κ n {k | totalCount k = n} = 1) (hP : P = hierarchicalCountMeasure μ κ) :
    μ = P.map totalCount ∧
      ∀ n, (P.map totalCount) {n} ≠ 0 → κ n = P[|{k | totalCount k = n}] := by
  subst hP; have hmap := map_totalCount_hierarchicalCountMeasure μ hκ_prob hκ_supp
  exact ⟨hmap.symm, fun n hn ↦
    (cond_hierarchicalCountMeasure_totalCount hκ_prob hκ_supp (hmap ▸ hn)).symm⟩

end HierarchicalDisintegration

/-! ### 3. Multi-Batch Markov Droplet Likelihoods and gLV Support Invariance -/

section DropletIndexing

/-- Total droplet count equals `B` times the batch-mean droplet count when `B ≠ 0`
(`introduction/likelihoods.tex:33`, `total-droplets-notation`). -/
theorem totalDroplets_eq_mul_sampleMean {B : ℕ} (hB : B ≠ 0) (D : Fin B → ℕ) :
    ((∑ b : Fin B, D b : ℕ) : ℝ) = (B : ℝ) * sampleMean (fun b : Fin B ↦ (D b : ℝ)) := by
  rw [sampleMean_def, Fintype.card_fin, Nat.cast_sum, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hB)]

private lemma globalDropletIndex_lt {B : ℕ} (D : Fin B → ℕ) (bd : Σ b : Fin B, Fin (D b)) :
    bd.2.val + ∑ β ∈ Finset.univ.filter (· < bd.1), D β < ∑ b : Fin B, D b := by
  have hsum : D bd.1 + ∑ β ∈ Finset.univ.filter (· < bd.1), D β ≤ ∑ b : Fin B, D b := by
    rw [← Finset.sum_insert (by simp : bd.1 ∉ Finset.univ.filter (· < bd.1))]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right bd.2.isLt _) hsum

/-- Global 0-based droplet index `d + ∑ β < b, D β` (`experiment-droplet-vector-notation`). -/
def globalDropletIndex {B : ℕ} (D : Fin B → ℕ) (bd : Σ b : Fin B, Fin (D b)) :
    Fin (∑ b : Fin B, D b) :=
  ⟨bd.2.val + ∑ β ∈ Finset.univ.filter (· < bd.1), D β, globalDropletIndex_lt D bd⟩

@[simp]
theorem val_globalDropletIndex {B : ℕ} (D : Fin B → ℕ) (bd : Σ b : Fin B, Fin (D b)) :
    (globalDropletIndex D bd).val = bd.2.val + ∑ β ∈ Finset.univ.filter (· < bd.1), D β := (rfl)

/-- Bijection `(b, d)` (`d < D b`) `≃ Fin (∑ b, D b)` (`likelihoods.tex:33, 168–173`). -/
def globalDropletIndexEquiv {B : ℕ} (D : Fin B → ℕ) :
    (Σ b : Fin B, Fin (D b)) ≃ Fin (∑ b : Fin B, D b) := by
  refine Equiv.ofBijective (globalDropletIndex D) ?_
  rw [Fintype.bijective_iff_injective_and_card]; refine ⟨?_, by simp⟩
  have hlt : ∀ {u v : Σ b : Fin B, Fin (D b)}, u.1 < v.1 →
      (globalDropletIndex D u).val < (globalDropletIndex D v).val := fun {u v} huv ↦ by
    have hsub : insert u.1 (Finset.univ.filter (· < u.1)) ⊆ Finset.univ.filter (· < v.1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.elim (· ▸ huv) (·.trans huv)
    have hsum : D u.1 + ∑ β ∈ Finset.univ.filter (· < u.1), D β ≤
        ∑ β ∈ Finset.univ.filter (· < v.1), D β := by
      rw [← Finset.sum_insert (by simp)]; exact Finset.sum_le_sum_of_subset hsub
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right u.2.isLt _) (hsum.trans (Nat.le_add_left _ _))
  intro bd₁ bd₂ h; have hval := congrArg Fin.val h
  rcases lt_trichotomy bd₁.1 bd₂.1 with h1 | hb | h2
  · exact absurd hval (hlt h1).ne
  · rcases bd₁ with ⟨b₁, d₁⟩; rcases bd₂ with ⟨b₂, d₂⟩; simp only at hb; subst hb
    simp only [val_globalDropletIndex, Nat.add_right_cancel_iff] at hval
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
  · exact absurd hval (hlt h2).ne'

@[simp]
theorem val_globalDropletIndexEquiv {B : ℕ} (D : Fin B → ℕ) (b : Fin B) (d : Fin (D b)) :
    (globalDropletIndexEquiv D ⟨b, d⟩).val = d.val + ∑ β ∈ Finset.univ.filter (· < b), D β := (rfl)

end DropletIndexing

section DropletFullDefs

variable {ι : Type*}

/-- Complete discrete-time trajectory `(n₀, m₁, ..., m_t, y)` (`likelihoods.tex:58–90`). -/
def dropletTrajectory {t : ℕ} (n₀ : ι → ℕ) (m : Fin t → ι → ℝ) (y : ι → ℝ) :
    Fin (t + 2) → ι → ℝ := Fin.cons (fun s ↦ (n₀ s : ℝ)) (Fin.snoc m y)

theorem dropletTrajectory_def {t : ℕ} (n₀ : ι → ℕ) (m : Fin t → ι → ℝ) (y : ι → ℝ) :
    dropletTrajectory n₀ m y = Fin.cons (fun s ↦ (n₀ s : ℝ)) (Fin.snoc m y) := (rfl)

@[simp]
theorem dropletTrajectory_zero {t : ℕ} (n₀ : ι → ℕ) (m : Fin t → ι → ℝ) (y : ι → ℝ) :
    dropletTrajectory n₀ m y 0 = fun s ↦ (n₀ s : ℝ) := by simp [dropletTrajectory]

@[simp]
theorem dropletTrajectory_last {t : ℕ} (n₀ : ι → ℕ) (m : Fin t → ι → ℝ) (y : ι → ℝ) :
    dropletTrajectory n₀ m y (Fin.last (t + 1)) = y := by
  rw [dropletTrajectory_def]
  change Fin.cons (α := fun _ ↦ ι → ℝ) _ (Fin.snoc (α := fun _ ↦ ι → ℝ) m y) (Fin.last t).succ = y
  rw [Fin.cons_succ, Fin.snoc_last]

/-- Full joint Markov likelihood (`ℝ≥0∞`-valued) of a single droplet (`eq:droplet_full`). -/
def dropletFullLikelihood [MeasurableSpace (ι → ℕ)] {t : ℕ} (P₀ : Measure (ι → ℕ))
    (L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ≥0∞)
    (n₀ : ι → ℕ) (m : Fin t → ι → ℝ) (y : ι → ℝ) : ℝ≥0∞ :=
  (∏ j : Fin (t + 1), L j (dropletTrajectory n₀ m y j.castSucc) (dropletTrajectory n₀ m y j.succ)) *
    P₀ {n₀}

theorem dropletFullLikelihood_def [MeasurableSpace (ι → ℕ)] {t : ℕ} (P₀ : Measure (ι → ℕ))
    (L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ≥0∞)
    (n₀ : ι → ℕ) (m : Fin t → ι → ℝ) (y : ι → ℝ) :
    dropletFullLikelihood P₀ L n₀ m y =
      (∏ j : Fin (t + 1),
        L j (dropletTrajectory n₀ m y j.castSucc) (dropletTrajectory n₀ m y j.succ)) *
        P₀ {n₀} := (rfl)

/-- Real-valued single-droplet full Markov likelihood (`introduction/likelihoods.tex:58`). -/
def dropletFullLikelihoodReal [MeasurableSpace (ι → ℕ)] {t : ℕ} (P₀ : Measure (ι → ℕ))
    (L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ)
    (n₀ : ι → ℕ) (m : Fin t → ι → ℝ) (y : ι → ℝ) : ℝ :=
  (∏ j : Fin (t + 1), L j (dropletTrajectory n₀ m y j.castSucc) (dropletTrajectory n₀ m y j.succ)) *
    P₀.real {n₀}

theorem dropletFullLikelihoodReal_def [MeasurableSpace (ι → ℕ)] {t : ℕ} (P₀ : Measure (ι → ℕ))
    (L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ)
    (n₀ : ι → ℕ) (m : Fin t → ι → ℝ) (y : ι → ℝ) :
    dropletFullLikelihoodReal P₀ L n₀ m y =
      (∏ j : Fin (t + 1),
        L j (dropletTrajectory n₀ m y j.castSucc) (dropletTrajectory n₀ m y j.succ)) *
        P₀.real {n₀} := (rfl)

end DropletFullDefs

section MarkovLikelihoods

private lemma tsum_fin_prod_ennreal {n : ℕ} {β : Fin n → Type*} (f : ∀ i, β i → ℝ≥0∞) :
    (∑' x : ∀ i, β i, ∏ i, f i (x i)) = ∏ i, ∑' y, f i y := by
  induction n with
  | zero => rw [tsum_fintype]; simp
  | succ n ih =>
    calc (∑' x : ∀ i, β i, ∏ i, f i (x i))
        = ∑' p : β 0 × (∀ j : Fin n, β j.succ), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
          rw [← (Fin.consEquiv β).tsum_eq]; refine tsum_congr fun p ↦ ?_
          rw [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero]
          exact congrArg (f 0 p.1 * ·) (Finset.prod_congr rfl fun j _ ↦ by rw [Fin.cons_succ])
      _ = ∑' y : β 0, ∑' z : ∀ j : Fin n, β j.succ, f 0 y * ∏ j : Fin n, f j.succ (z j) :=
          tsum_prod (f := fun (y : β 0) (z : ∀ j : Fin n, β j.succ) ↦
            f 0 y * ∏ j : Fin n, f j.succ (z j))
      _ = (∑' y : β 0, f 0 y) * ∑' z : ∀ j : Fin n, β j.succ, ∏ j : Fin n, f j.succ (z j) := by
          simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ = ∏ i, ∑' y, f i y := by rw [ih (fun j ↦ f j.succ), Fin.prod_univ_succ]

private lemma tsum_fintype_prod_ennreal {α : Type*} [Fintype α] {β : α → Type*}
    (f : ∀ a, β a → ℝ≥0∞) : (∑' x : ∀ a, β a, ∏ a, f a (x a)) = ∏ a, ∑' y, f a y := by
  let e := (Fintype.equivFin α).symm
  calc (∑' x : ∀ a, β a, ∏ a, f a (x a))
      = ∑' y : ∀ i, β (e i), ∏ a, f a (Equiv.piCongrLeft β e y a) :=
        ((Equiv.piCongrLeft β e).tsum_eq (fun x ↦ ∏ a, f a (x a))).symm
    _ = ∑' y : ∀ i, β (e i), ∏ i, f (e i) (y i) := tsum_congr fun y ↦ by
        rw [← e.prod_comp]; exact Finset.prod_congr rfl fun i _ ↦ by simp
    _ = ∏ i, ∑' z, f (e i) z := tsum_fin_prod_ennreal (fun i ↦ f (e i))
    _ = ∏ a, ∑' z, f a z := e.prod_comp (fun a ↦ ∑' z, f a z)

private lemma summable_and_tsum_fintype_prod_nonneg {α : Type*} [Fintype α] {β : α → Type*}
    {g : ∀ a, β a → ℝ} (hnn : ∀ a x, 0 ≤ g a x) (hsum : ∀ a, Summable (g a)) :
    Summable (fun x : ∀ a, β a ↦ ∏ a, g a (x a)) ∧
      (∑' x : ∀ a, β a, ∏ a, g a (x a)) = ∏ a, ∑' y, g a y := by
  have hprod_nn (x : ∀ a, β a) : 0 ≤ ∏ a, g a (x a) := Finset.prod_nonneg fun a _ ↦ hnn a (x a)
  have htsum_enn : (∑' x : ∀ a, β a, ENNReal.ofReal (∏ a, g a (x a))) =
      ENNReal.ofReal (∏ a, ∑' y, g a y) := by
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun a _ ↦ hnn a _)]
    rw [tsum_fintype_prod_ennreal (fun a x ↦ ENNReal.ofReal (g a x)),
      ENNReal.ofReal_prod_of_nonneg (fun a _ ↦ tsum_nonneg (hnn a))]
    exact Finset.prod_congr rfl fun a _ ↦ (ENNReal.ofReal_tsum_of_nonneg (hnn a) (hsum a)).symm
  have hnn_sum : Summable (fun x : ∀ a, β a ↦ Real.toNNReal (∏ a, g a (x a))) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (htsum_enn ▸ ENNReal.ofReal_ne_top)
  have hsummable : Summable (fun x : ∀ a, β a ↦ ∏ a, g a (x a)) :=
    (NNReal.summable_coe.mpr hnn_sum).congr fun x ↦ Real.coe_toNNReal _ (hprod_nn x)
  refine ⟨hsummable, ?_⟩
  have h2 := congrArg ENNReal.toReal
    ((ENNReal.ofReal_tsum_of_nonneg hprod_nn hsummable).trans htsum_enn)
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hprod_nn),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun a _ ↦ tsum_nonneg (hnn a))] at h2

private lemma measurable_dropletSum {ι : Type*} [Finite ι] {t : ℕ} (P₀ : Measure (ι → ℕ))
    {L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ≥0∞}
    (hL : ∀ j, Measurable (Function.uncurry (L j))) (y : ι → ℝ) :
    Measurable (fun m : Fin t → ι → ℝ ↦ ∑' n₀ : ι → ℕ, dropletFullLikelihood P₀ L n₀ m y) := by
  refine Measurable.tsum fun n₀ ↦ ?_
  have htraj : ∀ k : Fin (t + 2), Measurable (fun m : Fin t → ι → ℝ ↦ dropletTrajectory n₀ m y k) :=
    Fin.cases (by simp [dropletTrajectory]) fun k ↦ by
      change Measurable (fun m : Fin t → ι → ℝ ↦ Fin.snoc (α := fun _ ↦ ι → ℝ) m y k)
      exact k.lastCases (by simp) fun i ↦ by simpa [Fin.snoc_castSucc] using measurable_pi_apply i
  exact (Finset.measurable_prod Finset.univ fun j _ ↦
    (hL j).comp ((htraj j.castSucc).prodMk (htraj j.succ))).mul measurable_const

variable {ι : Type*} [Fintype ι]

/-- Marginalized observed single-droplet likelihood (`introduction/likelihoods.tex:72`,
`eq:droplet_observed`). -/
def dropletObservedLikelihood {t : ℕ} (P₀ : Measure (ι → ℕ))
    (L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ≥0∞) (y : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ m : Fin t → ι → ℝ, ∑' n₀ : ι → ℕ, dropletFullLikelihood P₀ L n₀ m y

theorem dropletObservedLikelihood_def {t : ℕ} (P₀ : Measure (ι → ℕ))
    (L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ≥0∞) (y : ι → ℝ) :
    dropletObservedLikelihood P₀ L y =
      ∫⁻ m : Fin t → ι → ℝ, ∑' n₀ : ι → ℕ, dropletFullLikelihood P₀ L n₀ m y := (rfl)

/-- Single-droplet observed likelihood with terminal transition `L (Fin.last t)` split off
(`introduction/likelihoods.tex:72–90`, `eq:droplet_observed`). -/
theorem dropletObservedLikelihood_eq_split {t : ℕ} (P₀ : Measure (ι → ℕ))
    (L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ≥0∞) (y : ι → ℝ) :
    dropletObservedLikelihood P₀ L y =
      ∫⁻ m : Fin t → ι → ℝ, ∑' n₀ : ι → ℕ,
        L (Fin.last t) (dropletTrajectory n₀ m y (Fin.last t).castSucc) y *
          (∏ i : Fin t, L i.castSucc (dropletTrajectory n₀ m y i.castSucc.castSucc)
            (dropletTrajectory n₀ m y i.castSucc.succ)) * P₀ {n₀} := by
  rw [dropletObservedLikelihood_def]; congr with m; congr with n₀
  rw [dropletFullLikelihood_def, Fin.prod_univ_castSucc, mul_comm (∏ i : Fin t, _)]
  have hlast : (Fin.last t).succ = Fin.last (t + 1) := rfl
  rw [hlast, dropletTrajectory_last]

/-- Single-batch Tonelli identity (`introduction/likelihoods.tex:104–160`,
`eq:batch_full` = `eq:batch_observed`). -/
theorem batchObservedLikelihood_eq_prod {D t : ℕ} (P₀ : Measure (ι → ℕ))
    {L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ≥0∞}
    (hL : ∀ j, Measurable (Function.uncurry (L j))) (y : Fin D → ι → ℝ) :
    (∫⁻ m : Fin D → Fin t → ι → ℝ,
        ∑' n₀ : Fin D → ι → ℕ, ∏ d : Fin D, dropletFullLikelihood P₀ L (n₀ d) (m d) (y d)) =
      ∏ d : Fin D, dropletObservedLikelihood P₀ L (y d) := by
  simp_rw [fun m : Fin D → Fin t → ι → ℝ ↦
    tsum_fintype_prod_ennreal (fun d n₀ ↦ dropletFullLikelihood P₀ L n₀ (m d) (y d))]
  exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin D ↦ (volume : Measure (Fin t → ι → ℝ)))
    (fun d ↦ measurable_dropletSum P₀ hL (y d))

/-- Full-experiment multi-batch Tonelli identity (`introduction/likelihoods.tex:181–280`,
`eq:experiment_full` = `eq:experiment_observed`). -/
theorem experimentObservedLikelihood_eq_prod {B : ℕ} (D : Fin B → ℕ) (P₀ : Measure (ι → ℕ))
    {L : (b : Fin B) → Fin (b.val + 1) → (ι → ℝ) → (ι → ℝ) → ℝ≥0∞}
    (hL : ∀ b j, Measurable (Function.uncurry (L b j))) (y : (b : Fin B) → Fin (D b) → ι → ℝ) :
    (∫⁻ m : (b : Fin B) → Fin (D b) → Fin b.val → ι → ℝ,
        ∑' n₀ : (b : Fin B) → Fin (D b) → ι → ℕ,
          ∏ b : Fin B, ∏ d : Fin (D b), dropletFullLikelihood P₀ (L b) (n₀ b d) (m b d) (y b d)) =
      ∏ b : Fin B, ∏ d : Fin (D b), dropletObservedLikelihood P₀ (L b) (y b d) := by
  have hinner (m : (b : Fin B) → Fin (D b) → Fin b.val → ι → ℝ) :
      (∑' n₀ : (b : Fin B) → Fin (D b) → ι → ℕ,
        ∏ b : Fin B, ∏ d : Fin (D b), dropletFullLikelihood P₀ (L b) (n₀ b d) (m b d) (y b d)) =
        ∏ b : Fin B, ∏ d : Fin (D b),
          ∑' n₀ : ι → ℕ, dropletFullLikelihood P₀ (L b) n₀ (m b d) (y b d) :=
    (tsum_fintype_prod_ennreal (fun b (n₀_b : Fin (D b) → ι → ℕ) ↦
      ∏ d : Fin (D b), dropletFullLikelihood P₀ (L b) (n₀_b d) (m b d) (y b d))).trans
      (Finset.prod_congr rfl fun b _ ↦
        tsum_fintype_prod_ennreal (fun d n₀ ↦ dropletFullLikelihood P₀ (L b) n₀ (m b d) (y b d)))
  simp_rw [hinner]
  exact (TauCeti.lintegral_fintype_prod_eq_prod
    (fun b : Fin B ↦ (volume : Measure (Fin (D b) → Fin b.val → ι → ℝ)))
    (f := fun b (m_b : Fin (D b) → Fin b.val → ι → ℝ) ↦
      ∏ d : Fin (D b), ∑' n₀ : ι → ℕ, dropletFullLikelihood P₀ (L b) n₀ (m_b d) (y b d))
    (fun b ↦ Finset.measurable_prod Finset.univ fun d _ ↦
      (measurable_dropletSum P₀ (hL b) (y b d)).comp (measurable_pi_apply d))).trans
    (Finset.prod_congr rfl fun b _ ↦ TauCeti.lintegral_fintype_prod_eq_prod
      (fun _ : Fin (D b) ↦ (volume : Measure (Fin b.val → ι → ℝ)))
      (fun d ↦ measurable_dropletSum P₀ (hL b) (y b d)))

/-- Real-valued marginalized observed single-droplet likelihood (`eq:droplet_observed`). -/
def dropletObservedLikelihoodReal {t : ℕ} (P₀ : Measure (ι → ℕ))
    (L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∫ m : Fin t → ι → ℝ, ∑' n₀ : ι → ℕ, dropletFullLikelihoodReal P₀ L n₀ m y

theorem dropletObservedLikelihoodReal_def {t : ℕ} (P₀ : Measure (ι → ℕ))
    (L : Fin (t + 1) → (ι → ℝ) → (ι → ℝ) → ℝ) (y : ι → ℝ) :
    dropletObservedLikelihoodReal P₀ L y =
      ∫ m : Fin t → ι → ℝ, ∑' n₀ : ι → ℕ, dropletFullLikelihoodReal P₀ L n₀ m y := (rfl)

/-- Real-valued multi-batch Fubini/Tonelli product-sum/integral interchange
(`introduction/likelihoods.tex:181–280`, `eq:experiment_full` = `eq:experiment_observed`). -/
theorem experimentObservedLikelihoodReal_eq_prod {B : ℕ} (D : Fin B → ℕ) (P₀ : Measure (ι → ℕ))
    {L : (b : Fin B) → Fin (b.val + 1) → (ι → ℝ) → (ι → ℝ) → ℝ}
    {y : (b : Fin B) → Fin (D b) → ι → ℝ} (hnn : ∀ b j u v, 0 ≤ L b j u v)
    (hsum : ∀ b d m, Summable (fun n₀ ↦ dropletFullLikelihoodReal P₀ (L b) n₀ m (y b d)))
    (hint : ∀ b d, Integrable (fun m ↦ ∑' n₀, dropletFullLikelihoodReal P₀ (L b) n₀ m (y b d))) :
    (∀ m : (b : Fin B) → Fin (D b) → Fin b.val → ι → ℝ,
      Summable (fun n₀ : (b : Fin B) → Fin (D b) → ι → ℕ ↦
        ∏ b : Fin B, ∏ d : Fin (D b),
          dropletFullLikelihoodReal P₀ (L b) (n₀ b d) (m b d) (y b d))) ∧
    Integrable (fun m : (b : Fin B) → Fin (D b) → Fin b.val → ι → ℝ ↦
      ∑' n₀ : (b : Fin B) → Fin (D b) → ι → ℕ,
        ∏ b : Fin B, ∏ d : Fin (D b),
          dropletFullLikelihoodReal P₀ (L b) (n₀ b d) (m b d) (y b d)) ∧
    (∫ m : (b : Fin B) → Fin (D b) → Fin b.val → ι → ℝ,
      ∑' n₀ : (b : Fin B) → Fin (D b) → ι → ℕ,
        ∏ b : Fin B, ∏ d : Fin (D b),
          dropletFullLikelihoodReal P₀ (L b) (n₀ b d) (m b d) (y b d)) =
      ∏ b : Fin B, ∏ d : Fin (D b), dropletObservedLikelihoodReal P₀ (L b) (y b d) := by
  have hf_nn (b : Fin B) (d : Fin (D b)) (m : Fin b.val → ι → ℝ) (n₀ : ι → ℕ) :
      0 ≤ dropletFullLikelihoodReal P₀ (L b) n₀ m (y b d) :=
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ hnn b j _ _) measureReal_nonneg
  have hbatch (b : Fin B) (m : Fin (D b) → Fin b.val → ι → ℝ) :=
    summable_and_tsum_fintype_prod_nonneg (fun d n₀ ↦ hf_nn b d (m d) n₀) (fun d ↦ hsum b d (m d))
  have hexp (m : (b : Fin B) → Fin (D b) → Fin b.val → ι → ℝ) :=
    summable_and_tsum_fintype_prod_nonneg
      (fun b (n₀ : Fin (D b) → ι → ℕ) ↦ Finset.prod_nonneg fun d _ ↦ hf_nn b d (m b d) (n₀ d))
      (fun b ↦ (hbatch b (m b)).1)
  have htsum_eq (m : (b : Fin B) → Fin (D b) → Fin b.val → ι → ℝ) :
      (∑' n₀ : (b : Fin B) → Fin (D b) → ι → ℕ,
        ∏ b : Fin B, ∏ d : Fin (D b),
          dropletFullLikelihoodReal P₀ (L b) (n₀ b d) (m b d) (y b d)) =
        ∏ b : Fin B, ∏ d : Fin (D b),
          ∑' n₀ : ι → ℕ, dropletFullLikelihoodReal P₀ (L b) n₀ (m b d) (y b d) :=
    (hexp m).2.trans (Finset.prod_congr rfl fun b _ ↦ (hbatch b (m b)).2)
  refine ⟨fun m ↦ (hexp m).1, ?_, ?_⟩ <;> simp_rw [htsum_eq]
  · exact Integrable.fintype_prod_dep (f := fun b (m_b : Fin (D b) → Fin b.val → ι → ℝ) ↦
      ∏ d : Fin (D b), ∑' n₀ : ι → ℕ, dropletFullLikelihoodReal P₀ (L b) n₀ (m_b d) (y b d))
      fun b ↦ Integrable.fintype_prod fun d ↦ hint b d
  · have hout := integral_fintype_prod_volume_eq_prod
      (fun b (m_b : Fin (D b) → Fin b.val → ι → ℝ) ↦
        ∏ d : Fin (D b), ∑' n₀ : ι → ℕ, dropletFullLikelihoodReal P₀ (L b) n₀ (m_b d) (y b d))
    exact hout.trans (Finset.prod_congr rfl fun b _ ↦ integral_fintype_prod_volume_eq_prod
      (fun d (m_bd : Fin b.val → ι → ℝ) ↦
        ∑' n₀ : ι → ℕ, dropletFullLikelihoodReal P₀ (L b) n₀ m_bd (y b d)))

end MarkovLikelihoods

section GlvTransitions

variable {ι : Type*} [Fintype ι]

/-- Discretized stochastic gLV single-step update (`introduction/likelihoods.tex:289–294`,
`eq:transitions_complicated`). -/
def glvDiscreteStep (r : ι → ℝ) (α : Matrix ι ι ℝ) (x : ι → ℝ) (ε : ι → ℝ) : ι → ℝ :=
  fun s ↦ if 0 < x s then x s * Real.exp (r s + ∑ σ, α σ s * x σ + ε s) else 0

theorem glvDiscreteStep_def (r : ι → ℝ) (α : Matrix ι ι ℝ) (x : ι → ℝ) (ε : ι → ℝ) :
    glvDiscreteStep r α x ε =
      fun s ↦ if 0 < x s then x s * Real.exp (r s + ∑ σ, α σ s * x σ + ε s) else 0 := (rfl)

@[simp]
theorem glvDiscreteStep_apply (r : ι → ℝ) (α : Matrix ι ι ℝ) (x : ι → ℝ) (ε : ι → ℝ) (s : ι) :
    glvDiscreteStep r α x ε s =
      if 0 < x s then x s * Real.exp (r s + ∑ σ, α σ s * x σ + ε s) else 0 := (rfl)

/-- Log-ratio increment across `glvDiscreteStep` for `0 < x s` (`eq:transitions_complicated`). -/
theorem log_glvDiscreteStep_sub_log (r : ι → ℝ) (α : Matrix ι ι ℝ) {x : ι → ℝ} (ε : ι → ℝ)
    {s : ι} (hx : 0 < x s) :
    Real.log (glvDiscreteStep r α x ε s) - Real.log (x s) = r s + ∑ σ, α σ s * x σ + ε s := by
  simp only [glvDiscreteStep_apply, hx, ↓reduceIte]
  rw [Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp]; ring

theorem glvDiscreteStep_nonneg (r : ι → ℝ) (α : Matrix ι ι ℝ) (x : ι → ℝ) (ε : ι → ℝ) (s : ι) :
    0 ≤ glvDiscreteStep r α x ε s := by
  rw [glvDiscreteStep_apply]; split_ifs with hx
  · exact mul_nonneg hx.le (Real.exp_pos _).le
  · exact le_rfl

theorem glvDiscreteStep_pos_iff (r : ι → ℝ) (α : Matrix ι ι ℝ) (x : ι → ℝ) (ε : ι → ℝ) (s : ι) :
    0 < glvDiscreteStep r α x ε s ↔ 0 < x s := by
  rw [glvDiscreteStep_apply]; split_ifs with hx
  · exact ⟨fun _ ↦ hx, fun _ ↦ mul_pos hx (Real.exp_pos _)⟩
  · exact ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun h ↦ False.elim (hx h)⟩

/-- Positivity invariance `0 < x β s ↔ 0 < x 0 s` (`eq:transitions`). -/
theorem glvTrajectory_pos_iff {r : ι → ℝ} {α : Matrix ι ι ℝ} {x : ℕ → ι → ℝ} {ε : ℕ → ι → ℝ}
    (hstep : ∀ β, x (β + 1) = glvDiscreteStep r α (x β) (ε β)) (β : ℕ) (s : ι) :
    0 < x β s ↔ 0 < x 0 s := by
  induction β with | zero => exact Iff.rfl | succ β ih => rw [hstep β, glvDiscreteStep_pos_iff, ih]

/-- Non-negativity along any discrete gLV trajectory starting from `x 0 ≥ 0`. -/
theorem glvTrajectory_nonneg {r : ι → ℝ} {α : Matrix ι ι ℝ} {x : ℕ → ι → ℝ} {ε : ℕ → ι → ℝ}
    (hx₀ : ∀ s, 0 ≤ x 0 s) (hstep : ∀ β, x (β + 1) = glvDiscreteStep r α (x β) (ε β))
    (β : ℕ) (s : ι) : 0 ≤ x β s := by
  induction β with | zero => exact hx₀ s | succ β _ => rw [hstep β]; exact glvDiscreteStep_nonneg ..

/-- Support invariance `realSupport (x β) = realSupport (x 0)` (`eq:transitions`). -/
theorem realSupport_glvTrajectory {r : ι → ℝ} {α : Matrix ι ι ℝ} {x : ℕ → ι → ℝ}
    {ε : ℕ → ι → ℝ} (hstep : ∀ β, x (β + 1) = glvDiscreteStep r α (x β) (ε β)) (β : ℕ) :
    realSupport (x β) = realSupport (x 0) := by
  ext s; simp only [mem_realSupport, glvTrajectory_pos_iff hstep β s]

/-- Initial-state transition characterization (`introduction/likelihoods.tex:298–305`). -/
theorem glvTrajectory_step_iff_initial {r : ι → ℝ} {α : Matrix ι ι ℝ} {x : ℕ → ι → ℝ}
    {ε : ℕ → ι → ℝ} (hx₀ : ∀ s, 0 ≤ x 0 s)
    (hstep : ∀ β, x (β + 1) = glvDiscreteStep r α (x β) (ε β)) (β : ℕ) (s : ι) :
    (0 < x 0 s →
      Real.log (x (β + 1) s) - Real.log (x β s) = r s + ∑ σ, α σ s * x β σ + ε β s) ∧
    (x 0 s = 0 → x (β + 1) s = 0) :=
  ⟨fun hpos ↦ hstep β ▸ log_glvDiscreteStep_sub_log r α (ε β)
      ((glvTrajectory_pos_iff hstep β s).mpr hpos),
   fun hzero ↦ le_antisymm
      (not_lt.mp fun h ↦ lt_irrefl 0 (hzero ▸ (glvTrajectory_pos_iff hstep (β + 1) s).mp h))
      (glvTrajectory_nonneg hx₀ hstep (β + 1) s)⟩

end GlvTransitions

/-! ### 4. Product Factorizations of `hPoMu` and `hNBDM` on `Measure (ι → ℕ)` -/

section KrinsmanNB

private theorem isProbabilityMeasure_krinsmanNBMeasure {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (krinsmanNBMeasure r lam) := by
  have hden : 0 < r + lam := by linarith
  rw [krinsmanNBMeasure_def]
  exact isProbabilityMeasure_negativeBinomialMeasure hr.le (div_pos hr hden)
    ((div_le_one hden).mpr (by linarith))

/-- Gamma-quotient point mass of `krinsmanNBMeasure r lam` (`initial_droplet/dens_het.tex:16`,
`eq:NB_pmf`). -/
theorem krinsmanNBMeasure_real_singleton {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (n : ℕ) :
    (krinsmanNBMeasure r lam).real {n} =
      Real.Gamma (r + (n : ℝ)) / Real.Gamma r *
        (r ^ r / (r + lam) ^ (r + (n : ℝ))) * (lam ^ n / (n.factorial : ℝ)) := by
  have hden : 0 < r + lam := by linarith
  have hp : 0 < r / (r + lam) := div_pos hr hden
  have hp1 : r / (r + lam) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1mp : 1 - r / (r + lam) = lam / (r + lam) := by field_simp [hden.ne']; ring
  rw [krinsmanNBMeasure_def, negativeBinomialMeasure_real_singleton hr.le hp hp1,
    negativeBinomialWeightReal_eq_gamma hr.ne' n, Real.rpow_eq_pow, h1mp, add_comm (n : ℝ) r,
    Real.div_rpow hr.le hden.le r, div_pow, ← Real.rpow_natCast (r + lam) n,
    Real.rpow_add hden r (n : ℝ)]; ring

/-- Rising-factorial point mass of `krinsmanNBMeasure r lam` (`0 < r`, `0 ≤ lam`). -/
theorem krinsmanNBMeasure_real_singleton_risingFactorial {r lam : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (n : ℕ) :
    (krinsmanNBMeasure r lam).real {n} =
      (r ^ r / (r + lam) ^ (r + (n : ℝ))) * risingFactorial r n *
        (lam ^ n / (n.factorial : ℝ)) := by
  rw [krinsmanNBMeasure_real_singleton hr hlam n, risingFactorial_eq_gamma_div hr n]; ring

/-- Zero-count probability `(krinsmanNBMeasure r lam).real {0} = (r / (r + lam)) ^ r`. -/
theorem krinsmanNBMeasure_real_singleton_zero {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    (krinsmanNBMeasure r lam).real {0} = (r / (r + lam)) ^ r := by
  have hden : 0 < r + lam := by linarith
  rw [krinsmanNBMeasure_def, negativeBinomialMeasure_real_singleton_zero hr.le (div_pos hr hden)
    ((div_le_one hden).mpr (by linarith))]

end KrinsmanNB

section HPoMuFactorization

variable {ι : Type*} [Fintype ι]

/-- Measure-level equivalence `hPoMuMeasure lam f = hPoMuIndepMeasure lam f`
(`introduction/hpomu.tex:12–28`, `initial_droplet/hpomu.tex:45`). -/
theorem hPoMuMeasure_eq_hPoMuIndepMeasure (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    hPoMuMeasure lam f = hPoMuIndepMeasure lam f := by
  rw [hPoMuMeasure_def, hierarchicalCountMeasure_def, hPoMuIndepMeasure_def,
    bind_poissonMeasure_multinomialMeasure]

private theorem isProbabilityMeasure_hPoMuMeasure (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    IsProbabilityMeasure (hPoMuMeasure lam f) := by
  rw [hPoMuMeasure_eq_hPoMuIndepMeasure, hPoMuIndepMeasure_def]; infer_instance

/-- Hierarchical Poisson–Multinomial point mass formula (`eq:hpomu_defn_1_main`). -/
theorem hPoMuMeasure_real_singleton (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (k : ι → ℕ) :
    (hPoMuMeasure lam f).real {k} =
      Real.exp (-lam) * (lam : ℝ) ^ totalCount k / (totalCount k).factorial *
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ s, (f.weights s : ℝ) ^ k s) := by
  rw [hPoMuMeasure_def,
    hierarchicalCountMeasure_real_singleton (poissonMeasure lam)
      (fun n ↦ isProbabilityMeasure_multinomialMeasure n f)
      (fun n ↦ by simpa only [totalCount_def] using multinomialMeasure_sum_eq n f) k,
    poissonMeasure_real_singleton, measureReal_def (multinomialMeasure (totalCount k) f),
    multinomialMeasure_singleton, ite_eq_left (totalCount_def k).symm,
    multinomialWeight_toReal, multinomialWeightReal_def]

/-- Factored independent-Poisson point mass formula for `hPoMuMeasure lam f`
(`eq:hpomu_defn_2_main`). -/
theorem hPoMuMeasure_real_singleton_prod (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (k : ι → ℕ) :
    (hPoMuMeasure lam f).real {k} =
      ∏ s, (Real.exp (-(lam * f.weights s : ℝ≥0)) *
        ((lam * f.weights s : ℝ≥0) : ℝ) ^ k s / (k s).factorial) := by
  rw [hPoMuMeasure_eq_hPoMuIndepMeasure, hPoMuIndepMeasure_def, measureReal_def,
    Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun s _ ↦ poissonMeasure_real_singleton (lam * f.weights s) (k s)

end HPoMuFactorization

section HNBDMFactorization

private lemma prod_rpow_eq_rpow_sum {α : Type*} {p : ℝ} (hp : 0 < p) (s : Finset α) (g : α → ℝ) :
    (∏ i ∈ s, p ^ g i) = p ^ (∑ i ∈ s, g i) := by
  simp_rw [Real.rpow_def_of_pos hp, ← Real.exp_sum, ← Finset.mul_sum]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma dirichletMultinomialMeasure_totalCount_eq_one {a : ι → ℝ} (ha : ∀ s, 0 < a s)
    (n : ℕ) : dirichletMultinomialMeasure n a {k | totalCount k = n} = 1 := by
  classical
  let _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
  rw [← prob_compl_eq_zero_iff (.of_discrete), dirichletMultinomialMeasure_eq_sum_dirac ha n,
    _root_.sum_apply]
  exact Finset.sum_eq_zero fun k hk ↦ by
    simp [(totalCount_def k).trans (Finset.mem_piAntidiag.mp hk).1]

private theorem isProbabilityMeasure_ghNBDMMeasure {zetaD zetaC lam : ℝ} {f : ι → ℝ}
    (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC) (hlam : 0 ≤ lam) (hf_pos : ∀ s, 0 < f s) :
    IsProbabilityMeasure (ghNBDMMeasure zetaD zetaC lam f) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let _ := isProbabilityMeasure_krinsmanNBMeasure (mul_pos hzetaD hS) hlam
  rw [ghNBDMMeasure_def]
  exact isProbabilityMeasure_hierarchicalCountMeasure fun n ↦
    isProbabilityMeasure_dirichletMultinomialMeasure
      (fun s ↦ mul_pos (mul_pos hzetaC hS) (hf_pos s)) n

/-- Explicit Gamma-ratio point mass formula for `ghNBDMMeasure zetaD zetaC lam f`
(`introduction/ghnbdm.tex:18–30`, `eq:ghnbdm_definition_intro`). -/
theorem ghNBDMMeasure_real_singleton {zetaD zetaC lam : ℝ} {f : ι → ℝ}
    (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC) (hlam : 0 ≤ lam)
    (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) (k : ι → ℕ) :
    (ghNBDMMeasure zetaD zetaC lam f).real {k} =
      let S : ℝ := (Fintype.card ι : ℝ); let n : ℕ := totalCount k
      Real.Gamma (zetaD * S + n) / Real.Gamma (zetaD * S) *
        ((zetaD * S) ^ (zetaD * S) / (zetaD * S + lam) ^ (zetaD * S + n)) *
        (lam ^ n / (n.factorial : ℝ)) * (Real.Gamma (zetaC * S) / Real.Gamma (zetaC * S + n)) *
        (∏ s, Real.Gamma (zetaC * S * f s + k s) / Real.Gamma (zetaC * S * f s)) *
        ((n.factorial : ℝ) / ∏ s, ((k s).factorial : ℝ)) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : ∀ s, 0 < zetaC * (Fintype.card ι : ℝ) * f s :=
    fun s ↦ mul_pos (mul_pos hzetaC hS) (hf_pos s)
  have hsum_a : ∑ s, zetaC * (Fintype.card ι : ℝ) * f s = zetaC * (Fintype.card ι : ℝ) := by
    rw [← Finset.mul_sum, hf_sum, mul_one]
  rw [ghNBDMMeasure_def, hierarchicalCountMeasure_real_singleton _
      (fun n ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha n)
      (fun n ↦ dirichletMultinomialMeasure_totalCount_eq_one ha n) k,
    krinsmanNBMeasure_real_singleton (mul_pos hzetaD hS) hlam (totalCount k),
    dirichletMultinomialMeasure_real_singleton ha (totalCount k) k,
    ite_eq_left (totalCount_def k).symm, hsum_a]; ring

/-- Measure-level factorization `hNBDMMeasure zeta lam f = hNBDMIndepMeasure zeta lam f`
(`introduction/hnbdm.tex:10–32`, `initial_droplet/dens_het.tex:57–115`). -/
theorem hNBDMMeasure_eq_hNBDMIndepMeasure {zeta lam : ℝ} {f : ι → ℝ}
    (hzeta : 0 < zeta) (hlam : 0 ≤ lam) (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    hNBDMMeasure zeta lam f = hNBDMIndepMeasure zeta lam f := by
  set S : ℝ := (Fintype.card ι : ℝ)
  have hzetaS : 0 < zeta * S := mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos)
  have hden : 0 < zeta * S + lam := by linarith
  have hp₀ : 0 < zeta * S / (zeta * S + lam) := div_pos hzetaS hden
  have hp₀1 : zeta * S / (zeta * S + lam) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have ha : ∀ s, 0 < zeta * S * f s := fun s ↦ mul_pos hzetaS (hf_pos s)
  have hsum_a : ∑ s, zeta * S * f s = zeta * S := by rw [← Finset.mul_sum, hf_sum, mul_one]
  let _ : IsProbabilityMeasure (hNBDMMeasure zeta lam f) :=
    hNBDMMeasure_def zeta lam f ▸ isProbabilityMeasure_ghNBDMMeasure hzeta hzeta hlam hf_pos
  let _ : ∀ s, IsProbabilityMeasure (krinsmanNBMeasure (zeta * S * f s) (f s * lam)) :=
    fun s ↦ isProbabilityMeasure_krinsmanNBMeasure (ha s) (mul_nonneg (hf_pos s).le hlam)
  let _ : IsProbabilityMeasure (hNBDMIndepMeasure zeta lam f) := by
    rw [hNBDMIndepMeasure_def]; infer_instance
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  set n : ℕ := totalCount k
  have hlhs : (hNBDMMeasure zeta lam f).real {k} =
      (Real.Gamma ((n : ℝ) + zeta * S) / ((n.factorial : ℝ) * Real.Gamma (zeta * S)) *
        (zeta * S / (zeta * S + lam)) ^ (zeta * S) * (1 - zeta * S / (zeta * S + lam)) ^ n) *
      (((n.factorial : ℝ) / ∏ s, ((k s).factorial : ℝ)) *
        (Real.Gamma (zeta * S) / Real.Gamma (zeta * S + (n : ℝ)) *
          ∏ s, Real.Gamma (zeta * S * f s + (k s : ℝ)) / Real.Gamma (zeta * S * f s))) := by
    rw [hNBDMMeasure_def, ghNBDMMeasure_def, hierarchicalCountMeasure_real_singleton _
        (fun m ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha m)
        (fun m ↦ dirichletMultinomialMeasure_totalCount_eq_one ha m) k,
      krinsmanNBMeasure_def, negativeBinomialMeasure_real_singleton hzetaS.le hp₀ hp₀1 n,
      negativeBinomialWeightReal_eq_gamma hzetaS.ne' n, Real.rpow_eq_pow,
      dirichletMultinomialMeasure_real_singleton ha n k,
      ite_eq_left (totalCount_def k).symm, hsum_a]
  have hrhs_term (s : ι) : (krinsmanNBMeasure (zeta * S * f s) (f s * lam)).real {k s} =
      (Real.Gamma (zeta * S * f s + (k s : ℝ)) / Real.Gamma (zeta * S * f s)) *
        ((k s).factorial : ℝ)⁻¹ * (zeta * S / (zeta * S + lam)) ^ (zeta * S * f s) *
        (1 - zeta * S / (zeta * S + lam)) ^ k s := by
    rw [krinsmanNBMeasure_def, show zeta * S * f s / (zeta * S * f s + f s * lam) =
        zeta * S / (zeta * S + lam) by
      rw [show zeta * S * f s + f s * lam = f s * (zeta * S + lam) by ring,
        show zeta * S * f s = f s * (zeta * S) by ring, mul_div_mul_left _ _ (hf_pos s).ne'],
      negativeBinomialMeasure_real_singleton (ha s).le hp₀ hp₀1 (k s),
      negativeBinomialWeightReal_eq_gamma (ha s).ne' (k s), Real.rpow_eq_pow,
      add_comm ((k s : ℝ)) _]; ring
  have hrhs : (hNBDMIndepMeasure zeta lam f).real {k} =
      (∏ s, Real.Gamma (zeta * S * f s + (k s : ℝ)) / Real.Gamma (zeta * S * f s)) *
        (∏ s, ((k s).factorial : ℝ))⁻¹ * (zeta * S / (zeta * S + lam)) ^ (zeta * S) *
        (1 - zeta * S / (zeta * S + lam)) ^ n := by
    rw [hNBDMIndepMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    change (∏ s, (krinsmanNBMeasure (zeta * S * f s) (f s * lam)).real {k s}) = _
    simp_rw [hrhs_term, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      prod_rpow_eq_rpow_sum hp₀ Finset.univ (fun s ↦ zeta * S * f s), hsum_a,
      Finset.prod_pow_eq_pow_sum, ← totalCount_def]; rfl
  rw [hlhs, hrhs, add_comm (n : ℝ) (zeta * S)]
  have hgS : Real.Gamma (zeta * S) ≠ 0 := (Real.Gamma_pos_of_pos hzetaS).ne'
  have hgSn : Real.Gamma (zeta * S + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkfac : (∏ s, ((k s).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k s))
  field_simp [hgS, hgSn, hnfac, hkfac]

end HNBDMFactorization

/-! ### 5. Submodel Retraction Projections and All Twelve Projected Estimand Identities -/

section SubmodelProjections

/-- Retraction `proj ∘ incl = id` implies `incl ∘ proj` is idempotent
(`introduction/hpomu.tex:41`, `introduction/projections.tex:18–21, 236–238`). -/
theorem submodelRetraction_idempotent {Submodel Model : Type*} {incl : Submodel → Model}
    {proj : Model → Submodel} (h_retract : proj ∘ incl = id) :
    (incl ∘ proj) ∘ (incl ∘ proj) = incl ∘ proj := by
  funext P; simpa only [Function.comp_apply, id_eq] using congrArg incl (congrFun h_retract _)

/-- Projected target parameter `Ψ ∘ incl ∘ proj` (`introduction/hpomu.tex:45`,
`introduction/projections.tex:33, 243`). -/
def projectedEstimand {Submodel Model : Type*} (Ψ : Model → ℝ) (incl : Submodel → Model)
    (proj : Model → Submodel) : Model → ℝ :=
  Ψ ∘ incl ∘ proj

theorem projectedEstimand_def {Submodel Model : Type*} (Ψ : Model → ℝ) (incl : Submodel → Model)
    (proj : Model → Submodel) : projectedEstimand Ψ incl proj = Ψ ∘ incl ∘ proj := (rfl)

/-- On submodel laws `incl Q`, the projected estimand equals `Ψ (incl Q)`
(`introduction/hpomu.tex:41–46`). -/
theorem projectedEstimand_apply_incl {Submodel Model : Type*} (Ψ : Model → ℝ)
    {incl : Submodel → Model} {proj : Model → Submodel} (h_retract : proj ∘ incl = id)
    (Q : Submodel) : projectedEstimand Ψ incl proj (incl Q) = Ψ (incl Q) := by
  rw [projectedEstimand_def]
  simpa only [Function.comp_apply, id_eq] using congrArg (Ψ ∘ incl) (congrFun h_retract Q)

end SubmodelProjections

section ProductSupportProbs

private lemma probReal_compl_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by rw [measureReal_compl hs, probReal_univ]

private lemma measureReal_posSet {ν : Measure ℕ} [IsProbabilityMeasure ν] :
    ν.real {n : ℕ | 0 < n} = 1 - ν.real {0} := by
  have hcompl : ({0} : Set ℕ)ᶜ = {n : ℕ | 0 < n} := by ext n; simp [Nat.pos_iff_ne_zero]
  rw [← hcompl, probReal_compl_eq (.of_discrete)]

variable {ι : Type*} [Fintype ι]

private lemma sum_erase_eq_one_sub [DecidableEq ι] {g : ι → ℝ} (hg : ∑ s, g s = 1) (s₁ : ι) :
    ∑ s ∈ Finset.univ.erase s₁, g s = 1 - g s₁ := by
  linarith [Finset.add_sum_erase Finset.univ g (Finset.mem_univ s₁)]

private lemma sum_erase_erase_eq_one_sub [DecidableEq ι] {g : ι → ℝ} (hg : ∑ s, g s = 1)
    {s₁ s₂ : ι} (hne : s₁ ≠ s₂) :
    ∑ s ∈ (Finset.univ.erase s₁).erase s₂, g s = 1 - g s₁ - g s₂ := by
  linarith [sum_erase_eq_one_sub hg s₁, Finset.add_sum_erase (Finset.univ.erase s₁) g
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s₂⟩)]

private lemma measureReal_pi_box {μ : ι → Measure ℕ} [∀ s, IsProbabilityMeasure (μ s)]
    (T : ι → Set ℕ) : (Measure.pi μ).real (Set.univ.pi T) = ∏ s, (μ s).real (T s) := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma gluttonousTreatmentProb_pi {μ : ι → Measure ℕ} [∀ s, IsProbabilityMeasure (μ s)]
    {s₁ s₂ : ι} (hne : s₁ ≠ s₂) :
    gluttonousTreatmentProb s₁ s₂ (Measure.pi μ) =
      (1 - (μ s₁).real {0}) * (1 - (μ s₂).real {0}) := by
  classical
  have hset : {k : ι → ℕ | strainSupport k ∈ gluttonousTreatmentSet s₁ s₂} =
      Set.univ.pi (fun s ↦ if s = s₁ ∨ s = s₂ then {n : ℕ | 0 < n} else Set.univ) := by
    ext k; simp only [Set.mem_ofPred_eq, mem_gluttonousTreatmentSet, mem_strainSupport, Set.mem_pi,
      Set.mem_univ, forall_const]
    refine ⟨fun ⟨h1, h2⟩ s ↦ ?_, fun h ↦ ⟨by simpa using h s₁, by simpa using h s₂⟩⟩
    split_ifs with hs
    · exact hs.elim (· ▸ h1) (· ▸ h2)
    · trivial
  rw [gluttonousTreatmentProb_def, supportGroupProb_def, hset, measureReal_pi_box,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₁),
    ← Finset.mul_prod_erase (Finset.univ.erase s₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s₂⟩),
    Finset.prod_eq_one fun s hs ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1, (Finset.mem_erase.mp hs).1],
    mul_one]
  simp [measureReal_posSet]

private lemma gluttonousControlProb_pi {μ : ι → Measure ℕ} [∀ s, IsProbabilityMeasure (μ s)]
    {s₁ s₂ : ι} (hne : s₁ ≠ s₂) :
    gluttonousControlProb s₁ s₂ (Measure.pi μ) =
      (1 - (μ s₂).real {0}) * (μ s₁).real {0} := by
  classical
  have hset : {k : ι → ℕ | strainSupport k ∈ gluttonousControlSet s₁ s₂} =
      Set.univ.pi
        (fun s ↦ if s = s₂ then {n : ℕ | 0 < n} else if s = s₁ then {0} else Set.univ) := by
    ext k; simp only [Set.mem_ofPred_eq, mem_gluttonousControlSet, mem_strainSupport, not_lt,
      Nat.le_zero, Set.mem_pi, Set.mem_univ, forall_const]
    refine ⟨fun ⟨h2, h1⟩ s ↦ ?_, fun h ↦ ⟨by simpa using h s₂, by simpa [hne] using h s₁⟩⟩
    split_ifs with hs2 hs1
    · exact hs2 ▸ h2
    · exact hs1 ▸ h1
    · trivial
  rw [gluttonousControlProb_def, supportGroupProb_def, hset, measureReal_pi_box,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₂),
    ← Finset.mul_prod_erase (Finset.univ.erase s₂) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s₁⟩),
    Finset.prod_eq_one fun s hs ↦ by
      simp [(Finset.mem_erase.mp hs).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1],
    mul_one]
  simp [hne, measureReal_posSet]

private lemma pickyTreatmentProb_pi [DecidableEq ι] {μ : ι → Measure ℕ}
    [∀ s, IsProbabilityMeasure (μ s)] {s₁ s₂ : ι} (hne : s₁ ≠ s₂) :
    pickyTreatmentProb s₁ s₂ (Measure.pi μ) =
      (1 - (μ s₁).real {0}) * (1 - (μ s₂).real {0}) *
        ∏ s ∈ (Finset.univ.erase s₁).erase s₂, (μ s).real {0} := by
  have hset : {k : ι → ℕ | strainSupport k ∈ pickyTreatmentSet s₁ s₂} =
      Set.univ.pi (fun s ↦ if s = s₁ ∨ s = s₂ then {n : ℕ | 0 < n} else {0}) := by
    ext k; simp only [Set.mem_ofPred_eq, mem_pickyTreatmentSet, Finset.ext_iff, mem_strainSupport,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_pi, Set.mem_univ, forall_const]
    exact forall_congr' fun s ↦ by split_ifs with hs <;> simp [hs, Nat.pos_iff_ne_zero]
  rw [pickyTreatmentProb_def, supportGroupProb_def, hset, measureReal_pi_box,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₁),
    ← Finset.mul_prod_erase (Finset.univ.erase s₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s₂⟩)]
  have hrest : ∏ s ∈ (Finset.univ.erase s₁).erase s₂,
      (μ s).real (if s = s₁ ∨ s = s₂ then {n : ℕ | 0 < n} else {0}) =
        ∏ s ∈ (Finset.univ.erase s₁).erase s₂, (μ s).real {0} :=
    Finset.prod_congr rfl fun s hs ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1, (Finset.mem_erase.mp hs).1]
  rw [hrest, ← mul_assoc]; simp [measureReal_posSet]

private lemma pickyControlProb_pi [DecidableEq ι] {μ : ι → Measure ℕ}
    [∀ s, IsProbabilityMeasure (μ s)] (s₂ : ι) :
    pickyControlProb s₂ (Measure.pi μ) =
      (1 - (μ s₂).real {0}) * ∏ s ∈ Finset.univ.erase s₂, (μ s).real {0} := by
  have hset : {k : ι → ℕ | strainSupport k ∈ pickyControlSet s₂} =
      Set.univ.pi (fun s ↦ if s = s₂ then {n : ℕ | 0 < n} else {0}) := by
    ext k; simp only [Set.mem_ofPred_eq, mem_pickyControlSet, Finset.ext_iff, mem_strainSupport,
      Finset.mem_singleton, Set.mem_pi, Set.mem_univ, forall_const]
    exact forall_congr' fun s ↦ by split_ifs with hs <;> simp [hs, Nat.pos_iff_ne_zero]
  rw [pickyControlProb_def, supportGroupProb_def, hset, measureReal_pi_box,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₂)]
  exact congrArg₂ (· * ·) (by simp [measureReal_posSet])
    (Finset.prod_congr rfl fun s hs ↦ by simp [(Finset.mem_erase.mp hs).1])

/-! #### 5a. `hPoMu` Closed-Form Projected Estimands -/

/-- Closed-form gluttonous treatment probability under `hPoMuMeasure lam f`
(`introduction/hpomu.tex:48`, `eq:hPoMu_projected_parameters_gluttonous_treatment`). -/
theorem gluttonousTreatmentProb_hPoMuMeasure {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    gluttonousTreatmentProb s₁ s₂ (hPoMuMeasure lam f) =
      (1 - Real.exp (-(lam : ℝ) * (f.weights s₁ : ℝ))) *
        (1 - Real.exp (-(lam : ℝ) * (f.weights s₂ : ℝ))) := by
  rw [hPoMuMeasure_eq_hPoMuIndepMeasure, hPoMuIndepMeasure_def, gluttonousTreatmentProb_pi hne]
  simp [poissonMeasure_real_singleton, neg_mul]

/-- Closed-form gluttonous control probability under `hPoMuMeasure lam f`
(`introduction/hpomu.tex:70`, `eq:hPoMu_projected_parameters_gluttonous_control`). -/
theorem gluttonousControlProb_hPoMuMeasure {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    gluttonousControlProb s₁ s₂ (hPoMuMeasure lam f) =
      (1 - Real.exp (-(lam : ℝ) * (f.weights s₂ : ℝ))) *
        Real.exp (-(lam : ℝ) * (f.weights s₁ : ℝ)) := by
  rw [hPoMuMeasure_eq_hPoMuIndepMeasure, hPoMuIndepMeasure_def, gluttonousControlProb_pi hne]
  simp [poissonMeasure_real_singleton, neg_mul]

/-- Closed-form picky treatment probability under `hPoMuMeasure lam f`
(`introduction/hpomu.tex:87`, `eq:hPoMu_projected_parameters_picky_treatment`). -/
theorem pickyTreatmentProb_hPoMuMeasure [DecidableEq ι] {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    pickyTreatmentProb s₁ s₂ (hPoMuMeasure lam f) =
      (1 - Real.exp (-(lam : ℝ) * (f.weights s₁ : ℝ))) *
        (1 - Real.exp (-(lam : ℝ) * (f.weights s₂ : ℝ))) *
        Real.exp (-(1 - (f.weights s₁ : ℝ) - (f.weights s₂ : ℝ)) * (lam : ℝ)) := by
  rw [hPoMuMeasure_eq_hPoMuIndepMeasure, hPoMuIndepMeasure_def, pickyTreatmentProb_pi hne]
  simp only [poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one, NNReal.coe_mul, neg_mul, ← Real.exp_sum]; congr 1; congr 1
  have hsum1 : ∑ s : ι, (f.weights s : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  simp_rw [← neg_mul, ← Finset.mul_sum, sum_erase_erase_eq_one_sub hsum1 hne]; ring

/-- Closed-form picky control probability under `hPoMuMeasure lam f`
(`introduction/hpomu.tex:102`, `eq:hPoMu_projected_parameters_picky_control`). -/
theorem pickyControlProb_hPoMuMeasure (s₂ : ι) (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    pickyControlProb s₂ (hPoMuMeasure lam f) =
      (1 - Real.exp (-(lam : ℝ) * (f.weights s₂ : ℝ))) *
        Real.exp (-(1 - (f.weights s₂ : ℝ)) * (lam : ℝ)) := by
  classical
  rw [hPoMuMeasure_eq_hPoMuIndepMeasure, hPoMuIndepMeasure_def, pickyControlProb_pi s₂]
  simp only [poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one, NNReal.coe_mul, neg_mul, ← Real.exp_sum]; congr 1; congr 1
  have hsum1 : ∑ s : ι, (f.weights s : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
  simp_rw [← neg_mul, ← Finset.mul_sum, sum_erase_eq_one_sub hsum1 s₂]; ring

end ProductSupportProbs

/-! #### 5b. `hNBDM` Closed-Form Projected Estimands and Poisson Limit -/

section HNBDMProjections

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma isProb_hNBDMMarginal {zeta lam : ℝ} {f : ι → ℝ} (hzeta : 0 < zeta)
    (hlam : 0 ≤ lam) (hf_pos : ∀ s, 0 < f s) (s : ι) :
    IsProbabilityMeasure (krinsmanNBMeasure (zeta * (Fintype.card ι : ℝ) * f s) (f s * lam)) :=
  isProbabilityMeasure_krinsmanNBMeasure
    (mul_pos (mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos)) (hf_pos s))
    (mul_nonneg (hf_pos s).le hlam)

/-- Marginal zero-count probability `(krinsmanNBMeasure (zeta * S * f s) (f s * lam)).real {0}`
(`introduction/projections.tex:265–272`). -/
theorem krinsmanNBMeasure_real_singleton_zero_mul {zeta lam : ℝ} {f : ι → ℝ}
    (hzeta : 0 < zeta) (hlam : 0 ≤ lam) {s : ι} (hfs : 0 < f s) :
    let S : ℝ := (Fintype.card ι : ℝ)
    (krinsmanNBMeasure (zeta * S * f s) (f s * lam)).real {0} =
      (zeta * S / (zeta * S + lam)) ^ (zeta * S * f s) := by
  intro S
  rw [krinsmanNBMeasure_real_singleton_zero
    (mul_pos (mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos)) hfs) (mul_nonneg hfs.le hlam)]
  congr 1; rw [show zeta * S * f s + f s * lam = f s * (zeta * S + lam) by ring,
    show zeta * S * f s = f s * (zeta * S) by ring, mul_div_mul_left _ _ hfs.ne']

/-- Closed-form gluttonous treatment probability under `hNBDMMeasure zeta lam f`
(`introduction/projections.tex:247`, `eq:hNBDM_projected_parameters_gluttonous_treatment`). -/
theorem gluttonousTreatmentProb_hNBDMMeasure {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    {zeta lam : ℝ} {f : ι → ℝ} (hzeta : 0 < zeta) (hlam : 0 ≤ lam)
    (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    let S : ℝ := (Fintype.card ι : ℝ)
    let p₀ : ℝ := zeta * S / (zeta * S + lam)
    gluttonousTreatmentProb s₁ s₂ (hNBDMMeasure zeta lam f) =
      (1 - p₀ ^ (zeta * S * f s₁)) * (1 - p₀ ^ (zeta * S * f s₂)) := by
  intro S p₀; let _ := isProb_hNBDMMarginal hzeta hlam hf_pos
  rw [hNBDMMeasure_eq_hNBDMIndepMeasure hzeta hlam hf_pos hf_sum, hNBDMIndepMeasure_def,
    gluttonousTreatmentProb_pi hne,
    krinsmanNBMeasure_real_singleton_zero_mul hzeta hlam (hf_pos s₁),
    krinsmanNBMeasure_real_singleton_zero_mul hzeta hlam (hf_pos s₂)]

/-- Closed-form gluttonous control probability under `hNBDMMeasure zeta lam f`
(`introduction/projections.tex:296`, `eq:hNBDM_projected_parameters_gluttonous_control`). -/
theorem gluttonousControlProb_hNBDMMeasure {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    {zeta lam : ℝ} {f : ι → ℝ} (hzeta : 0 < zeta) (hlam : 0 ≤ lam)
    (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    let S : ℝ := (Fintype.card ι : ℝ)
    let p₀ : ℝ := zeta * S / (zeta * S + lam)
    gluttonousControlProb s₁ s₂ (hNBDMMeasure zeta lam f) =
      (1 - p₀ ^ (zeta * S * f s₂)) * p₀ ^ (zeta * S * f s₁) := by
  intro S p₀; let _ := isProb_hNBDMMarginal hzeta hlam hf_pos
  rw [hNBDMMeasure_eq_hNBDMIndepMeasure hzeta hlam hf_pos hf_sum, hNBDMIndepMeasure_def,
    gluttonousControlProb_pi hne,
    krinsmanNBMeasure_real_singleton_zero_mul hzeta hlam (hf_pos s₁),
    krinsmanNBMeasure_real_singleton_zero_mul hzeta hlam (hf_pos s₂)]

/-- Closed-form picky treatment probability under `hNBDMMeasure zeta lam f`
(`introduction/projections.tex:340`, `eq:hNBDM_projected_parameters_picky_treatment`). -/
theorem pickyTreatmentProb_hNBDMMeasure [DecidableEq ι] {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    {zeta lam : ℝ} {f : ι → ℝ} (hzeta : 0 < zeta) (hlam : 0 ≤ lam)
    (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    let S : ℝ := (Fintype.card ι : ℝ)
    let p₀ : ℝ := zeta * S / (zeta * S + lam)
    pickyTreatmentProb s₁ s₂ (hNBDMMeasure zeta lam f) =
      (1 - p₀ ^ (zeta * S * f s₁)) * (1 - p₀ ^ (zeta * S * f s₂)) *
        p₀ ^ (zeta * S * (1 - f s₁ - f s₂)) := by
  intro S p₀; let _ := isProb_hNBDMMarginal hzeta hlam hf_pos
  have hp₀ : 0 < p₀ := div_pos (mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos))
    (by linarith [mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos : 0 < S)])
  rw [hNBDMMeasure_eq_hNBDMIndepMeasure hzeta hlam hf_pos hf_sum, hNBDMIndepMeasure_def,
    pickyTreatmentProb_pi hne]
  simp_rw [krinsmanNBMeasure_real_singleton_zero_mul hzeta hlam (hf_pos _)]
  rw [prod_rpow_eq_rpow_sum hp₀, ← Finset.mul_sum, sum_erase_erase_eq_one_sub hf_sum hne]

/-- Closed-form picky control probability under `hNBDMMeasure zeta lam f`
(`introduction/projections.tex:400`, `eq:hNBDM_projected_parameters_picky_control`). -/
theorem pickyControlProb_hNBDMMeasure (s₂ : ι) {zeta lam : ℝ} {f : ι → ℝ}
    (hzeta : 0 < zeta) (hlam : 0 ≤ lam) (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    let S : ℝ := (Fintype.card ι : ℝ)
    let p₀ : ℝ := zeta * S / (zeta * S + lam)
    pickyControlProb s₂ (hNBDMMeasure zeta lam f) =
      (1 - p₀ ^ (zeta * S * f s₂)) * p₀ ^ (zeta * S * (1 - f s₂)) := by
  classical
  intro S p₀; let _ := isProb_hNBDMMarginal hzeta hlam hf_pos
  have hp₀ : 0 < p₀ := div_pos (mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos))
    (by linarith [mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos : 0 < S)])
  rw [hNBDMMeasure_eq_hNBDMIndepMeasure hzeta hlam hf_pos hf_sum, hNBDMIndepMeasure_def,
    pickyControlProb_pi s₂]
  simp_rw [krinsmanNBMeasure_real_singleton_zero_mul hzeta hlam (hf_pos _)]
  rw [prod_rpow_eq_rpow_sum hp₀, ← Finset.mul_sum, sum_erase_eq_one_sub hf_sum s₂]

/-- Convergence of the `hNBDM` zero-count probability to `Real.exp (-(f s * lam))` as `zeta → ∞`
(`introduction/projections.tex:442`, `eq:NB_probs_approach_poisson_probs`). -/
theorem tendsto_hNBDM_zeroProb_atTop {lam : ℝ} {f : ι → ℝ} (hlam : 0 ≤ lam) {s : ι}
    (hfs : 0 < f s) :
    let S : ℝ := (Fintype.card ι : ℝ)
    Tendsto (fun zeta : ℝ ↦
        ((zeta * S * f s) / (zeta * S * f s + f s * lam)) ^ (zeta * S * f s))
      atTop (𝓝 (Real.exp (-(f s * lam)))) := by
  intro S
  have hc : 0 < S * f s := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hfs
  have hb : 0 ≤ f s * lam := mul_nonneg hfs.le hlam
  have hexp : Tendsto (fun x : ℝ ↦ ((1 + (f s * lam) / x) ^ x)⁻¹) atTop
      (𝓝 (Real.exp (-(f s * lam)))) := by
    rw [Real.exp_neg]; exact (Real.tendsto_one_add_div_rpow_exp _).inv₀ (Real.exp_ne_zero _)
  refine (hexp.comp (Filter.Tendsto.atTop_mul_const hc tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with zeta hzeta
  dsimp only [Function.comp_def, id_eq]
  have hzc : 0 < zeta * (S * f s) := mul_pos hzeta hc
  have hpos : 0 ≤ (zeta * (S * f s) + f s * lam) / (zeta * (S * f s)) := by positivity
  rw [one_add_div hzc.ne', ← Real.inv_rpow hpos, inv_div, mul_assoc]

/-- Marginal `krinsmanNBMeasure` zero-count probability converges to `Real.exp (-(f s * lam))` as
`zeta → ∞` (`introduction/projections.tex:442`). -/
theorem tendsto_krinsmanNBMeasure_zero_atTop {lam : ℝ} {f : ι → ℝ} (hlam : 0 ≤ lam) {s : ι}
    (hfs : 0 < f s) :
    let S : ℝ := (Fintype.card ι : ℝ)
    Tendsto (fun zeta : ℝ ↦ (krinsmanNBMeasure (zeta * S * f s) (f s * lam)).real {0})
      atTop (𝓝 (Real.exp (-(f s * lam)))) := by
  intro S; refine (tendsto_hNBDM_zeroProb_atTop hlam hfs).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with zeta hzeta
  exact (krinsmanNBMeasure_real_singleton_zero
    (mul_pos (mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos)) hfs)
    (mul_nonneg hfs.le hlam)).symm

end HNBDMProjections

/-! #### 5c. `ghNBDM` Infinite-Series Projected Estimands -/

section GhNBDMProjections

private lemma beta_div_beta_eq_risingFactorial {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (n : ℕ) :
    ProbabilityTheory.beta b₁ (b₂ + (n : ℝ)) / ProbabilityTheory.beta b₁ b₂ =
      risingFactorial b₂ n / risingFactorial (b₁ + b₂) n := by
  induction n with
  | zero => simp [div_self (ProbabilityTheory.beta_pos hb₁ hb₂).ne']
  | succ n ih =>
    have hb₂n : b₂ + (n : ℝ) ≠ 0 := by positivity
    have hsum : (b₂ + (n : ℝ)) + b₁ ≠ 0 := by positivity
    have hrsum : risingFactorial (b₁ + b₂) n ≠ 0 := by
      rw [risingFactorial_def]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
    rw [show ProbabilityTheory.beta b₁ (b₂ + ((n + 1 : ℕ) : ℝ)) =
        ((b₂ + (n : ℝ)) / ((b₁ + b₂) + (n : ℝ))) * ProbabilityTheory.beta b₁ (b₂ + (n : ℝ)) by
      rw [Nat.cast_succ, ← add_assoc, ProbabilityTheory.beta_comm b₁ _,
        ProbabilityTheory.beta_add_one_left hb₂n hsum,
        ProbabilityTheory.beta_comm (b₂ + (n : ℝ)) b₁]; ring,
      mul_div_assoc, ih, risingFactorial_succ, risingFactorial_succ]
    field_simp [hrsum, show (b₁ + b₂) + (n : ℝ) ≠ 0 by positivity]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Probability under `dirichletMultinomialMeasure n a` (`∀ s, 0 < a s`) that `strainSupport k ⊆ A`
equals `risingFactorial (∑ s ∈ A, a s) n / risingFactorial (∑ s, a s) n`
(`introduction/projections.tex:37–220`). -/
theorem dirichletMultinomialMeasure_real_strainSupport_subset {a : ι → ℝ} (ha : ∀ s, 0 < a s)
    (n : ℕ) (A : Finset ι) :
    (dirichletMultinomialMeasure n a).real {k | strainSupport k ⊆ A} =
      risingFactorial (∑ s ∈ A, a s) n / risingFactorial (∑ s, a s) n := by
  classical
  have hsum_pos : 0 < ∑ s, a s := Finset.sum_pos (fun s _ ↦ ha s) Finset.univ_nonempty
  have hr_pos : 0 < risingFactorial (∑ s, a s) n := by
    rw [risingFactorial_def]; exact Finset.prod_pos fun i _ ↦ by positivity
  by_cases hA : A = ∅
  · subst hA
    rw [show {k : ι → ℕ | strainSupport k ⊆ ∅} = {(0 : ι → ℕ)} by
      ext k; simp [Finset.subset_empty, Finset.ext_iff, Nat.pos_iff_ne_zero, funext_iff],
      Finset.sum_empty]
    rcases n with _ | m
    · rw [dirichletMultinomialMeasure_zero_trials ha, risingFactorial_zero]; simp
    · rw [dirichletMultinomialMeasure_real_singleton ha (m + 1) 0, risingFactorial_zero_left_succ,
        zero_div]; simp
  · by_cases hAc : Aᶜ = ∅
    · obtain rfl : A = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true]
        by_contra hx; exact Finset.notMem_empty x (hAc ▸ Finset.mem_compl.mpr hx)
      let _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
      rw [show {k : ι → ℕ | strainSupport k ⊆ Finset.univ} = Set.univ by ext k; simp,
        probReal_univ, div_self hr_pos.ne']
    · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      have hAc_ne : Aᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAc
      have hset : {k : ι → ℕ | strainSupport k ⊆ A} =
          (fun k : ι → ℕ ↦ ∑ s ∈ Aᶜ, k s) ⁻¹' {0} := by
        ext k; simp only [Set.mem_ofPred_eq, Finset.subset_iff, mem_strainSupport, Set.mem_preimage,
          Set.mem_singleton_iff, Finset.sum_eq_zero_iff, Finset.mem_compl]
        exact ⟨fun h s hs ↦ by by_contra h0; exact hs (h (Nat.pos_of_ne_zero h0)),
          fun h s hs ↦ by by_contra hsA; exact hs.ne' (h s hsA)⟩
      have hb₁ : 0 < ∑ s ∈ Aᶜ, a s := Finset.sum_pos (fun s _ ↦ ha s) hAc_ne
      have hb₂ : 0 < ∑ s ∈ A, a s := Finset.sum_pos (fun s _ ↦ ha s) hA_ne
      rw [hset, show (dirichletMultinomialMeasure n a).real
          ((fun k : ι → ℕ ↦ ∑ s ∈ Aᶜ, k s) ⁻¹' {0}) =
          ((dirichletMultinomialMeasure n a).map (fun k : ι → ℕ ↦ ∑ s ∈ Aᶜ, k s)).real {0} by
        rw [measureReal_def, measureReal_def, Measure.map_apply (.of_discrete) (.of_discrete)],
        map_sum_dirichletMultinomialMeasure ha n hAc_ne (by simpa only [compl_compl] using hA_ne),
        compl_compl, betaBinomialMeasure_real_singleton hb₁ hb₂ n 0]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, tsub_zero]
      rw [beta_div_beta_eq_risingFactorial hb₁ hb₂ n, Finset.sum_compl_add_sum A a]

private lemma ghNBDMMeasure_real_eq_tsum {zetaD zetaC lam : ℝ} {f : ι → ℝ}
    (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC) (hlam : 0 ≤ lam) (hf_pos : ∀ s, 0 < f s)
    (E : Set (ι → ℕ)) :
    let S : ℝ := (Fintype.card ι : ℝ)
    Summable (fun n : ℕ ↦ (krinsmanNBMeasure (zetaD * S) lam).real {n} *
      (dirichletMultinomialMeasure n (fun s ↦ zetaC * S * f s)).real E) ∧
    (ghNBDMMeasure zetaD zetaC lam f).real E =
      ∑' n : ℕ, (krinsmanNBMeasure (zetaD * S) lam).real {n} *
        (dirichletMultinomialMeasure n (fun s ↦ zetaC * S * f s)).real E := by
  intro S
  have hS : 0 < S := Nat.cast_pos.mpr Fintype.card_pos
  set μ : Measure ℕ := krinsmanNBMeasure (zetaD * S) lam
  set κ : ℕ → Measure (ι → ℕ) := fun n ↦ dirichletMultinomialMeasure n (fun s ↦ zetaC * S * f s)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_krinsmanNBMeasure (mul_pos hzetaD hS) hlam
  let _ : ∀ n, IsProbabilityMeasure (κ n) := fun n ↦
    isProbabilityMeasure_dirichletMultinomialMeasure
      (fun s ↦ mul_pos (mul_pos hzetaC hS) (hf_pos s)) n
  let _ : IsProbabilityMeasure (ghNBDMMeasure zetaD zetaC lam f) :=
    isProbabilityMeasure_ghNBDMMeasure hzetaD hzetaC hlam hf_pos
  have henn : ghNBDMMeasure zetaD zetaC lam f E = ∑' n : ℕ, μ {n} * κ n E := by
    rw [ghNBDMMeasure_def, hierarchicalCountMeasure_def,
      Measure.bind_apply (.of_discrete) (.of_discrete), lintegral_countable']
    exact tsum_congr fun n ↦ mul_comm _ _
  have htoReal (n : ℕ) : (μ {n} * κ n E).toReal = μ.real {n} * (κ n).real E := by
    simp [measureReal_def, ENNReal.toReal_mul]
  refine ⟨(ENNReal.hasSum_toReal (henn ▸ measure_ne_top _ E)).summable.congr htoReal, ?_⟩
  rw [measureReal_def, henn, ENNReal.tsum_toReal_eq fun n ↦
    ENNReal.mul_ne_top (measure_ne_top μ {n}) (measure_ne_top (κ n) E)]
  exact tsum_congr htoReal

private lemma ghNBDMMeasure_real_shift {zetaD zetaC lam : ℝ} {f : ι → ℝ}
    (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC) (hlam : 0 ≤ lam)
    (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) (E : Set (ι → ℕ)) (k : ℕ) (num : ℕ → ℝ)
    (hslice : ∀ n, (∀ s, 0 < zetaC * (Fintype.card ι : ℝ) * f s) →
      ∑ s, zetaC * (Fintype.card ι : ℝ) * f s = zetaC * (Fintype.card ι : ℝ) →
      (dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s)).real E =
        num n / risingFactorial (zetaC * (Fintype.card ι : ℝ)) n)
    (hzero : ∀ i < k, num i = 0) :
    (ghNBDMMeasure zetaD zetaC lam f).real E =
      let S : ℝ := (Fintype.card ι : ℝ)
      ∑' m : ℕ,
        let n : ℕ := m + k
        ((zetaD * S) ^ (zetaD * S) / (zetaD * S + lam) ^ (zetaD * S + (n : ℝ))) *
          (risingFactorial (zetaD * S) n / risingFactorial (zetaC * S) n) *
          (lam ^ n / (n.factorial : ℝ)) * num n := by
  set S : ℝ := (Fintype.card ι : ℝ)
  have hS : 0 < S := Nat.cast_pos.mpr Fintype.card_pos
  have ha : ∀ s, 0 < zetaC * S * f s := fun s ↦ mul_pos (mul_pos hzetaC hS) (hf_pos s)
  have hsum_a : ∑ s, zetaC * S * f s = zetaC * S := by rw [← Finset.mul_sum, hf_sum, mul_one]
  obtain ⟨hsum_gh, heq_gh⟩ := ghNBDMMeasure_real_eq_tsum hzetaD hzetaC hlam hf_pos E
  rw [heq_gh, ← hsum_gh.sum_add_tsum_nat_add k, Finset.sum_eq_zero fun i hi ↦ by
    rw [hslice i ha hsum_a, hzero i (Finset.mem_range.mp hi), zero_div, mul_zero], zero_add]
  refine tsum_congr fun m ↦ ?_
  rw [krinsmanNBMeasure_real_singleton_risingFactorial (mul_pos hzetaD hS) hlam (m + k),
    hslice (m + k) ha hsum_a]; ring

/-- Infinite-series formula for the gluttonous treatment probability under `ghNBDMMeasure`
(`introduction/projections.tex:37`, `eq:ghNBDM_projected_parameters_gluttonous_treatment`). -/
theorem gluttonousTreatmentProb_ghNBDMMeasure {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    {zetaD zetaC lam : ℝ} {f : ι → ℝ} (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC)
    (hlam : 0 ≤ lam) (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    let S : ℝ := (Fintype.card ι : ℝ)
    gluttonousTreatmentProb s₁ s₂ (ghNBDMMeasure zetaD zetaC lam f) =
      ∑' m : ℕ, let n : ℕ := m + 2
        ((zetaD * S) ^ (zetaD * S) / (zetaD * S + lam) ^ (zetaD * S + (n : ℝ))) *
          (risingFactorial (zetaD * S) n / risingFactorial (zetaC * S) n) *
          (lam ^ n / (n.factorial : ℝ)) *
          (risingFactorial (zetaC * S) n - risingFactorial (zetaC * S * (1 - f s₁)) n -
            risingFactorial (zetaC * S * (1 - f s₂)) n +
            risingFactorial (zetaC * S * (1 - f s₁ - f s₂)) n) := by
  classical
  intro S; dsimp only [S]
  set GT : Set (ι → ℕ) := {k | strainSupport k ∈ gluttonousTreatmentSet s₁ s₂}
  rw [gluttonousTreatmentProb_def, supportGroupProb_def]
  refine ghNBDMMeasure_real_shift hzetaD hzetaC hlam hf_pos hf_sum GT 2
    (fun n ↦ risingFactorial (zetaC * (Fintype.card ι : ℝ)) n -
      risingFactorial (zetaC * (Fintype.card ι : ℝ) * (1 - f s₁)) n -
      risingFactorial (zetaC * (Fintype.card ι : ℝ) * (1 - f s₂)) n +
      risingFactorial (zetaC * (Fintype.card ι : ℝ) * (1 - f s₁ - f s₂)) n)
    (fun n ha hsum_a ↦ ?_) (fun i hi ↦ ?_)
  · set κ := dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s)
    let _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
    set E₁ : Set (ι → ℕ) := {k | strainSupport k ⊆ Finset.univ.erase s₁}
    set E₂ : Set (ι → ℕ) := {k | strainSupport k ⊆ Finset.univ.erase s₂}
    have hcompl : GTᶜ = E₁ ∪ E₂ := by
      ext k; simp only [GT, E₁, E₂, Set.mem_compl_iff, Set.mem_ofPred_eq,
        mem_gluttonousTreatmentSet, not_and_or, Set.mem_union, Finset.subset_iff,
        Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl fun s hs hss ↦ h1 (hss ▸ hs))
        (fun h2 ↦ Or.inr fun s hs hss ↦ h2 (hss ▸ hs)),
        fun h ↦ h.elim (fun h1 ↦ Or.inl fun hs1 ↦ (h1 hs1) rfl)
          (fun h2 ↦ Or.inr fun hs2 ↦ (h2 hs2) rfl)⟩
    have hinter : E₁ ∩ E₂ = {k | strainSupport k ⊆ (Finset.univ.erase s₁).erase s₂} := by
      ext k; simp only [E₁, E₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.subset_iff,
        Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨h1, h2⟩ s hs ↦ ⟨h2 hs, h1 hs⟩,
        fun h ↦ ⟨fun s hs ↦ (h hs).2, fun s hs ↦ (h hs).1⟩⟩
    have hc := probReal_compl_eq (μ := κ) (s := GT) (.of_discrete)
    have hu := measureReal_union_add_inter (μ := κ) (s := E₁) (t := E₂) (.of_discrete)
    rw [hcompl] at hc
    have hrC : risingFactorial (zetaC * (Fintype.card ι : ℝ)) n ≠ 0 := by
      rw [risingFactorial_def]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
        by positivity [mul_pos hzetaC (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)))]
    rw [show κ.real GT = 1 - (κ.real E₁ + κ.real E₂ - κ.real (E₁ ∩ E₂)) by linarith, hinter,
      dirichletMultinomialMeasure_real_strainSupport_subset ha n (Finset.univ.erase s₁),
      dirichletMultinomialMeasure_real_strainSupport_subset ha n (Finset.univ.erase s₂),
      dirichletMultinomialMeasure_real_strainSupport_subset ha n ((Finset.univ.erase s₁).erase s₂),
      hsum_a, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_erase_eq_one_sub hf_sum s₁, sum_erase_eq_one_sub hf_sum s₂,
      sum_erase_erase_eq_one_sub hf_sum hne]; field_simp [hrC]; ring
  · interval_cases i
    · simp
    · simp only [risingFactorial_one]; ring

/-- Infinite-series formula for the gluttonous control probability under `ghNBDMMeasure`
(`introduction/projections.tex:96`, `eq:ghNBDM_projected_parameters_gluttonous_control`). -/
theorem gluttonousControlProb_ghNBDMMeasure {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    {zetaD zetaC lam : ℝ} {f : ι → ℝ} (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC)
    (hlam : 0 ≤ lam) (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    let S : ℝ := (Fintype.card ι : ℝ)
    gluttonousControlProb s₁ s₂ (ghNBDMMeasure zetaD zetaC lam f) =
      ∑' m : ℕ, let n : ℕ := m + 1
        ((zetaD * S) ^ (zetaD * S) / (zetaD * S + lam) ^ (zetaD * S + (n : ℝ))) *
          (risingFactorial (zetaD * S) n / risingFactorial (zetaC * S) n) *
          (lam ^ n / (n.factorial : ℝ)) *
          (risingFactorial (zetaC * S * (1 - f s₁)) n -
            risingFactorial (zetaC * S * (1 - f s₁ - f s₂)) n) := by
  classical
  intro S; dsimp only [S]
  set GC : Set (ι → ℕ) := {k | strainSupport k ∈ gluttonousControlSet s₁ s₂}
  rw [gluttonousControlProb_def, supportGroupProb_def]
  refine ghNBDMMeasure_real_shift hzetaD hzetaC hlam hf_pos hf_sum GC 1
    (fun n ↦ risingFactorial (zetaC * (Fintype.card ι : ℝ) * (1 - f s₁)) n -
      risingFactorial (zetaC * (Fintype.card ι : ℝ) * (1 - f s₁ - f s₂)) n)
    (fun n ha hsum_a ↦ ?_) (fun i hi ↦ ?_)
  · set κ := dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s)
    let _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
    set E₁ : Set (ι → ℕ) := {k | strainSupport k ⊆ Finset.univ.erase s₁}
    set E₁₂ : Set (ι → ℕ) := {k | strainSupport k ⊆ (Finset.univ.erase s₁).erase s₂}
    have hunion : GC ∪ E₁₂ = E₁ := by
      ext k; simp only [GC, E₁, E₁₂, Set.mem_union, Set.mem_ofPred_eq, mem_gluttonousControlSet,
        Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun h s hs ↦ h.elim (fun ⟨_, h1⟩ hss ↦ h1 (hss ▸ hs)) (fun h12 ↦ (h12 hs).2),
        fun h1 ↦ ?_⟩
      by_cases hs2 : s₂ ∈ strainSupport k
      · exact Or.inl ⟨hs2, fun hs1 ↦ (h1 hs1) rfl⟩
      · exact Or.inr fun s hs ↦ ⟨fun hss ↦ hs2 (hss ▸ hs), h1 hs⟩
    have hdisj : Disjoint GC E₁₂ := Set.disjoint_left.mpr fun k hkGC hk12 ↦
      (Finset.mem_erase.mp (hk12 (mem_gluttonousControlSet.mp hkGC).1)).1 rfl
    have hadd := measureReal_union hdisj (.of_discrete) (μ := κ); rw [hunion] at hadd
    rw [show κ.real GC = κ.real E₁ - κ.real E₁₂ by linarith,
      dirichletMultinomialMeasure_real_strainSupport_subset ha n (Finset.univ.erase s₁),
      dirichletMultinomialMeasure_real_strainSupport_subset ha n ((Finset.univ.erase s₁).erase s₂),
      hsum_a, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_erase_eq_one_sub hf_sum s₁, sum_erase_erase_eq_one_sub hf_sum hne, sub_div]
  · interval_cases i; simp

/-- Infinite-series formula for the picky treatment probability under `ghNBDMMeasure`
(`introduction/projections.tex:139`, `eq:ghNBDM_projected_parameters_picky_treatment`). -/
theorem pickyTreatmentProb_ghNBDMMeasure [DecidableEq ι] {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    {zetaD zetaC lam : ℝ} {f : ι → ℝ} (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC)
    (hlam : 0 ≤ lam) (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    let S : ℝ := (Fintype.card ι : ℝ)
    pickyTreatmentProb s₁ s₂ (ghNBDMMeasure zetaD zetaC lam f) =
      ∑' m : ℕ, let n : ℕ := m + 2
        ((zetaD * S) ^ (zetaD * S) / (zetaD * S + lam) ^ (zetaD * S + (n : ℝ))) *
          (risingFactorial (zetaD * S) n / risingFactorial (zetaC * S) n) *
          (lam ^ n / (n.factorial : ℝ)) *
          (risingFactorial (zetaC * S * (f s₁ + f s₂)) n -
            risingFactorial (zetaC * S * f s₁) n - risingFactorial (zetaC * S * f s₂) n) := by
  intro S; dsimp only [S]
  set PT : Set (ι → ℕ) := {k | strainSupport k ∈ pickyTreatmentSet s₁ s₂}
  rw [pickyTreatmentProb_def, supportGroupProb_def]
  have hshift := ghNBDMMeasure_real_shift hzetaD hzetaC hlam hf_pos hf_sum PT 2
    (fun n ↦ risingFactorial (zetaC * (Fintype.card ι : ℝ) * (f s₁ + f s₂)) n -
      risingFactorial (zetaC * (Fintype.card ι : ℝ) * f s₁) n -
      risingFactorial (zetaC * (Fintype.card ι : ℝ) * f s₂) n + risingFactorial 0 n)
    (fun n ha hsum_a ↦ ?_) (fun i hi ↦ ?_)
  · refine hshift.trans (tsum_congr fun m ↦ ?_)
    dsimp only; rw [risingFactorial_zero_left_succ (m + 1), add_zero]
  · set κ := dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s)
    let _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
    set E₁₂ : Set (ι → ℕ) := {k | strainSupport k ⊆ {s₁, s₂}}
    set E₁ : Set (ι → ℕ) := {k | strainSupport k ⊆ {s₁}}
    set E₂ : Set (ι → ℕ) := {k | strainSupport k ⊆ {s₂}}
    have hunion : PT ∪ (E₁ ∪ E₂) = E₁₂ := by
      ext k; simp only [PT, E₁₂, E₁, E₂, Set.mem_union, Set.mem_ofPred_eq, mem_pickyTreatmentSet]
      refine ⟨fun h ↦ h.elim (· ▸ Finset.Subset.rfl) fun h12 ↦ h12.elim
        (·.trans fun x hx ↦ by simp [Finset.mem_singleton.mp hx])
        (·.trans fun x hx ↦ by simp [Finset.mem_singleton.mp hx]), fun hsub ↦ ?_⟩
      by_cases hs1 : s₁ ∈ strainSupport k
      · by_cases hs2 : s₂ ∈ strainSupport k
        · exact Or.inl (Finset.Subset.antisymm hsub fun x hx ↦
            (Finset.mem_insert.mp hx).elim (· ▸ hs1) (fun hx2 ↦ Finset.mem_singleton.mp hx2 ▸ hs2))
        · exact Or.inr (Or.inl fun x hx ↦
            (Finset.mem_insert.mp (hsub hx)).elim (· ▸ Finset.mem_singleton_self _)
              (fun hx2 ↦ absurd (Finset.mem_singleton.mp hx2 ▸ hx) hs2))
      · exact Or.inr (Or.inr fun x hx ↦
          (Finset.mem_insert.mp (hsub hx)).elim (fun h1 ↦ absurd (h1 ▸ hx) hs1) id)
    have hdisj : Disjoint PT (E₁ ∪ E₂) := by
      rw [Set.disjoint_left]; rintro k hkPT (hk1 | hk2)
      · simp only [PT, E₁, Set.mem_ofPred_eq, mem_pickyTreatmentSet] at hkPT hk1; rw [hkPT] at hk1
        exact hne (Finset.mem_singleton.mp
          (hk1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂)))).symm
      · simp only [PT, E₂, Set.mem_ofPred_eq, mem_pickyTreatmentSet] at hkPT hk2; rw [hkPT] at hk2
        exact hne (Finset.mem_singleton.mp (hk2 (Finset.mem_insert_self s₁ {s₂})))
    have hinter : E₁ ∩ E₂ = {k | strainSupport k ⊆ ∅} := by
      ext k; simp only [E₁, E₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.subset_iff,
        Finset.mem_singleton, Finset.notMem_empty, imp_false]
      exact ⟨fun ⟨h1, h2⟩ x hx ↦ hne ((h1 hx).symm.trans (h2 hx)),
        fun h ↦ ⟨fun _ hx ↦ False.elim (h hx), fun _ hx ↦ False.elim (h hx)⟩⟩
    have hadd1 := measureReal_union hdisj (.of_discrete) (μ := κ); rw [hunion] at hadd1
    have hadd2 := measureReal_union_add_inter (μ := κ) (s := E₁) (t := E₂) (.of_discrete)
    rw [show κ.real PT = κ.real E₁₂ - κ.real E₁ - κ.real E₂ + κ.real (E₁ ∩ E₂) by linarith,
      hinter, dirichletMultinomialMeasure_real_strainSupport_subset ha n {s₁, s₂},
      dirichletMultinomialMeasure_real_strainSupport_subset ha n {s₁},
      dirichletMultinomialMeasure_real_strainSupport_subset ha n {s₂},
      dirichletMultinomialMeasure_real_strainSupport_subset ha n ∅,
      Finset.sum_pair hne, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty, hsum_a,
      show zetaC * (Fintype.card ι : ℝ) * f s₁ + zetaC * (Fintype.card ι : ℝ) * f s₂ =
        zetaC * (Fintype.card ι : ℝ) * (f s₁ + f s₂) by ring]; ring
  · interval_cases i
    · simp
    · rw [risingFactorial_zero_left_succ 0]; simp only [risingFactorial_one]; ring

/-- Infinite-series formula for the picky control probability under `ghNBDMMeasure`
(`introduction/projections.tex:195`, `eq:ghNBDM_projected_parameters_picky_control`). -/
theorem pickyControlProb_ghNBDMMeasure (s₂ : ι) {zetaD zetaC lam : ℝ} {f : ι → ℝ}
    (hzetaD : 0 < zetaD) (hzetaC : 0 < zetaC) (hlam : 0 ≤ lam)
    (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    let S : ℝ := (Fintype.card ι : ℝ)
    pickyControlProb s₂ (ghNBDMMeasure zetaD zetaC lam f) =
      ∑' m : ℕ, let n : ℕ := m + 1
        ((zetaD * S) ^ (zetaD * S) / (zetaD * S + lam) ^ (zetaD * S + (n : ℝ))) *
          (risingFactorial (zetaD * S) n / risingFactorial (zetaC * S) n) *
          (lam ^ n / (n.factorial : ℝ)) * risingFactorial (zetaC * S * f s₂) n := by
  intro S; dsimp only [S]
  set PC : Set (ι → ℕ) := {k | strainSupport k ∈ pickyControlSet s₂}
  rw [pickyControlProb_def, supportGroupProb_def]
  have hshift := ghNBDMMeasure_real_shift hzetaD hzetaC hlam hf_pos hf_sum PC 1
    (fun n ↦ risingFactorial (zetaC * (Fintype.card ι : ℝ) * f s₂) n - risingFactorial 0 n)
    (fun n ha hsum_a ↦ ?_) (fun i hi ↦ ?_)
  · refine hshift.trans (tsum_congr fun m ↦ ?_)
    dsimp only; rw [risingFactorial_zero_left_succ m, sub_zero]
  · set κ := dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s)
    let _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
    set E₂ : Set (ι → ℕ) := {k | strainSupport k ⊆ {s₂}}
    set E₀ : Set (ι → ℕ) := {k | strainSupport k ⊆ ∅}
    have hunion : PC ∪ E₀ = E₂ := by
      ext k; simp only [PC, E₂, E₀, Set.mem_union, Set.mem_ofPred_eq, mem_pickyControlSet,
        Finset.subset_empty]
      exact ⟨fun h ↦ h.elim (· ▸ Finset.Subset.rfl) (· ▸ Finset.empty_subset _),
        fun hsub ↦ (Finset.subset_singleton_iff.mp hsub).elim Or.inr Or.inl⟩
    have hdisj : Disjoint PC E₀ := Set.disjoint_left.mpr fun k hkPC hk0 ↦
      Finset.singleton_ne_empty s₂
        ((mem_pickyControlSet.mp hkPC).symm.trans (Finset.subset_empty.mp hk0))
    have hadd := measureReal_union hdisj (.of_discrete) (μ := κ); rw [hunion] at hadd
    rw [show κ.real PC = κ.real E₂ - κ.real E₀ by linarith,
      dirichletMultinomialMeasure_real_strainSupport_subset ha n {s₂},
      dirichletMultinomialMeasure_real_strainSupport_subset ha n ∅,
      Finset.sum_singleton, Finset.sum_empty, hsum_a, sub_div]
  · interval_cases i; simp

end GhNBDMProjections

end

end Papers.arxiv_2210_09080
