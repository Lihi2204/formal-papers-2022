module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernst Schulte-Geers and Bo Waggoner, "Balls and Bins - Simple Concentration Bounds",
arXiv:2205.14494, https://arxiv.org/abs/2205.14494. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2205_14494.LowerBound
public import Papers.arxiv_2205_14494.UpperBound
import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Generalizations to Restricted Bin Subsets and Countably Infinite Bins

This module establishes the two generalizations of the two-sided concentration bounds for
balls-and-bins maximum loads and waiting times:

- **Waiting-time event identities**:
  `Papers.«arxiv-2205.14494».measureReal_waitTimeSet_le_eq_maxLoadSet`
  and `Papers.«arxiv-2205.14494».measureReal_waitTimeSet_le_eq_maxLoadIn` identify the distribution
  tail
  `{ω | waitTimeSet X S k ω ≤ m}` with `{ω | k ≤ maxLoadSet X S m ω}` (and `maxLoadIn` for finite
  bin subsets).
- **Restricted finite bin subsets**: `Papers.«arxiv-2205.14494».restricted_bins_maxLoadIn_bounds`,
  `Papers.«arxiv-2205.14494».restricted_bins_maxLoadIn_bounds_canonicalBallsMeasure`, and the
  proper-prefix
  specialization `Papers.«arxiv-2205.14494».restricted_bins_prefix_bounds` prove
  `Bin(m, ‖(p)_S‖_k).real {j | k ≤ j} ≤ P.real {ω | k ≤ maxLoadIn X S m ω} ≤
  C(m, k) * ‖(p)_S‖_k ^ k` by conditioning on the subset of throws landing in `S` and applying
  binomial thinning.
- **Countably infinite bins and arbitrary subsets**:
  `Papers.«arxiv-2205.14494».collapsePMFToStdSimplex`
  collapses any `PMF ι` onto a finite bin subset plus an overflow bin `Option F`, and
  `Papers.«arxiv-2205.14494».pmf_maxLoadSet_bounds`,
  `Papers.«arxiv-2205.14494».pmf_maxLoadSet_bounds_canonicalPMFMeasure`, and
  `Papers.«arxiv-2205.14494».pmf_maxLoad_univ_bounds` pass to the monotone finite-exhaustion limit
  `r → ∞`
  to prove the two-sided bounds on countable bin spaces.
- **Non-vacuity witness**: `Papers.«arxiv-2205.14494».exists_pmf_infinite_support_bounds_witness`
  instantiates the countable bounds on the geometric distribution `p i = (1 / 2) ^ (i + 1)` on `ℕ`
  with infinite support for both `S = {0, 1, 2}` and `S = Set.univ`.

## Main declarations

* `Papers.«arxiv-2205.14494».measureReal_waitTimeSet_le_eq_maxLoadSet`,
  `Papers.«arxiv-2205.14494».measureReal_waitTimeSet_le_eq_maxLoadIn`
* `Papers.«arxiv-2205.14494».restricted_bins_maxLoadIn_bounds`,
  `Papers.«arxiv-2205.14494».restricted_bins_maxLoadIn_bounds_canonicalBallsMeasure`,
  `Papers.«arxiv-2205.14494».restricted_bins_prefix_bounds`
* `Papers.«arxiv-2205.14494».collapsePMFToStdSimplex`,
  `Papers.«arxiv-2205.14494».loadNormIn_collapsePMFToStdSimplex_some`
* `Papers.«arxiv-2205.14494».pmf_maxLoadSet_bounds`,
  `Papers.«arxiv-2205.14494».pmf_maxLoadSet_bounds_canonicalPMFMeasure`,
  `Papers.«arxiv-2205.14494».pmf_maxLoad_univ_bounds`
* `Papers.«arxiv-2205.14494».exists_pmf_infinite_support_bounds_witness`

## Source correspondence

Formalizes Section 6 (`\label{sec:inf}`, lines 574–601; previewed in Section 1, lines 98–99) of
`arXiv:2205.14494` (`max-loaded-bin_fin.tex`):

* Section 1 & Section 6(1) waiting-time reformulation (lines 90, 577–578):
  `Papers.«arxiv-2205.14494».measureReal_waitTimeSet_le_eq_maxLoadIn`,
  `Papers.«arxiv-2205.14494».measureReal_waitTimeSet_le_eq_maxLoadSet`.
* Section 6, Paragraph (1) — Maximum load in a restricted set of bins (lines 577–589):
  `Papers.«arxiv-2205.14494».restricted_bins_prefix_bounds`,
  `Papers.«arxiv-2205.14494».restricted_bins_maxLoadIn_bounds`,
  `Papers.«arxiv-2205.14494».restricted_bins_maxLoadIn_bounds_canonicalBallsMeasure`.
* Section 6, Paragraph (2) & combined generalization — Countably infinite many bins and arbitrary
  subsets (lines 591–600):
  `Papers.«arxiv-2205.14494».collapsePMFToStdSimplex`,
  `Papers.«arxiv-2205.14494».pmf_maxLoad_univ_bounds`,
  `Papers.«arxiv-2205.14494».pmf_maxLoadSet_bounds`,
  `Papers.«arxiv-2205.14494».pmf_maxLoadSet_bounds_canonicalPMFMeasure`.

-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_14494

/-! ### Waiting-time event identities on subsets -/

section WaitTimeSet

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Measure identity `{ω | waitTimeSet X S k ω ≤ m} = {ω | k ≤ maxLoadSet X S m ω}` for any subset
of bins `S : Set ι`. -/
theorem measure_waitTimeSet_le_eq_maxLoadSet (P : Measure Ω) (X : ℕ → Ω → ι)
    (S : Set ι) (k m : ℕ) :
    P {ω | waitTimeSet X S k ω ≤ (m : ℕ∞)} = P {ω | k ≤ maxLoadSet X S m ω} := by
  congr 1
  ext ω
  exact waitTimeSet_le_coe_iff X S k m ω

/-- Real probability identity `P.real {ω | waitTimeSet X S k ω ≤ m} =
P.real {ω | k ≤ maxLoadSet X S m ω}` for any subset of bins `S : Set ι`. -/
theorem measureReal_waitTimeSet_le_eq_maxLoadSet (P : Measure Ω) (X : ℕ → Ω → ι)
    (S : Set ι) (k m : ℕ) :
    P.real {ω | waitTimeSet X S k ω ≤ (m : ℕ∞)} = P.real {ω | k ≤ maxLoadSet X S m ω} := by
  congr 1
  ext ω
  exact waitTimeSet_le_coe_iff X S k m ω

/-- Measure identity `{ω | waitTimeSet X (S : Set ι) k ω ≤ m} = {ω | k ≤ maxLoadIn X S m ω}` for
any finite subset of bins `S : Finset ι`. -/
theorem measure_waitTimeSet_le_eq_maxLoadIn (P : Measure Ω) (X : ℕ → Ω → ι)
    (S : Finset ι) (k m : ℕ) :
    P {ω | waitTimeSet X (S : Set ι) k ω ≤ (m : ℕ∞)} = P {ω | k ≤ maxLoadIn X S m ω} := by
  rw [measure_waitTimeSet_le_eq_maxLoadSet]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, maxLoadSet_coe_finset]

/-- Real probability identity `P.real {ω | waitTimeSet X (S : Set ι) k ω ≤ m} =
P.real {ω | k ≤ maxLoadIn X S m ω}` for any finite subset of bins `S : Finset ι`. -/
theorem measureReal_waitTimeSet_le_eq_maxLoadIn (P : Measure Ω) (X : ℕ → Ω → ι)
    (S : Finset ι) (k m : ℕ) :
    P.real {ω | waitTimeSet X (S : Set ι) k ω ≤ (m : ℕ∞)} =
      P.real {ω | k ≤ maxLoadIn X S m ω} := by
  rw [measureReal_waitTimeSet_le_eq_maxLoadSet]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, maxLoadSet_coe_finset]

end WaitTimeSet

/-! ### Binomial tail polynomial and thinning identity -/

section BinomialThinning

private lemma binomial_real_Ici_eq_sum (α : unitInterval) (m k : ℕ) :
    Bin(m, α).real {j : ℕ | k ≤ j} =
      ∑ j ∈ Finset.Icc k m, (m.choose j : ℝ) * (α : ℝ) ^ j * (1 - (α : ℝ)) ^ (m - j) := by
  have hae : {j : ℕ | k ≤ j} =ᵐ[Bin(m, α)] ((Finset.Icc k m : Finset ℕ) : Set ℕ) := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(m, α)))] with j hj
    dsimp only [id_eq] at hj
    exact ⟨fun h ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by change k ≤ j at h; exact h, hj⟩),
      fun h ↦ (Finset.mem_Icc.mp (Finset.mem_coe.mp h)).1⟩
  rw [measureReal_congr hae, ← sum_measureReal_singleton (Finset.Icc k m)]
  simp_rw [binomial_real_singleton]

private lemma binomial_thinning_sum_eq (pS u : ℝ) (m k : ℕ) :
    (∑ t ∈ Finset.range (m + 1),
        (m.choose t : ℝ) * (1 - pS) ^ (m - t) * pS ^ t *
          (∑ j ∈ Finset.Icc k t, (t.choose j : ℝ) * u ^ j * (1 - u) ^ (t - j))) =
      ∑ j ∈ Finset.Icc k m, (m.choose j : ℝ) * (pS * u) ^ j * (1 - pS * u) ^ (m - j) := by
  have hswap :
      (∑ t ∈ Finset.range (m + 1),
          (m.choose t : ℝ) * (1 - pS) ^ (m - t) * pS ^ t *
            (∑ j ∈ Finset.Icc k t, (t.choose j : ℝ) * u ^ j * (1 - u) ^ (t - j))) =
        ∑ j ∈ Finset.Icc k m,
          ∑ t ∈ Finset.Icc j m,
            (m.choose t : ℝ) * (t.choose j : ℝ) * (1 - pS) ^ (m - t) * pS ^ t *
              u ^ j * (1 - u) ^ (t - j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨t, j⟩ htj
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at htj ⊢
      omega
    · rintro ⟨t₁, j₁⟩ _ ⟨t₂, j₂⟩ _ h
      simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, rfl⟩
      exact Sigma.ext rfl (heq_of_eq rfl)
    · rintro ⟨j, t⟩ hjt
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hjt ⊢
      refine ⟨⟨t, j⟩, ?_, rfl⟩
      dsimp
      exact ⟨by omega, hjt.1.1, hjt.2.1⟩
    · rintro ⟨t, j⟩ _
      ring
  rw [hswap]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hinner :
      (∑ t ∈ Finset.Icc j m,
          (m.choose t : ℝ) * (t.choose j : ℝ) * (1 - pS) ^ (m - t) * pS ^ t *
            u ^ j * (1 - u) ^ (t - j)) =
        (m.choose j : ℝ) * (pS * u) ^ j *
          ∑ r ∈ Finset.range (m - j + 1),
            (pS * (1 - u)) ^ r * (1 - pS) ^ (m - j - r) * ((m - j).choose r : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ ↦ t - j) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      omega
    · intro t₁ ht₁ t₂ ht₂ h
      rw [Finset.mem_Icc] at ht₁ ht₂
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      exact ⟨j + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      rw [Finset.mem_Icc] at ht
      have hjt : j ≤ t := ht.1
      have hchoose : (m.choose t : ℝ) * (t.choose j : ℝ) =
          (m.choose j : ℝ) * ((m - j).choose (t - j) : ℝ) := by
        exact_mod_cast Nat.choose_mul hjt
      have hsub : m - t = m - j - (t - j) := by omega
      have hpS_pow : pS ^ t = pS ^ j * pS ^ (t - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjt]
      rw [hsub, hpS_pow, hchoose, mul_pow, mul_pow]
      ring
  rw [hinner, ← add_pow (pS * (1 - u)) (1 - pS) (m - j)]
  have hbase : pS * (1 - u) + (1 - pS) = 1 - pS * u := by ring
  rw [hbase]

end BinomialThinning

/-! ### Paragraph (1): Maximum load in a restricted finite set of bins -/

section RestrictedBins

private lemma binLoad_eq_card_univ_fin {Ω ι : Type*} [DecidableEq ι]
    (X : ℕ → Ω → ι) (m : ℕ) (i : ι) (ω : Ω) :
    binLoad X m i ω = (Finset.univ.filter fun a : Fin m ↦ X a.1 ω = i).card := by
  rw [binLoad_def]
  symm
  refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_range.mpr a.2, ha.2⟩
  · intro _ _ _ _ h
    exact Fin.ext h
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨⟨r, hr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩

private lemma measureReal_maxLoadIn_ge_eq_sum {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} (p : Convexity.StdSimplex ℝ≥0 ι) {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    (S : Finset ι) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | k ≤ maxLoadIn X S m ω} =
      ∑ x : Fin m → ι,
        if (∃ i ∈ S, k ≤ (Finset.univ.filter fun a : Fin m ↦ x a = i).card)
        then ∏ a : Fin m, (p.weights (x a) : ℝ)
        else 0 := by
  have _ := hind.isProbabilityMeasure
  let Y : Fin m → Ω → ι := fun a ω ↦ X a.1 ω
  have hindY : iIndepFun Y P := hind.precomp Fin.val_injective
  have haeY : ∀ a : Fin m, AEMeasurable (Y a) P := fun a ↦ (hX a.1).aemeasurable
  have hpi : P.map (fun ω a ↦ Y a ω) = Measure.pi fun _ : Fin m ↦ categoricalMeasure p := by
    rw [hindY.map_fun_eq_pi_map haeY]
    congr 1
    ext a : 1
    exact (hX a.1).map_eq
  let μ : Measure (Fin m → ι) := Measure.pi fun _ : Fin m ↦ categoricalMeasure p
  have hlaw_pi : HasLaw (fun ω (a : Fin m) ↦ X a.1 ω) μ P :=
    ⟨aemeasurable_pi_iff.mpr haeY, hpi⟩
  let E : Set (Fin m → ι) :=
    {x | ∃ i ∈ S, k ≤ (Finset.univ.filter fun a : Fin m ↦ x a = i).card}
  have hev : {ω | k ≤ maxLoadIn X S m ω} = (fun ω (a : Fin m) ↦ X a.1 ω) ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E]
    rw [le_maxLoadIn_iff X S hk m ω]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    rw [binLoad_eq_card_univ_fin]
  have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
  have hlaw_real : P.real {ω | k ≤ maxLoadIn X S m ω} = μ.real E := by
    rw [hev]
    exact hlaw_pi.measureReal_eq (p := (· ∈ E)) hE_meas
  let F : Finset (Fin m → ι) := Finset.univ.filter fun x ↦ x ∈ E
  have hE_union : E = ⋃ x ∈ F, ({x} : Set (Fin m → ι)) := by
    ext x
    simp [F]
  have hdisj : Set.PairwiseDisjoint (F : Set (Fin m → ι))
      (fun x ↦ ({x} : Set (Fin m → ι))) := fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy
  have hsing_meas : ∀ x : Fin m → ι, MeasurableSet ({x} : Set (Fin m → ι)) := fun x ↦ by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hμ_sing : ∀ x : Fin m → ι, μ.real {x} = ∏ a : Fin m, (p.weights (x a) : ℝ) := by
    intro x
    rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp_rw [categoricalMeasure_singleton, ENNReal.toReal_prod, ENNReal.coe_toReal]
  rw [hlaw_real, hE_union, measureReal_biUnion_finset hdisj (fun x _ ↦ hsing_meas x)]
  simp_rw [hμ_sing, F, Finset.sum_filter, E, Set.mem_ofPred_eq]

private def combineSubsetThrows {ι : Type*} {m : ℕ} (S : Finset ι) (T : Finset (Fin m))
    (y : T → S) (z : {a : Fin m // a ∉ T} → {i : ι // i ∉ S}) (a : Fin m) : ι :=
  if ha : a ∈ T then (y ⟨a, ha⟩).1 else (z ⟨a, ha⟩).1

private lemma sum_filter_throwsIn_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (S : Finset ι) (T : Finset (Fin m)) (f : (Fin m → ι) → ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin m → ι ↦
        (Finset.univ.filter fun a : Fin m ↦ x a ∈ S) = T), f x) =
      ∑ yz : (T → S) × ({a : Fin m // a ∉ T} → {i : ι // i ∉ S}),
        f (combineSubsetThrows S T yz.1 yz.2) := by
  symm
  refine Finset.sum_bij (fun yz _ ↦ combineSubsetThrows S T yz.1 yz.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨y, z⟩ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, combineSubsetThrows]
    by_cases ha : a ∈ T
    · simp [ha, (y ⟨a, ha⟩).2]
    · simp [ha, (z ⟨a, ha⟩).2]
  · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ h
    refine Prod.ext (funext fun a ↦ Subtype.ext ?_) (funext fun a ↦ Subtype.ext ?_)
    · have ha := congrFun h a.1
      simpa only [combineSubsetThrows, a.2, ↓reduceDIte] using ha
    · have ha := congrFun h a.1
      simpa only [combineSubsetThrows, a.2, ↓reduceDIte] using ha
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hxT : ∀ a : Fin m, a ∈ T ↔ x a ∈ S := fun a ↦ by
      rw [← hx.2]
      simp
    refine ⟨(fun a ↦ ⟨x a.1, (hxT a.1).mp a.2⟩,
      fun a ↦ ⟨x a.1, (hxT a.1).not.mp a.2⟩), Finset.mem_univ _, ?_⟩
    ext a
    by_cases ha : a ∈ T <;> simp [combineSubsetThrows, ha]

private lemma card_combineSubsetThrows_mem {ι : Type*} [DecidableEq ι] {m : ℕ}
    (S : Finset ι) (T : Finset (Fin m)) (y : T → S)
    (z : {a : Fin m // a ∉ T} → {i : ι // i ∉ S}) (i : S) :
    (Finset.univ.filter fun a : Fin m ↦ combineSubsetThrows S T y z a = i.1).card =
      (Finset.univ.filter fun a : T ↦ y a = i).card := by
  refine Finset.card_bij (fun a ha ↦ ⟨a, by
    rw [Finset.mem_filter] at ha
    by_contra haT
    have hcomb := ha.2
    simp only [combineSubsetThrows, haT, ↓reduceDIte] at hcomb
    exact (z ⟨a, haT⟩).2 (hcomb ▸ i.2)⟩) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
    have haT : a ∈ T := by
      by_contra hnot
      have hcomb := ha.2
      simp only [combineSubsetThrows, hnot, ↓reduceDIte] at hcomb
      exact (z ⟨a, hnot⟩).2 (hcomb ▸ i.2)
    simpa only [combineSubsetThrows, haT, ↓reduceDIte] using ha.2
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact ⟨a.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [combineSubsetThrows, a.2, ha.2]⟩, Subtype.ext rfl⟩

private lemma prod_combineSubsetThrows_weights {ι : Type*} {m : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) (T : Finset (Fin m))
    (y : T → S) (z : {a : Fin m // a ∉ T} → {i : ι // i ∉ S}) :
    (∏ a : Fin m, (p.weights (combineSubsetThrows S T y z a) : ℝ)) =
      (∏ a : T, (p.weights (y a).1 : ℝ)) *
        ∏ a : {a : Fin m // a ∉ T}, (p.weights (z a).1 : ℝ) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin m ↦ a ∈ T)]
  congr 1
  · refine Finset.prod_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Subtype.ext rfl⟩)
      (fun a ha ↦ ?_)
    have haT : a ∈ T := (Finset.mem_filter.mp ha).2
    simp [combineSubsetThrows, haT]
  · refine Finset.prod_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Subtype.ext rfl⟩)
      (fun a ha ↦ ?_)
    have haT : a ∉ T := (Finset.mem_filter.mp ha).2
    simp [combineSubsetThrows, haT]

private lemma sum_compl_pow_of_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) {S : Finset ι}
    (hp : ∑ i ∈ S, (p.weights i : ℝ) < 1) {m : ℕ} (T : Finset (Fin m)) :
    (∑ z : {a : Fin m // a ∉ T} → {i : ι // i ∉ S},
        ∏ a : {a : Fin m // a ∉ T}, (p.weights (z a).1 : ℝ)) =
      (1 - ∑ i ∈ S, (p.weights i : ℝ)) ^ (m - T.card) := by
  have hp_nn : ∑ i ∈ S, p.weights i < 1 := by exact_mod_cast hp
  let c : ℝ≥0 := 1 - ∑ i ∈ S, p.weights i
  have hc_pos : 0 < c := tsub_pos_iff_lt.mpr hp_nn
  have hc_real : (c : ℝ) = 1 - ∑ i ∈ S, (p.weights i : ℝ) := by
    rw [NNReal.coe_sub hp_nn.le]
    simp
  have hsum_compl : ∑ i : {i : ι // i ∉ S}, p.weights i.1 = c := by
    apply NNReal.coe_injective
    push_cast
    rw [hc_real]
    have htot : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ i ∈ S)
      (fun i ↦ (p.weights i : ℝ))
    have hS : (Finset.univ.filter fun i : ι ↦ i ∈ S) = S := by ext i; simp
    have hSc : (∑ i : {i : ι // i ∉ S}, (p.weights i.1 : ℝ)) =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ S), (p.weights i : ℝ) :=
      Finset.sum_bij (fun i _ ↦ i.1)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hS, htot] at hpart
    rw [hSc]
    linarith
  let qCompl : Convexity.StdSimplex ℝ≥0 {i : ι // i ∉ S} :=
    { weights := Finsupp.equivFunOnFinite.symm fun i ↦ p.weights i.1 / c
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
        rw [hsum_compl, div_self hc_pos.ne'] }
  have hq_apply : ∀ i : {i : ι // i ∉ S}, (qCompl.weights i : ℝ) = (p.weights i.1 : ℝ) / (c : ℝ) :=
    fun i ↦ by simp [qCompl]
  have hq_tot : ∑ z : {a : Fin m // a ∉ T} → {i : ι // i ∉ S},
      ∏ a : {a : Fin m // a ∉ T}, (qCompl.weights (z a) : ℝ) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {a : Fin m // a ∉ T}) (i : {i : ι // i ∉ S}) ↦
      (qCompl.weights i : ℝ))]
    have h1 : ∑ i : {i : ι // i ∉ S}, (qCompl.weights i : ℝ) = 1 := by
      exact_mod_cast qCompl.total_of_fintype
    simp [h1]
  have hcard : Fintype.card {a : Fin m // a ∉ T} = m - T.card := by
    have hc : Fintype.card {a : Fin m // a ∉ T} = (Tᶜ : Finset (Fin m)).card := by
      simpa [Finset.mem_compl] using Fintype.card_coe (Tᶜ : Finset (Fin m))
    rw [hc, Finset.card_compl, Fintype.card_fin]
  have hc_ne_real : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc_pos.ne'
  calc
    (∑ z : {a : Fin m // a ∉ T} → {i : ι // i ∉ S},
        ∏ a : {a : Fin m // a ∉ T}, (p.weights (z a).1 : ℝ))
        = ∑ z : {a : Fin m // a ∉ T} → {i : ι // i ∉ S},
            ∏ a : {a : Fin m // a ∉ T}, ((c : ℝ) * (qCompl.weights (z a) : ℝ)) := by
          refine Finset.sum_congr rfl fun z _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
          rw [hq_apply, mul_div_cancel₀ _ hc_ne_real]
    _ = (c : ℝ) ^ (m - T.card) *
          ∑ z : {a : Fin m // a ∉ T} → {i : ι // i ∉ S},
            ∏ a : {a : Fin m // a ∉ T}, (qCompl.weights (z a) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
    _ = (1 - ∑ i ∈ S, (p.weights i : ℝ)) ^ (m - T.card) := by
          rw [hq_tot, mul_one, hc_real]

private lemma sum_throwsIn_fiber_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) {S : Finset ι}
    (hp : ∑ i ∈ S, (p.weights i : ℝ) < 1) {pS_nn : ℝ≥0} (hpS_pos : (0 : ℝ) < pS_nn)
    (hpS_eq : (pS_nn : ℝ) = ∑ i ∈ S, (p.weights i : ℝ))
    (q : Convexity.StdSimplex ℝ≥0 S)
    (hq_apply : ∀ i : S, (q.weights i : ℝ) = (p.weights i.1 : ℝ) / (pS_nn : ℝ))
    {m k : ℕ} (hk : 1 ≤ k) (T : Finset (Fin m)) :
    (1 - (pS_nn : ℝ)) ^ (m - T.card) * (pS_nn : ℝ) ^ T.card *
        Bin(T.card, loadNormToUnitInterval q k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι ↦
          (Finset.univ.filter fun a : Fin m ↦ x a ∈ S) = T),
        if (∃ i ∈ S, k ≤ (Finset.univ.filter fun a : Fin m ↦ x a = i).card)
        then ∏ a : Fin m, (p.weights (x a) : ℝ)
        else 0 := by
  rw [sum_filter_throwsIn_eq S T, Fintype.sum_prod_type]
  have hfactor :
      (∑ y : T → S, ∑ z : {a : Fin m // a ∉ T} → {i : ι // i ∉ S},
          if (∃ i ∈ S, k ≤ (Finset.univ.filter fun a : Fin m ↦
              combineSubsetThrows S T y z a = i).card)
          then ∏ a : Fin m, (p.weights (combineSubsetThrows S T y z a) : ℝ)
          else 0) =
        (1 - (pS_nn : ℝ)) ^ (m - T.card) * (pS_nn : ℝ) ^ T.card *
          ∑ y : T → S,
            if (∃ i : S, k ≤ (Finset.univ.filter fun a : T ↦ y a = i).card)
            then ∏ a : T, (q.weights (y a) : ℝ)
            else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcond : ∀ z : {a : Fin m // a ∉ T} → {i : ι // i ∉ S},
        (∃ i ∈ S, k ≤ (Finset.univ.filter fun a : Fin m ↦
            combineSubsetThrows S T y z a = i).card) ↔
          ∃ i : S, k ≤ (Finset.univ.filter fun a : T ↦ y a = i).card := fun z ↦
      ⟨fun ⟨i, hiS, hik⟩ ↦ ⟨⟨i, hiS⟩, (card_combineSubsetThrows_mem S T y z ⟨i, hiS⟩) ▸ hik⟩,
       fun ⟨i, hik⟩ ↦ ⟨i.1, i.2, (card_combineSubsetThrows_mem S T y z i).symm ▸ hik⟩⟩
    simp_rw [hcond]
    split_ifs with hy
    · simp_rw [prod_combineSubsetThrows_weights p S T y, ← Finset.mul_sum]
      have hz_sum := sum_compl_pow_of_lt_one p hp T
      rw [← hpS_eq] at hz_sum
      rw [hz_sum]
      have hy_prod : (∏ a : T, (p.weights (y a).1 : ℝ)) =
          (pS_nn : ℝ) ^ T.card * ∏ a : T, (q.weights (y a) : ℝ) := by
        calc
          (∏ a : T, (p.weights (y a).1 : ℝ))
              = ∏ a : T, ((pS_nn : ℝ) * (q.weights (y a) : ℝ)) :=
                Finset.prod_congr rfl fun a _ ↦ by
                  rw [hq_apply, mul_div_cancel₀ _ hpS_pos.ne']
          _ = (pS_nn : ℝ) ^ T.card * ∏ a : T, (q.weights (y a) : ℝ) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                  Fintype.card_coe]
      rw [hy_prod]
      ring
    · simp
  rw [hfactor]
  have hp_le : (pS_nn : ℝ) < 1 := hpS_eq.trans_lt hp
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hpS_pos.le _))
  let eT : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
  have hreindex :
      (∑ y : T → S,
          if (∃ i : S, k ≤ (Finset.univ.filter fun a : T ↦ y a = i).card)
          then ∏ a : T, (q.weights (y a) : ℝ)
          else 0) =
        (canonicalBallsMeasure q).real
          {ω' : ℕ → S | k ≤ maxLoad (fun j x ↦ x j) T.card ω'} := by
    have hmax_eq : {ω' : ℕ → S | k ≤ maxLoad (fun j x ↦ x j) T.card ω'} =
        {ω' : ℕ → S | k ≤ maxLoadIn (fun j x ↦ x j) Finset.univ T.card ω'} := by
      ext ω'; simp [maxLoad_def]
    rw [hmax_eq, measureReal_maxLoadIn_ge_eq_sum q
      (iIndepFun_eval_canonicalBallsMeasure q) (hasLaw_eval_canonicalBallsMeasure q)
      Finset.univ T.card hk]
    refine Fintype.sum_equiv (Equiv.piCongrLeft (fun _ ↦ S) eT) _ _ fun y ↦ ?_
    have hcard_eq : ∀ i : S,
        (Finset.univ.filter fun a : T ↦ y a = i).card =
          (Finset.univ.filter fun a : Fin T.card ↦
            (Equiv.piCongrLeft (fun _ ↦ S) eT y) a = i).card := fun i ↦
      Finset.card_bij (fun a _ ↦ eT a)
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [Equiv.piCongrLeft_apply_apply] using (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h ↦ eT.injective h)
        (fun a ha ↦ ⟨eT.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have ha' := (Finset.mem_filter.mp ha).2
          rw [← eT.apply_symm_apply a, Equiv.piCongrLeft_apply_apply] at ha'
          exact ha'⟩, eT.apply_symm_apply a⟩)
    have hiff : (∃ i : S, k ≤ (Finset.univ.filter fun a : T ↦ y a = i).card) ↔
        ∃ i ∈ (Finset.univ : Finset S), k ≤ (Finset.univ.filter fun a : Fin T.card ↦
          (Equiv.piCongrLeft (fun _ ↦ S) eT y) a = i).card := by
      simp_rw [Finset.mem_univ, true_and, hcard_eq]
    simp_rw [hiff]
    split_ifs
    · refine Fintype.prod_equiv eT _ _ fun a ↦ ?_
      rw [Equiv.piCongrLeft_apply_apply]
    · rfl
  rw [hreindex]
  exact prop_lower_bound_canonicalBallsMeasure q T.card hk

private lemma measureReal_maxLoadIn_ge_lower_of_lt_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {S : Finset ι} (hp : ∑ i ∈ S, (p.weights i : ℝ) < 1) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, loadNormInToUnitInterval p S k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      P.real {ω | k ≤ maxLoadIn X S m ω} := by
  classical
  let pS_nn : ℝ≥0 := ∑ i ∈ S, p.weights i
  by_cases hpS0 : pS_nn = 0
  · have hno_pos : ¬ ∃ i ∈ S, 0 < p.weights i := by
      rintro ⟨i, hiS, hipos⟩
      have hle : p.weights i ≤ pS_nn := Finset.single_le_sum (fun _ _ ↦ bot_le) hiS
      exact (hipos.trans_le (hpS0 ▸ hle)).false
    have hnorm0 : loadNormIn p S (k : ℝ) = 0 := by
      refine le_antisymm (not_lt.mp fun hpos ↦ hno_pos ?_) (loadNormIn_nonneg p S (k : ℝ))
      exact (loadNormIn_pos_iff p S (Nat.cast_pos.mpr hk)).mp hpos
    have hunit0 : loadNormInToUnitInterval p S k (Nat.one_le_cast.mpr hk) = 0 := by
      ext; simp [hnorm0]
    rw [hunit0, binomial_real_Ici_eq_sum 0 m k]
    have hsum0 : (∑ j ∈ Finset.Icc k m,
        (m.choose j : ℝ) * ((0 : unitInterval) : ℝ) ^ j *
          (1 - ((0 : unitInterval) : ℝ)) ^ (m - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ne : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp [zero_pow hj_ne]
    rw [hsum0]
    exact measureReal_nonneg
  have hpS_pos : (0 : ℝ) < pS_nn := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hpS0)
  have hpS_eq : (pS_nn : ℝ) = ∑ i ∈ S, (p.weights i : ℝ) := by simp [pS_nn]
  let q : Convexity.StdSimplex ℝ≥0 S :=
    { weights := Finsupp.equivFunOnFinite.symm fun i : S ↦ p.weights i.1 / pS_nn
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
        rw [Finset.sum_coe_sort S p.weights, div_self hpS0] }
  have hq_apply : ∀ i : S, (q.weights i : ℝ) = (p.weights i.1 : ℝ) / (pS_nn : ℝ) := fun i ↦ by
    simp [q]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_one : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hq_norm : (pS_nn : ℝ) * loadNorm q (k : ℝ) = loadNormIn p S (k : ℝ) := by
    have hpow_eq : ((pS_nn : ℝ) * loadNorm q (k : ℝ)) ^ (k : ℝ) =
        loadNormIn p S (k : ℝ) ^ (k : ℝ) := by
      rw [Real.mul_rpow hpS_pos.le (loadNorm_nonneg q (k : ℝ)), loadNorm_rpow q hk_pos,
        loadNormIn_rpow p S hk_pos]
      simp_rw [hq_apply, Real.div_rpow (p.weights _).coe_nonneg hpS_pos.le, ← Finset.sum_div]
      rw [Finset.sum_coe_sort S (fun i ↦ (p.weights i : ℝ) ^ (k : ℝ)),
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpS_pos (k : ℝ)).ne']
    calc
      (pS_nn : ℝ) * loadNorm q (k : ℝ)
          = (((pS_nn : ℝ) * loadNorm q (k : ℝ)) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by
            rw [← Real.rpow_mul (mul_nonneg hpS_pos.le (loadNorm_nonneg q _)),
              mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      _ = (loadNormIn p S (k : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by rw [hpow_eq]
      _ = loadNormIn p S (k : ℝ) := by
            rw [← Real.rpow_mul (loadNormIn_nonneg p S _), mul_one_div_cancel hk_pos.ne',
              Real.rpow_one]
  rw [measureReal_maxLoadIn_ge_eq_sum p hind hX S m hk,
    ← Finset.sum_fiberwise Finset.univ (fun x : Fin m → ι ↦
      Finset.univ.filter fun a : Fin m ↦ x a ∈ S)]
  refine le_trans ?_ (Finset.sum_le_sum fun T _ ↦
    sum_throwsIn_fiber_ge p hp hpS_pos hpS_eq q hq_apply hk T)
  have hgroup :
      (∑ T : Finset (Fin m),
          (1 - (pS_nn : ℝ)) ^ (m - T.card) * (pS_nn : ℝ) ^ T.card *
            Bin(T.card, loadNormToUnitInterval q k hk_one).real {j : ℕ | k ≤ j}) =
        ∑ t ∈ Finset.range (m + 1),
          (m.choose t : ℝ) * (1 - (pS_nn : ℝ)) ^ (m - t) * (pS_nn : ℝ) ^ t *
            Bin(t, loadNormToUnitInterval q k hk_one).real {j : ℕ | k ≤ j} := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (m + 1)) (fun T _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ T).trans_eq (Fintype.card_fin m))))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hconst :
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) ↦ T.card = t),
            (1 - (pS_nn : ℝ)) ^ (m - T.card) * (pS_nn : ℝ) ^ T.card *
              Bin(T.card, loadNormToUnitInterval q k hk_one).real {j : ℕ | k ≤ j}) =
          ∑ _T ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
            (1 - (pS_nn : ℝ)) ^ (m - t) * (pS_nn : ℝ) ^ t *
              Bin(t, loadNormToUnitInterval q k hk_one).real {j : ℕ | k ≤ j} :=
      Finset.sum_bij (fun T _ ↦ T)
        (fun T hT ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, (Finset.mem_filter.mp hT).2⟩)
        (fun _ _ _ _ h ↦ h)
        (fun T hT ↦ ⟨T, Finset.mem_filter.mpr
          ⟨Finset.mem_univ T, (Finset.mem_powersetCard.mp hT).2⟩, rfl⟩)
        (fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2])
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hgroup]
  simp_rw [binomial_real_Ici_eq_sum, coe_loadNormToUnitInterval, coe_loadNormInToUnitInterval,
    ← hq_norm]
  exact (binomial_thinning_sum_eq (pS_nn : ℝ) (loadNorm q (k : ℝ)) m k).ge

private lemma sum_filter_lt_fin {n r : ℕ} (hr : r ≤ n) {α : Type*} [AddCommMonoid α]
    (g : Fin n → α) :
    (∑ i : Fin n with i.1 < r, g i) =
      ∑ i : Fin r, g ⟨i.1, i.2.trans_le hr⟩ :=
  Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin r))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
    (fun i _ ↦ ⟨⟨i.1, i.2.trans_le hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Two-sided concentration bounds for the maximum load in a proper prefix of `r < n` bins on
`Fin n` with total prefix probability strictly less than `1`:
`Bin(m, ‖(p)_r‖_k).real {j | k ≤ j} ≤ P.real {ω | k ≤ maxLoadIn X {i | i.1 < r} m ω} ≤
m.choose k * ‖(p)_r‖_k ^ k`. -/
theorem restricted_bins_prefix_bounds {Ω : Type*} [MeasurableSpace Ω] {n r : ℕ} (hr : r < n)
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 (Fin n)}
    (hp : ∑ i : Fin n with i.1 < r, (p.weights i : ℝ) < 1)
    {X : ℕ → Ω → Fin n} (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, loadNormInToUnitInterval p (Finset.univ.filter fun i : Fin n ↦ i.1 < r) k
        (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      P.real {ω | k ≤ maxLoadIn X (Finset.univ.filter fun i : Fin n ↦ i.1 < r) m ω} ∧
    P.real {ω | k ≤ maxLoadIn X (Finset.univ.filter fun i : Fin n ↦ i.1 < r) m ω} ≤
      (m.choose k : ℝ) *
        loadNormIn p (Finset.univ.filter fun i : Fin n ↦ i.1 < r) k ^ k := by
  let f : Fin n → Fin (r + 1) := fun i ↦
    if hi : i.1 < r then ⟨i.1, Nat.lt_succ_of_lt hi⟩ else ⟨r, Nat.lt_succ_self r⟩
  let p' : Convexity.StdSimplex ℝ≥0 (Fin (r + 1)) := p.map f
  let S_n : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < r
  let S_r : Finset (Fin (r + 1)) := Finset.univ.filter fun j : Fin (r + 1) ↦ j.1 < r
  have hp'_prefix : ∀ j : Fin (r + 1), (hj : j.1 < r) →
      p'.weights j = p.weights ⟨j.1, hj.trans hr⟩ := by
    intro j hj
    have hw : p'.weights j = ∑ i : Fin n with f i = j, p.weights i := by
      simp [p', StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finset.sum_apply,
        Finsupp.single_apply, Finset.sum_filter]
    rw [hw]
    refine Finset.sum_eq_single (⟨j.1, hj.trans hr⟩ : Fin n) ?_ ?_
    · intro i hi hne
      exfalso
      have hfi : f i = j := (Finset.mem_filter.mp hi).2
      by_cases hir : i.1 < r
      · simp only [f, hir, ↓reduceDIte, Fin.ext_iff] at hfi
        exact hne (Fin.ext hfi)
      · simp only [f, hir, ↓reduceDIte, Fin.ext_iff] at hfi
        omega
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hj]⟩)
  have hsum_eq : ∑ j ∈ S_r, (p'.weights j : ℝ) = ∑ i ∈ S_n, (p.weights i : ℝ) := by
    dsimp only [S_r, S_n]
    rw [sum_filter_lt_fin (Nat.le_succ r), sum_filter_lt_fin hr.le]
    exact Finset.sum_congr rfl fun i _ ↦ by
      exact_mod_cast hp'_prefix ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2
  have hnorm_eq : loadNormIn p' S_r (k : ℝ) = loadNormIn p S_n (k : ℝ) := by
    rw [loadNormIn_def, loadNormIn_def]
    congr 1
    dsimp only [S_r, S_n]
    rw [sum_filter_lt_fin (Nat.le_succ r), sum_filter_lt_fin hr.le]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hp'_prefix ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2]
  have hunit_eq : loadNormInToUnitInterval p' S_r k (Nat.one_le_cast.mpr hk) =
      loadNormInToUnitInterval p S_n k (Nat.one_le_cast.mpr hk) := by
    ext
    simp [hnorm_eq]
  let Y : ℕ → Ω → Fin (r + 1) := fun t ω ↦ f (X t ω)
  have hindY : iIndepFun Y P := hind.comp (fun _ ↦ f) fun _ ↦ measurable_of_finite f
  have hlaw_f : HasLaw f (categoricalMeasure p') (categoricalMeasure p) :=
    ⟨(measurable_of_finite f).aemeasurable, map_categoricalMeasure f p⟩
  have hY : ∀ t, HasLaw (Y t) (categoricalMeasure p') P := fun t ↦ hlaw_f.comp (hX t)
  have hmax_eq : ∀ ω, maxLoadIn Y S_r m ω = maxLoadIn X S_n m ω := fun ω ↦ by
    have hbin : ∀ j : Fin (r + 1), (hj : j.1 < r) →
        binLoad Y m j ω = binLoad X m ⟨j.1, hj.trans hr⟩ ω := fun j hj ↦ by
      rw [binLoad_def, binLoad_def]
      congr 1
      ext t
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      simp only [Y, f]
      by_cases hxt : (X t ω).1 < r
      · simp [hxt, Fin.ext_iff]
      · simp only [hxt, ↓reduceDIte, Fin.ext_iff]
        exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    refine le_antisymm ?_ ?_
    · rw [maxLoadIn_le_iff]
      intro j hj
      have hjr : j.1 < r := (Finset.mem_filter.mp hj).2
      have hj_mem : (⟨j.1, hjr.trans hr⟩ : Fin n) ∈ S_n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr⟩
      rw [hbin j hjr]
      exact binLoad_le_maxLoadIn hj_mem m ω
    · rw [maxLoadIn_le_iff]
      intro i hi
      have hir : i.1 < r := (Finset.mem_filter.mp hi).2
      have hi_mem : (⟨i.1, Nat.lt_succ_of_lt hir⟩ : Fin (r + 1)) ∈ S_r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩
      have heq : i = ⟨i.1, hir.trans hr⟩ := Fin.ext rfl
      rw [heq, ← hbin ⟨i.1, Nat.lt_succ_of_lt hir⟩ hir]
      exact binLoad_le_maxLoadIn hi_mem m ω
  have hp' : ∑ j ∈ S_r, (p'.weights j : ℝ) < 1 := hsum_eq ▸ hp
  refine ⟨?_, measureReal_maxLoadIn_ge_le hind hX S_n m hk⟩
  have hlow := measureReal_maxLoadIn_ge_lower_of_lt_one hindY hY hp' m hk
  rw [hunit_eq] at hlow
  simpa only [hmax_eq] using hlow

/-- Two-sided concentration bounds for the maximum load in any finite subset of bins `S : Finset ι`
under i.i.d. categorical throws: for `1 ≤ k`,
`Bin(m, ‖(p)_S‖_k).real {j | k ≤ j} ≤ P.real {ω | k ≤ maxLoadIn X S m ω} ≤
m.choose k * ‖(p)_S‖_k ^ k`. -/
theorem restricted_bins_maxLoadIn_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    (S : Finset ι) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, loadNormInToUnitInterval p S k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      P.real {ω | k ≤ maxLoadIn X S m ω} ∧
    P.real {ω | k ≤ maxLoadIn X S m ω} ≤ (m.choose k : ℝ) * loadNormIn p S k ^ k := by
  refine ⟨?_, measureReal_maxLoadIn_ge_le hind hX S m hk⟩
  classical
  by_cases hp : ∑ i ∈ S, (p.weights i : ℝ) < 1
  · exact measureReal_maxLoadIn_ge_lower_of_lt_one hind hX hp m hk
  · have htot : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
    have hle : ∑ i ∈ S, (p.weights i : ℝ) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun i _ _ ↦ (p.weights i).coe_nonneg).trans_eq htot
    have heq1 : ∑ i ∈ S, (p.weights i : ℝ) = 1 := le_antisymm hle (not_lt.mp hp)
    have hzero_out : ∀ i ∉ S, p.weights i = 0 := by
      intro i hiS
      by_contra hne
      have hpos : (0 : ℝ) < p.weights i := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)
      have hins : ∑ j ∈ insert i S, (p.weights j : ℝ) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ ↦ (p.weights j).coe_nonneg).trans_eq htot
      rw [Finset.sum_insert hiS, heq1] at hins
      linarith
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hnorm_eq : loadNormIn p S (k : ℝ) = loadNorm p (k : ℝ) := by
      rw [loadNorm_def, loadNormIn_def, loadNormIn_def]
      congr 1
      exact Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by
        rw [hzero_out i hiS, NNReal.coe_zero, Real.zero_rpow hk_pos.ne']
    have hunit_eq : loadNormInToUnitInterval p S k (Nat.one_le_cast.mpr hk) =
        loadNormToUnitInterval p k (Nat.one_le_cast.mpr hk) := by
      ext
      simp [hnorm_eq]
    have hprob_eq : P.real {ω | k ≤ maxLoadIn X S m ω} = P.real {ω | k ≤ maxLoad X m ω} := by
      have hmax_def : {ω | k ≤ maxLoad X m ω} = {ω | k ≤ maxLoadIn X Finset.univ m ω} := by
        ext ω; simp [maxLoad_def]
      rw [hmax_def, measureReal_maxLoadIn_ge_eq_sum p hind hX S m hk,
        measureReal_maxLoadIn_ge_eq_sum p hind hX Finset.univ m hk]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxS : ∀ a : Fin m, x a ∈ S
      · have hiff : (∃ i ∈ S, k ≤ (Finset.univ.filter fun a : Fin m ↦ x a = i).card) ↔
            ∃ i ∈ (Finset.univ : Finset ι),
              k ≤ (Finset.univ.filter fun a : Fin m ↦ x a = i).card := by
          refine ⟨fun ⟨i, _, hik⟩ ↦ ⟨i, Finset.mem_univ i, hik⟩, fun ⟨i, _, hik⟩ ↦ ?_⟩
          have hne : (Finset.univ.filter fun a : Fin m ↦ x a = i).Nonempty :=
            Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos 0) (hk.trans hik))
          obtain ⟨a₀, ha₀⟩ := hne
          have hxa₀ : x a₀ = i := (Finset.mem_filter.mp ha₀).2
          exact ⟨i, hxa₀ ▸ hxS a₀, hik⟩
        simp_rw [hiff]
      · push Not at hxS
        obtain ⟨a₀, ha₀⟩ := hxS
        have hprod0 : (∏ a : Fin m, (p.weights (x a) : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [hzero_out (x a₀) ha₀])
        rw [hprod0]
        simp
    rw [hunit_eq, hprob_eq]
    exact prop_lower_bound hind hX m hk

/-- Specialization of `restricted_bins_maxLoadIn_bounds` to the canonical infinite product measure
`canonicalBallsMeasure p`. -/
theorem restricted_bins_maxLoadIn_bounds_canonicalBallsMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, loadNormInToUnitInterval p S k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      (canonicalBallsMeasure p).real {ω : ℕ → ι | k ≤ maxLoadIn (fun j x ↦ x j) S m ω} ∧
    (canonicalBallsMeasure p).real {ω : ℕ → ι | k ≤ maxLoadIn (fun j x ↦ x j) S m ω} ≤
      (m.choose k : ℝ) * loadNormIn p S k ^ k :=
  restricted_bins_maxLoadIn_bounds (iIndepFun_eval_canonicalBallsMeasure p)
    (hasLaw_eval_canonicalBallsMeasure p) S m hk

end RestrictedBins

/-! ### Paragraph (2): Countably infinite bins and arbitrary subsets -/

section CountableBins

private instance instMeasurableSingletonClassOption {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] : MeasurableSingletonClass (Option X) where
  measurableSet_singleton o := by
    cases o with
    | none => exact Option.measurableSet_none
    | some x =>
      have himg : ({some x} : Set (Option X)) = some '' ({x} : Set X) := by simp
      rw [himg]
      exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)

private lemma ennreal_tsum_subtype_add_compl {ι : Type*} (f : ι → ℝ≥0∞) (s : Set ι) :
    (∑' x : s, f x.1) + (∑' x : (sᶜ : Set ι), f x.1) = ∑' x, f x := by
  rw [tsum_subtype s f, tsum_subtype (sᶜ : Set ι) f, ← tsum_add]
  exact tsum_congr fun x ↦ congrFun (s.indicator_self_add_compl f) x

/-- Collapse a probability mass function `p : PMF ι` onto `Option F` for a finite subset
`F : Finset ι`, assigning weight `(p i.1).toNNReal` to `some i` and the remaining tail mass
`(∑' x : (F : Set ι)ᶜ, p x.1).toNNReal` to `none`. -/
def collapsePMFToStdSimplex {ι : Type*} (p : PMF ι) (F : Finset ι) :
    Convexity.StdSimplex ℝ≥0 (Option F) where
  weights := Finsupp.equivFunOnFinite.symm fun o ↦
    match o with
    | some i => (p i.1).toNNReal
    | none => (∑' x : ((F : Set ι)ᶜ : Set ι), p x.1).toNNReal
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_option]
    have hsplit : (∑' x : (F : Set ι), p x.1) + (∑' x : ((F : Set ι)ᶜ : Set ι), p x.1) = 1 := by
      rw [ennreal_tsum_subtype_add_compl (fun x ↦ p x) (F : Set ι), p.tsum_coe]
    have hF : ∑' x : (F : Set ι), p x.1 = ∑ i : F, p i.1 := tsum_fintype _
    rw [hF] at hsplit
    have hcompl_ne : (∑' x : ((F : Set ι)ᶜ : Set ι), p x.1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hsplit)
    apply ENNReal.coe_injective
    push_cast
    rw [ENNReal.coe_toNNReal hcompl_ne]
    have hcoe_sum : (∑ x : F, ((p x.1).toNNReal : ℝ≥0∞)) = ∑ x : F, p x.1 :=
      Finset.sum_congr rfl fun x _ ↦ ENNReal.coe_toNNReal (p.apply_ne_top x.1)
    rw [hcoe_sum, add_comm, hsplit]

/-- Unfolding formula for `collapsePMFToStdSimplex` weights. -/
theorem collapsePMFToStdSimplex_weights_def {ι : Type*} (p : PMF ι) (F : Finset ι) (o : Option F) :
    (collapsePMFToStdSimplex p F).weights o =
      match o with
      | some i => (p i.1).toNNReal
      | none => (∑' x : ((F : Set ι)ᶜ : Set ι), p x.1).toNNReal := by
  simp [collapsePMFToStdSimplex]

/-- Weight of `some i` under `collapsePMFToStdSimplex p F`. -/
@[simp, grind =]
theorem collapsePMFToStdSimplex_weights_some {ι : Type*} (p : PMF ι) (F : Finset ι) (i : F) :
    (collapsePMFToStdSimplex p F).weights (some i) = (p i.1).toNNReal := by
  simp [collapsePMFToStdSimplex]

/-- Weight of `none` under `collapsePMFToStdSimplex p F`. -/
@[simp, grind =]
theorem collapsePMFToStdSimplex_weights_none {ι : Type*} (p : PMF ι) (F : Finset ι) :
    (collapsePMFToStdSimplex p F).weights none =
      (∑' x : ((F : Set ι)ᶜ : Set ι), p x.1).toNNReal := by
  simp [collapsePMFToStdSimplex]

/-- Real weight of `some i` under `collapsePMFToStdSimplex p F`. -/
theorem coe_collapsePMFToStdSimplex_weights_some {ι : Type*} (p : PMF ι) (F : Finset ι) (i : F) :
    ((collapsePMFToStdSimplex p F).weights (some i) : ℝ) = (p i.1).toReal := by
  rw [collapsePMFToStdSimplex_weights_some]
  rfl

/-- Real weight of `none` under `collapsePMFToStdSimplex p F`. -/
theorem coe_collapsePMFToStdSimplex_weights_none {ι : Type*} (p : PMF ι) (F : Finset ι) :
    ((collapsePMFToStdSimplex p F).weights none : ℝ) =
      (∑' x : ((F : Set ι)ᶜ : Set ι), p x.1).toReal := by
  rw [collapsePMFToStdSimplex_weights_none]
  rfl

/-- On `Finset.univ.map ⟨some, Option.some_injective F⟩`, `loadNormIn (collapsePMFToStdSimplex p F)`
coincides with `pmfLoadNorm p (F : Set ι)`. -/
theorem loadNormIn_collapsePMFToStdSimplex_some {ι : Type*} (p : PMF ι) (F : Finset ι) (k : ℝ) :
    loadNormIn (collapsePMFToStdSimplex p F)
        (Finset.univ.map ⟨some, Option.some_injective F⟩) k =
      pmfLoadNorm p (F : Set ι) k := by
  rw [loadNormIn_def, pmfLoadNorm_coe_finset, Finset.sum_map]
  congr 1
  simp_rw [Function.Embedding.coeFn_mk, coe_collapsePMFToStdSimplex_weights_some]
  exact Finset.sum_coe_sort F (fun i ↦ ((p i).toReal) ^ k)

private def collapseOptionFun {ι : Type*} (F : Finset ι) (x : ι) : Option F :=
  by classical exact if h : x ∈ F then some ⟨x, h⟩ else none

private lemma measurable_collapseOptionFun {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (F : Finset ι) :
    Measurable (collapseOptionFun F) := by
  refine measurable_to_countable' fun o ↦ ?_
  cases o with
  | none =>
    have hpre : collapseOptionFun F ⁻¹' ({none} : Set (Option F)) = (F : Set ι)ᶜ := by
      ext x
      classical
      simp [collapseOptionFun]
    rw [hpre]
    exact F.finite_toSet.measurableSet.compl
  | some i =>
    have hpre : collapseOptionFun F ⁻¹' ({some i} : Set (Option F)) = ({i.1} : Set ι) := by
      ext x
      classical
      simp only [Set.mem_preimage, Set.mem_singleton_iff, collapseOptionFun]
      by_cases hx : x ∈ F
      · simp [hx, Subtype.ext_iff]
      · simp only [hx, ↓reduceDIte, reduceCtorEq, false_iff]
        exact fun h ↦ hx (h ▸ i.2)
    rw [hpre]
    exact measurableSet_singleton i.1

private lemma map_toMeasure_collapseOptionFun {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : PMF ι) (F : Finset ι) :
    p.toMeasure.map (collapseOptionFun F) =
      categoricalMeasure (collapsePMFToStdSimplex p F) := by
  refine Measure.ext_of_singleton fun o ↦ ?_
  rw [Measure.map_apply (measurable_collapseOptionFun F) (measurableSet_singleton o),
    categoricalMeasure_singleton]
  cases o with
  | none =>
    have hpre : collapseOptionFun F ⁻¹' ({none} : Set (Option F)) = (F : Set ι)ᶜ := by
      ext x
      classical
      simp [collapseOptionFun]
    have hsplit : (∑' x : (F : Set ι), p x.1) + (∑' x : ((F : Set ι)ᶜ : Set ι), p x.1) = 1 := by
      rw [ennreal_tsum_subtype_add_compl (fun x ↦ p x) (F : Set ι), p.tsum_coe]
    have hcompl_ne : (∑' x : ((F : Set ι)ᶜ : Set ι), p x.1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hsplit)
    rw [hpre, p.toMeasure_apply_eq_tsum, ← tsum_subtype ((F : Set ι)ᶜ) p,
      collapsePMFToStdSimplex_weights_none, ENNReal.coe_toNNReal hcompl_ne]
  | some i =>
    have hpre : collapseOptionFun F ⁻¹' ({some i} : Set (Option F)) = ({i.1} : Set ι) := by
      ext x
      classical
      simp only [Set.mem_preimage, Set.mem_singleton_iff, collapseOptionFun]
      by_cases hx : x ∈ F
      · simp [hx, Subtype.ext_iff]
      · simp only [hx, ↓reduceDIte, reduceCtorEq, false_iff]
        exact fun h ↦ hx (h ▸ i.2)
    rw [hpre, p.toMeasure_apply_singleton i.1 (measurableSet_singleton i.1),
      collapsePMFToStdSimplex_weights_some, ENNReal.coe_toNNReal (p.apply_ne_top i.1)]

private lemma pmf_finset_maxLoadSet_bounds {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : PMF ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) p.toMeasure P)
    (F : Finset ι) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, pmfLoadNormToUnitInterval p (F : Set ι) k (Nat.one_le_cast.mpr hk)).real
        {j : ℕ | k ≤ j} ≤
      P.real {ω | k ≤ maxLoadSet X (F : Set ι) m ω} ∧
    P.real {ω | k ≤ maxLoadSet X (F : Set ι) m ω} ≤
      (m.choose k : ℝ) * pmfLoadNorm p (F : Set ι) k ^ k := by
  let Y : ℕ → Ω → Option F := fun j ω ↦ collapseOptionFun F (X j ω)
  have hmeas_g : Measurable (collapseOptionFun F) := measurable_collapseOptionFun F
  have hindY : iIndepFun Y P := hind.comp (fun _ ↦ collapseOptionFun F) fun _ ↦ hmeas_g
  have hlaw_g : HasLaw (collapseOptionFun F)
      (categoricalMeasure (collapsePMFToStdSimplex p F)) p.toMeasure :=
    ⟨hmeas_g.aemeasurable, map_toMeasure_collapseOptionFun p F⟩
  have hY : ∀ j, HasLaw (Y j) (categoricalMeasure (collapsePMFToStdSimplex p F)) P := fun j ↦
    hlaw_g.comp (hX j)
  let S_opt : Finset (Option F) := Finset.univ.map ⟨some, Option.some_injective F⟩
  have hbounds := restricted_bins_maxLoadIn_bounds hindY hY S_opt m hk
  have hnorm : loadNormIn (collapsePMFToStdSimplex p F) S_opt (k : ℝ) =
      pmfLoadNorm p (F : Set ι) (k : ℝ) :=
    loadNormIn_collapsePMFToStdSimplex_some p F (k : ℝ)
  have hunit : loadNormInToUnitInterval (collapsePMFToStdSimplex p F) S_opt k
      (Nat.one_le_cast.mpr hk) =
      pmfLoadNormToUnitInterval p (F : Set ι) k (Nat.one_le_cast.mpr hk) := by
    ext
    simp [hnorm]
  have hmax_eq : ∀ ω, maxLoadIn Y S_opt m ω = maxLoadSet X (F : Set ι) m ω := fun ω ↦ by
    rw [maxLoadSet_coe_finset]
    classical
    have hbin : ∀ i : F, binLoad Y m (some i) ω = binLoad X m i.1 ω := fun i ↦ by
      rw [binLoad_def, binLoad_def]
      congr 1
      ext j
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      simp only [Y, collapseOptionFun]
      by_cases hxj : X j ω ∈ F
      · simp [hxj, Subtype.ext_iff]
      · simp only [hxj, ↓reduceDIte, reduceCtorEq, false_iff]
        exact fun h ↦ hxj (h ▸ i.2)
    refine le_antisymm ?_ ?_
    · rw [maxLoadIn_le_iff]
      intro o ho
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ho
      rw [Function.Embedding.coeFn_mk, hbin i]
      exact binLoad_le_maxLoadIn i.2 m ω
    · rw [maxLoadIn_le_iff]
      intro i hi
      have hmem : some (⟨i, hi⟩ : F) ∈ S_opt :=
        Finset.mem_map_of_mem ⟨some, Option.some_injective F⟩ (Finset.mem_univ (⟨i, hi⟩ : F))
      rw [← hbin ⟨i, hi⟩]
      exact binLoad_le_maxLoadIn hmem m ω
  rw [hunit, hnorm] at hbounds
  simpa only [hmax_eq] using hbounds

private lemma exists_monotone_finset_exhaustion {ι : Type*} [Countable ι] (S : Set ι) :
    ∃ F : ℕ → Finset ι, Monotone F ∧ (∀ r, (F r : Set ι) ⊆ S) ∧ S ⊆ ⋃ r, (F r : Set ι) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ ↦ ∅, monotone_const, fun _ ↦ by simp, by simp⟩
  · have : Nonempty S := hS.to_subtype
    obtain ⟨g, hg⟩ := exists_surjective_nat S
    refine ⟨fun r ↦ (Finset.range r).image (fun n ↦ (g n).1), ?_, ?_, ?_⟩
    · intro r₁ r₂ hr
      exact Finset.image_subset_image (Finset.range_mono hr)
    · intro r x hx
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (g n).2
    · intro x hx
      obtain ⟨n, hn⟩ := hg ⟨x, hx⟩
      refine Set.mem_iUnion.mpr ⟨n + 1, Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)⟩
      exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), congrArg Subtype.val hn⟩

private lemma tendsto_bounds_along_exhaustion {ι : Type*} [MeasurableSpace ι]
    (p : PMF ι) (S : Set ι) (m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {F : ℕ → Finset ι} (hmono : Monotone F) (hsub : ∀ r, (F r : Set ι) ⊆ S)
    (hcover : S ⊆ ⋃ r, (F r : Set ι))
    (hstage : ∀ r,
      Bin(m, pmfLoadNormToUnitInterval p (F r : Set ι) k (Nat.one_le_cast.mpr hk)).real
          {j : ℕ | k ≤ j} ≤
        (canonicalPMFMeasure p).real
          {ω : ℕ → ι | k ≤ maxLoadSet (fun j x ↦ x j) (F r : Set ι) m ω} ∧
      (canonicalPMFMeasure p).real
          {ω : ℕ → ι | k ≤ maxLoadSet (fun j x ↦ x j) (F r : Set ι) m ω} ≤
        (m.choose k : ℝ) * pmfLoadNorm p (F r : Set ι) k ^ k) :
    Bin(m, pmfLoadNormToUnitInterval p S k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      (canonicalPMFMeasure p).real {ω : ℕ → ι | k ≤ maxLoadSet (fun j x ↦ x j) S m ω} ∧
    (canonicalPMFMeasure p).real {ω : ℕ → ι | k ≤ maxLoadSet (fun j x ↦ x j) S m ω} ≤
      (m.choose k : ℝ) * pmfLoadNorm p S k ^ k := by
  have hk_one : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hnorm_lim := tendsto_pmfLoadNorm_exhaustion p S hk_one hmono hsub hcover
  let X₀ : ℕ → (ℕ → ι) → ι := fun j x ↦ x j
  let A : ℕ → Set (ℕ → ι) := fun r ↦ {ω | k ≤ maxLoadSet X₀ (F r : Set ι) m ω}
  have hA_mono : Monotone A := fun r₁ r₂ hr ω hω ↦
    hω.trans (maxLoadSet_mono_set X₀ (Finset.coe_subset.mpr (hmono hr)) m ω)
  have hA_union : (⋃ r, A r) = {ω : ℕ → ι | k ≤ maxLoadSet X₀ S m ω} := by
    ext ω
    simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq]
    rw [le_maxLoadSet_iff X₀ S hk m ω]
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨i, hiF, hik⟩ := (le_maxLoadSet_iff X₀ (F r : Set ι) hk m ω).mp hr
      exact ⟨i, hsub r hiF, hik⟩
    · rintro ⟨i, hiS, hik⟩
      obtain ⟨r, hiF⟩ := Set.mem_iUnion.mp (hcover hiS)
      exact ⟨r, (le_maxLoadSet_iff X₀ (F r : Set ι) hk m ω).mpr ⟨i, hiF, hik⟩⟩
  have hmeas_tendsto : Tendsto (fun r ↦ (canonicalPMFMeasure p) (A r)) atTop
      (𝓝 ((canonicalPMFMeasure p) {ω : ℕ → ι | k ≤ maxLoadSet X₀ S m ω})) := by
    rw [← hA_union]
    exact tendsto_measure_iUnion_atTop hA_mono
  have hprob_lim : Tendsto (fun r ↦ (canonicalPMFMeasure p).real (A r)) atTop
      (𝓝 ((canonicalPMFMeasure p).real {ω : ℕ → ι | k ≤ maxLoadSet X₀ S m ω})) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeas_tendsto
  let polyBin : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.Icc k m, (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j)
  have hpoly_cont : Continuous polyBin := by fun_prop
  have hlhs_lim : Tendsto
      (fun r ↦ Bin(m, pmfLoadNormToUnitInterval p (F r : Set ι) k hk_one).real {j : ℕ | k ≤ j})
      atTop (𝓝 (Bin(m, pmfLoadNormToUnitInterval p S k hk_one).real {j : ℕ | k ≤ j})) := by
    simp_rw [binomial_real_Ici_eq_sum, coe_pmfLoadNormToUnitInterval]
    exact (hpoly_cont.tendsto _).comp hnorm_lim
  have hrhs_cont : Continuous (fun x : ℝ ↦ (m.choose k : ℝ) * x ^ k) := by fun_prop
  have hrhs_lim : Tendsto (fun r ↦ (m.choose k : ℝ) * pmfLoadNorm p (F r : Set ι) k ^ k) atTop
      (𝓝 ((m.choose k : ℝ) * pmfLoadNorm p S k ^ k)) :=
    (hrhs_cont.tendsto _).comp hnorm_lim
  exact ⟨le_of_tendsto_of_tendsto hlhs_lim hprob_lim (Eventually.of_forall fun r ↦ (hstage r).1),
    le_of_tendsto_of_tendsto hprob_lim hrhs_lim (Eventually.of_forall fun r ↦ (hstage r).2)⟩

/-- Two-sided concentration bounds for `maxLoadSet` on the canonical infinite product space
`canonicalPMFMeasure p` over any countable bin type `ι` and subset `S : Set ι`. -/
theorem pmf_maxLoadSet_bounds_canonicalPMFMeasure {ι : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : PMF ι) (S : Set ι) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, pmfLoadNormToUnitInterval p S k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      (canonicalPMFMeasure p).real {ω : ℕ → ι | k ≤ maxLoadSet (fun j x ↦ x j) S m ω} ∧
    (canonicalPMFMeasure p).real {ω : ℕ → ι | k ≤ maxLoadSet (fun j x ↦ x j) S m ω} ≤
      (m.choose k : ℝ) * pmfLoadNorm p S k ^ k := by
  obtain ⟨F, hmono, hsub, hcover⟩ := exists_monotone_finset_exhaustion S
  exact tendsto_bounds_along_exhaustion p S m hk hmono hsub hcover fun r ↦
    pmf_finset_maxLoadSet_bounds (iIndepFun_eval_canonicalPMFMeasure p)
      (hasLaw_eval_canonicalPMFMeasure p) (F r) m hk

/-- Combined two-sided concentration bounds for the maximum load in any subset `S : Set ι` of a
countable bin space `ι` under i.i.d. `PMF` throws: for `1 ≤ k`,
`Bin(m, ‖(p)_S‖_k).real {j | k ≤ j} ≤ P.real {ω | k ≤ maxLoadSet X S m ω} ≤
m.choose k * ‖(p)_S‖_k ^ k`. -/
theorem pmf_maxLoadSet_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : PMF ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) p.toMeasure P)
    (S : Set ι) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, pmfLoadNormToUnitInterval p S k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      P.real {ω | k ≤ maxLoadSet X S m ω} ∧
    P.real {ω | k ≤ maxLoadSet X S m ω} ≤ (m.choose k : ℝ) * pmfLoadNorm p S k ^ k := by
  rw [measureReal_maxLoadSet_eq_of_hasLaw hind hX
    (iIndepFun_eval_canonicalPMFMeasure p) (hasLaw_eval_canonicalPMFMeasure p) S m k]
  exact pmf_maxLoadSet_bounds_canonicalPMFMeasure p S m hk

/-- Countably infinite-support specialization on `ℕ`: for any `p : PMF ℕ` with infinite support
and `1 ≤ k`, throwing `m` independent balls according to `p` satisfies
`Bin(m, ‖p‖_k).real {j | k ≤ j} ≤ P.real {ω | k ≤ maxLoadSet X Set.univ m ω} ≤
m.choose k * ‖p‖_k ^ k`. -/
theorem pmf_maxLoad_univ_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : PMF ℕ} (hp : p.support.Infinite)
    {X : ℕ → Ω → ℕ} (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) p.toMeasure P) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Bin(m, pmfLoadNormToUnitInterval p Set.univ k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      P.real {ω | k ≤ maxLoadSet X Set.univ m ω} ∧
    P.real {ω | k ≤ maxLoadSet X Set.univ m ω} ≤
      (m.choose k : ℝ) * pmfLoadNorm p Set.univ k ^ k := by
  rw [measureReal_maxLoadSet_eq_of_hasLaw hind hX
    (iIndepFun_eval_canonicalPMFMeasure p) (hasLaw_eval_canonicalPMFMeasure p) Set.univ m k]
  refine tendsto_bounds_along_exhaustion p Set.univ m hk Finset.range_mono
    (fun _ ↦ Set.subset_univ _)
    (fun i _ ↦ Set.mem_iUnion.mpr ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_self i))⟩)
    fun r ↦ ?_
  let e_opt : Option (Finset.range r) ≃ Fin (r + 1) :=
    { toFun := fun o ↦ match o with
        | some i => ⟨i.1, Nat.lt_succ_of_lt (Finset.mem_range.mp i.2)⟩
        | none => ⟨r, Nat.lt_succ_self r⟩
      invFun := fun j ↦ if hj : j.1 < r then some ⟨j.1, Finset.mem_range.mpr hj⟩ else none
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some i => simp [Finset.mem_range.mp i.2]
      right_inv := fun j ↦ by
        by_cases hj : j.1 < r
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega) }
  let q_r : Convexity.StdSimplex ℝ≥0 (Fin (r + 1)) :=
    (collapsePMFToStdSimplex p (Finset.range r)).map e_opt
  let f : ℕ → Fin (r + 1) := fun i ↦ e_opt (collapseOptionFun (Finset.range r) i)
  have hf_meas : Measurable f :=
    (measurable_of_finite e_opt).comp (measurable_collapseOptionFun (Finset.range r))
  have hmap_q : p.toMeasure.map f = categoricalMeasure q_r := by
    change p.toMeasure.map (e_opt ∘ collapseOptionFun (Finset.range r)) = _
    rw [← Measure.map_map (measurable_of_finite e_opt)
      (measurable_collapseOptionFun (Finset.range r)),
      map_toMeasure_collapseOptionFun, map_categoricalMeasure]
  have hqr_prefix : ∀ j : Fin (r + 1), (hj : j.1 < r) →
      (q_r.weights j : ℝ) = (p j.1).toReal := fun j hj ↦ by
    have hej : j = e_opt (some ⟨j.1, Finset.mem_range.mpr hj⟩) := Fin.ext rfl
    have hw : q_r.weights (e_opt (some ⟨j.1, Finset.mem_range.mpr hj⟩)) =
        (collapsePMFToStdSimplex p (Finset.range r)).weights
          (some ⟨j.1, Finset.mem_range.mpr hj⟩) := by
      simp [q_r, StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply]
    conv_lhs => rw [hej]
    rw [hw, coe_collapsePMFToStdSimplex_weights_some]
  have hnot_sub : ¬ p.support ⊆ ((Finset.range r : Finset ℕ) : Set ℕ) := fun hsub ↦
    hp ((Finset.range r).finite_toSet.subset hsub)
  obtain ⟨i₀, hi₀_supp, hi₀_not⟩ := Set.not_subset.mp hnot_sub
  have hp_lt_one : ∑ j : Fin (r + 1) with j.1 < r, (q_r.weights j : ℝ) < 1 := by
    have hsum_qr : ∑ j : Fin (r + 1) with j.1 < r, (q_r.weights j : ℝ) =
        ∑ i ∈ Finset.range r, (p i).toReal := by
      rw [sum_filter_lt_fin (Nat.le_succ r), Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ hqr_prefix ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2
    have hi₀_pos : 0 < (p i₀).toReal :=
      ENNReal.toReal_pos ((p.mem_support_iff i₀).mp hi₀_supp) (p.apply_ne_top i₀)
    have hi₀_nmem : i₀ ∉ Finset.range r := Finset.mem_coe.not.mp hi₀_not
    have hins_le : ∑ i ∈ insert i₀ (Finset.range r), (p i).toReal ≤ 1 := by
      rw [← ENNReal.toReal_sum fun i _ ↦ p.apply_ne_top i]
      have hle1 : ∑ i ∈ insert i₀ (Finset.range r), p i ≤ 1 :=
        (sum_le_tsum (insert i₀ (Finset.range r))).trans_eq p.tsum_coe
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans_eq ENNReal.toReal_one
    rw [Finset.sum_insert hi₀_nmem] at hins_le
    rw [hsum_qr]
    linarith
  let Y : ℕ → (ℕ → ℕ) → Fin (r + 1) := fun t ω ↦ f (ω t)
  have hindY : iIndepFun Y (canonicalPMFMeasure p) :=
    (iIndepFun_eval_canonicalPMFMeasure p).comp (fun _ ↦ f) fun _ ↦ hf_meas
  have hlaw_f : HasLaw f (categoricalMeasure q_r) p.toMeasure :=
    ⟨hf_meas.aemeasurable, hmap_q⟩
  have hY : ∀ t, HasLaw (Y t) (categoricalMeasure q_r) (canonicalPMFMeasure p) := fun t ↦
    hlaw_f.comp (hasLaw_eval_canonicalPMFMeasure p t)
  have hpref := restricted_bins_prefix_bounds (Nat.lt_succ_self r) hp_lt_one hindY hY m hk
  let S_r : Finset (Fin (r + 1)) := Finset.univ.filter fun j : Fin (r + 1) ↦ j.1 < r
  have hnorm_eq : loadNormIn q_r S_r (k : ℝ) = pmfLoadNorm p (Finset.range r : Set ℕ) (k : ℝ) := by
    rw [loadNormIn_def, pmfLoadNorm_coe_finset]
    congr 1
    dsimp only [S_r]
    rw [sum_filter_lt_fin (Nat.le_succ r), Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hqr_prefix ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2]
  have hunit_eq : loadNormInToUnitInterval q_r S_r k (Nat.one_le_cast.mpr hk) =
      pmfLoadNormToUnitInterval p (Finset.range r : Set ℕ) k (Nat.one_le_cast.mpr hk) := by
    ext
    simp [hnorm_eq]
  have hmax_eq : ∀ ω : ℕ → ℕ,
      maxLoadIn Y S_r m ω = maxLoadSet (fun t x ↦ x t) (Finset.range r : Set ℕ) m ω := fun ω ↦ by
    rw [maxLoadSet_coe_finset]
    have hbin : ∀ j : Fin (r + 1), j.1 < r →
        binLoad Y m j ω = binLoad (fun t (x : ℕ → ℕ) ↦ x t) m j.1 ω := fun j hj ↦ by
      rw [binLoad_def, binLoad_def]
      congr 1
      ext t
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      have hej : j = e_opt (some ⟨j.1, Finset.mem_range.mpr hj⟩) := Fin.ext rfl
      conv_lhs => rw [hej]
      simp only [Y, f, e_opt.apply_eq_iff_eq, collapseOptionFun]
      classical
      by_cases hω : ω t ∈ Finset.range r
      · simp [hω, Subtype.ext_iff]
      · simp only [hω, ↓reduceDIte, reduceCtorEq, false_iff]
        exact fun h ↦ hω (h ▸ Finset.mem_range.mpr hj)
    refine le_antisymm ?_ ?_
    · rw [maxLoadIn_le_iff]
      intro j hj
      have hjr : j.1 < r := (Finset.mem_filter.mp hj).2
      rw [hbin j hjr]
      exact binLoad_le_maxLoadIn (Finset.mem_range.mpr hjr) m ω
    · rw [maxLoadIn_le_iff]
      intro i hi
      have hir : i < r := Finset.mem_range.mp hi
      have hi_mem : (⟨i, Nat.lt_succ_of_lt hir⟩ : Fin (r + 1)) ∈ S_r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩
      rw [← hbin ⟨i, Nat.lt_succ_of_lt hir⟩ hir]
      exact binLoad_le_maxLoadIn hi_mem m ω
  change Bin(m, loadNormInToUnitInterval q_r S_r k (Nat.one_le_cast.mpr hk)).real {j : ℕ | k ≤ j} ≤
      (canonicalPMFMeasure p).real {ω | k ≤ maxLoadIn Y S_r m ω} ∧
    (canonicalPMFMeasure p).real {ω | k ≤ maxLoadIn Y S_r m ω} ≤
      (m.choose k : ℝ) * loadNormIn q_r S_r k ^ k at hpref
  rw [hunit_eq, hnorm_eq] at hpref
  simpa only [hmax_eq] using hpref

end CountableBins

/-! ### Non-vacuity witness -/

section Witnesses

private lemma binomial_tail_pos_of_pos {m k : ℕ} (hkm : k ≤ m)
    {α : unitInterval} (hα : 0 < (α : ℝ)) :
    0 < Bin(m, α).real {j : ℕ | k ≤ j} := by
  have hsub : ({m} : Set ℕ) ⊆ {j : ℕ | k ≤ j} := fun j hj ↦ by
    rw [Set.mem_singleton_iff.mp hj]
    exact hkm
  have hpos_m : 0 < Bin(m, α).real {m} := by
    rw [binomial_real_self]
    exact pow_pos hα m
  exact hpos_m.trans_le (measureReal_mono hsub)

/-- Intended-domain witness on geometric `PMF ℕ` (`p i = (1 / 2) ^ (i + 1)`, `p.support.Infinite`),
verifying both the restricted subset `S = {0, 1, 2}` (`∑_{i ∈ S} p_i = 7 / 8 < 1`) at `m = 3,
k = 2` with strict bounds `0 < Bin(...) ≤ P.real {...} ≤ C(3, 2) * pmfLoadNorm p S 2 ^ 2 =
63 / 64 < 1`, and the full countable bin space `S = Set.univ` at `m = 3, k = 2` (with
`0 < Bin(...) ≤ P.real {...} < 1`) and `m = 4, k = 3` (with
`0 < Bin(...) ≤ P.real {...} ≤ C(4, 3) * pmfLoadNorm p Set.univ 3 ^ 3 = 4 / 7 < 1`). -/
theorem exists_pmf_infinite_support_bounds_witness :
    ∃ p : PMF ℕ,
      (∀ i : ℕ, p i = (1 / 2 : ℝ≥0∞) ^ (i + 1)) ∧
      p.support.Infinite ∧
      let P := canonicalPMFMeasure p
      let S : Set ℕ := ({0, 1, 2} : Finset ℕ)
      (∑ i ∈ ({0, 1, 2} : Finset ℕ), (p i).toReal = 7 / 8) ∧
      0 < Bin(3, pmfLoadNormToUnitInterval p S 2 one_le_two).real {j : ℕ | 2 ≤ j} ∧
      Bin(3, pmfLoadNormToUnitInterval p S 2 one_le_two).real {j : ℕ | 2 ≤ j} ≤
        P.real {ω : ℕ → ℕ | 2 ≤ maxLoadSet (fun j x ↦ x j) S 3 ω} ∧
      P.real {ω : ℕ → ℕ | 2 ≤ maxLoadSet (fun j x ↦ x j) S 3 ω} ≤
        ((3 : ℕ).choose 2 : ℝ) * pmfLoadNorm p S 2 ^ 2 ∧
      ((3 : ℕ).choose 2 : ℝ) * pmfLoadNorm p S 2 ^ 2 < 1 ∧
      0 < Bin(3, pmfLoadNormToUnitInterval p Set.univ 2 one_le_two).real {j : ℕ | 2 ≤ j} ∧
      Bin(3, pmfLoadNormToUnitInterval p Set.univ 2 one_le_two).real {j : ℕ | 2 ≤ j} ≤
        P.real {ω : ℕ → ℕ | 2 ≤ maxLoadSet (fun j x ↦ x j) Set.univ 3 ω} ∧
      P.real {ω : ℕ → ℕ | 2 ≤ maxLoadSet (fun j x ↦ x j) Set.univ 3 ω} < 1 ∧
      P.real {ω : ℕ → ℕ | 2 ≤ maxLoadSet (fun j x ↦ x j) Set.univ 3 ω} ≤
        ((3 : ℕ).choose 2 : ℝ) * pmfLoadNorm p Set.univ 2 ^ 2 ∧
      0 < Bin(4, pmfLoadNormToUnitInterval p Set.univ 3 (by norm_num)).real {j : ℕ | 3 ≤ j} ∧
      Bin(4, pmfLoadNormToUnitInterval p Set.univ 3 (by norm_num)).real {j : ℕ | 3 ≤ j} ≤
        P.real {ω : ℕ → ℕ | 3 ≤ maxLoadSet (fun j x ↦ x j) Set.univ 4 ω} ∧
      P.real {ω : ℕ → ℕ | 3 ≤ maxLoadSet (fun j x ↦ x j) Set.univ 4 ω} ≤
        ((4 : ℕ).choose 3 : ℝ) * pmfLoadNorm p Set.univ 3 ^ 3 ∧
      ((4 : ℕ).choose 3 : ℝ) * pmfLoadNorm p Set.univ 3 ^ 3 < 1 := by
  obtain ⟨p, hp_apply, hinf, hpos_univ2, _⟩ := exists_pmf_infinite_support_witness
  let F : Finset ℕ := {0, 1, 2}
  let S : Set ℕ := (F : Set ℕ)
  have hp_real : ∀ i : ℕ, (p i).toReal = (1 / 2 : ℝ) ^ (i + 1) := fun i ↦ by
    rw [hp_apply, ENNReal.toReal_pow, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hsum_F : ∑ i ∈ F, (p i).toReal = 7 / 8 := by
    change ∑ i ∈ ({0, 1, 2} : Finset ℕ), (p i).toReal = 7 / 8
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton, hp_real]
    norm_num
  have hpos_S : 0 < pmfLoadNorm p S 2 := by
    rw [pmfLoadNorm_pos_iff p S one_le_two]
    exact ⟨0, by simp [S, F], by simp [hp_apply]⟩
  have hbin_S_pos : 0 < Bin(3, pmfLoadNormToUnitInterval p S 2 one_le_two).real {j : ℕ | 2 ≤ j} :=
    binomial_tail_pos_of_pos (by decide) hpos_S
  have hb_S := pmf_maxLoadSet_bounds_canonicalPMFMeasure p S 3 (by decide : 1 ≤ 2)
  have hub_S_lt1 : ((3 : ℕ).choose 2 : ℝ) * pmfLoadNorm p S 2 ^ 2 < 1 := by
    have hpow_S : pmfLoadNorm p S 2 ^ 2 = 21 / 64 := by
      rw [← Real.rpow_two, pmfLoadNorm_rpow p S one_le_two, tsum_fintype]
      have hcoe : (∑ i : S, ((p i.1).toReal) ^ (2 : ℝ)) = ∑ i ∈ F, ((p i).toReal) ^ (2 : ℝ) :=
        Finset.sum_coe_sort F (fun i ↦ ((p i).toReal) ^ (2 : ℝ))
      rw [hcoe]
      change ∑ i ∈ ({0, 1, 2} : Finset ℕ), ((p i).toReal) ^ (2 : ℝ) = 21 / 64
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
        hp_real, Real.rpow_two]
      norm_num
    rw [hpow_S]
    norm_num
  have hbin_univ2_pos :
      0 < Bin(3, pmfLoadNormToUnitInterval p Set.univ 2 one_le_two).real {j : ℕ | 2 ≤ j} :=
    binomial_tail_pos_of_pos (by decide) hpos_univ2
  have hb_univ2 := pmf_maxLoad_univ_bounds hinf (iIndepFun_eval_canonicalPMFMeasure p)
    (hasLaw_eval_canonicalPMFMeasure p) 3 (by decide : 1 ≤ 2)
  have huniv2_lt1 :
      (canonicalPMFMeasure p).real {ω : ℕ → ℕ | 2 ≤ maxLoadSet (fun j x ↦ x j) Set.univ 3 ω} <
        1 := by
    let T_distinct : Set (ℕ → ℕ) :=
      ⋂ j ∈ ({0, 1, 2} : Finset ℕ), (fun ω : ℕ → ℕ ↦ ω j) ⁻¹' ({j} : Set ℕ)
    have hsub_compl : T_distinct ⊆
        ({ω : ℕ → ℕ | 2 ≤ maxLoadSet (fun j x ↦ x j) Set.univ 3 ω})ᶜ := by
      intro ω hω
      have h0 : ω 0 = 0 := Set.mem_singleton_iff.mp (Set.mem_iInter₂.mp hω 0 (by decide))
      have h1 : ω 1 = 1 := Set.mem_singleton_iff.mp (Set.mem_iInter₂.mp hω 1 (by decide))
      have h2 : ω 2 = 2 := Set.mem_singleton_iff.mp (Set.mem_iInter₂.mp hω 2 (by decide))
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      have hle1 : maxLoadSet (fun j x ↦ x j) Set.univ 3 ω ≤ 1 := by
        rw [maxLoadSet_le_iff]
        intro i _
        rw [binLoad_def]
        have hsub_i : ((Finset.range 3).filter fun j ↦ ω j = i) ⊆ {i} := by
          intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [Finset.mem_singleton]
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · exact h0.symm.trans hj.2
          · exact h1.symm.trans hj.2
          · exact h2.symm.trans hj.2
        exact (Finset.card_le_card hsub_i).trans_eq (Finset.card_singleton i)
      omega
    have hT_pos : 0 < (canonicalPMFMeasure p).real T_distinct := by
      rw [measureReal_def, (iIndepFun_eval_canonicalPMFMeasure p).measure_inter_preimage_eq_mul
        ({0, 1, 2} : Finset ℕ) (sets := fun j ↦ ({j} : Set ℕ))
        (fun j _ ↦ measurableSet_singleton j)]
      have hj_eq : ∀ j : ℕ, (canonicalPMFMeasure p) ((fun ω : ℕ → ℕ ↦ ω j) ⁻¹' {j}) =
          p j := fun j ↦ by
        have hpre : (fun ω : ℕ → ℕ ↦ ω j) ⁻¹' ({j} : Set ℕ) = {ω | ω j = j} := rfl
        rw [hpre, (hasLaw_eval_canonicalPMFMeasure p j).measure_eq (measurableSet_singleton j),
          Set.ofPred_eq_eq_singleton, p.toMeasure_apply_singleton j (measurableSet_singleton j)]
      simp_rw [hj_eq]
      rw [ENNReal.toReal_prod]
      simp only [Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.prod_singleton,
        hp_real]
      norm_num
    have hmeas_ev : MeasurableSet
        {ω : ℕ → ℕ | 2 ≤ maxLoadSet (fun j x ↦ x j) Set.univ 3 ω} :=
      (measurable_maxLoadSet (fun j ↦ measurable_pi_apply j) Set.univ 3) measurableSet_Ici
    have hadd := measureReal_add_measureReal_compl hmeas_ev (μ := canonicalPMFMeasure p)
    rw [probReal_univ] at hadd
    have hcompl_pos : 0 < (canonicalPMFMeasure p).real
        ({ω : ℕ → ℕ | 2 ≤ maxLoadSet (fun j x ↦ x j) Set.univ 3 ω})ᶜ :=
      hT_pos.trans_le (measureReal_mono hsub_compl)
    linarith
  have hpos_univ3 : 0 < pmfLoadNorm p Set.univ 3 := by
    rw [pmfLoadNorm_pos_iff p Set.univ (by norm_num)]
    exact ⟨0, Set.mem_univ 0, by simp [hp_apply]⟩
  have hbin_univ3_pos :
      0 < Bin(4, pmfLoadNormToUnitInterval p Set.univ 3 (by norm_num)).real {j : ℕ | 3 ≤ j} :=
    binomial_tail_pos_of_pos (by decide) hpos_univ3
  have hb_univ3 := pmf_maxLoad_univ_bounds hinf (iIndepFun_eval_canonicalPMFMeasure p)
    (hasLaw_eval_canonicalPMFMeasure p) 4 (by decide : 1 ≤ 3)
  have hub_univ3_lt1 : ((4 : ℕ).choose 3 : ℝ) * pmfLoadNorm p Set.univ 3 ^ 3 < 1 := by
    have hpow3 : pmfLoadNorm p Set.univ 3 ^ 3 = 1 / 7 := by
      have hrpow3 : pmfLoadNorm p Set.univ 3 ^ (3 : ℝ) = pmfLoadNorm p Set.univ 3 ^ (3 : ℕ) :=
        Real.rpow_natCast _ 3
      rw [← hrpow3, pmfLoadNorm_rpow p Set.univ (by norm_num),
        tsum_subtype (Set.univ : Set ℕ) (fun i ↦ ((p i).toReal) ^ (3 : ℝ))]
      simp only [Set.indicator_univ]
      have hterm : ∀ i : ℕ, ((p i).toReal) ^ (3 : ℝ) = (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ i := fun i ↦ by
        have hp3 : ((p i).toReal) ^ (3 : ℝ) = ((p i).toReal) ^ (3 : ℕ) := Real.rpow_natCast _ 3
        rw [hp3, hp_real, ← pow_mul, mul_comm (i + 1) 3, pow_mul, pow_succ']
        norm_num [mul_comm]
      simp_rw [hterm, tsum_mul_left]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hpow3]
    norm_num
  exact ⟨p, hp_apply, hinf, hsum_F, hbin_S_pos, hb_S.1, hb_S.2, hub_S_lt1,
    hbin_univ2_pos, hb_univ2.1, huniv2_lt1, hb_univ2.2,
    hbin_univ3_pos, hb_univ3.1, hb_univ3.2, hub_univ3_lt1⟩

end Witnesses

end Papers.arxiv_2205_14494
