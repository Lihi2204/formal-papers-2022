module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.ErgodicFrequencies
public import Papers.arxiv_2210_08543.FiniteFiberLowerBound
public import Papers.arxiv_2210_08543.LatticeLiftProps

/-!
# Uniqueness and Characterization of Lattice Central Measures (`arXiv:2210.08543`, Theorem 2)

Lean 4 formalization of Theorem 2 of A. M. Vershik, *One-dimensional central measures on numberings
of ordered sets* (`arXiv:2210.08543v1`, `main.tex`, Section 2,
lines 156–191, before `\end{document}`), under standard Lean axioms, deriving almost-sure
empirical frequency existence (`empiricalFreq μ`) unconditionally from centrality and tail
ergodicity (`ErgodicFrequencies.lean`) rather than taking `HasEmpiricalFreqs` as an explicit
hypothesis:

1. `eq_offsetLatticeBernoulliMeasure_of_isOffsetLatticeCentral_isTailErgodic`: telescoping lift
   identification for arbitrary `k₀`-offset lattice central tail-ergodic measures with
   order-compatible empirical frequencies `empiricalFreq μ`.
2. `existsUnique_offsetLatticeCentral_of_agreesWithOrder`: existence and uniqueness of `k₀`-offset
   lattice central tail-ergodic probability measures with `empiricalFreq μ = Λ`.
3. `eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic`,
   `eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic_of_injective`,
   `existsUnique_latticeCentral_of_agreesWithOrder`,
   `existsUnique_latticeCentral_of_pairwiseDistinct`,
   `latticeCentral_agreesWithOrder_iff`, and `nondegenerate_latticeCentral_iff`: Theorem 2 on
   `latticeSequences P`, characterizing the positive-Bernoulli `AgreesWithOrder` and
   pairwise-distinct strata via `IsLatticeCentral`, `IsTailErgodic`, and `empiricalFreq μ`.

## Formalization notes
1. Uses the non-strict `offsetLatticeSequences` / `latticeSequences` repair (`main.tex`, line 137).
2. `existsUnique_latticeCentral_of_agreesWithOrder` and `latticeCentral_agreesWithOrder_iff`
   establish uniqueness and Bernoulli identification for every strictly order-compatible
   `Λ : P → ℝ` (`AgreesWithOrder Λ`), without requiring injectivity on incomparable elements
   (`diamondCentralMeasure` counterexample in `ErrataAndBallot.lean`, `main.tex`, lines 167–169);
   comparable-element ties (e.g. `meanderMeasure` on `Fin 2`) fall outside the positive-Bernoulli
   stratum (`BrownianMeanderUniqueness.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### Uniqueness and characterization of lattice central measures (Theorem 2) -/

private theorem eq_offsetLatticeBernoulliMeasure_of_central_hasEmpiricalFreqs {P : Type*}
    [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {Λ : P → ℝ} (hΛ : IsProbabilityVector Λ) (hord : AgreesWithOrder Λ)
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a)
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) (hfreq : HasEmpiricalFreqs μ Λ) :
    μ = offsetLatticeBernoulliMeasure hΛ k₀ := by
  classical
  by_cases hPairs : ∃ a b : P, b < a
  · obtain ⟨δ, N₀, α₀, hδ_pos, hα₀_pos, _, hlb⟩ :=
      exists_good_words_lower_bound hΛ hord hk₀ hPairs
    have hgood_ne : ∀ N ≥ N₀, ∀ c : P → ℕ, (∑ p : P, c p = N) →
        (∀ p : P, |(c p : ℝ) - N * Λ p| ≤ δ * N) → (goodWordsOfCount k₀ N c).Nonempty := by
      intro N hN c hsum hcl
      obtain ⟨w₀, hw₀⟩ := nonempty_wordsOfCount N c hsum
      have hw_pos : 0 < (wordsOfCount N c).card := Finset.card_pos.mpr ⟨w₀, hw₀⟩
      have hpos : (0 : ℝ) < ((goodWordsOfCount k₀ N c).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hα₀_pos (Nat.cast_pos.mpr hw_pos)) (hlb N hN c hsum hcl)
      exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    let slice : ℕ → Measure (ℕ → P)
      | 0 => liftMeasure Λ k₀ δ μ N₀
      | k + 1 => (liftMeasure Λ k₀ δ μ (N₀ + k + 1)).restrict (goodTailEvent Λ k₀ δ (N₀ + k))ᶜ
    have hsum_slice : ∀ K : ℕ,
        ∑ j ∈ Finset.range (K + 1), slice j = liftMeasure Λ k₀ δ μ (N₀ + K) := by
      intro K
      induction K with
      | zero => simp [slice]
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [slice]
        have hrest := liftMeasure_succ_restrict (Λ := Λ) (k₀ := k₀) (δ := δ) hcent
          (hgood_ne (N₀ + K) (Nat.le_add_right N₀ K))
        rw [← Nat.add_assoc, ← hrest, Measure.restrict_add_restrict_compl
          (μ := liftMeasure Λ k₀ δ μ (N₀ + K + 1)) (measurableSet_goodTailEvent Λ k₀ δ (N₀ + K))]
    let ν : Measure (ℕ → P) := Measure.sum slice
    have hν_apply : ∀ {A : Set (ℕ → P)}, MeasurableSet A →
        ν A = ⨆ K : ℕ, liftMeasure Λ k₀ δ μ (N₀ + K) A := by
      intro A hA
      rw [Measure.sum_apply _ hA,
        ENNReal.tsum_eq_iSup_nat' (f := fun j ↦ slice j A)
          (N := fun K ↦ K + 1) (tendsto_add_atTop_nat 1)]
      refine iSup_congr fun K ↦ ?_
      have h := congrArg (fun m : Measure (ℕ → P) ↦ m A) (hsum_slice K)
      simpa [sum_apply] using h
    have hν_univ_le : ν Set.univ ≤ ENNReal.ofReal α₀⁻¹ := by
      rw [hν_apply MeasurableSet.univ]
      exact iSup_le fun K ↦
        liftMeasure_univ_le hα₀_pos hcent (hlb (N₀ + K) (Nat.le_add_right N₀ K))
    have hν_ne_top : ν Set.univ ≠ ⊤ :=
      (hν_univ_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hν_restrict : ν.restrict (offsetLatticeSequences P k₀) = μ := by
      ext A hA
      rw [Measure.restrict_apply hA,
        hν_apply (hA.inter (measurableSet_offsetLatticeSequences k₀))]
      simp_rw [liftMeasure_apply_inter_offsetLattice hcent _ hA]
      have hmono : Monotone (fun K : ℕ ↦ A ∩ goodTailEvent Λ k₀ δ (N₀ + K)) :=
        fun k₁ k₂ hk ↦ Set.inter_subset_inter_right A
          (goodTailEvent_mono Λ k₀ δ (Nat.add_le_add_left hk N₀))
      rw [← hmono.measure_iUnion, ← Set.inter_iUnion,
        iUnion_goodTailEvent_eq hord k₀ hδ_pos N₀,
        measure_inter_conull (measure_compl_empFreqSet_eq_zero hfreq)]
    have hν_lat_one : ν (offsetLatticeSequences P k₀) = 1 := by
      have h := congrArg (fun m : Measure (ℕ → P) ↦ m Set.univ) hν_restrict
      simpa [Measure.restrict_apply_univ] using h
    have hν_univ_ne_zero : ν Set.univ ≠ 0 := by
      intro h0
      have : ν (offsetLatticeSequences P k₀) = 0 :=
        measure_mono_null (Set.subset_univ _) h0
      exact one_ne_zero (hν_lat_one.symm.trans this)
    have hν_cent : IsSeqCentral ν := by
      rw [isSeqCentral_iff]
      intro m w₁ w₂ hm B hB
      have hmeas1 : MeasurableSet (prefixCyl w₁ ∩ (shiftTail m) ⁻¹' B) :=
        (measurableSet_prefixCyl w₁).inter ((measurable_shiftTail m) hB)
      have hmeas2 : MeasurableSet (prefixCyl w₂ ∩ (shiftTail m) ⁻¹' B) :=
        (measurableSet_prefixCyl w₂).inter ((measurable_shiftTail m) hB)
      have hmono_lift : ∀ {E : Set (ℕ → P)}, MeasurableSet E →
          Monotone (fun K : ℕ ↦ liftMeasure Λ k₀ δ μ (N₀ + K) E) := by
        intro E _
        refine monotone_nat_of_le_succ fun K ↦ ?_
        have h := congrArg (fun m : Measure (ℕ → P) ↦ m E) (hsum_slice (K + 1))
        rw [Finset.sum_range_succ, hsum_slice K, add_apply] at h
        exact le_self_add.trans_eq h
      rw [hν_apply hmeas1, hν_apply hmeas2,
        ← (hmono_lift hmeas1).iSup_nat_add m, ← (hmono_lift hmeas2).iSup_nat_add m]
      refine iSup_congr fun K ↦ ?_
      exact liftMeasure_perm_eq Λ k₀ δ μ (by omega : m ≤ N₀ + (K + m)) hm hB
    have hν_emp : ν (empFreqSet Λ)ᶜ = 0 := by
      rw [hν_apply (measurableSet_empFreqSet Λ).compl]
      simp [liftMeasure_apply_compl_empFreqSet]
    let νNorm : Measure (ℕ → P) := (ν Set.univ)⁻¹ • ν
    have hνNorm_prob : IsProbabilityMeasure νNorm :=
      ⟨by simp [νNorm, ENNReal.inv_mul_cancel hν_univ_ne_zero hν_ne_top]⟩
    have hνNorm_cent : IsSeqCentral νNorm := by
      rw [isSeqCentral_iff]
      intro m w₁ w₂ hm B hB
      simp only [νNorm, smul_apply, smul_eq_mul]
      rw [(isSeqCentral_iff ν).mp hν_cent m w₁ w₂ hm hB]
    have hνNorm_freq : HasEmpiricalFreqs νNorm Λ := by
      rw [hasEmpiricalFreqs_iff]
      intro p
      rw [ae_iff]
      have hsub : { x : ℕ → P |
          ¬ Tendsto (fun n : ℕ ↦ (prefixCount x n p : ℝ) / n) atTop (𝓝 (Λ p)) } ⊆
          (empFreqSet Λ)ᶜ := fun x hx hmem ↦ hx (mem_empFreqSet.mp hmem p)
      refine measure_mono_null hsub ?_
      simp [νNorm, hν_emp]
    have hνNorm_eq : νNorm = bernoulliSeqMeasure hΛ :=
      eq_bernoulliSeqMeasure_of_isSeqCentral_hasEmpiricalFreqs hΛ hνNorm_cent hνNorm_freq
    have hν_smul : ν = (ν Set.univ) • bernoulliSeqMeasure hΛ := by
      ext A _
      have h := congrArg (fun m : Measure (ℕ → P) ↦ m A) hνNorm_eq
      simp only [νNorm, smul_apply, smul_eq_mul] at h
      rw [smul_apply, smul_eq_mul, ← h, ← mul_assoc,
        ENNReal.mul_inv_cancel hν_univ_ne_zero hν_ne_top, one_mul]
    have hbern_lat : (ν Set.univ) * bernoulliSeqMeasure hΛ (offsetLatticeSequences P k₀) = 1 := by
      have h := congrArg (fun m : Measure (ℕ → P) ↦ m (offsetLatticeSequences P k₀)) hν_smul
      simpa [hν_lat_one] using h.symm
    ext A hA
    rw [← hν_restrict, Measure.restrict_apply hA, hν_smul, smul_apply, smul_eq_mul,
      offsetLatticeBernoulliMeasure_apply, Set.inter_comm]
    have hpos_b := (measure_offsetLatticeSequences_pos hΛ hord hk₀).ne'
    have htop_b := measure_ne_top (bernoulliSeqMeasure hΛ) (offsetLatticeSequences P k₀)
    have hinv_eq : ν Set.univ = (bernoulliSeqMeasure hΛ (offsetLatticeSequences P k₀))⁻¹ := by
      calc ν Set.univ
          = (ν Set.univ * bernoulliSeqMeasure hΛ (offsetLatticeSequences P k₀)) *
              (bernoulliSeqMeasure hΛ (offsetLatticeSequences P k₀))⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hpos_b htop_b, mul_one]
        _ = (bernoulliSeqMeasure hΛ (offsetLatticeSequences P k₀))⁻¹ := by
            rw [hbern_lat, one_mul]
    rw [hinv_eq]
  · push Not at hPairs
    have huniv_lat : offsetLatticeSequences P k₀ = Set.univ := by
      ext x; simp only [mem_offsetLatticeSequences, isOffsetLatticeSeq_iff, Set.mem_univ, iff_true]
      intro a b hba; exact absurd hba (hPairs a b)
    have hseq_cent : IsSeqCentral μ := by
      rw [isSeqCentral_iff]
      have hcent' := (isSetCentral_iff _ μ).mp (isOffsetLatticeCentral_def P k₀ μ ▸ hcent)
      intro n w₁ w₂ hm B hB
      simpa [huniv_lat] using hcent'.2 n w₁ w₂ hm hB
    rw [eq_bernoulliSeqMeasure_of_isSeqCentral_hasEmpiricalFreqs hΛ hseq_cent hfreq,
      offsetLatticeBernoulliMeasure_def, huniv_lat, cond_univ]

/-- **Uniqueness of offset lattice central measures (`arXiv:2210.08543`, Theorem 2, offset
version)**: on any finite discrete poset `P`, if `b < a → k₀ b ≤ k₀ a`, then any tail-ergodic
`k₀`-offset lattice central probability measure `μ` whose canonical empirical frequencies
`empiricalFreq μ` agree strictly with the partial order equals `offsetLatticeBernoulliMeasure`
for `empiricalFreq μ` and `k₀`. -/
theorem eq_offsetLatticeBernoulliMeasure_of_isOffsetLatticeCentral_isTailErgodic {P : Type*}
    [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a)
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) (herg : IsTailErgodic μ)
    (hord : AgreesWithOrder (empiricalFreq μ)) :
    μ = offsetLatticeBernoulliMeasure
      (isProbabilityVector_empiricalFreq_of_isOffsetLatticeCentral hk₀ hcent herg) k₀ :=
  eq_offsetLatticeBernoulliMeasure_of_central_hasEmpiricalFreqs
    (isProbabilityVector_empiricalFreq_of_isOffsetLatticeCentral hk₀ hcent herg)
    hord hk₀ hcent
    (hasEmpiricalFreqs_empiricalFreq_of_isOffsetLatticeCentral_isTailErgodic hk₀ hcent herg)

/-- **Uniqueness of lattice central measures (`arXiv:2210.08543`, Theorem 2, order-compatible
frequencies)**: any tail-ergodic lattice central probability measure `μ` on `ℕ → P` whose
canonical empirical frequencies `empiricalFreq μ` satisfy `AgreesWithOrder` equals
`latticeBernoulliMeasure (isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg)`. -/
theorem eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic {P : Type*}
    [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral P μ) (herg : IsTailErgodic μ)
    (hord : AgreesWithOrder (empiricalFreq μ)) :
    μ = latticeBernoulliMeasure
      (isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg) := by
  rw [latticeBernoulliMeasure_eq_offset_zero]
  exact eq_offsetLatticeBernoulliMeasure_of_isOffsetLatticeCentral_isTailErgodic
    (k₀ := fun _ ↦ 0) (fun _ _ _ ↦ le_rfl)
    (isLatticeCentral_eq_offset_zero P μ ▸ hcent) herg hord

/-- **Uniqueness of lattice central measures (`arXiv:2210.08543`, Theorem 2, pairwise-distinct
frequencies)**: any tail-ergodic lattice central probability measure `μ` on `ℕ → P` whose
canonical empirical frequencies `empiricalFreq μ` are injective automatically satisfies
`AgreesWithOrder (empiricalFreq μ)` and equals
`latticeBernoulliMeasure (isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg)`. -/
theorem eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic_of_injective
    {P : Type*} [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral P μ) (herg : IsTailErgodic μ)
    (hinj : Function.Injective (empiricalFreq μ)) :
    μ = latticeBernoulliMeasure
      (isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg) := by
  have hord : AgreesWithOrder (empiricalFreq μ) :=
    agreesWithOrder_of_injective_of_offsetLatticeCentral
      (isLatticeCentral_eq_offset_zero P μ ▸ hcent)
      (hasEmpiricalFreqs_empiricalFreq_of_isLatticeCentral_isTailErgodic hcent herg) hinj
  exact eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic hcent herg hord

/-- **Existence and uniqueness of offset lattice central measures (`arXiv:2210.08543`, Theorem 2,
offset generalization)**: for any probability vector `Λ` agreeing strictly with the partial order on
`P` and any monotone offset `k₀`, there is a unique probability measure `μ` on `ℕ → P` that is
`k₀`-offset lattice central, tail ergodic, and satisfies `empiricalFreq μ = Λ`. -/
theorem existsUnique_offsetLatticeCentral_of_agreesWithOrder {P : Type*}
    [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {Λ : P → ℝ} (hΛ : IsProbabilityVector Λ) (hord : AgreesWithOrder Λ)
    {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a) :
    ∃! μ : Measure (ℕ → P),
      IsProbabilityMeasure μ ∧ IsOffsetLatticeCentral P k₀ μ ∧
        IsTailErgodic μ ∧ empiricalFreq μ = Λ := by
  refine ⟨offsetLatticeBernoulliMeasure hΛ k₀, ?_, ?_⟩
  · have : IsProbabilityMeasure (offsetLatticeBernoulliMeasure hΛ k₀) :=
      isProbabilityMeasure_offsetLatticeBernoulliMeasure hΛ hord hk₀
    exact ⟨this,
      isOffsetLatticeCentral_offsetLatticeBernoulliMeasure hΛ hord hk₀,
      isTailErgodic_offsetLatticeBernoulliMeasure hΛ hord hk₀,
      empiricalFreq_eq_of_hasEmpiricalFreqs
        (hasEmpiricalFreqs_offsetLatticeBernoulliMeasure hΛ hord hk₀)⟩
  · rintro μ ⟨hprob, hcent, herg, hfreq⟩
    exact @eq_offsetLatticeBernoulliMeasure_of_central_hasEmpiricalFreqs P _ _ _ _ Λ hΛ hord k₀ hk₀
      μ hprob hcent
      (hfreq ▸ @hasEmpiricalFreqs_empiricalFreq_of_isOffsetLatticeCentral_isTailErgodic
        P _ _ _ _ k₀ hk₀ μ hprob hcent herg)

/-- **Theorem 2 (`arXiv:2210.08543`, order-compatible frequencies)**: for any probability vector
`Λ` on a finite discrete poset `P` satisfying `AgreesWithOrder Λ` (`b < a → Λ b < Λ a`), there
exists a unique probability measure `μ` on `ℕ → P` that is central on `latticeSequences P`, tail
ergodic, and satisfies `empiricalFreq μ = Λ`, namely `latticeBernoulliMeasure hΛ`. -/
theorem existsUnique_latticeCentral_of_agreesWithOrder {P : Type*}
    [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {Λ : P → ℝ} (hΛ : IsProbabilityVector Λ) (hord : AgreesWithOrder Λ) :
    ∃! μ : Measure (ℕ → P),
      IsProbabilityMeasure μ ∧ IsLatticeCentral P μ ∧
        IsTailErgodic μ ∧ empiricalFreq μ = Λ := by
  simpa only [isLatticeCentral_eq_offset_zero] using
    existsUnique_offsetLatticeCentral_of_agreesWithOrder hΛ hord
      (k₀ := fun _ ↦ 0) (fun _ _ _ ↦ le_rfl)

/-- **Theorem 2 (`arXiv:2210.08543`, pairwise-distinct frequencies)**: for any probability vector
`Λ` on a finite discrete poset `P` with pairwise distinct entries (`Function.Injective Λ`)
agreeing with the partial order (`AgreesWithOrder Λ`), there exists a unique central tail-ergodic
probability measure on `latticeSequences P` satisfying `empiricalFreq μ = Λ`. -/
theorem existsUnique_latticeCentral_of_pairwiseDistinct {P : Type*}
    [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {Λ : P → ℝ} (hΛ : IsProbabilityVector Λ) (_hinj : Function.Injective Λ)
    (hord : AgreesWithOrder Λ) :
    ∃! μ : Measure (ℕ → P),
      IsProbabilityMeasure μ ∧ IsLatticeCentral P μ ∧
        IsTailErgodic μ ∧ empiricalFreq μ = Λ :=
  existsUnique_latticeCentral_of_agreesWithOrder hΛ hord

private theorem isTailErgodic_of_isLatticeCentral_hasEmpiricalFreqs {P : Type*}
    [PartialOrder P] [Finite P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ] (hcent : IsLatticeCentral P μ)
    {Λ : P → ℝ} (hord : AgreesWithOrder Λ) (hfreq : HasEmpiricalFreqs μ Λ) :
    IsTailErgodic μ := by
  let _ := Fintype.ofFinite P
  have hΛ : IsProbabilityVector Λ := isProbabilityVector_of_hasEmpiricalFreqs hfreq
  have hcent0 : IsOffsetLatticeCentral P (fun _ ↦ 0) μ :=
    isLatticeCentral_eq_offset_zero P μ ▸ hcent
  have hμ_eq : μ = latticeBernoulliMeasure hΛ := by
    rw [latticeBernoulliMeasure_eq_offset_zero]
    exact eq_offsetLatticeBernoulliMeasure_of_central_hasEmpiricalFreqs hΛ hord
      (fun _ _ _ ↦ le_rfl) hcent0 hfreq
  rw [hμ_eq]
  exact isTailErgodic_latticeBernoulliMeasure hΛ hord

/-- **Theorem 2 (`arXiv:2210.08543`, order-compatible stratum)**: a probability measure `μ` on
`ℕ → P` is lattice-central, tail ergodic, and satisfies `AgreesWithOrder (empiricalFreq μ)` if and
only if `μ = latticeBernoulliMeasure hΛ` for some probability vector `Λ` with `AgreesWithOrder Λ`.
-/
theorem latticeCentral_agreesWithOrder_iff {P : Type*}
    [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    (μ : Measure (ℕ → P)) [IsProbabilityMeasure μ] :
    (IsLatticeCentral P μ ∧ IsTailErgodic μ ∧ AgreesWithOrder (empiricalFreq μ)) ↔
      ∃ (Λ : P → ℝ) (hΛ : IsProbabilityVector Λ),
        AgreesWithOrder Λ ∧ μ = latticeBernoulliMeasure hΛ := by
  constructor
  · rintro ⟨hcent, herg, hord⟩
    exact ⟨empiricalFreq μ, isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg, hord,
      eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic hcent herg hord⟩
  · rintro ⟨Λ, hΛ, hord, rfl⟩
    have : IsProbabilityMeasure (latticeBernoulliMeasure hΛ) :=
      isProbabilityMeasure_latticeBernoulliMeasure hΛ hord
    have hfreq_eq : empiricalFreq (latticeBernoulliMeasure hΛ) = Λ :=
      empiricalFreq_eq_of_hasEmpiricalFreqs (hasEmpiricalFreqs_latticeBernoulliMeasure hΛ hord)
    exact ⟨isLatticeCentral_latticeBernoulliMeasure hΛ hord,
      isTailErgodic_latticeBernoulliMeasure hΛ hord, hfreq_eq.symm ▸ hord⟩

/-- **Theorem 2 (`arXiv:2210.08543`, pairwise-distinct stratum)**: a probability measure `μ` on
`ℕ → P` is lattice-central, tail ergodic, and has injective `empiricalFreq μ` if and only if
`μ = latticeBernoulliMeasure hΛ` for some injective probability vector `Λ` agreeing strictly with
the partial order on `P`. -/
theorem nondegenerate_latticeCentral_iff {P : Type*}
    [PartialOrder P] [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    (μ : Measure (ℕ → P)) [IsProbabilityMeasure μ] :
    (IsLatticeCentral P μ ∧ IsTailErgodic μ ∧ Function.Injective (empiricalFreq μ)) ↔
      ∃ (Λ : P → ℝ) (hΛ : IsProbabilityVector Λ),
        Function.Injective Λ ∧ AgreesWithOrder Λ ∧ μ = latticeBernoulliMeasure hΛ := by
  constructor
  · rintro ⟨hcent, herg, hinj⟩
    have hord : AgreesWithOrder (empiricalFreq μ) :=
      agreesWithOrder_of_injective_of_offsetLatticeCentral
        (isLatticeCentral_eq_offset_zero P μ ▸ hcent)
        (hasEmpiricalFreqs_empiricalFreq_of_isLatticeCentral_isTailErgodic hcent herg) hinj
    exact ⟨empiricalFreq μ, isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg, hinj,
      hord, eq_latticeBernoulliMeasure_of_isLatticeCentral_isTailErgodic hcent herg hord⟩
  · rintro ⟨Λ, hΛ, hinj, hord, rfl⟩
    have : IsProbabilityMeasure (latticeBernoulliMeasure hΛ) :=
      isProbabilityMeasure_latticeBernoulliMeasure hΛ hord
    have hfreq_eq : empiricalFreq (latticeBernoulliMeasure hΛ) = Λ :=
      empiricalFreq_eq_of_hasEmpiricalFreqs (hasEmpiricalFreqs_latticeBernoulliMeasure hΛ hord)
    exact ⟨isLatticeCentral_latticeBernoulliMeasure hΛ hord,
      isTailErgodic_latticeBernoulliMeasure hΛ hord, hfreq_eq.symm ▸ hinj⟩

end Papers.arxiv_2210_08543
