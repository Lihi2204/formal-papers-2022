module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernst Schulte-Geers and Bo Waggoner, "Balls and Bins - Simple Concentration Bounds",
arXiv:2205.14494, https://arxiv.org/abs/2205.14494. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2205_14494.LoadNorm

/-!
# Collision Upper Bound for the Maximum-Loaded Bin

This module formalizes the `k`-way collision counting upper bound for independent balls thrown
into bins according to a categorical probability distribution `p`:

- **Collision counts**: `Papers.«arxiv-2205.14494».collisionCountIn` (counting `k`-element subsets
  of
  the first `m` balls falling into a common bin of `S : Finset ι`) and
  `Papers.«arxiv-2205.14494».collisionCount` (the full-bin version), with cardinality, monotonicity,
  threshold equivalence (`1 ≤ k`), measurability, a.e. measurability, and integrability lemmas.
- **Expected collision count**: `Papers.«arxiv-2205.14494».integral_collisionCountIn_eq` and
  `Papers.«arxiv-2205.14494».integral_collisionCount_eq`, proving that for `1 ≤ k`, the expected
  number
  of `k`-way collisions equals `(m.choose k : ℝ) * loadNormIn p S k ^ k` (respectively
  `(m.choose k : ℝ) * loadNorm p k ^ k`).
- **Upper bounds**: `Papers.«arxiv-2205.14494».measureReal_maxLoadIn_ge_le` (the finite
  restricted-subset
  upper bound), `Papers.«arxiv-2205.14494».prop_collision_upper` (general `(Ω, P, X)` form), and
  `Papers.«arxiv-2205.14494».prop_collision_upper_canonicalBallsMeasure` (canonical product measure
  specialization), together with concrete non-vacuity checks on `Fin 4` and `Fin 3`.

## Main declarations

* `Papers.«arxiv-2205.14494».collisionCountIn`, `Papers.«arxiv-2205.14494».collisionCount`
* `Papers.«arxiv-2205.14494».le_maxLoadIn_iff_one_le_collisionCountIn`,
  `Papers.«arxiv-2205.14494».le_maxLoad_iff_one_le_collisionCount`
* `Papers.«arxiv-2205.14494».integral_collisionCountIn_eq`,
  `Papers.«arxiv-2205.14494».integral_collisionCount_eq`
* `Papers.«arxiv-2205.14494».measureReal_maxLoadIn_ge_le`,
  `Papers.«arxiv-2205.14494».measureReal_maxLoadIn_ge_le_canonicalBallsMeasure`
* `Papers.«arxiv-2205.14494».prop_collision_upper`,
  `Papers.«arxiv-2205.14494».prop_collision_upper_canonicalBallsMeasure`
* `Papers.«arxiv-2205.14494».exists_collision_upper_fin4_uniform_witness`,
  `Papers.«arxiv-2205.14494».exists_collision_upper_fin3_restricted_witness`

## Source correspondence

Formalizes the collision upper bound of `arXiv:2205.14494`
(`max-loaded-bin_fin.tex`):

* Section 2 (`\label{sec:upper}`, Proposition 1 `\label{prop:collision-upper}`, lines 232–255):
  `Papers.«arxiv-2205.14494».collisionCount`,
  `Papers.«arxiv-2205.14494».integral_collisionCount_eq`,
  `Papers.«arxiv-2205.14494».prop_collision_upper`,
  `Papers.«arxiv-2205.14494».prop_collision_upper_canonicalBallsMeasure`.
* Section 6(1) (`\label{sec:inf}`, lines 576–580): `Papers.«arxiv-2205.14494».collisionCountIn`,
  `Papers.«arxiv-2205.14494».integral_collisionCountIn_eq`,
  `Papers.«arxiv-2205.14494».measureReal_maxLoadIn_ge_le`,
  `Papers.«arxiv-2205.14494».measureReal_maxLoadIn_ge_le_canonicalBallsMeasure`.

-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2205_14494

/-! ### `k`-way collision counts -/

section CollisionCount

variable {Ω ι : Type*}

private lemma exists_measurable_ae_eq [MeasurableSpace Ω] [MeasurableSpace ι]
    {P : Measure Ω} {X : ℕ → Ω → ι} (hX : ∀ j, AEMeasurable (X j) P) :
    ∃ Y : ℕ → Ω → ι, (∀ j, Measurable (Y j)) ∧ ∀ᵐ ω ∂P, ∀ j, X j ω = Y j ω :=
  ⟨fun j ↦ (hX j).mk (X j), fun j ↦ (hX j).measurable_mk,
    ae_all_iff.mpr fun j ↦ (hX j).ae_eq_mk⟩

/-- The number of `k`-element subsets `T ⊆ Finset.range m` of balls all landing in the same bin
belonging to `S : Finset ι`. -/
def collisionCountIn (X : ℕ → Ω → ι) (S : Finset ι) (m k : ℕ) (ω : Ω) : ℕ :=
  by classical
  exact (((Finset.range m).powersetCard k).filter fun T ↦ ∃ i ∈ S, ∀ j ∈ T, X j ω = i).card

/-- Unfolding formula for `collisionCountIn` with respect to any decidable equality on `ι`. -/
theorem collisionCountIn_def [DecidableEq ι] (X : ℕ → Ω → ι) (S : Finset ι) (m k : ℕ) (ω : Ω) :
    collisionCountIn X S m k ω =
      (((Finset.range m).powersetCard k).filter
        fun T ↦ ∃ i ∈ S, ∀ j ∈ T, X j ω = i).card := by
  classical
  dsimp [collisionCountIn]
  congr 1
  exact Finset.filter_congr_decidable ((Finset.range m).powersetCard k)
    (fun T ↦ ∃ i ∈ S, ∀ j ∈ T, X j ω = i) _

/-- Over the empty set of bins, there are zero collisions. -/
@[simp, grind =]
theorem collisionCountIn_empty (X : ℕ → Ω → ι) (m k : ℕ) (ω : Ω) :
    collisionCountIn X ∅ m k ω = 0 := by
  classical
  simp [collisionCountIn_def]

/-- When fewer than `k` balls are thrown, there are zero `k`-way collisions. -/
theorem collisionCountIn_of_lt (X : ℕ → Ω → ι) (S : Finset ι) {m k : ℕ} (hmk : m < k) (ω : Ω) :
    collisionCountIn X S m k ω = 0 := by
  classical
  rw [collisionCountIn_def, Finset.powersetCard_eq_empty.mpr (by simpa using hmk),
    Finset.filter_empty, Finset.card_empty]

/-- After zero throws, there are zero `k`-way collisions for `1 ≤ k`. -/
@[simp, grind =]
theorem collisionCountIn_zero (X : ℕ → Ω → ι) (S : Finset ι) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    collisionCountIn X S 0 k ω = 0 :=
  collisionCountIn_of_lt X S hk ω

/-- For `k = 0` and nonempty `S`, the empty subset of balls yields `collisionCountIn = 1`. -/
theorem collisionCountIn_zero_right {X : ℕ → Ω → ι} {S : Finset ι} (hS : S.Nonempty) (m : ℕ)
    (ω : Ω) : collisionCountIn X S m 0 ω = 1 := by
  classical
  have hex : ∃ i ∈ S, ∀ j ∈ (∅ : Finset ℕ), X j ω = i := by
    rcases hS with ⟨i, hi⟩
    exact ⟨i, hi, fun _ hj ↦ by simp at hj⟩
  rw [collisionCountIn_def, Finset.powersetCard_zero, Finset.filter_singleton,
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hex hnot)]
  simp

/-- The number of `k`-way collisions among `m` balls is at most `m.choose k`. -/
theorem collisionCountIn_le_choose (X : ℕ → Ω → ι) (S : Finset ι) (m k : ℕ) (ω : Ω) :
    collisionCountIn X S m k ω ≤ m.choose k := by
  classical
  rw [collisionCountIn_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- `collisionCountIn` is monotone in the number of throws `m`. -/
theorem collisionCountIn_mono (X : ℕ → Ω → ι) (S : Finset ι) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (k : ℕ) (ω : Ω) : collisionCountIn X S m₁ k ω ≤ collisionCountIn X S m₂ k ω := by
  classical
  rw [collisionCountIn_def, collisionCountIn_def]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.powersetCard_mono (Finset.range_mono hm)))

/-- `collisionCountIn` is monotone in the bin subset `S`. -/
theorem collisionCountIn_mono_set (X : ℕ → Ω → ι) {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂)
    (m k : ℕ) (ω : Ω) : collisionCountIn X S₁ m k ω ≤ collisionCountIn X S₂ m k ω := by
  classical
  rw [collisionCountIn_def, collisionCountIn_def]
  exact Finset.card_le_card fun T hT ↦ by
    simp only [Finset.mem_filter] at hT ⊢
    rcases hT with ⟨hTm, i, hi, hTi⟩
    exact ⟨hTm, i, hS hi, hTi⟩

/-- For `1 ≤ k`, some bin in `S` has load at least `k` iff at least one `k`-way collision occurs
in `S`. -/
theorem le_maxLoadIn_iff_one_le_collisionCountIn (X : ℕ → Ω → ι) (S : Finset ι) {k : ℕ}
    (hk : 1 ≤ k) (m : ℕ) (ω : Ω) :
    k ≤ maxLoadIn X S m ω ↔ 1 ≤ collisionCountIn X S m k ω := by
  classical
  rw [le_maxLoadIn_iff X S hk m ω, collisionCountIn_def, Nat.succ_le_iff, Finset.card_pos]
  simp_rw [Finset.Nonempty, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨i, hiS, hik⟩
    rw [binLoad_def] at hik
    obtain ⟨T, hTF, hTk⟩ := Finset.exists_subset_card_eq hik
    refine ⟨T, ⟨hTF.trans (Finset.filter_subset _ _), hTk⟩, i, hiS, fun j hj ↦ ?_⟩
    exact (Finset.mem_filter.mp (hTF hj)).2
  · rintro ⟨T, ⟨hTm, hTk⟩, i, hiS, hTi⟩
    refine ⟨i, hiS, ?_⟩
    rw [binLoad_def, ← hTk]
    exact Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨hTm hj, hTi j hj⟩

private lemma collisionCountIn_eq_sum_indicator_nat (X : ℕ → Ω → ι) (S : Finset ι) (m k : ℕ)
    (ω : Ω) :
    collisionCountIn X S m k ω =
      ∑ T ∈ (Finset.range m).powersetCard k,
        Set.indicator {ω' | ∃ i ∈ S, ∀ j ∈ T, X j ω' = i} (fun _ ↦ (1 : ℕ)) ω := by
  classical
  rw [collisionCountIn_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases h : ∃ i ∈ S, ∀ j ∈ T, X j ω = i <;> simp [Set.indicator, h]

/-- `collisionCountIn X S m k` is measurable whenever every `X j` is measurable and singletons in
`ι` are measurable. -/
@[fun_prop]
theorem measurable_collisionCountIn [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} (hX : ∀ j, Measurable (X j))
    (S : Finset ι) (m k : ℕ) : Measurable (collisionCountIn X S m k) := by
  have hfun : collisionCountIn X S m k =
      fun ω ↦ ∑ T ∈ (Finset.range m).powersetCard k,
        Set.indicator {ω' | ∃ i ∈ S, ∀ j ∈ T, X j ω' = i} (fun _ ↦ (1 : ℕ)) ω :=
    funext (collisionCountIn_eq_sum_indicator_nat X S m k)
  rw [hfun]
  refine Finset.measurable_sum _ fun T _ ↦ measurable_const.indicator ?_
  have hset : {ω' | ∃ i ∈ S, ∀ j ∈ T, X j ω' = i} = ⋃ i ∈ S, ⋂ j ∈ T, X j ⁻¹' {i} := by
    ext ω'; simp
  rw [hset]
  exact MeasurableSet.biUnion S.countable_toSet fun i _ ↦
    MeasurableSet.biInter T.countable_toSet fun j _ ↦ (hX j) (measurableSet_singleton i)

/-- `collisionCountIn X S m k` is `P`-a.e. measurable whenever every `X j` is `P`-a.e. measurable
and singletons in `ι` are measurable. -/
theorem aemeasurable_collisionCountIn [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {X : ℕ → Ω → ι}
    (hX : ∀ j, AEMeasurable (X j) P) (S : Finset ι) (m k : ℕ) :
    AEMeasurable (collisionCountIn X S m k) P := by
  obtain ⟨Y, hY, hae⟩ := exists_measurable_ae_eq hX
  refine ⟨collisionCountIn Y S m k, measurable_collisionCountIn hY S m k, ?_⟩
  filter_upwards [hae] with ω hω
  classical
  simp only [collisionCountIn_def]
  congr 1
  exact Finset.filter_congr fun T _ ↦ exists_congr fun i ↦
    and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ by rw [hω j]

/-- Under a finite measure `P`, `(collisionCountIn X S m k : Ω → ℝ)` is integrable because it is
uniformly bounded by `m.choose k`. -/
theorem integrable_natCast_collisionCountIn [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ι}
    (hX : ∀ j, AEMeasurable (X j) P) (S : Finset ι) (m k : ℕ) :
    Integrable (fun ω ↦ (collisionCountIn X S m k ω : ℝ)) P := by
  refine Integrable.of_mem_Icc 0 (m.choose k : ℝ)
    ((measurable_from_nat (α := ℝ)).comp_aemeasurable (aemeasurable_collisionCountIn hX S m k))
    (ae_of_all P fun ω ↦ ⟨Nat.cast_nonneg _, ?_⟩)
  exact_mod_cast collisionCountIn_le_choose X S m k ω

/-- The total number of `k`-way collisions among the first `m` throws across all bins in a finite
bin type `ι`. -/
def collisionCount [Fintype ι] (X : ℕ → Ω → ι) (m k : ℕ) (ω : Ω) : ℕ :=
  collisionCountIn X Finset.univ m k ω

/-- Unfolding formula for `collisionCount`. -/
theorem collisionCount_def [Fintype ι] (X : ℕ → Ω → ι) (m k : ℕ) (ω : Ω) :
    collisionCount X m k ω = collisionCountIn X Finset.univ m k ω := (rfl)

/-- When fewer than `k` balls are thrown, `collisionCount` is zero. -/
theorem collisionCount_of_lt [Fintype ι] (X : ℕ → Ω → ι) {m k : ℕ} (hmk : m < k) (ω : Ω) :
    collisionCount X m k ω = 0 :=
  collisionCountIn_of_lt X Finset.univ hmk ω

/-- After zero throws, `collisionCount` is zero for `1 ≤ k`. -/
@[simp, grind =]
theorem collisionCount_zero [Fintype ι] (X : ℕ → Ω → ι) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    collisionCount X 0 k ω = 0 :=
  collisionCountIn_zero X Finset.univ hk ω

/-- The total number of `k`-way collisions among `m` balls is at most `m.choose k`. -/
theorem collisionCount_le_choose [Fintype ι] (X : ℕ → Ω → ι) (m k : ℕ) (ω : Ω) :
    collisionCount X m k ω ≤ m.choose k :=
  collisionCountIn_le_choose X Finset.univ m k ω

/-- `collisionCount` is monotone in `m`. -/
theorem collisionCount_mono [Fintype ι] (X : ℕ → Ω → ι) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (k : ℕ) (ω : Ω) : collisionCount X m₁ k ω ≤ collisionCount X m₂ k ω :=
  collisionCountIn_mono X Finset.univ hm k ω

/-- `collisionCountIn` over any finite subset of bins is at most `collisionCount`. -/
theorem collisionCountIn_le_collisionCount [Fintype ι] (X : ℕ → Ω → ι) (S : Finset ι)
    (m k : ℕ) (ω : Ω) : collisionCountIn X S m k ω ≤ collisionCount X m k ω :=
  collisionCountIn_mono_set X (Finset.subset_univ S) m k ω

/-- For `1 ≤ k`, the maximum load is at least `k` iff at least one `k`-way collision occurs. -/
theorem le_maxLoad_iff_one_le_collisionCount [Fintype ι] (X : ℕ → Ω → ι) {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) (ω : Ω) : k ≤ maxLoad X m ω ↔ 1 ≤ collisionCount X m k ω := by
  simpa only [maxLoad_def, collisionCount_def] using
    le_maxLoadIn_iff_one_le_collisionCountIn X Finset.univ hk m ω

/-- `collisionCount X m k` is measurable whenever every `X j` is measurable and singletons in `ι`
are measurable. -/
@[fun_prop]
theorem measurable_collisionCount [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} (hX : ∀ j, Measurable (X j)) (m k : ℕ) :
    Measurable (collisionCount X m k) :=
  measurable_collisionCountIn hX Finset.univ m k

/-- `collisionCount X m k` is `P`-a.e. measurable whenever every `X j` is `P`-a.e. measurable
and singletons in `ι` are measurable. -/
theorem aemeasurable_collisionCount [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {X : ℕ → Ω → ι}
    (hX : ∀ j, AEMeasurable (X j) P) (m k : ℕ) : AEMeasurable (collisionCount X m k) P :=
  aemeasurable_collisionCountIn hX Finset.univ m k

/-- Under a finite measure `P`, `(collisionCount X m k : Ω → ℝ)` is integrable. -/
theorem integrable_natCast_collisionCount [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ι}
    (hX : ∀ j, AEMeasurable (X j) P) (m k : ℕ) :
    Integrable (fun ω ↦ (collisionCount X m k ω : ℝ)) P :=
  integrable_natCast_collisionCountIn hX Finset.univ m k

end CollisionCount

/-! ### Expectation and collision upper bounds -/

section UpperBound

variable {Ω ι : Type*}

private lemma collisionCountIn_eq_sum_indicator_real (Y : ℕ → Ω → ι) (S : Finset ι) (m : ℕ)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    (collisionCountIn Y S m k ω : ℝ) =
      ∑ T ∈ (Finset.range m).powersetCard k,
        ∑ i ∈ S, Set.indicator {ω' | ∀ j ∈ T, Y j ω' = i} 1 ω := by
  classical
  rw [collisionCountIn_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTne : T.Nonempty := by
    rw [Finset.mem_powersetCard] at hT
    exact Finset.card_pos.mp (by omega)
  by_cases h : ∃ i ∈ S, ∀ j ∈ T, Y j ω = i
  · obtain ⟨i₀, hi₀S, hi₀⟩ := h
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨i₀, hi₀S, hi₀⟩ hnot), Nat.cast_one]
    symm
    calc
      ∑ i ∈ S, Set.indicator {ω' | ∀ j ∈ T, Y j ω' = i} (1 : Ω → ℝ) ω
          = Set.indicator {ω' | ∀ j ∈ T, Y j ω' = i₀} (1 : Ω → ℝ) ω := by
        refine Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ ?_) (fun hnot ↦ absurd hi₀S hnot)
        refine Set.indicator_of_notMem (fun hi ↦ hii₀ ?_) _
        obtain ⟨j₀, hj₀⟩ := hTne
        exact (hi j₀ hj₀).symm.trans (hi₀ j₀ hj₀)
      _ = 1 := Set.indicator_of_mem hi₀ _
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun i hiS ↦ Set.indicator_of_notMem (fun hi ↦ h ⟨i, hiS, hi⟩) _

/-- Expected number of `k`-way collisions in a finite bin subset `S` for `1 ≤ k` under i.i.d.
categorical throws. -/
theorem integral_collisionCountIn_eq [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι}
    {X : ℕ → Ω → ι} (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (S : Finset ι) (m : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ ω, (collisionCountIn X S m k ω : ℝ) ∂P = (m.choose k : ℝ) * loadNormIn p S k ^ k := by
  have := hind.isProbabilityMeasure
  obtain ⟨Y, hY_meas, hae⟩ := exists_measurable_ae_eq (fun j ↦ (hX j).aemeasurable)
  have hae_j : ∀ j, X j =ᵐ[P] Y j := fun j ↦ hae.mono fun ω hω ↦ hω j
  have hindY : iIndepFun Y P := (iIndepFun_congr hae_j).mp hind
  have hY_law : ∀ j, HasLaw (Y j) (categoricalMeasure p) P :=
    fun j ↦ (hX j).congr (hae_j j).symm
  have hcount_ae : (fun ω ↦ (collisionCountIn X S m k ω : ℝ)) =ᵐ[P]
      fun ω ↦ (collisionCountIn Y S m k ω : ℝ) := by
    filter_upwards [hae] with ω hω
    classical
    simp only [collisionCountIn_def]
    congr 2
    exact Finset.filter_congr fun T _ ↦ exists_congr fun i ↦
      and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ by rw [hω j]
  rw [integral_congr_ae hcount_ae]
  have hfun : (fun ω ↦ (collisionCountIn Y S m k ω : ℝ)) =
      fun ω ↦ ∑ T ∈ (Finset.range m).powersetCard k,
        ∑ i ∈ S, Set.indicator {ω' | ∀ j ∈ T, Y j ω' = i} 1 ω :=
    funext (collisionCountIn_eq_sum_indicator_real Y S m hk)
  have hmeas_ev : ∀ T : Finset ℕ, ∀ i : ι,
      MeasurableSet {ω' | ∀ j ∈ T, Y j ω' = i} := fun T i ↦ by
    have hset : {ω' | ∀ j ∈ T, Y j ω' = i} = ⋂ j ∈ T, Y j ⁻¹' {i} := by ext ω'; simp
    rw [hset]
    exact MeasurableSet.biInter T.countable_toSet fun j _ ↦ (hY_meas j) (measurableSet_singleton i)
  have hint_ev : ∀ T : Finset ℕ, ∀ i : ι,
      Integrable (Set.indicator {ω' | ∀ j ∈ T, Y j ω' = i} 1) P :=
    fun T i ↦ (integrable_const (1 : ℝ)).indicator (hmeas_ev T i)
  rw [hfun, integral_finsetSum _ fun T _ ↦ integrable_finsetSum _ fun i _ ↦ hint_ev T i]
  have hterm : ∀ T ∈ (Finset.range m).powersetCard k, ∀ i ∈ S,
      ∫ ω, Set.indicator {ω' | ∀ j ∈ T, Y j ω' = i} 1 ω ∂P =
        (p.weights i : ℝ) ^ k := fun T hT i _ ↦ by
    rw [integral_indicator_one (hmeas_ev T i), measureReal_def]
    have hset : {ω' | ∀ j ∈ T, Y j ω' = i} = ⋂ j ∈ T, Y j ⁻¹' {i} := by ext ω'; simp
    rw [hset, hindY.measure_inter_preimage_eq_mul T (sets := fun _ ↦ {i})
      (fun _ _ ↦ measurableSet_singleton i)]
    have hj_meas : ∀ j, P (Y j ⁻¹' {i}) = (p.weights i : ℝ≥0∞) := fun j ↦ by
      have hpre : Y j ⁻¹' {i} = {ω | Y j ω = i} := rfl
      rw [hpre, (hY_law j).measure_eq (measurableSet_singleton i)]
      simp
    simp_rw [hj_meas, Finset.prod_const, (Finset.mem_powersetCard.mp hT).2]
    simp [ENNReal.toReal_pow]
  calc
    ∑ T ∈ (Finset.range m).powersetCard k,
        ∫ ω, (∑ i ∈ S, Set.indicator {ω' | ∀ j ∈ T, Y j ω' = i} 1 ω) ∂P
        = ∑ T ∈ (Finset.range m).powersetCard k,
            ∑ i ∈ S, ∫ ω, Set.indicator {ω' | ∀ j ∈ T, Y j ω' = i} 1 ω ∂P :=
          Finset.sum_congr rfl fun T _ ↦ integral_finsetSum _ fun i _ ↦ hint_ev T i
    _ = ∑ T ∈ (Finset.range m).powersetCard k, ∑ i ∈ S, (p.weights i : ℝ) ^ k :=
          Finset.sum_congr rfl fun T hT ↦ Finset.sum_congr rfl fun i hi ↦ hterm T hT i hi
    _ = ∑ _T ∈ (Finset.range m).powersetCard k, loadNormIn p S k ^ k := by
          simp_rw [loadNormIn_pow p S hk]
    _ = (m.choose k : ℝ) * loadNormIn p S k ^ k := by
          simp [nsmul_eq_mul]

/-- Expected total number of `k`-way collisions for `1 ≤ k` under i.i.d. categorical throws. -/
theorem integral_collisionCount_eq [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι}
    {X : ℕ → Ω → ι} (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (collisionCount X m k ω : ℝ) ∂P = (m.choose k : ℝ) * loadNorm p k ^ k := by
  simpa only [collisionCount_def, loadNorm_def] using
    integral_collisionCountIn_eq hind hX Finset.univ m hk

/-- Restricted-subset collision upper bound: for any finite subset of bins `S` and `1 ≤ k`, the
probability that `maxLoadIn X S m` is at least `k` is at most
`m.choose k * loadNormIn p S k ^ k`. -/
theorem measureReal_maxLoadIn_ge_le [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι}
    {X : ℕ → Ω → ι} (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (S : Finset ι) (m : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    P.real {ω | k ≤ maxLoadIn X S m ω} ≤ (m.choose k : ℝ) * loadNormIn p S k ^ k := by
  have := hind.isProbabilityMeasure
  have hint := integrable_natCast_collisionCountIn (fun j ↦ (hX j).aemeasurable) S m k
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ Nat.cast_nonneg (collisionCountIn X S m k ω)) hint (1 : ℝ)
  have hset : {ω | k ≤ maxLoadIn X S m ω} = {ω | (1 : ℝ) ≤ collisionCountIn X S m k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Nat.one_le_cast]
    exact le_maxLoadIn_iff_one_le_collisionCountIn X S hk m ω
  rw [hset, ← one_mul (P.real _)]
  exact hmarkov.trans_eq (integral_collisionCountIn_eq hind hX S m hk)

/-- Restricted-subset collision upper bound specialized to the canonical product probability
measure `canonicalBallsMeasure p`. -/
theorem measureReal_maxLoadIn_ge_le_canonicalBallsMeasure [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) (m : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    (canonicalBallsMeasure p).real
      {ω : ℕ → ι | k ≤ maxLoadIn (fun j x ↦ x j) S m ω} ≤
      (m.choose k : ℝ) * loadNormIn p S k ^ k :=
  measureReal_maxLoadIn_ge_le (iIndepFun_eval_canonicalBallsMeasure p)
    (hasLaw_eval_canonicalBallsMeasure p) S m hk

/-- Collision upper bound: for `1 ≤ k` and i.i.d. categorical throws with distribution `p`, the
probability that the maximum bin load is at least `k` is at most `m.choose k * loadNorm p k ^ k`. -/
theorem prop_collision_upper [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι}
    {X : ℕ → Ω → ι} (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | k ≤ maxLoad X m ω} ≤ (m.choose k : ℝ) * loadNorm p k ^ k := by
  have hset : {ω | k ≤ maxLoad X m ω} = {ω | k ≤ maxLoadIn X Finset.univ m ω} := by
    ext ω; simp [maxLoad_def]
  rw [hset, loadNorm_def]
  exact measureReal_maxLoadIn_ge_le hind hX Finset.univ m hk

/-- Collision upper bound specialized to the canonical product probability measure
`canonicalBallsMeasure p`. -/
theorem prop_collision_upper_canonicalBallsMeasure [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : Convexity.StdSimplex ℝ≥0 ι) (m : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    (canonicalBallsMeasure p).real
      {ω : ℕ → ι | k ≤ maxLoad (fun j x ↦ x j) m ω} ≤
      (m.choose k : ℝ) * loadNorm p k ^ k :=
  prop_collision_upper (iIndepFun_eval_canonicalBallsMeasure p)
    (hasLaw_eval_canonicalBallsMeasure p) m hk

end UpperBound

/-! ### Non-vacuity witnesses -/

section Witnesses

private lemma measureReal_two_collision_pos {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : Convexity.StdSimplex ℝ≥0 ι) (S : Finset ι) {i : ι}
    (hi : i ∈ S) (hi_pos : 0 < p.weights i) {m : ℕ} (hm : 2 ≤ m) :
    0 < (canonicalBallsMeasure p).real
      {ω : ℕ → ι | 2 ≤ maxLoadIn (fun j x ↦ x j) S m ω} := by
  let T : Finset ℕ := {0, 1}
  have hsub : (⋂ j ∈ T, (fun ω : ℕ → ι ↦ ω j) ⁻¹' {i}) ⊆
      {ω : ℕ → ι | 2 ≤ maxLoadIn (fun j x ↦ x j) S m ω} := by
    intro ω hω
    have h0 : ω 0 = i := Set.mem_singleton_iff.mp (Set.mem_iInter₂.mp hω 0 (by simp [T]))
    have h1 : ω 1 = i := Set.mem_singleton_iff.mp (Set.mem_iInter₂.mp hω 1 (by simp [T]))
    refine (le_maxLoadIn_iff (fun j x ↦ x j) S (by decide : 1 ≤ 2) m ω).mpr ⟨i, hi, ?_⟩
    classical
    rw [binLoad_def]
    have hpair : ({0, 1} : Finset ℕ) ⊆ (Finset.range m).filter fun j ↦ ω j = i := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩
    calc
      2 = ({0, 1} : Finset ℕ).card := by decide
      _ ≤ ((Finset.range m).filter fun j ↦ ω j = i).card := Finset.card_le_card hpair
  have hmeas_inter : (canonicalBallsMeasure p) (⋂ j ∈ T, (fun ω : ℕ → ι ↦ ω j) ⁻¹' {i}) =
      (p.weights i : ℝ≥0∞) ^ 2 := by
    rw [(iIndepFun_eval_canonicalBallsMeasure p).measure_inter_preimage_eq_mul T
      (sets := fun _ ↦ {i}) (fun _ _ ↦ measurableSet_singleton i)]
    have hj : ∀ j, (canonicalBallsMeasure p) ((fun ω : ℕ → ι ↦ ω j) ⁻¹' {i}) =
        (p.weights i : ℝ≥0∞) := fun j ↦ by
      have hpre : (fun ω : ℕ → ι ↦ ω j) ⁻¹' {i} = {ω | ω j = i} := rfl
      rw [hpre, (hasLaw_eval_canonicalBallsMeasure p j).measure_eq (measurableSet_singleton i)]
      simp
    simp_rw [hj, Finset.prod_const]
    have hcard : T.card = 2 := by decide
    rw [hcard]
  have hpos_real : (0 : ℝ) < (canonicalBallsMeasure p).real
      (⋂ j ∈ T, (fun ω : ℕ → ι ↦ ω j) ⁻¹' {i}) := by
    rw [measureReal_def, hmeas_inter, ENNReal.toReal_pow, ENNReal.coe_toReal]
    positivity
  exact hpos_real.trans_le (measureReal_mono hsub)

/-- Intended-domain witness on `Fin 4` with `uniformSimplex 4`, `m = 3`, and `k = 2`, showing
that `prop_collision_upper_canonicalBallsMeasure` is nontrivial (`0 < P.real ≤ 3 / 4 < 1`). -/
theorem exists_collision_upper_fin4_uniform_witness :
    let p := uniformSimplex 4
    let P := canonicalBallsMeasure p
    0 < P.real {ω : ℕ → Fin 4 | 2 ≤ maxLoad (fun j x ↦ x j) 3 ω} ∧
      P.real {ω : ℕ → Fin 4 | 2 ≤ maxLoad (fun j x ↦ x j) 3 ω} ≤
        ((3 : ℕ).choose 2 : ℝ) * loadNorm p 2 ^ 2 ∧
      ((3 : ℕ).choose 2 : ℝ) * loadNorm p 2 ^ 2 = 3 / 4 := by
  let p := uniformSimplex 4
  have hpos_w : 0 < p.weights 0 := by simp [p]
  have hpos : 0 < (canonicalBallsMeasure p).real
      {ω : ℕ → Fin 4 | 2 ≤ maxLoad (fun j x ↦ x j) 3 ω} := by
    simpa only [maxLoad_def] using
      measureReal_two_collision_pos p Finset.univ (Finset.mem_univ 0) hpos_w (by decide)
  have hub : (canonicalBallsMeasure p).real
      {ω : ℕ → Fin 4 | 2 ≤ maxLoad (fun j x ↦ x j) 3 ω} ≤
      ((3 : ℕ).choose 2 : ℝ) * loadNorm p 2 ^ 2 := by
    simpa only [Nat.cast_ofNat] using
      prop_collision_upper_canonicalBallsMeasure p 3 (by decide : 1 ≤ 2)
  have hval : ((3 : ℕ).choose 2 : ℝ) * loadNorm p 2 ^ 2 = 3 / 4 := by
    have hpow : loadNorm p 2 ^ 2 = 1 / 4 := by
      rw [← Real.rpow_two, loadNorm_rpow p zero_lt_two, Fin.sum_univ_four]
      simp [p]
      norm_num
    rw [hpow]
    norm_num
  exact ⟨hpos, hub, hval⟩

/-- Intended-domain witness on `Fin 3` with non-uniform weights `(1/2, 1/3, 1/6)` and restricted
subset `S = {1, 2}` at `m = 3, k = 2`, showing that `measureReal_maxLoadIn_ge_le` gives the
nontrivial bound `0 < P.real ≤ 5 / 12 < 1`. -/
theorem exists_collision_upper_fin3_restricted_witness :
    ∃ p : Convexity.StdSimplex ℝ≥0 (Fin 3),
      p.weights 0 = 1 / 2 ∧ p.weights 1 = 1 / 3 ∧ p.weights 2 = 1 / 6 ∧
      let S : Finset (Fin 3) := {1, 2}
      0 < (canonicalBallsMeasure p).real
        {ω : ℕ → Fin 3 | 2 ≤ maxLoadIn (fun j x ↦ x j) S 3 ω} ∧
      (canonicalBallsMeasure p).real
        {ω : ℕ → Fin 3 | 2 ≤ maxLoadIn (fun j x ↦ x j) S 3 ω} ≤
        ((3 : ℕ).choose 2 : ℝ) * loadNormIn p S 2 ^ 2 ∧
      ((3 : ℕ).choose 2 : ℝ) * loadNormIn p S 2 ^ 2 = 5 / 12 := by
  let w : Fin 3 → ℝ≥0 := ![1 / 2, 1 / 3, 1 / 6]
  let p : Convexity.StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm w
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp [Fin.sum_univ_three, w]
        norm_num }
  have hp0 : p.weights 0 = 1 / 2 := by simp [p, w]
  have hp1 : p.weights 1 = 1 / 3 := by simp [p, w]
  have hp2 : p.weights 2 = 1 / 6 := by simp [p, w]
  let S : Finset (Fin 3) := {1, 2}
  have hpos_w1 : 0 < p.weights 1 := by rw [hp1]; norm_num
  have hpos : 0 < (canonicalBallsMeasure p).real
      {ω : ℕ → Fin 3 | 2 ≤ maxLoadIn (fun j x ↦ x j) S 3 ω} :=
    measureReal_two_collision_pos p S (by simp [S]) hpos_w1 (by decide)
  have hub : (canonicalBallsMeasure p).real
      {ω : ℕ → Fin 3 | 2 ≤ maxLoadIn (fun j x ↦ x j) S 3 ω} ≤
      ((3 : ℕ).choose 2 : ℝ) * loadNormIn p S 2 ^ 2 := by
    simpa only [Nat.cast_ofNat] using
      measureReal_maxLoadIn_ge_le_canonicalBallsMeasure p S 3 (by decide : 1 ≤ 2)
  have hval : ((3 : ℕ).choose 2 : ℝ) * loadNormIn p S 2 ^ 2 = 5 / 12 := by
    have hpow : loadNormIn p S 2 ^ 2 = 5 / 36 := by
      rw [← Real.rpow_two, loadNormIn_rpow p S zero_lt_two]
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      rw [show S = insert 1 {2} from rfl, Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      have h1r : (p.weights 1 : ℝ) = 1 / 3 := by rw [hp1]; norm_num
      have h2r : (p.weights 2 : ℝ) = 1 / 6 := by rw [hp2]; norm_num
      rw [h1r, h2r]
      norm_num
    rw [hpow]
    norm_num
  exact ⟨p, hp0, hp1, hp2, hpos, hub, hval⟩

end Witnesses

end Papers.arxiv_2205_14494
