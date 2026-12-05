module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.PrefixChebyshevBound

import Mathlib.Topology.Instances.Discrete

/-!
# Good Tail Events and Fiberwise Measure Lifts (`arXiv:2210.08543`)

Lean 4 formalization of the empirical-frequency tail events `empFreqSet`, `goodTailEvent`, and the
finite-fiber prefix-replacement lift measures `wordLift` and `liftMeasure`, supporting Step 2 of
Theorem 2 in A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`, `main.tex`, Section 2, lines 181–184,
before `\end{document}`), under standard Lean axioms.

## Main declarations
- `prefixCount_prepend_le`, `prefixCount_prepend_ge`
- `empFreqSet`, `measurableSet_empFreqSet`, `measure_compl_empFreqSet_eq_zero`,
  `prependPrefix_mem_empFreqSet_iff`
- `goodTailEvent`, `measurableSet_goodTailEvent`, `goodTailEvent_mono`,
  `prependPrefix_mem_goodTailEvent_iff`, `iUnion_goodTailEvent_eq`
- `wordLift`, `liftMeasure`, `liftMeasure_apply`, `wordLift_eq_of_mem_goodWordsOfCount`,
  `wordLift_apply_of_mem_goodWordsOfCount`, `wordLift_apply_eq_zero`,
  `wordLift_apply_inter_prefixCyl`, `liftMeasure_apply_prefixCyl_inter_shiftTail`

## Formalization notes
Uses the non-strict `offsetLatticeSequences` / `IsOffsetLatticePrefix` repair documented in
`LatticeSequences.lean` (`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### Prefix-count splitting, good tail events, and word lifts -/

/-- Prefix counts of `prependPrefix w t` up to `k ≤ n` count matches in `w` below `k`. -/
theorem prefixCount_prepend_le {P : Type*} [DecidableEq P] {n : ℕ}
    (w : Fin n → P) (t : ℕ → P) {k : ℕ} (hk : k ≤ n) (p : P) :
    prefixCount (prependPrefix w t) k p =
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k ∧ w i = p).card := by
  rw [prefixCount_def]
  refine Finset.card_bij (fun m hm ↦ ⟨m,
      lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hm).1) hk⟩)
    (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) fun i hi ↦ ?_
  · rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_range.mp hm.1,
      by simpa [prependPrefix_of_lt w t (lt_of_lt_of_le (Finset.mem_range.mp hm.1) hk)] using hm.2⟩
  · rw [Finset.mem_filter] at hi
    exact ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi.2.1, by simpa [prependPrefix_of_lt w t i.isLt] using hi.2.2⟩,
      Fin.eta _ _⟩

/-- Prefix counts of `prependPrefix w t` at `k ≥ n` split as
`wordCount w p + prefixCount t (k - n) p`. -/
theorem prefixCount_prepend_ge {P : Type*} {n : ℕ}
    (w : Fin n → P) (t : ℕ → P) {k : ℕ} (hk : n ≤ k) (p : P) :
    prefixCount (prependPrefix w t) k p = wordCount w p + prefixCount t (k - n) p := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero =>
    rw [Nat.add_zero, prefixCount_zero, Nat.add_zero, prefixCount_prepend_le w t le_rfl p,
      wordCount_def, count_prefixMultiset]
    congr 1; ext i; simp
  | succ m ih =>
    rw [← Nat.add_assoc, prefixCount_succ, ih, prependPrefix_add, prefixCount_succ, Nat.add_assoc]

/-- Set of sequences whose empirical frequencies equal `Λ`. -/
def empFreqSet {P : Type*} (Λ : P → ℝ) : Set (ℕ → P) :=
  { y | ∀ p : P, Tendsto (fun n : ℕ ↦ (prefixCount y n p : ℝ) / n) atTop (𝓝 (Λ p)) }

/-- Membership characterization for `empFreqSet`. -/
@[simp, grind =]
theorem mem_empFreqSet {P : Type*} {Λ : P → ℝ} {y : ℕ → P} :
    y ∈ empFreqSet Λ ↔
      ∀ p : P, Tendsto (fun n : ℕ ↦ (prefixCount y n p : ℝ) / n) atTop (𝓝 (Λ p)) := Iff.rfl

/-- `empFreqSet Λ` is measurable for countable `P` with measurable singletons. -/
theorem measurableSet_empFreqSet {P : Type*} [Countable P] [MeasurableSpace P]
    [MeasurableSingletonClass P] (Λ : P → ℝ) : MeasurableSet (empFreqSet Λ) := by
  have hchar : empFreqSet Λ = ⋂ (p : P) (k : ℕ), ⋃ M : ℕ, ⋂ n ≥ M,
      { y : ℕ → P | |(prefixCount y n p : ℝ) / n - Λ p| ≤ 1 / ((k : ℝ) + 1) } := by
    ext y
    simp only [mem_empFreqSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Metric.tendsto_atTop, Real.dist_eq]
    refine ⟨fun hy p k ↦ (hy p (1 / ((k : ℝ) + 1)) (by positivity)).imp fun M hM n hn ↦
      (hM n hn).le, fun hy p ε hε ↦ ?_⟩
    let k : ℕ := Nat.ceil (1 / ε)
    obtain ⟨M, hM⟩ := hy p k
    refine ⟨M, fun n hn ↦ (hM n hn).trans_lt ?_⟩
    have hk : 1 / ε < (k : ℝ) + 1 := (Nat.le_ceil (1 / ε)).trans_lt (lt_add_one _)
    exact (div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ hε).mp hk).trans_eq (mul_comm _ _))
  rw [hchar]
  refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun k ↦
    MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hcnt : Measurable fun y : ℕ → P ↦ (prefixCount y n p : ℝ) :=
    (measurable_from_top (α := ℕ) (β := ℝ)).comp (measurable_prefixCount' n p)
  exact measurableSet_le (continuous_abs.measurable.comp ((hcnt.div_const _).sub measurable_const))
    measurable_const

/-- `empFreqSet Λ` has full measure under any measure with empirical frequencies `Λ`. -/
theorem measure_compl_empFreqSet_eq_zero {P : Type*} [Countable P] [MeasurableSpace P]
    {μ : Measure (ℕ → P)} {Λ : P → ℝ} (hfreq : HasEmpiricalFreqs μ Λ) :
    μ (empFreqSet Λ)ᶜ = 0 :=
  ae_iff.mp (ae_all_iff.mpr ((hasEmpiricalFreqs_iff μ Λ).mp hfreq))

/-- Prepending equal-multiset finite prefixes preserves membership in `empFreqSet Λ`. -/
theorem prependPrefix_mem_empFreqSet_iff {P : Type*} {n : ℕ} {w₁ w₂ : Fin n → P}
    (hm : prefixMultiset w₁ = prefixMultiset w₂) (t : ℕ → P) (Λ : P → ℝ) :
    prependPrefix w₁ t ∈ empFreqSet Λ ↔ prependPrefix w₂ t ∈ empFreqSet Λ := by
  have heq : ∀ p : P, wordCount w₁ p = wordCount w₂ p := fun p ↦ by
    classical
    simp only [wordCount_def, hm]
  refine forall_congr' fun p ↦ tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [prefixCount_prepend_ge w₁ t hk p, prefixCount_prepend_ge w₂ t hk p, heq p]

/-- Tail event requiring empirical frequencies `Λ`, offset lattice inequalities for `n ≥ N`, and
`δ`-concentration of prefix counts for `m ≥ N`. -/
def goodTailEvent {P : Type*} [PartialOrder P] (Λ : P → ℝ) (k₀ : P → ℕ) (δ : ℝ)
    (N : ℕ) : Set (ℕ → P) :=
  empFreqSet Λ ∩
    ({ y | ∀ ⦃a b : P⦄, b < a → ∀ n ≥ N, prefixCount y n b + k₀ b ≤ prefixCount y n a + k₀ a } ∩
      { y | ∀ m ≥ N, ∀ p : P, |(prefixCount y m p : ℝ) - m * Λ p| ≤ δ * m })

/-- Membership characterization for `goodTailEvent`. -/
@[simp, grind =]
theorem mem_goodTailEvent {P : Type*} [PartialOrder P] {Λ : P → ℝ} {k₀ : P → ℕ} {δ : ℝ}
    {N : ℕ} {y : ℕ → P} :
    y ∈ goodTailEvent Λ k₀ δ N ↔
      y ∈ empFreqSet Λ ∧
        (∀ ⦃a b : P⦄, b < a → ∀ n ≥ N, prefixCount y n b + k₀ b ≤ prefixCount y n a + k₀ a) ∧
          (∀ m ≥ N, ∀ p : P, |(prefixCount y m p : ℝ) - m * Λ p| ≤ δ * m) := by
  simp only [goodTailEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- `goodTailEvent Λ k₀ δ N` is measurable for countable `P` with measurable singletons. -/
theorem measurableSet_goodTailEvent {P : Type*} [PartialOrder P] [Countable P]
    [MeasurableSpace P] [MeasurableSingletonClass P] (Λ : P → ℝ) (k₀ : P → ℕ) (δ : ℝ) (N : ℕ) :
    MeasurableSet (goodTailEvent Λ k₀ δ N) := by
  rw [goodTailEvent]
  refine (measurableSet_empFreqSet Λ).inter (MeasurableSet.inter ?_ ?_)
  · rw [show { y : ℕ → P | ∀ ⦃a b : P⦄, b < a → ∀ n ≥ N,
        prefixCount y n b + k₀ b ≤ prefixCount y n a + k₀ a } =
      ⋂ (a : P) (b : P) (_ : b < a) (n : ℕ) (_ : N ≤ n),
        { y : ℕ → P | prefixCount y n b + k₀ b ≤ prefixCount y n a + k₀ a } by ext y; simp]
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le ((measurable_prefixCount' n b).add measurable_const)
      ((measurable_prefixCount' n a).add measurable_const)
  · rw [show { y : ℕ → P | ∀ m ≥ N, ∀ p : P, |(prefixCount y m p : ℝ) - m * Λ p| ≤ δ * m } =
      ⋂ (m : ℕ) (_ : N ≤ m) (p : P),
        { y : ℕ → P | |(prefixCount y m p : ℝ) - m * Λ p| ≤ δ * m } by ext y; simp]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun p ↦ ?_
    have hcnt : Measurable fun y : ℕ → P ↦ (prefixCount y m p : ℝ) :=
      (measurable_from_top (α := ℕ) (β := ℝ)).comp (measurable_prefixCount' m p)
    exact measurableSet_le (continuous_abs.measurable.comp (hcnt.sub measurable_const))
      measurable_const

/-- `goodTailEvent` is monotone in the cutoff `N`. -/
theorem goodTailEvent_mono {P : Type*} [PartialOrder P] (Λ : P → ℝ) (k₀ : P → ℕ)
    (δ : ℝ) {M N : ℕ} (hMN : M ≤ N) :
    goodTailEvent Λ k₀ δ M ⊆ goodTailEvent Λ k₀ δ N := by
  intro y hy
  rw [mem_goodTailEvent] at hy ⊢
  exact ⟨hy.1, fun _ _ hba n hn ↦ hy.2.1 hba n (hMN.trans hn),
    fun m hm p ↦ hy.2.2 m (hMN.trans hm) p⟩

/-- Prepending equal-multiset finite prefixes of length `n ≤ N` preserves
`goodTailEvent Λ k₀ δ N`. -/
theorem prependPrefix_mem_goodTailEvent_iff {P : Type*} [PartialOrder P]
    {Λ : P → ℝ} {k₀ : P → ℕ} {δ : ℝ} {n N : ℕ} (hnN : n ≤ N) {w₁ w₂ : Fin n → P}
    (hm : prefixMultiset w₁ = prefixMultiset w₂) (t : ℕ → P) :
    prependPrefix w₁ t ∈ goodTailEvent Λ k₀ δ N ↔
      prependPrefix w₂ t ∈ goodTailEvent Λ k₀ δ N := by
  have heq : ∀ p : P, wordCount w₁ p = wordCount w₂ p := fun p ↦ by
    classical
    simp only [wordCount_def, hm]
  simp only [mem_goodTailEvent]
  refine and_congr (prependPrefix_mem_empFreqSet_iff hm t Λ) (and_congr ?_ ?_)
  · refine forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun _ ↦
      forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
    rw [prefixCount_prepend_ge w₁ t (hnN.trans hk) b,
      prefixCount_prepend_ge w₁ t (hnN.trans hk) a,
      prefixCount_prepend_ge w₂ t (hnN.trans hk) b,
      prefixCount_prepend_ge w₂ t (hnN.trans hk) a, heq b, heq a]
  · refine forall_congr' fun m ↦ forall_congr' fun hm' ↦ forall_congr' fun p ↦ ?_
    rw [prefixCount_prepend_ge w₁ t (hnN.trans hm') p,
      prefixCount_prepend_ge w₂ t (hnN.trans hm') p, heq p]

/-- Increasing union of `goodTailEvent Λ k₀ δ (N₀ + K)` recovers `empFreqSet Λ`. -/
theorem iUnion_goodTailEvent_eq {P : Type*} [PartialOrder P] [Finite P]
    {Λ : P → ℝ} (hord : AgreesWithOrder Λ) (k₀ : P → ℕ) {δ : ℝ} (hδ : 0 < δ) (N₀ : ℕ) :
    (⋃ K : ℕ, goodTailEvent Λ k₀ δ (N₀ + K)) = empFreqSet Λ := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun _ _ hy ↦ (mem_goodTailEvent.mp hy).1)
    fun y hy ↦ ?_
  have hy' : ∀ p : P, Tendsto (fun n : ℕ ↦ (prefixCount y n p : ℝ) / n) atTop (𝓝 (Λ p)) :=
    mem_empFreqSet.mp hy
  have hclose_ev : ∀ p : P, ∀ᶠ m : ℕ in atTop,
      |(prefixCount y m p : ℝ) - m * Λ p| ≤ δ * m := fun p ↦ by
    filter_upwards [(Metric.tendsto_nhds.mp (hy' p) δ hδ), eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [Real.dist_eq] at hm
    have hmul : |(prefixCount y m p : ℝ) / m - Λ p| * m ≤ δ * m :=
      (mul_lt_mul_of_pos_right hm hm_pos).le
    have hrew : |(prefixCount y m p : ℝ) / m - Λ p| * m =
        |(prefixCount y m p : ℝ) - m * Λ p| := by
      calc |(prefixCount y m p : ℝ) / m - Λ p| * m
          = |(prefixCount y m p : ℝ) / m - Λ p| * |(m : ℝ)| := by rw [abs_of_pos hm_pos]
        _ = |((prefixCount y m p : ℝ) / m - Λ p) * m| := (abs_mul _ _).symm
        _ = |(prefixCount y m p : ℝ) - m * Λ p| := by
              rw [sub_mul, div_mul_cancel₀ _ hm_pos.ne', mul_comm (Λ p)]
    rwa [hrew] at hmul
  have hord_ev : ∀ q : { q : P × P // q.2 < q.1 }, ∀ᶠ n : ℕ in atTop,
      prefixCount y n q.1.2 + k₀ q.1.2 ≤ prefixCount y n q.1.1 + k₀ q.1.1 := by
    rintro ⟨⟨a, b⟩, hba⟩
    have hdiff : 0 < Λ a - Λ b := sub_pos.mpr ((agreesWithOrder_iff Λ).mp hord hba)
    let ε : ℝ := (Λ a - Λ b) / 2
    have hε : 0 < ε := half_pos hdiff
    have hev1 : ∀ᶠ n : ℕ in atTop,
        ε < (prefixCount y n a : ℝ) / n - (prefixCount y n b : ℝ) / n :=
      ((hy' a).sub (hy' b)).eventually (lt_mem_nhds (half_lt_self hdiff))
    filter_upwards [hev1, eventually_ge_atTop (Nat.ceil ((k₀ b : ℝ) / ε) + 1)] with n hn1 hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 1 ≤ n by omega)
    have hmul : ε * n < (prefixCount y n a : ℝ) - (prefixCount y n b : ℝ) := by
      have := mul_lt_mul_of_pos_right hn1 hn_pos
      rwa [← sub_div, div_mul_cancel₀ _ hn_pos.ne'] at this
    have hk_le : (k₀ b : ℝ) ≤ ε * n := by
      have hceil : (k₀ b : ℝ) / ε ≤ n :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _ |>.trans hn2))
      have := mul_le_mul_of_nonneg_right hceil hε.le
      rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at this
    have hka : (0 : ℝ) ≤ (k₀ a : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (by linarith :
      (prefixCount y n b : ℝ) + (k₀ b : ℝ) ≤ (prefixCount y n a : ℝ) + (k₀ a : ℝ))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (eventually_all.mpr hclose_ev)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (eventually_all.mpr hord_ev)
  refine Set.mem_iUnion.mpr ⟨M₁ + M₂, mem_goodTailEvent.mpr ⟨hy, fun a b hba n hn ↦
    hM₂ n (by omega) ⟨(a, b), hba⟩, fun m hm p ↦ hM₁ m (by omega) p⟩⟩

/-- Fiberwise transport of `μ` from a representative good word onto the cylinder of `w`. -/
def wordLift {P : Type*} [PartialOrder P] [Fintype P] [MeasurableSpace P]
    (Λ : P → ℝ) (k₀ : P → ℕ) (δ : ℝ) (μ : Measure (ℕ → P)) (N : ℕ) (w : Fin N → P) :
    Measure (ℕ → P) :=
  if h : (goodWordsOfCount k₀ N (wordCount w)).Nonempty then
    (μ.restrict (prefixCyl h.choose ∩ goodTailEvent Λ k₀ δ N)).map
      (prependPrefix w ∘ shiftTail N)
  else 0

/-- Definitional unfolding of `wordLift`. -/
theorem wordLift_def {P : Type*} [PartialOrder P] [Fintype P] [MeasurableSpace P]
    (Λ : P → ℝ) (k₀ : P → ℕ) (δ : ℝ) (μ : Measure (ℕ → P)) (N : ℕ) (w : Fin N → P) :
    wordLift Λ k₀ δ μ N w =
      if h : (goodWordsOfCount k₀ N (wordCount w)).Nonempty then
        (μ.restrict (prefixCyl h.choose ∩ goodTailEvent Λ k₀ δ N)).map
          (prependPrefix w ∘ shiftTail N)
      else 0 := by rfl

/-- Sum of `wordLift Λ k₀ δ μ N w` over all prefixes `w : Fin N → P`. -/
def liftMeasure {P : Type*} [PartialOrder P] [Fintype P] [MeasurableSpace P]
    (Λ : P → ℝ) (k₀ : P → ℕ) (δ : ℝ) (μ : Measure (ℕ → P)) (N : ℕ) : Measure (ℕ → P) :=
  ∑ w : Fin N → P, wordLift Λ k₀ δ μ N w

/-- Definitional unfolding of `liftMeasure`. -/
theorem liftMeasure_def {P : Type*} [PartialOrder P] [Fintype P] [MeasurableSpace P]
    (Λ : P → ℝ) (k₀ : P → ℕ) (δ : ℝ) (μ : Measure (ℕ → P)) (N : ℕ) :
    liftMeasure Λ k₀ δ μ N = ∑ w : Fin N → P, wordLift Λ k₀ δ μ N w := by rfl

/-- Pointwise evaluation of `liftMeasure`. -/
theorem liftMeasure_apply {P : Type*} [PartialOrder P] [Fintype P] [MeasurableSpace P]
    (Λ : P → ℝ) (k₀ : P → ℕ) (δ : ℝ) (μ : Measure (ℕ → P)) (N : ℕ) (A : Set (ℕ → P)) :
    liftMeasure Λ k₀ δ μ N A = ∑ w : Fin N → P, wordLift Λ k₀ δ μ N w A := by
  rw [liftMeasure_def, sum_apply]

/-- Independence of `wordLift` from the choice of good-word representative `u` under centrality. -/
theorem wordLift_eq_of_mem_goodWordsOfCount {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [DiscreteMeasurableSpace P] {Λ : P → ℝ} {k₀ : P → ℕ} {δ : ℝ}
    {μ : Measure (ℕ → P)} (hcent : IsOffsetLatticeCentral P k₀ μ) {N : ℕ}
    (w u : Fin N → P) (hu : u ∈ goodWordsOfCount k₀ N (wordCount w)) :
    wordLift Λ k₀ δ μ N w =
      (μ.restrict (prefixCyl u ∩ goodTailEvent Λ k₀ δ N)).map
        (prependPrefix w ∘ shiftTail N) := by
  classical
  have hne : (goodWordsOfCount k₀ N (wordCount w)).Nonempty := ⟨u, hu⟩
  rw [wordLift_def, dite_eq_left hne]
  let u₀ := hne.choose
  have hu₀ : u₀ ∈ goodWordsOfCount k₀ N (wordCount w) := hne.choose_spec
  have hmap_meas : Measurable (prependPrefix w ∘ shiftTail N) :=
    (measurable_prependPrefix w).comp (measurable_shiftTail N)
  ext A hA
  rw [Measure.map_apply hmap_meas hA, Measure.map_apply hmap_meas hA,
    Measure.restrict_apply (hmap_meas hA), Measure.restrict_apply (hmap_meas hA)]
  let B : Set (ℕ → P) := prependPrefix w ⁻¹' A ∩ prependPrefix w ⁻¹' goodTailEvent Λ k₀ δ N
  have hB : MeasurableSet B :=
    ((measurable_prependPrefix w) hA).inter
      ((measurable_prependPrefix w) (measurableSet_goodTailEvent Λ k₀ δ N))
  have hmult_wu : prefixMultiset w = prefixMultiset u :=
    Multiset.ext.mpr fun p ↦ by
      simpa [wordCount_def] using ((mem_goodWordsOfCount.mp hu).1 p).symm
  have hmult_wu₀ : prefixMultiset w = prefixMultiset u₀ :=
    Multiset.ext.mpr fun p ↦ by
      simpa [wordCount_def] using ((mem_goodWordsOfCount.mp hu₀).1 p).symm
  have hset_eq : ∀ {v : Fin N → P}, prefixMultiset w = prefixMultiset v →
      prependPrefix w ∘ shiftTail N ⁻¹' A ∩ (prefixCyl v ∩ goodTailEvent Λ k₀ δ N) =
        prefixCyl v ∩ (shiftTail N) ⁻¹' B := by
    intro v hmv; ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, B]
    refine ⟨fun ⟨hA', hcyl, hgood⟩ ↦ ⟨hcyl, hA', ?_⟩,
      fun ⟨hcyl, hA', hgood_w⟩ ↦ ⟨hA', hcyl, ?_⟩⟩
    · rw [prependPrefix_mem_goodTailEvent_iff le_rfl hmv, prependPrefix_shiftTail_eq hcyl]
      exact hgood
    · rw [← prependPrefix_shiftTail_eq hcyl]
      exact (prependPrefix_mem_goodTailEvent_iff le_rfl hmv _).mp hgood_w
  rw [hset_eq hmult_wu₀, hset_eq hmult_wu]
  exact ((isOffsetLatticeCentral_iff).mp hcent).2 N u₀ u
    (mem_goodWordsOfCount.mp hu₀).2 (mem_goodWordsOfCount.mp hu).2
    (hmult_wu₀.symm.trans hmult_wu) hB

/-- Explicit set evaluation of `wordLift` using any good word `u` matching `wordCount w`. -/
theorem wordLift_apply_of_mem_goodWordsOfCount {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [DiscreteMeasurableSpace P] {Λ : P → ℝ} {k₀ : P → ℕ} {δ : ℝ}
    {μ : Measure (ℕ → P)} (hcent : IsOffsetLatticeCentral P k₀ μ) {N : ℕ}
    (w u : Fin N → P) (hu : u ∈ goodWordsOfCount k₀ N (wordCount w)) {A : Set (ℕ → P)}
    (hA : MeasurableSet A) :
    wordLift Λ k₀ δ μ N w A =
      μ ((prependPrefix w ∘ shiftTail N) ⁻¹' A ∩ (prefixCyl u ∩ goodTailEvent Λ k₀ δ N)) := by
  have hmap : Measurable (prependPrefix w ∘ shiftTail N) :=
    (measurable_prependPrefix w).comp (measurable_shiftTail N)
  rw [wordLift_eq_of_mem_goodWordsOfCount hcent w u hu, Measure.map_apply hmap hA,
    Measure.restrict_apply (hmap hA)]

/-- Criterion for `wordLift Λ k₀ δ μ N w A = 0`. -/
theorem wordLift_apply_eq_zero {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] {Λ : P → ℝ} {k₀ : P → ℕ} {δ : ℝ}
    {μ : Measure (ℕ → P)} {N : ℕ} (w : Fin N → P) {A : Set (ℕ → P)} (hA : MeasurableSet A)
    (h0 : ∀ u ∈ goodWordsOfCount k₀ N (wordCount w), ∀ x ∈ prefixCyl u,
      x ∈ goodTailEvent Λ k₀ δ N → prependPrefix w (shiftTail N x) ∉ A) :
    wordLift Λ k₀ δ μ N w A = 0 := by
  by_cases hne : (goodWordsOfCount k₀ N (wordCount w)).Nonempty
  · rw [wordLift_def, dite_eq_left hne]
    have hmap : Measurable (prependPrefix w ∘ shiftTail N) :=
      (measurable_prependPrefix w).comp (measurable_shiftTail N)
    rw [Measure.map_apply hmap hA, Measure.restrict_apply (hmap hA)]
    convert measure_empty (μ := μ)
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
      Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hxA hcyl hgood ↦ h0 hne.choose hne.choose_spec x hcyl hgood hxA
  · simp [wordLift_def, hne]

/-- Intersecting with `prefixCyl w'` isolates the `w = w'` term of `wordLift`. -/
theorem wordLift_apply_inter_prefixCyl {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [MeasurableSpace P] [DiscreteMeasurableSpace P] (Λ : P → ℝ) (k₀ : P → ℕ) (δ : ℝ)
    (μ : Measure (ℕ → P)) (N : ℕ) (w w' : Fin N → P) {A : Set (ℕ → P)} (hA : MeasurableSet A) :
    wordLift Λ k₀ δ μ N w (A ∩ prefixCyl w') =
      if w = w' then wordLift Λ k₀ δ μ N w A else 0 := by
  by_cases hww : w = w'
  · subst hww; rw [ite_eq_left rfl]
    by_cases hne : (goodWordsOfCount k₀ N (wordCount w)).Nonempty
    · rw [wordLift_def, dite_eq_left hne]
      have hmap : Measurable (prependPrefix w ∘ shiftTail N) :=
        (measurable_prependPrefix w).comp (measurable_shiftTail N)
      rw [Measure.map_apply hmap (hA.inter (measurableSet_prefixCyl w)), Measure.map_apply hmap hA,
        show (prependPrefix w ∘ shiftTail N) ⁻¹' (A ∩ prefixCyl w) =
          (prependPrefix w ∘ shiftTail N) ⁻¹' A from by ext x; simp]
    · simp [wordLift_def, hne]
  · rw [ite_eq_right hww]
    exact wordLift_apply_eq_zero w (hA.inter (measurableSet_prefixCyl w'))
      fun _ _ _ _ _ ⟨_, hx⟩ ↦ hww (funext fun i ↦
        (prependPrefix_of_lt w _ i.isLt).symm.trans (mem_prefixCyl.mp hx i))

/-- Cylinder-tail evaluation of `liftMeasure`. -/
theorem liftMeasure_apply_prefixCyl_inter_shiftTail {P : Type*} [PartialOrder P]
    [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] (Λ : P → ℝ) (k₀ : P → ℕ)
    (δ : ℝ) (μ : Measure (ℕ → P)) (N : ℕ) (w : Fin N → P) {B : Set (ℕ → P)}
    (hB : MeasurableSet B) :
    liftMeasure Λ k₀ δ μ N (prefixCyl w ∩ (shiftTail N) ⁻¹' B) =
      if h : (goodWordsOfCount k₀ N (wordCount w)).Nonempty then
        μ (prefixCyl h.choose ∩ (shiftTail N) ⁻¹'
          (B ∩ prependPrefix w ⁻¹' goodTailEvent Λ k₀ δ N))
      else 0 := by
  classical
  rw [liftMeasure_apply, Set.inter_comm (prefixCyl w)]
  simp_rw [fun w' ↦ wordLift_apply_inter_prefixCyl Λ k₀ δ μ N w' w ((measurable_shiftTail N) hB)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hne : (goodWordsOfCount k₀ N (wordCount w)).Nonempty
  · rw [wordLift_def, dite_eq_left hne, dite_eq_left hne]
    have hmult : prefixMultiset w = prefixMultiset hne.choose := Multiset.ext.mpr fun p ↦ by
      simpa [wordCount_def] using ((mem_goodWordsOfCount.mp hne.choose_spec).1 p).symm
    have hmap : Measurable (prependPrefix w ∘ shiftTail N) :=
      (measurable_prependPrefix w).comp (measurable_shiftTail N)
    rw [Measure.map_apply hmap ((measurable_shiftTail N) hB),
      Measure.restrict_apply (hmap ((measurable_shiftTail N) hB))]
    congr 1; ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, shiftTail_prependPrefix]
    exact ⟨fun ⟨hxB, hcyl, hg⟩ ↦ ⟨hcyl, hxB, by
        rwa [prependPrefix_mem_goodTailEvent_iff le_rfl hmult, prependPrefix_shiftTail_eq hcyl]⟩,
      fun ⟨hcyl, hxB, hgw⟩ ↦ ⟨hxB, hcyl, by
        rw [← prependPrefix_shiftTail_eq hcyl]
        exact (prependPrefix_mem_goodTailEvent_iff le_rfl hmult _).mp hgw⟩⟩
  · simp [wordLift_def, hne]

end Papers.arxiv_2210_08543
