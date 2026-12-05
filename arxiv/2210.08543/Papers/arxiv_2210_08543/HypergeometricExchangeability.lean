module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.BernoulliPositivity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Discrete

/-!
# Frequency Necessity and Hypergeometric Identification (`arXiv:2210.08543`)

Lean 4 formalization of the necessity of order-compatibility for injective empirical spectra and
the hypergeometric identification of exchangeable central measures with empirical frequencies on
`ℕ → P`, supporting Theorem 2 of A. M. Vershik, *One-dimensional central measures on numberings
of ordered sets* (`arXiv:2210.08543v1`, `main.tex`, Section 2,
lines 156–184, before `\end{document}`), under standard Lean axioms:

1. **Frequency & order necessity**: `isProbabilityVector_of_hasEmpiricalFreqs`,
   `le_of_lt_of_offsetLatticeCentral_hasEmpiricalFreqs`,
   `agreesWithOrder_of_injective_of_offsetLatticeCentral`.
2. **Word-count & cylinder API**: `wordCount`, `wordsOfCount`, `countEvent`,
   `card_perm_word_fiber_and_total`, `prod_sub_mul_factorial`.
3. **Hypergeometric identification on `P^∞`**:
   `eq_bernoulliSeqMeasure_of_isSeqCentral_hasEmpiricalFreqs` — any central (`IsSeqCentral`)
   probability measure on `ℕ → P` with empirical frequencies `Λ` equals `bernoulliSeqMeasure hΛ`.

## Formalization notes
Uses the non-strict `offsetLatticeSequences` / `latticeSequences` repair documented in
`LatticeSequences.lean` (`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Necessity of frequency and order properties -/

section FrequencyNecessity

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If a probability measure `μ` on `ℕ → P` (`P` finite) has empirical frequencies `Λ`, then `Λ`
is a probability vector. -/
theorem isProbabilityVector_of_hasEmpiricalFreqs {P : Type*} [Fintype P] [MeasurableSpace P]
    {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ] {Λ : P → ℝ}
    (hΛ : HasEmpiricalFreqs μ Λ) : IsProbabilityVector Λ := by
  obtain ⟨x, hx⟩ := (ae_all_iff.mpr ((hasEmpiricalFreqs_iff μ Λ).mp hΛ)).exists
  rw [isProbabilityVector_iff]
  refine ⟨fun p ↦ ge_of_tendsto' (hx p) fun n ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  have hsum_one : Tendsto (fun n : ℕ ↦ ∑ p : P, (prefixCount x n p : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_prefixCount, div_self hn_ne]
  exact tendsto_nhds_unique (tendsto_sum_finset Finset.univ fun p _ ↦ hx p) hsum_one

/-- For any `k₀`-offset lattice central probability measure `μ` with empirical frequencies `Λ`,
`b < a` implies `Λ b ≤ Λ a`. -/
theorem le_of_lt_of_offsetLatticeCentral_hasEmpiricalFreqs {P : Type*} [PartialOrder P]
    [Countable P] [MeasurableSpace P] {k₀ : P → ℕ} {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) {Λ : P → ℝ} (hΛ : HasEmpiricalFreqs μ Λ)
    ⦃a b : P⦄ (hba : b < a) : Λ b ≤ Λ a := by
  have hcompl : μ (offsetLatticeSequences P k₀)ᶜ = 0 :=
    ((isSetCentral_iff _ μ).mp (isOffsetLatticeCentral_def P k₀ μ ▸ hcent)).1
  have hae_lat : ∀ᵐ x ∂μ, x ∈ offsetLatticeSequences P k₀ := ae_iff.mpr hcompl
  obtain ⟨x, hx_lat, hx_freq⟩ :=
    (hae_lat.and (ae_all_iff.mpr ((hasEmpiricalFreqs_iff μ Λ).mp hΛ))).exists
  have hlim_b :
      Tendsto (fun n : ℕ ↦ (prefixCount x n b : ℝ) / n + (k₀ b : ℝ) / n) atTop (𝓝 (Λ b)) := by
    simpa using (hx_freq b).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlim_a :
      Tendsto (fun n : ℕ ↦ (prefixCount x n a : ℝ) / n + (k₀ a : ℝ) / n) atTop (𝓝 (Λ a)) := by
    simpa using (hx_freq a).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine le_of_tendsto_of_tendsto' hlim_b hlim_a fun n ↦ ?_
  have hcnt : (prefixCount x n b : ℝ) + (k₀ b : ℝ) ≤ (prefixCount x n a : ℝ) + (k₀ a : ℝ) := by
    exact_mod_cast (isOffsetLatticeSeq_iff k₀ x).mp (mem_offsetLatticeSequences.mp hx_lat) hba n
  simpa [add_div] using div_le_div_of_nonneg_right hcnt (Nat.cast_nonneg n)

/-- If `μ` is `k₀`-offset lattice central with pairwise distinct empirical frequencies `Λ`, then
`Λ` agrees strictly with the partial order on `P`. -/
theorem agreesWithOrder_of_injective_of_offsetLatticeCentral {P : Type*} [PartialOrder P]
    [Countable P] [MeasurableSpace P] {k₀ : P → ℕ} {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) {Λ : P → ℝ} (hΛ : HasEmpiricalFreqs μ Λ)
    (hinj : Function.Injective Λ) : AgreesWithOrder Λ :=
  (agreesWithOrder_iff Λ).mpr fun _ _ hba ↦
    lt_of_le_of_ne (le_of_lt_of_offsetLatticeCentral_hasEmpiricalFreqs hcent hΛ hba)
      (fun h ↦ hba.ne (hinj h))

end FrequencyNecessity

/-! ### 2. Word-count combinatorics and hypergeometric identification -/

section HypergeometricIdentification

/-- Multiplicity of `p : P` in a finite prefix word `w : Fin n → P`. -/
def wordCount {P : Type*} {n : ℕ} (w : Fin n → P) (p : P) : ℕ :=
  let _ := Classical.decEq P
  Multiset.count p (prefixMultiset w)

/-- Definitional unfolding of `wordCount` using an explicit `DecidableEq` instance. -/
theorem wordCount_def {P : Type*} [DecidableEq P] {n : ℕ} (w : Fin n → P) (p : P) :
    wordCount w p = Multiset.count p (prefixMultiset w) := by
  simp only [wordCount]; congr!

/-- The word counts over all symbols in a finite alphabet `P` sum to `n`. -/
theorem sum_wordCount {P : Type*} [Fintype P] {n : ℕ} (w : Fin n → P) :
    ∑ p : P, wordCount w p = n := by
  classical
  simp only [wordCount_def, count_prefixMultiset, Finset.card_filter]
  rw [Finset.sum_comm]; simp

/-- Equal word counts determine equal prefix multisets. -/
theorem prefixMultiset_eq_of_wordCount {P : Type*} {n : ℕ} {w₁ w₂ : Fin n → P}
    (h : ∀ p : P, wordCount w₁ p = wordCount w₂ p) :
    prefixMultiset w₁ = prefixMultiset w₂ := by
  classical
  exact Multiset.ext.mpr fun p ↦ by simpa only [wordCount_def] using h p

/-- Cylinder sets of distinct length-`n` words are pairwise disjoint. -/
theorem prefixCyl_pairwiseDisjoint {P : Type*} (n : ℕ) (S : Set (Fin n → P)) :
    S.PairwiseDisjoint prefixCyl := fun _ _ _ _ hne ↦
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne (funext fun i ↦ (mem_prefixCyl.mp h1 i).symm.trans (mem_prefixCyl.mp h2 i))

/-- `prefixCount x n p` equals `wordCount` of the length-`n` prefix of `x`. -/
theorem prefixCount_eq_wordCount {P : Type*} (x : ℕ → P) (n : ℕ) (p : P) :
    prefixCount x n p = wordCount (fun i : Fin n ↦ x i) p := by
  classical
  rw [prefixCount_def, wordCount_def, count_prefixMultiset]
  exact Finset.card_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩)
    (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) fun i hi ↦
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩,
      Fin.eta _ _⟩

/-- Prefix counts on `prefixCyl w` agree with `wordCount w`. -/
theorem prefixCount_of_mem_prefixCyl {P : Type*} {n : ℕ} {w : Fin n → P} {x : ℕ → P}
    (hx : x ∈ prefixCyl w) (p : P) : prefixCount x n p = wordCount w p := by
  rw [prefixCount_eq_wordCount]; congr 1; exact funext (mem_prefixCyl.mp hx)

/-- Measurability of `x ↦ prefixCount x n a`. -/
theorem measurable_prefixCount' {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] (n : ℕ) (a : P) :
    Measurable fun x : ℕ → P ↦ prefixCount x n a := by
  classical
  rw [show (fun x : ℕ → P ↦ prefixCount x n a) =
      fun x ↦ ∑ k ∈ Finset.range n, if x k = a then (1 : ℕ) else 0 from
    funext fun x ↦ by rw [prefixCount_def, Finset.card_filter]]
  refine Finset.measurable_sum _ fun k _ ↦ Measurable.ite ?_ measurable_const measurable_const
  change MeasurableSet ((fun x : ℕ → P ↦ x k) ⁻¹' {a})
  exact (measurable_pi_apply k) (measurableSet_singleton a)

/-- Shifted index embedding `Fin (N - m) → Fin N` starting at offset `m ≤ N`. -/
def tailIndex {m N : ℕ} (hmN : m ≤ N) (j : Fin (N - m)) : Fin N := ⟨m + j.1, by omega⟩

/-- Value of `tailIndex` as a natural number. -/
@[simp]
theorem val_tailIndex {m N : ℕ} (hmN : m ≤ N) (j : Fin (N - m)) :
    (tailIndex hmN j : ℕ) = m + j.1 := by rfl

/-- `tailIndex hmN` is injective. -/
theorem tailIndex_injective {m N : ℕ} (hmN : m ≤ N) :
    Function.Injective (tailIndex hmN) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; simp only [val_tailIndex] at this; omega)

private theorem wordCount_split {P : Type*} {m N : ℕ} (hmN : m ≤ N) (w : Fin N → P) (p : P) :
    wordCount w p =
      wordCount (fun i : Fin m ↦ w (Fin.castLE hmN i)) p +
        wordCount (fun j : Fin (N - m) ↦ w (tailIndex hmN j)) p := by
  classical
  simp only [wordCount_def, count_prefixMultiset]
  have hpart : (Finset.univ : Finset (Fin N)) =
      (Finset.univ.image (Fin.castLE hmN)) ∪ (Finset.univ.image (tailIndex hmN)) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    rcases lt_or_ge (k : ℕ) m with hk | hk
    · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k - m, by omega⟩, Fin.ext (by simp; omega)⟩
  have hdisj : Disjoint ((Finset.univ.image (Fin.castLE hmN)).filter fun i ↦ w i = p)
      ((Finset.univ.image (tailIndex hmN)).filter fun i ↦ w i = p) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨j, _, h⟩
      have := congrArg Fin.val h; simp only [Fin.val_castLE, val_tailIndex] at this; omega
  rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint hdisj, Finset.filter_image,
    Finset.card_image_of_injective _ (Fin.castLE_injective hmN), Finset.filter_image,
    Finset.card_image_of_injective _ (tailIndex_injective hmN)]

/-- The finset of length-`N` words over `P` with prescribed symbol counts `c : P → ℕ`. -/
def wordsOfCount {P : Type*} [Fintype P] (N : ℕ) (c : P → ℕ) : Finset (Fin N → P) :=
  let _ := Classical.decEq P
  Finset.univ.filter fun w ↦ ∀ p : P, wordCount w p = c p

/-- Membership characterization for `wordsOfCount`. -/
@[simp, grind =]
theorem mem_wordsOfCount {P : Type*} [Fintype P] {n : ℕ} {c : P → ℕ} {w : Fin n → P} :
    w ∈ wordsOfCount n c ↔ ∀ p : P, wordCount w p = c p := by
  simp [wordsOfCount]

/-- `wordsOfCount n c` is nonempty whenever `∑ p, c p = n`. -/
theorem nonempty_wordsOfCount {P : Type*} [Fintype P] (n : ℕ) (c : P → ℕ)
    (hsum : ∑ p : P, c p = n) : (wordsOfCount n c).Nonempty := by
  classical
  let e : Fin n ≃ Σ p : P, Fin (c p) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hsum])
  refine ⟨fun i ↦ (e i).1, mem_wordsOfCount.mpr fun p ↦ ?_⟩
  rw [wordCount_def, count_prefixMultiset, ← Finset.card_fin (c p)]
  refine (Finset.card_bij (fun (j : Fin (c p)) _ ↦ e.symm ⟨p, j⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun _ _ _ _ h ↦ Fin.ext <|
      congrArg (fun s : Σ q : P, Fin (c q) ↦ (s.2 : ℕ)) (e.symm.injective h))
    (fun i hi ↦ ?_)).symm
  rcases h_eq : e i with ⟨q, k⟩
  have hq : q = p := by simpa [h_eq] using (Finset.mem_filter.mp hi).2
  subst hq; exact ⟨k, Finset.mem_univ _, by rw [← h_eq, e.symm_apply_apply]⟩

private def startWordsOfCount {P : Type*} [Fintype P] {m : ℕ} (w₀ : Fin m → P) (N : ℕ)
    (hmN : m ≤ N) (c : P → ℕ) : Finset (Fin N → P) :=
  let _ := Classical.decEq P
  (wordsOfCount N c).filter fun w ↦ ∀ i : Fin m, w (Fin.castLE hmN i) = w₀ i

private theorem mem_startWordsOfCount {P : Type*} [Fintype P] {m : ℕ} {w₀ : Fin m → P} {N : ℕ}
    {hmN : m ≤ N} {c : P → ℕ} {w : Fin N → P} :
    w ∈ startWordsOfCount w₀ N hmN c ↔
      w ∈ wordsOfCount N c ∧ ∀ i : Fin m, w (Fin.castLE hmN i) = w₀ i := by
  simp [startWordsOfCount]

/-- Event of sequences `y : ℕ → P` whose length-`N` prefix has symbol counts `c`. -/
def countEvent {P : Type*} (N : ℕ) (c : P → ℕ) : Set (ℕ → P) :=
  { y | ∀ p : P, prefixCount y N p = c p }

/-- Membership characterization for `countEvent`. -/
@[simp, grind =]
theorem mem_countEvent {P : Type*} {N : ℕ} {c : P → ℕ} {y : ℕ → P} :
    y ∈ countEvent N c ↔ ∀ p : P, prefixCount y N p = c p := Iff.rfl

/-- `countEvent N c` is measurable when `P` is countable with measurable singletons. -/
theorem measurableSet_countEvent {P : Type*} [Countable P] [MeasurableSpace P]
    [MeasurableSingletonClass P] (N : ℕ) (c : P → ℕ) : MeasurableSet (countEvent N c) := by
  rw [show countEvent N c = ⋂ p : P, { y | prefixCount y N p = c p } by ext y; simp]
  exact MeasurableSet.iInter fun p ↦
    measurableSet_eq_fun (measurable_prefixCount' N p) measurable_const

/-- Distinct count vectors yield disjoint `countEvent` sets. -/
theorem pairwiseDisjoint_countEvent {P : Type*} (N : ℕ) (C : Finset (P → ℕ)) :
    (C : Set (P → ℕ)).PairwiseDisjoint (countEvent N) := fun _ _ _ _ hne ↦
  Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (funext fun p ↦ (h1 p).symm.trans (h2 p))

/-- The events `countEvent N c` over all realized word-count vectors partition `Set.univ`. -/
theorem iUnion_countEvent_univ {P : Type*} [Fintype P] (N : ℕ) :
    (⋃ c ∈ Finset.univ.image (fun w : Fin N → P ↦ wordCount w), countEvent N c) = Set.univ := by
  ext y; simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, mem_countEvent,
    Set.mem_univ, iff_true]
  exact ⟨fun p ↦ prefixCount y N p,
    ⟨fun i ↦ y i, funext fun p ↦ (prefixCount_eq_wordCount y N p).symm⟩, fun _ ↦ rfl⟩

/-- Orbit-stabilizer cardinality for the `Equiv.Perm (Fin n)` action on `wordsOfCount n c`. -/
theorem card_perm_word_fiber_and_total {P : Type*} [Fintype P] [DecidableEq P] (n : ℕ)
    (c : P → ℕ) {w_ref : Fin n → P} (hw_ref : w_ref ∈ wordsOfCount n c) :
    (∀ w ∈ wordsOfCount n c,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ : Equiv.Perm (Fin n) ↦ w_ref ∘ ⇑σ = w).card = ∏ p : P, (c p).factorial) ∧
      (wordsOfCount n c).card * ∏ p : P, (c p).factorial = n.factorial := by
  classical
  have hw_ref' : ∀ p : P, wordCount w_ref p = c p := mem_wordsOfCount.mp hw_ref
  have hfib_ref :
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ : Equiv.Perm (Fin n) ↦ w_ref ∘ ⇑σ = w_ref).card = ∏ p : P, (c p).factorial := by
    let eFib : { σ : Equiv.Perm (Fin n) // w_ref ∘ ⇑σ = w_ref } ≃
        ∀ p : P, Equiv.Perm { i : Fin n // w_ref i = p } :=
      { toFun := fun ⟨σ, hσ⟩ p ↦
          { toFun := fun i ↦ ⟨σ i.1, (congrFun hσ i.1).trans i.2⟩
            invFun := fun i ↦ ⟨σ.symm i.1, by
              have h0 := congrFun hσ (σ.symm i.1); dsimp only [Function.comp_apply] at h0
              rw [σ.apply_symm_apply] at h0; exact h0.symm.trans i.2⟩
            left_inv := fun i ↦ Subtype.ext (σ.symm_apply_apply i.1)
            right_inv := fun i ↦ Subtype.ext (σ.apply_symm_apply i.1) }
        invFun := fun ψ ↦
          ⟨(Equiv.sigmaFiberEquiv w_ref).symm.trans
              ((Equiv.sigmaCongrRight ψ).trans (Equiv.sigmaFiberEquiv w_ref)),
            funext fun i ↦ (ψ (w_ref i) ⟨i, rfl⟩).2⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext i; rfl
        right_inv := fun _ ↦ by ext p ⟨i, rfl⟩; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_pi]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Fintype.card_perm, Fintype.card_subtype, ← count_prefixMultiset w_ref p]
    exact congrArg Nat.factorial (by simpa [wordCount_def] using hw_ref' p)
  have hfib : ∀ w ∈ wordsOfCount n c,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ : Equiv.Perm (Fin n) ↦ w_ref ∘ ⇑σ = w).card =
        ∏ p : P, (c p).factorial := fun w hw ↦ by
    obtain ⟨τ, hτ⟩ := (prefixMultiset_eq_iff_exists_perm w_ref w).mp
      (prefixMultiset_eq_of_wordCount fun p ↦ (hw_ref' p).trans (mem_wordsOfCount.mp hw p).symm)
    rw [← hfib_ref]
    exact Finset.card_bij (fun σ _ ↦ σ * τ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦
        (congrFun (Finset.mem_filter.mp hσ).2 (τ i)).trans (congrFun hτ i).symm⟩)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun σ hσ ↦ ⟨σ * τ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦
        (congrFun (Finset.mem_filter.mp hσ).2 (τ⁻¹ i)).trans
          (by simpa using congrFun hτ (τ⁻¹ i))⟩, inv_mul_cancel_right σ τ⟩)
  have htot := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) ↦ w_ref ∘ ⇑σ)
    (s := Finset.univ) (t := wordsOfCount n c) fun σ _ ↦ mem_wordsOfCount.mpr fun p ↦ by
      simpa only [wordCount_def, prefixMultiset_comp_perm] using hw_ref' p
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at htot
  exact ⟨hfib, htot.symm⟩

private theorem card_startWordsOfCount_eq {P : Type*} [Fintype P] {m : ℕ} (w₀ : Fin m → P)
    (N : ℕ) (hmN : m ≤ N) (c : P → ℕ) (hle : ∀ p : P, wordCount w₀ p ≤ c p) :
    (startWordsOfCount w₀ N hmN c).card =
      (wordsOfCount (N - m) (fun p ↦ c p - wordCount w₀ p)).card := by
  classical
  refine Finset.card_bij (fun w _ (j : Fin (N - m)) ↦ w (tailIndex hmN j))
    (fun w hw ↦ mem_wordsOfCount.mpr fun p ↦ by
      obtain ⟨hwc, hwp⟩ := mem_startWordsOfCount.mp hw
      have hsplit := wordCount_split hmN w p
      rw [show (fun i : Fin m ↦ w (Fin.castLE hmN i)) = w₀ from funext hwp,
        mem_wordsOfCount.mp hwc p] at hsplit
      have hle_p := hle p; omega)
    (fun w₁ hw₁ w₂ hw₂ h ↦ funext fun k ↦ by
      rcases lt_or_ge (k : ℕ) m with hk | hk
      · exact ((mem_startWordsOfCount.mp hw₁).2 ⟨k, hk⟩).trans
          ((mem_startWordsOfCount.mp hw₂).2 ⟨k, hk⟩).symm
      · have hq : k = tailIndex hmN ⟨k - m, by omega⟩ := Fin.ext (by simp; omega)
        rw [hq]; exact congrFun h ⟨k - m, by omega⟩)
    (fun u hu ↦ by
      let w : Fin N → P := fun k ↦ if hk : (k : ℕ) < m then w₀ ⟨k, hk⟩ else u ⟨k - m, by omega⟩
      have hws : (fun i : Fin m ↦ w (Fin.castLE hmN i)) = w₀ := funext fun i ↦ by simp [w, i.isLt]
      have hwt : (fun j : Fin (N - m) ↦ w (tailIndex hmN j)) = u :=
        funext fun j ↦ by simp [w]
      exact ⟨w, mem_startWordsOfCount.mpr ⟨mem_wordsOfCount.mpr fun p ↦ by
        rw [wordCount_split hmN w p, hws, hwt, mem_wordsOfCount.mp hu p,
          Nat.add_sub_of_le (hle p)], fun i ↦ congrFun hws i⟩, hwt⟩)

/-- Falling-factorial identity in `ℝ`: `(∏ j < b, (a - j)) * (a - b)! = a!` when `b ≤ a`. -/
theorem prod_sub_mul_factorial {a b : ℕ} (hba : b ≤ a) :
    (∏ j ∈ Finset.range b, ((a : ℝ) - j)) * ((a - b).factorial : ℝ) = (a.factorial : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hba' : b ≤ a := Nat.le_of_succ_le hba
    rw [Finset.prod_range_succ, mul_assoc, show ((a : ℝ) - b) * ((a - (b + 1)).factorial : ℝ) =
      ((a - b).factorial : ℝ) from by
        have hab : a - b = (a - (b + 1)) + 1 := by omega
        rw [← Nat.cast_sub hba', hab, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one],
      ih hba']

private def hypergeomRatio {P : Type*} [Fintype P] {m : ℕ} (w₀ : Fin m → P) (N : ℕ)
    (c : P → ℕ) : ℝ :=
  (∏ p : P, ∏ j ∈ Finset.range (wordCount w₀ p), (((c p : ℝ) - j) / N)) /
    (∏ k ∈ Finset.range m, (((N : ℝ) - k) / N))

private theorem hypergeomRatio_eq_card_div {P : Type*} [Fintype P] {m : ℕ} (w₀ : Fin m → P)
    {N : ℕ} (hmN : m ≤ N) {c : P → ℕ} (hne : (wordsOfCount N c).Nonempty) :
    hypergeomRatio w₀ N c =
      ((startWordsOfCount w₀ N hmN c).card : ℝ) / ((wordsOfCount N c).card : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hstart : startWordsOfCount w₀ N hmN c = wordsOfCount N c := by
      ext w; simp [startWordsOfCount]
    have hwc : ∀ p : P, wordCount w₀ p = 0 := fun p ↦ by simp [wordCount_def, count_prefixMultiset]
    have hne' : ((wordsOfCount N c).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
    simp [hypergeomRatio, hwc, hstart, div_self hne']
  · have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hm_pos hmN).ne'
    have hnum_pow :
        (∏ p : P, ∏ j ∈ Finset.range (wordCount w₀ p), (((c p : ℝ) - j) / N)) * (N : ℝ) ^ m =
          ∏ p : P, ∏ j ∈ Finset.range (wordCount w₀ p), ((c p : ℝ) - j) := by
      rw [show (N : ℝ) ^ m = ∏ p : P, (N : ℝ) ^ wordCount w₀ p by
          rw [Finset.prod_pow_eq_pow_sum, sum_wordCount], ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
          div_mul_cancel₀ _ (pow_ne_zero _ hN_ne)]
    have hden_pow : (∏ k ∈ Finset.range m, (((N : ℝ) - k) / N)) * (N : ℝ) ^ m =
        ∏ k ∈ Finset.range m, ((N : ℝ) - k) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        div_mul_cancel₀ _ (pow_ne_zero _ hN_ne)]
    rw [hypergeomRatio, ← mul_div_mul_right _ _ (pow_ne_zero m hN_ne), hnum_pow, hden_pow]
    by_cases hle : ∀ p : P, wordCount w₀ p ≤ c p
    · obtain ⟨w_ref, hw_ref⟩ := hne
      have hsum_c : ∑ p : P, c p = N := by
        simp_rw [← mem_wordsOfCount.mp hw_ref]; exact sum_wordCount w_ref
      obtain ⟨w_d, hw_d⟩ := nonempty_wordsOfCount (N - m) (fun p ↦ c p - wordCount w₀ p) <| by
        rw [Finset.sum_tsub_distrib _ (fun p _ ↦ hle p), hsum_c, sum_wordCount]
      have hfac1 : ((wordsOfCount N c).card : ℝ) * (∏ p : P, ((c p).factorial : ℝ)) =
          (N.factorial : ℝ) := by exact_mod_cast (card_perm_word_fiber_and_total N c hw_ref).2
      have hfac2 : ((startWordsOfCount w₀ N hmN c).card : ℝ) *
          (∏ p : P, ((c p - wordCount w₀ p).factorial : ℝ)) = ((N - m).factorial : ℝ) := by
        rw [card_startWordsOfCount_eq w₀ N hmN c hle]
        exact_mod_cast (card_perm_word_fiber_and_total (N - m) _ hw_d).2
      have hden_fac := prod_sub_mul_factorial hmN
      have hnum_fac : (∏ p : P, ∏ j ∈ Finset.range (wordCount w₀ p), ((c p : ℝ) - j)) *
          (∏ p : P, ((c p - wordCount w₀ p).factorial : ℝ)) = ∏ p : P, ((c p).factorial : ℝ) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ prod_sub_mul_factorial (hle p)
      have hden_ne : (∏ k ∈ Finset.range m, ((N : ℝ) - k)) ≠ 0 := fun h0 ↦
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N) <| by
          have := congrArg (· * ((N - m).factorial : ℝ)) h0; rwa [zero_mul, hden_fac] at this
      have hw_ne : ((wordsOfCount N c).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨w_ref, hw_ref⟩).ne'
      have hprod_ne : (∏ p : P, ((c p - wordCount w₀ p).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [div_eq_div_iff hden_ne hw_ne]
      apply mul_right_cancel₀ hprod_ne
      calc (∏ p : P, ∏ j ∈ Finset.range (wordCount w₀ p), ((c p : ℝ) - j)) *
              ((wordsOfCount N c).card : ℝ) * (∏ p : P, ((c p - wordCount w₀ p).factorial : ℝ))
          = ((wordsOfCount N c).card : ℝ) * ((∏ p : P, ∏ j ∈ Finset.range (wordCount w₀ p),
              ((c p : ℝ) - j)) * (∏ p : P, ((c p - wordCount w₀ p).factorial : ℝ))) := by ring
        _ = (N.factorial : ℝ) := by rw [hnum_fac, hfac1]
        _ = (∏ k ∈ Finset.range m, ((N : ℝ) - k)) * ((N - m).factorial : ℝ) := hden_fac.symm
        _ = ((startWordsOfCount w₀ N hmN c).card : ℝ) * (∏ k ∈ Finset.range m, ((N : ℝ) - k)) *
              (∏ p : P, ((c p - wordCount w₀ p).factorial : ℝ)) := by rw [← hfac2]; ring
    · push Not at hle; obtain ⟨p₀, hp₀⟩ := hle
      have hstart_empty : startWordsOfCount w₀ N hmN c = ∅ := by
        ext w; simp only [mem_startWordsOfCount, mem_wordsOfCount, Finset.notMem_empty,
          iff_false, not_and]
        intro hcw hw0
        have hle0 : wordCount w₀ p₀ ≤ wordCount w p₀ := by
          simp only [wordCount_def, count_prefixMultiset]
          exact Finset.card_le_card_of_injOn (Fin.castLE hmN)
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hw0 i).trans (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h ↦ Fin.castLE_injective hmN h)
        have hcw0 := hcw p₀; omega
      have hnum_zero : (∏ p : P, ∏ j ∈ Finset.range (wordCount w₀ p), ((c p : ℝ) - j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p₀)
          (Finset.prod_eq_zero (Finset.mem_range.mpr hp₀) (sub_self _))
      simp [hstart_empty, hnum_zero]

private theorem tendsto_prod_finset {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f n i) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Exchangeable identification with empirical frequencies (`arXiv:2210.08543`, Theorem 2)**:
any central probability measure `ν` on `ℕ → P` (`P` finite discrete) with empirical frequencies `Λ`
coincides with the i.i.d. Bernoulli product measure `bernoulliSeqMeasure hΛ`. -/
theorem eq_bernoulliSeqMeasure_of_isSeqCentral_hasEmpiricalFreqs {P : Type*} [Fintype P]
    [MeasurableSpace P] [DiscreteMeasurableSpace P] {Λ : P → ℝ} (hΛ : IsProbabilityVector Λ)
    {ν : Measure (ℕ → P)} [IsProbabilityMeasure ν] (hcent : IsSeqCentral ν)
    (hfreq : HasEmpiricalFreqs ν Λ) : ν = bernoulliSeqMeasure hΛ := by
  classical
  refine measure_eq_of_fin_marginals_eq fun m S _ ↦ ?_
  have hcyl_eq : ∀ w₀ : Fin m → P, ν (prefixCyl w₀) = bernoulliSeqMeasure hΛ (prefixCyl w₀) := by
    intro w₀
    rw [← ofReal_measureReal (measure_ne_top ν _),
      ← ofReal_measureReal (measure_ne_top (bernoulliSeqMeasure hΛ) _)]
    congr 1
    let g : ℕ → (ℕ → P) → ℝ := fun N y ↦
      if m ≤ N then hypergeomRatio w₀ N (fun p ↦ prefixCount y N p) else 0
    have hg_meas : ∀ N : ℕ, Measurable (g N) := fun N ↦ by
      by_cases hmN : m ≤ N
      · simp only [g, hmN, ↓reduceIte]
        exact Measurable.div (Finset.measurable_prod _ fun p _ ↦
          Finset.measurable_prod _ fun j _ ↦
            (((measurable_from_top.comp (measurable_prefixCount' N p)).sub
              measurable_const).div_const _))
          measurable_const
      · simp [g, hmN]
    have hg_bound : ∀ (N : ℕ) (y : ℕ → P), ‖g N y‖ ≤ (1 : ℝ) := fun N y ↦ by
      by_cases hmN : m ≤ N
      · simp only [g, hmN, ↓reduceIte, Real.norm_eq_abs]
        have hne : (wordsOfCount N (fun p ↦ prefixCount y N p)).Nonempty :=
          ⟨fun i : Fin N ↦ y i, mem_wordsOfCount.mpr fun p ↦ (prefixCount_eq_wordCount y N p).symm⟩
        rw [hypergeomRatio_eq_card_div w₀ hmN hne,
          abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)
      · simp [g, hmN]
    have hint_eq : ∀ N ≥ m, ∫ y, g N y ∂ν = ν.real (prefixCyl w₀) := fun N hmN ↦ by
      have hg_int : Integrable (g N) ν := (integrable_const (1 : ℝ)).mono'
        (hg_meas N).aestronglyMeasurable (ae_of_all _ (hg_bound N))
      simp only [g, hmN, ↓reduceIte] at hg_int ⊢
      let C : Finset (P → ℕ) := Finset.univ.image fun w : Fin N → P ↦ wordCount w
      have huniv_part : (Set.univ : Set (ℕ → P)) = ⋃ c ∈ C, countEvent N c :=
        (iUnion_countEvent_univ N).symm
      have hdisj_C := pairwiseDisjoint_countEvent N C
      have hmeas_C := measurableSet_countEvent (P := P) N
      have hterm : ∀ c ∈ C,
          ∫ y in countEvent N c, hypergeomRatio w₀ N (fun p ↦ prefixCount y N p) ∂ν =
            ν.real (prefixCyl w₀ ∩ countEvent N c) := fun c hc ↦ by
        rcases Finset.mem_image.mp hc with ⟨w_c, _, rfl⟩
        have hne_c : (wordsOfCount N (wordCount w_c)).Nonempty :=
          ⟨w_c, mem_wordsOfCount.mpr fun _ ↦ rfl⟩
        rw [setIntegral_congr_fun (hmeas_C _) (g := fun _ ↦ hypergeomRatio w₀ N (wordCount w_c))
          (fun y hy ↦ congrArg (hypergeomRatio w₀ N) (funext hy)), setIntegral_const,
          smul_eq_mul, hypergeomRatio_eq_card_div w₀ hmN hne_c, mul_comm]
        have hpart_w : countEvent N (wordCount w_c) =
            ⋃ w ∈ wordsOfCount N (wordCount w_c), prefixCyl w := by
          ext y; simp only [mem_countEvent, Set.mem_iUnion, mem_wordsOfCount, mem_prefixCyl]
          exact ⟨fun hy ↦ ⟨fun i ↦ y i, fun p ↦ (prefixCount_eq_wordCount y N p).symm.trans (hy p),
            fun _ ↦ rfl⟩, fun ⟨w, hw, hyw⟩ p ↦ by
            rw [prefixCount_eq_wordCount, show (fun i : Fin N ↦ y i) = w from funext hyw]
            exact hw p⟩
        have hpart_sw : prefixCyl w₀ ∩ countEvent N (wordCount w_c) =
            ⋃ w ∈ startWordsOfCount w₀ N hmN (wordCount w_c), prefixCyl w := by
          ext y; rw [Set.mem_inter_iff, hpart_w]
          simp only [Set.mem_iUnion, mem_prefixCyl, mem_startWordsOfCount]
          exact ⟨fun ⟨hy0, w, hw, hyw⟩ ↦ ⟨w, ⟨hw, fun i ↦ (hyw _).symm.trans (hy0 i)⟩, hyw⟩,
            fun ⟨w, ⟨hw, hws⟩, hyw⟩ ↦ ⟨fun i ↦ (hyw _).trans (hws i), w, hw, hyw⟩⟩
        have hcyl_const : ∀ w ∈ wordsOfCount N (wordCount w_c),
            ν.real (prefixCyl w) = ν.real (prefixCyl w_c) := fun w hw ↦ by
          have hmult := prefixMultiset_eq_of_wordCount (mem_wordsOfCount.mp hw)
          have heq := (isSeqCentral_iff ν).mp hcent N w w_c hmult MeasurableSet.univ
          simp only [Set.preimage_univ, Set.inter_univ] at heq
          rw [measureReal_def, measureReal_def, heq]
        have hmeas_sub : ∀ S : Finset (Fin N → P), S ⊆ wordsOfCount N (wordCount w_c) →
            ν.real (⋃ w ∈ S, prefixCyl w) = (S.card : ℝ) * ν.real (prefixCyl w_c) := fun S hS ↦ by
          rw [measureReal_biUnion_finset (μ := ν) (s := S)
              (prefixCyl_pairwiseDisjoint N (S : Set (Fin N → P)))
              fun w _ ↦ measurableSet_prefixCyl w,
            Finset.sum_congr rfl fun w hw ↦ hcyl_const w (hS hw), Finset.sum_const, nsmul_eq_mul]
        have hmeas_c := hpart_w ▸ hmeas_sub (wordsOfCount N (wordCount w_c)) Finset.Subset.rfl
        have hmeas_sc := hpart_sw ▸
          hmeas_sub (startWordsOfCount w₀ N hmN (wordCount w_c)) (Finset.filter_subset _ _)
        have hcard_ne : ((wordsOfCount N (wordCount w_c)).card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.mpr hne_c).ne'
        rw [hmeas_c, hmeas_sc, div_mul_eq_mul_div, mul_comm _ (ν.real (prefixCyl w_c)),
          ← mul_assoc, mul_div_cancel_right₀ _ hcard_ne, mul_comm]
      rw [← setIntegral_univ, huniv_part,
        integral_biUnion_finset C (fun c _ ↦ hmeas_C c) hdisj_C (fun _ _ ↦ hg_int.integrableOn),
        Finset.sum_congr rfl hterm, ← measureReal_biUnion_finset
          (fun c₁ h1 c₂ h2 hne ↦
            (hdisj_C h1 h2 hne).mono Set.inter_subset_right Set.inter_subset_right)
          (fun c _ ↦ (measurableSet_prefixCyl w₀).inter (hmeas_C c)),
        ← Set.inter_iUnion₂, ← huniv_part, Set.inter_univ]
    have hae_lim : ∀ᵐ y ∂ν, Tendsto (fun N : ℕ ↦ g N y) atTop (𝓝 (∏ i : Fin m, Λ (w₀ i))) := by
      filter_upwards [ae_all_iff.mpr ((hasEmpiricalFreqs_iff ν Λ).mp hfreq)] with y hy
      have hnum_lim : Tendsto (fun N : ℕ ↦ ∏ p : P, ∏ j ∈ Finset.range (wordCount w₀ p),
            (((prefixCount y N p : ℝ) - j) / N)) atTop
          (𝓝 (∏ p : P, ∏ j ∈ Finset.range (wordCount w₀ p), Λ p)) :=
        tendsto_prod_finset _ fun p _ ↦ tendsto_prod_finset _ fun j _ ↦ by
          simpa [sub_div] using
            (hy p).sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hden_lim : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range m, (((N : ℝ) - k) / N))
          atTop (𝓝 (∏ _ ∈ Finset.range m, (1 : ℝ))) :=
        tendsto_prod_finset _ fun k _ ↦ by
          have hsub : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (k : ℝ) / N) atTop (𝓝 1) := by
            simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          refine hsub.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with N hN
          rw [sub_div, div_self (by exact_mod_cast (show N ≠ 0 by omega) : (N : ℝ) ≠ 0)]
      have hprod_eq : (∏ p : P, ∏ _ ∈ Finset.range (wordCount w₀ p), Λ p) /
          (∏ _ ∈ Finset.range m, (1 : ℝ)) = ∏ i : Fin m, Λ (w₀ i) := by
        simp only [Finset.prod_const, Finset.card_range, one_pow, div_one, wordCount_def,
          count_prefixMultiset]
        rw [← Finset.prod_fiberwise_of_maps_to (g := w₀) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        exact Finset.prod_congr rfl fun p _ ↦ by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      refine ((hnum_lim.div hden_lim (by simp)).congr' ?_).trans (by rw [hprod_eq])
      filter_upwards [eventually_ge_atTop m] with N hmN; simp only [g, hmN, ↓reduceIte]; rfl
    have hlim_int : Tendsto (fun N : ℕ ↦ ∫ y, g N y ∂ν) atTop (𝓝 (∏ i : Fin m, Λ (w₀ i))) := by
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ (hg_meas N).aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun N ↦ ae_of_all _ (hg_bound N)) hae_lim
    have hlim_const : Tendsto (fun N : ℕ ↦ ∫ y, g N y ∂ν) atTop (𝓝 (ν.real (prefixCyl w₀))) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun N hmN ↦ (hint_eq N hmN).symm)
    rw [tendsto_nhds_unique hlim_const hlim_int, measureReal_def,
      bernoulliSeqMeasure_prefixCyl hΛ w₀,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hΛ.nonneg (w₀ i)),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hΛ.nonneg (w₀ i))]
  have hpre : prefixProj P m ⁻¹' S = ⋃ w₀ ∈ S.toFinite.toFinset, prefixCyl w₀ := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop,
      mem_prefixCyl]
    exact ⟨fun hx ↦ ⟨fun i ↦ x i, hx, fun _ ↦ rfl⟩,
      fun ⟨w₀, hw₀, hxw₀⟩ ↦ (show prefixProj P m x = w₀ from funext hxw₀) ▸ hw₀⟩
  rw [Measure.map_apply (measurable_prefixProj m) S.toFinite.measurableSet,
    Measure.map_apply (measurable_prefixProj m) S.toFinite.measurableSet, hpre,
    measure_biUnion_finset (prefixCyl_pairwiseDisjoint m _) fun w₀ _ ↦ measurableSet_prefixCyl w₀,
    measure_biUnion_finset (prefixCyl_pairwiseDisjoint m _) fun w₀ _ ↦ measurableSet_prefixCyl w₀]
  exact Finset.sum_congr rfl fun w₀ _ ↦ hcyl_eq w₀

end HypergeometricIdentification

end Papers.arxiv_2210_08543
