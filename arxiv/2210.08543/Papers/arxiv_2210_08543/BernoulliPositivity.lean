module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.CentralMeasures
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import PaperLib.Order.UpperLower.Covering
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bernoulli Positivity and Conditioned Central Measures (`arXiv:2210.08543`)

Formalization of Step 1 and the existence half of Step 2 in the proof of Theorem 2 from
A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`, `main.tex`, Section 2, lines 166–181,
before `\end{document}`), under standard Lean axioms:
1. **Probability vectors and Bernoulli sequence measures**: `IsProbabilityVector`, `bernoulliPMF`,
   `bernoulliProbMeasure`, `bernoulliSeqMeasure`, centrality, tail ergodicity, empirical
   frequencies, and cylinder-tail factorization (`infinitePi_prefixCyl_inter_shiftTail`).
2. **Pairwise decomposition**: `pairOffsetLatticeEvent`, `offsetLatticeSequences_eq_biInter_pair`,
   `latticeSequences_eq_biInter_pair`, and `offset_le_of_isOffsetLatticeSeq`.
3. **Strict Bernoulli positivity**: `exists_offsetLatticePrefix_margin`,
   `measure_offsetLatticeSequences_pos`, `measure_offsetLatticeSequences_pos_iff`,
   `measure_latticeSequences_pos`, and `measure_latticeSequences_fin2_pos`.
4. **Conditioned Bernoulli central measures**: `offsetLatticeBernoulliMeasure`,
   `latticeBernoulliMeasure`, centrality, tail ergodicity, and empirical frequencies.

-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Valid frequency systems, Bernoulli measures, and cylinder-tail factorization -/

section BernoulliMeasures

variable {P : Type*} [Fintype P] {Λ : P → ℝ}

/-- A real-valued assignment `Λ : P → ℝ` on a finite set `P` is a probability vector if its
entries are nonnegative and sum to `1`. -/
def IsProbabilityVector (Λ : P → ℝ) : Prop := (∀ p, 0 ≤ Λ p) ∧ ∑ p, Λ p = 1

/-- Unfolding characterization of `IsProbabilityVector`. -/
@[simp, grind =]
theorem isProbabilityVector_iff (Λ : P → ℝ) :
    IsProbabilityVector Λ ↔ (∀ p, 0 ≤ Λ p) ∧ ∑ p, Λ p = 1 := Iff.rfl

/-- Every entry of a probability vector is nonnegative. -/
theorem IsProbabilityVector.nonneg (hΛ : IsProbabilityVector Λ) (p : P) : 0 ≤ Λ p := hΛ.1 p

/-- The entries of a probability vector sum to `1`. -/
theorem IsProbabilityVector.sum_eq_one (hΛ : IsProbabilityVector Λ) : ∑ p, Λ p = 1 := hΛ.2

/-- Every entry of a probability vector is at most `1`. -/
theorem IsProbabilityVector.le_one (hΛ : IsProbabilityVector Λ) (p : P) : Λ p ≤ 1 :=
  (Finset.single_le_sum (fun q _ ↦ hΛ.1 q) (Finset.mem_univ p)).trans_eq hΛ.2

/-- Existence of a probability vector on `P` forces `P` to be nonempty. -/
theorem IsProbabilityVector.nonempty (hΛ : IsProbabilityVector Λ) : Nonempty P := by
  by_contra h; have : IsEmpty P := not_nonempty_iff.mp h; have hsum := hΛ.2; simp at hsum

/-- Every probability vector on a finite set has at least one strictly positive coordinate. -/
theorem IsProbabilityVector.exists_pos (hΛ : IsProbabilityVector Λ) : ∃ p : P, 0 < Λ p := by
  by_contra! hle
  have hzero : ∀ p : P, Λ p = 0 := fun p ↦ le_antisymm (hle p) (hΛ.1 p)
  have hsum := hΛ.2; simp [hzero] at hsum

/-- The `ℝ≥0∞`-valued entries of a probability vector sum to `1`. -/
theorem IsProbabilityVector.sum_ofReal_eq_one (hΛ : IsProbabilityVector Λ) :
    ∑ p : P, ENNReal.ofReal (Λ p) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hΛ.1 p), hΛ.2, ENNReal.ofReal_one]

/-- The probability mass function on `P` associated with a probability vector `Λ`. -/
def bernoulliPMF (hΛ : IsProbabilityVector Λ) : PMF P :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (Λ p)) hΛ.sum_ofReal_eq_one

/-- Definitional unfolding of `bernoulliPMF`. -/
theorem bernoulliPMF_def (hΛ : IsProbabilityVector Λ) :
    bernoulliPMF hΛ = PMF.ofFintype (fun p ↦ ENNReal.ofReal (Λ p)) hΛ.sum_ofReal_eq_one := by rfl

/-- Pointwise evaluation of `bernoulliPMF`. -/
@[simp]
theorem bernoulliPMF_apply (hΛ : IsProbabilityVector Λ) (p : P) :
    bernoulliPMF hΛ p = ENNReal.ofReal (Λ p) := by rw [bernoulliPMF_def, PMF.ofFintype_apply]

variable [MeasurableSpace P]

/-- The single-coordinate `ProbabilityMeasure` on `P` with probability vector `Λ`. -/
def bernoulliProbMeasure (hΛ : IsProbabilityVector Λ) : ProbabilityMeasure P :=
  ⟨(bernoulliPMF hΛ).toMeasure, inferInstance⟩

/-- Coercion of `bernoulliProbMeasure` to `Measure P`. -/
theorem coe_bernoulliProbMeasure (hΛ : IsProbabilityVector Λ) :
    (bernoulliProbMeasure hΛ : Measure P) = (bernoulliPMF hΛ).toMeasure := by rfl

/-- The i.i.d. Bernoulli product measure `μ_Λ` on `ℕ → P` with law `bernoulliProbMeasure hΛ`. -/
def bernoulliSeqMeasure (hΛ : IsProbabilityVector Λ) : Measure (ℕ → P) :=
  Measure.infinitePi fun _ : ℕ ↦ (bernoulliProbMeasure hΛ : Measure P)

/-- Definitional unfolding of `bernoulliSeqMeasure`. -/
theorem bernoulliSeqMeasure_def (hΛ : IsProbabilityVector Λ) :
    bernoulliSeqMeasure hΛ =
      Measure.infinitePi fun _ : ℕ ↦ (bernoulliProbMeasure hΛ : Measure P) := by rfl

/-- `bernoulliSeqMeasure hΛ` is a probability measure on `ℕ → P`. -/
instance instIsProbabilityMeasureBernoulliSeqMeasure (hΛ : IsProbabilityVector Λ) :
    IsProbabilityMeasure (bernoulliSeqMeasure hΛ) := by rw [bernoulliSeqMeasure_def]; infer_instance

/-- Singleton real masses of a `ProbabilityMeasure` on a finite space form a probability vector. -/
theorem isProbabilityVector_measureReal_singleton [MeasurableSingletonClass P]
    (Q : ProbabilityMeasure P) :
    IsProbabilityVector fun p : P ↦ (Q : Measure P).real {p} := by
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  rw [sum_measureReal_singleton (μ := (Q : Measure P)) Finset.univ]; simp

/-- Measure of a singleton under `bernoulliProbMeasure`. -/
@[simp]
theorem bernoulliProbMeasure_singleton [MeasurableSingletonClass P]
    (hΛ : IsProbabilityVector Λ) (p : P) :
    (bernoulliProbMeasure hΛ : Measure P) {p} = ENNReal.ofReal (Λ p) := by
  rw [coe_bernoulliProbMeasure,
    (bernoulliPMF hΛ).toMeasure_apply_singleton p (measurableSet_singleton p), bernoulliPMF_apply]

/-- Real-valued measure of a singleton under `bernoulliProbMeasure`. -/
theorem bernoulliProbMeasure_real_singleton [MeasurableSingletonClass P]
    (hΛ : IsProbabilityVector Λ) (p : P) :
    (bernoulliProbMeasure hΛ : Measure P).real {p} = Λ p := by
  rw [measureReal_def, bernoulliProbMeasure_singleton, ENNReal.toReal_ofReal (hΛ.nonneg p)]

/-- Reconstructing `bernoulliProbMeasure` from the singleton real masses of `Q` recovers `Q`. -/
theorem bernoulliProbMeasure_measureReal_singleton [DiscreteMeasurableSpace P]
    (Q : ProbabilityMeasure P) :
    bernoulliProbMeasure (isProbabilityVector_measureReal_singleton Q) = Q := by
  apply Subtype.val_injective
  change (bernoulliProbMeasure (isProbabilityVector_measureReal_singleton Q) : Measure P) =
    (Q : Measure P)
  rw [coe_bernoulliProbMeasure, PMF.toMeasure_eq_iff_eq_toPMF]
  ext p; rw [bernoulliPMF_apply, Measure.toPMF_apply, ofReal_measureReal]

private theorem discreteMeasurableSpace_of_finite (α : Type*) [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : DiscreteMeasurableSpace α :=
  ⟨fun s ↦ s.toFinite.measurableSet⟩

/-- The Bernoulli sequence measure `bernoulliSeqMeasure hΛ` is central on `ℕ → P`. -/
theorem isSeqCentral_bernoulliSeqMeasure [MeasurableSingletonClass P]
    (hΛ : IsProbabilityVector Λ) : IsSeqCentral (bernoulliSeqMeasure hΛ) := by
  let _ : DiscreteMeasurableSpace P := discreteMeasurableSpace_of_finite P
  exact ((isSeqCentral_and_isTailErgodic_iff_infinitePi (μ := bernoulliSeqMeasure hΛ)).mpr
    ⟨bernoulliProbMeasure hΛ, bernoulliSeqMeasure_def hΛ⟩).1

/-- The Bernoulli sequence measure `bernoulliSeqMeasure hΛ` is tail ergodic on `ℕ → P`. -/
theorem isTailErgodic_bernoulliSeqMeasure [MeasurableSingletonClass P]
    (hΛ : IsProbabilityVector Λ) : IsTailErgodic (bernoulliSeqMeasure hΛ) := by
  let _ : DiscreteMeasurableSpace P := discreteMeasurableSpace_of_finite P
  exact ((isSeqCentral_and_isTailErgodic_iff_infinitePi (μ := bernoulliSeqMeasure hΛ)).mpr
    ⟨bernoulliProbMeasure hΛ, bernoulliSeqMeasure_def hΛ⟩).2

/-- Almost every sequence under `bernoulliSeqMeasure hΛ` has empirical frequencies `Λ`. -/
theorem hasEmpiricalFreqs_bernoulliSeqMeasure [MeasurableSingletonClass P]
    (hΛ : IsProbabilityVector Λ) : HasEmpiricalFreqs (bernoulliSeqMeasure hΛ) Λ := by
  rw [hasEmpiricalFreqs_iff, bernoulliSeqMeasure_def]; intro p
  simpa only [bernoulliProbMeasure_real_singleton] using
    (hasEmpiricalFreqs_iff _ _).mp (hasEmpiricalFreqs_infinitePi (bernoulliProbMeasure hΛ)) p

/-- Measure of a finite prefix cylinder `prefixCyl w` under an i.i.d. product measure `Q^{⊗ℕ}`. -/
theorem infinitePi_prefixCyl {α : Type*} [MeasurableSpace α] (Q : ProbabilityMeasure α)
    [MeasurableSingletonClass α] {n : ℕ} (w : Fin n → α) :
    (Measure.infinitePi fun _ : ℕ ↦ (Q : Measure α)) (prefixCyl w) =
      ∏ i : Fin n, (Q : Measure α) {w i} := by
  let t : (k : ℕ) → Set α := fun k ↦ if hk : k < n then {w ⟨k, hk⟩} else Set.univ
  have hcyl : prefixCyl w = Set.pi (Finset.range n : Set ℕ) t := by
    ext x; simp only [mem_prefixCyl, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
    exact ⟨fun hx k hk ↦ by simp [hk, hx ⟨k, hk⟩], fun hx i ↦ by simpa [i.isLt] using hx i.1 i.isLt⟩
  have hmeas : ∀ k ∈ Finset.range n, MeasurableSet (t k) := fun k hk ↦ by
    simp only [t, Finset.mem_range.mp hk, ↓reduceDIte]; exact measurableSet_singleton _
  rw [hcyl, Measure.infinitePi_pi (X := fun _ : ℕ ↦ α)
    (μ := fun _ : ℕ ↦ (Q : Measure α)) (s := Finset.range n) hmeas]
  refine Finset.prod_bij' (fun k hk ↦ (⟨k, Finset.mem_range.mp hk⟩ : Fin n))
    (fun i _ ↦ (i : ℕ)) (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ ↦ rfl) (fun i _ ↦ Fin.eta i i.isLt) fun k hk ↦ by simp [t, Finset.mem_range.mp hk]

/-- Prefix-tail product factorization for an i.i.d. product measure `Q^{⊗ℕ}` on `ℕ → α`. -/
theorem infinitePi_prefixCyl_inter_shiftTail {α : Type*} [MeasurableSpace α]
    (Q : ProbabilityMeasure α) [MeasurableSingletonClass α] {n : ℕ} (w : Fin n → α)
    {B : Set (ℕ → α)} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ℕ ↦ (Q : Measure α))
        (prefixCyl w ∩ (shiftTail n) ⁻¹' B) =
      (∏ i : Fin n, (Q : Measure α) {w i}) *
        (Measure.infinitePi fun _ : ℕ ↦ (Q : Measure α)) B := by
  let pairMap : (ℕ → α) → (Fin n → α) × (ℕ → α) := fun x ↦ (fun i ↦ x i, fun m ↦ x (n + m))
  have hpref : Measurable (fun x : ℕ → α ↦ fun i : Fin n ↦ x i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hpair_meas : Measurable pairMap :=
    hpref.prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (n + m))
  have hdisj : Disjoint (Set.range (Fin.val : Fin n → ℕ)) (Set.range fun m : ℕ ↦ n + m) := by
    rw [Set.disjoint_left]; rintro k ⟨i, rfl⟩ ⟨m, hm_eq⟩
    have hi := i.isLt; have hm : n + m = (i : ℕ) := hm_eq; omega
  have hmap := infinitePi_map_pair_comp (fun _ : ℕ ↦ (Q : Measure α))
    (e := (Fin.val : Fin n → ℕ)) (g := fun m : ℕ ↦ n + m) (add_right_injective n) hdisj
  have hshift_eq : (shiftTail n : (ℕ → α) → (ℕ → α)) = fun x m ↦ x (n + m) :=
    funext fun x ↦ funext fun m ↦ shiftTail_apply n x m
  have hpre : pairMap ⁻¹' ({w} ×ˢ B) = prefixCyl w ∩ (shiftTail n) ⁻¹' B := by
    ext x; simp [pairMap, mem_prefixCyl, hshift_eq, funext_iff]
  have hw_meas : MeasurableSet ({w} : Set (Fin n → α)) := measurableSet_singleton w
  rw [← hpre, ← Measure.map_apply hpair_meas (hw_meas.prod hB), hmap, Measure.prod_prod,
    Measure.map_apply hpref hw_meas]
  have hpref_cyl : (fun x : ℕ → α ↦ fun i : Fin n ↦ x i) ⁻¹' ({w} : Set (Fin n → α)) =
      prefixCyl w := by ext x; simp [mem_prefixCyl, funext_iff]
  rw [hpref_cyl, infinitePi_prefixCyl Q w]

/-- Explicit prefix-cylinder formula for `bernoulliSeqMeasure hΛ`. -/
theorem bernoulliSeqMeasure_prefixCyl [MeasurableSingletonClass P]
    (hΛ : IsProbabilityVector Λ) {n : ℕ} (w : Fin n → P) :
    bernoulliSeqMeasure hΛ (prefixCyl w) = ∏ i : Fin n, ENNReal.ofReal (Λ (w i)) := by
  simp [bernoulliSeqMeasure_def, infinitePi_prefixCyl]

/-- Prefix-tail factorization for `bernoulliSeqMeasure hΛ`. -/
theorem bernoulliSeqMeasure_prefixCyl_inter_shiftTail [MeasurableSingletonClass P]
    (hΛ : IsProbabilityVector Λ) {n : ℕ} (w : Fin n → P) {B : Set (ℕ → P)} (hB : MeasurableSet B) :
    bernoulliSeqMeasure hΛ (prefixCyl w ∩ (shiftTail n) ⁻¹' B) =
      (∏ i : Fin n, ENNReal.ofReal (Λ (w i))) * bernoulliSeqMeasure hΛ B := by
  simp [bernoulliSeqMeasure_def, infinitePi_prefixCyl_inter_shiftTail _ w hB]

/-- A finite prefix cylinder whose entries all have positive frequency has positive measure. -/
theorem bernoulliSeqMeasure_prefixCyl_pos [MeasurableSingletonClass P]
    (hΛ : IsProbabilityVector Λ) {n : ℕ} {w : Fin n → P} (hw : ∀ i : Fin n, 0 < Λ (w i)) :
    0 < bernoulliSeqMeasure hΛ (prefixCyl w) := by
  rw [bernoulliSeqMeasure_prefixCyl, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ (ENNReal.ofReal_pos.mpr (hw i)).ne'

end BernoulliMeasures

/-! ### 2. Pairwise lattice-event decomposition and offset monotonicity -/

section PairwiseDecomposition

/-- The event that the `k₀`-offset lattice inequality between `b` and `a` holds for all `n : ℕ`. -/
def pairOffsetLatticeEvent {P : Type*} (k₀ : P → ℕ) (a b : P) : Set (ℕ → P) :=
  { x | ∀ n : ℕ, prefixCount x n b + k₀ b ≤ prefixCount x n a + k₀ a }

/-- Definitional unfolding of `pairOffsetLatticeEvent`. -/
theorem pairOffsetLatticeEvent_def {P : Type*} (k₀ : P → ℕ) (a b : P) :
    pairOffsetLatticeEvent k₀ a b =
      { x | ∀ n : ℕ, prefixCount x n b + k₀ b ≤ prefixCount x n a + k₀ a } := by rfl

/-- Membership characterization of `pairOffsetLatticeEvent`. -/
@[simp, grind =]
theorem mem_pairOffsetLatticeEvent {P : Type*} {k₀ : P → ℕ} {a b : P} {x : ℕ → P} :
    x ∈ pairOffsetLatticeEvent k₀ a b ↔
      ∀ n : ℕ, prefixCount x n b + k₀ b ≤ prefixCount x n a + k₀ a := Iff.rfl

private theorem measurable_prefixCount {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] (n : ℕ) (a : P) :
    Measurable fun x : ℕ → P ↦ prefixCount x n a := by
  classical
  rw [show (fun x : ℕ → P ↦ prefixCount x n a) =
      fun x ↦ ∑ k ∈ Finset.range n, if x k = a then (1 : ℕ) else 0 from
    funext fun x ↦ by rw [prefixCount_def, Finset.card_filter]]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hpred : MeasurableSet { x : ℕ → P | x k = a } := by
    change MeasurableSet ((fun x : ℕ → P ↦ x k) ⁻¹' {a})
    exact (measurable_pi_apply k) (measurableSet_singleton a)
  exact Measurable.ite hpred measurable_const measurable_const

/-- Each pairwise offset lattice event is measurable when singletons are measurable. -/
theorem measurableSet_pairOffsetLatticeEvent {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] (k₀ : P → ℕ) (a b : P) :
    MeasurableSet (pairOffsetLatticeEvent k₀ a b) := by
  rw [show pairOffsetLatticeEvent k₀ a b =
      ⋂ n : ℕ, { x : ℕ → P | prefixCount x n b + k₀ b ≤ prefixCount x n a + k₀ a } by ext x; simp]
  exact MeasurableSet.iInter fun n ↦ measurableSet_le
    ((measurable_prefixCount n b).add measurable_const)
    ((measurable_prefixCount n a).add measurable_const)

/-- Decomposition of `offsetLatticeSequences P k₀` into pairwise events over `b < a`. -/
theorem offsetLatticeSequences_eq_biInter_pair (P : Type*) [PartialOrder P] (k₀ : P → ℕ) :
    offsetLatticeSequences P k₀ =
      ⋂ (a : P) (b : P) (_ : b < a), pairOffsetLatticeEvent k₀ a b := by ext x; simp

/-- Decomposition of `latticeSequences P` into zero-offset pairwise events over `b < a`. -/
theorem latticeSequences_eq_biInter_pair (P : Type*) [PartialOrder P] :
    latticeSequences P =
      ⋂ (a : P) (b : P) (_ : b < a), pairOffsetLatticeEvent (fun _ ↦ 0) a b := by
  rw [latticeSequences_eq_offset_zero]; exact offsetLatticeSequences_eq_biInter_pair P (fun _ ↦ 0)

/-- Evaluating the `k₀`-offset lattice condition at `n = 0` shows `b < a → k₀ b ≤ k₀ a`. -/
theorem offset_le_of_isOffsetLatticeSeq {P : Type*} [PartialOrder P] {k₀ : P → ℕ} {x : ℕ → P}
    (hx : IsOffsetLatticeSeq k₀ x) {a b : P} (hba : b < a) : k₀ b ≤ k₀ a := by
  simpa using (isOffsetLatticeSeq_iff k₀ x).mp hx hba 0

/-- If `k₀` violates `b < a → k₀ b ≤ k₀ a`, then `offsetLatticeSequences P k₀` is empty. -/
theorem offsetLatticeSequences_eq_empty_of_not_le {P : Type*} [PartialOrder P] {k₀ : P → ℕ}
    (hnot : ¬ ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a) : offsetLatticeSequences P k₀ = ∅ := by
  ext x; simp only [mem_offsetLatticeSequences, Set.mem_empty_iff_false, iff_false]
  exact fun hx ↦ hnot fun _ _ hba ↦ offset_le_of_isOffsetLatticeSeq hx hba

end PairwiseDecomposition

/-! ### 3. Bernoulli positivity on finite posets and on the two-point chain -/

section Positivity

private def tailGoodEvent {P : Type*} [PartialOrder P] (k₀ : P → ℕ) (M : ℕ) : Set (ℕ → P) :=
  { t | ∀ ⦃a b : P⦄, b < a → ∀ m, M ≤ m → prefixCount t m b + k₀ b ≤ prefixCount t m a }

private theorem measurableSet_tailGoodEvent {P : Type*} [PartialOrder P] [Countable P]
    [MeasurableSpace P] [MeasurableSingletonClass P] (k₀ : P → ℕ) (M : ℕ) :
    MeasurableSet (tailGoodEvent k₀ M) := by
  rw [show tailGoodEvent k₀ M = ⋂ (a : P) (b : P) (_ : b < a) (m : ℕ) (_ : M ≤ m),
      { t : ℕ → P | prefixCount t m b + k₀ b ≤ prefixCount t m a } by ext t; simp [tailGoodEvent]]
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le ((measurable_prefixCount m b).add measurable_const)
    (measurable_prefixCount m a)

private theorem exists_pos_tailGoodEvent {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [MeasurableSingletonClass P] {Λ : P → ℝ}
    (hΛ : IsProbabilityVector Λ) (hord : AgreesWithOrder Λ) (k₀ : P → ℕ) :
    ∃ M : ℕ, 0 < bernoulliSeqMeasure hΛ (tailGoodEvent k₀ M) := by
  have hae_all : ∀ᵐ t ∂(bernoulliSeqMeasure hΛ),
      ∀ p : P, Tendsto (fun m : ℕ ↦ (prefixCount t m p : ℝ) / m) atTop (𝓝 (Λ p)) :=
    ae_all_iff.mpr ((hasEmpiricalFreqs_iff _ _).mp (hasEmpiricalFreqs_bernoulliSeqMeasure hΛ))
  have hae_mem : ∀ᵐ t ∂(bernoulliSeqMeasure hΛ), ∃ M : ℕ, t ∈ tailGoodEvent k₀ M := by
    filter_upwards [hae_all] with t ht
    have hpair : ∀ q : { q : P × P // q.2 < q.1 },
        ∀ᶠ m : ℕ in atTop, prefixCount t m q.1.2 + k₀ q.1.2 ≤ prefixCount t m q.1.1 := by
      intro ⟨⟨a, b⟩, hba⟩
      have hdiff : Λ b < Λ a := (agreesWithOrder_iff Λ).mp hord hba
      let δ : ℝ := (Λ a - Λ b) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr hdiff)
      have hev1 : ∀ᶠ m : ℕ in atTop,
          δ < (prefixCount t m a : ℝ) / m - (prefixCount t m b : ℝ) / m :=
        ((ht a).sub (ht b)).eventually (lt_mem_nhds (half_lt_self (sub_pos.mpr hdiff)))
      let M₀ : ℕ := Nat.ceil ((k₀ b : ℝ) / δ) + 1
      filter_upwards [hev1, eventually_ge_atTop M₀] with m hm1 hm2
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 1 ≤ m by omega)
      have hmul : δ * m < (prefixCount t m a : ℝ) - (prefixCount t m b : ℝ) := by
        have := mul_lt_mul_of_pos_right hm1 hm_pos
        rwa [← sub_div, div_mul_cancel₀ _ hm_pos.ne'] at this
      have hk_le : (k₀ b : ℝ) ≤ δ * m := by
        have hceil : (k₀ b : ℝ) / δ ≤ M₀ :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        calc (k₀ b : ℝ) = ((k₀ b : ℝ) / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
          _ ≤ M₀ * δ := mul_le_mul_of_nonneg_right hceil hδ.le
          _ ≤ m * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hδ.le
          _ = δ * m := mul_comm _ _
      exact (Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)).le
    obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_all.mpr hpair)
    exact ⟨M, fun a b hba m hm ↦ hM m hm ⟨(a, b), hba⟩⟩
  by_contra! hzero
  have hunion_null : bernoulliSeqMeasure hΛ (⋃ M : ℕ, tailGoodEvent k₀ M) = 0 :=
    measure_iUnion_null fun M ↦ nonpos_iff_eq_zero.mp (hzero M)
  have hcompl_null : bernoulliSeqMeasure hΛ (⋃ M : ℕ, tailGoodEvent k₀ M)ᶜ = 0 := by
    rw [show (⋃ M : ℕ, tailGoodEvent k₀ M)ᶜ = { t | ¬ ∃ M : ℕ, t ∈ tailGoodEvent k₀ M } by
      ext t; simp]
    exact ae_iff.mp hae_mem
  have hone : bernoulliSeqMeasure hΛ Set.univ = 0 := by
    rw [← measure_add_measure_compl (MeasurableSet.iUnion (measurableSet_tailGoodEvent k₀)),
      hunion_null, hcompl_null, add_zero]
  exact one_ne_zero (measure_univ.symm.trans hone)

private theorem prefixCount_prependPrefix_le {P : Type*} [DecidableEq P] {L : ℕ}
    (w : Fin L → P) (t : ℕ → P) {k : ℕ} (hk : k ≤ L) (q : P) :
    prefixCount (prependPrefix w t) k q =
      (Finset.univ.filter fun i : Fin L ↦ (i : ℕ) < k ∧ w i = q).card := by
  rw [prefixCount_def]
  refine Finset.card_bij (fun m hm ↦ ⟨m,
      lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hm).1) hk⟩)
    (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) fun i hi ↦ ?_
  · rw [Finset.mem_filter] at hm ⊢
    have hmk : m < k := Finset.mem_range.mp hm.1
    exact ⟨Finset.mem_univ _, hmk,
      by simpa [prependPrefix_of_lt w t (lt_of_lt_of_le hmk hk)] using hm.2⟩
  · rw [Finset.mem_filter] at hi
    exact ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi.2.1, by simpa [prependPrefix_fin] using hi.2.2⟩, Fin.eta _ _⟩

private theorem prefixCount_prependPrefix_ge {P : Type*} [DecidableEq P] {L : ℕ}
    (w : Fin L → P) (t : ℕ → P) (m : ℕ) (p : P) :
    prefixCount (prependPrefix w t) (L + m) p =
      Multiset.count p (prefixMultiset w) + prefixCount t m p := by
  induction m with
  | zero =>
    rw [Nat.add_zero, prefixCount_zero, Nat.add_zero, prefixCount_prependPrefix_le w t le_rfl p,
      count_prefixMultiset]
    congr 1; ext i; simp
  | succ m ih =>
    rw [← Nat.add_assoc, prefixCount_succ, ih, prependPrefix_add, prefixCount_succ, Nat.add_assoc]

private def descBlockList {P : Type*} [Fintype P] (e : Fin (Fintype.card P) ≃ P) (Λ : P → ℝ)
    (M : ℕ) : ℕ → List P
  | 0 => []
  | r + 1 =>
    (if hr : r < Fintype.card P then
      List.replicate (if 0 < Λ (e ⟨r, hr⟩) then (r + 1) * (M + 1) else 0) (e ⟨r, hr⟩)
    else []) ++ descBlockList e Λ M r

private theorem pos_of_mem_descBlockList {P : Type*} [Fintype P]
    (e : Fin (Fintype.card P) ≃ P) (Λ : P → ℝ) (M : ℕ) :
    ∀ {r : ℕ} {p : P}, p ∈ descBlockList e Λ M r → 0 < Λ p
  | 0, _, hp => by simp [descBlockList] at hp
  | r + 1, p, hp => by
    rcases List.mem_append.mp hp with hhead | htail
    · split_ifs at hhead with hr hpos
      · exact (List.mem_replicate.mp hhead).2 ▸ hpos
      · simp at hhead
      · simp at hhead
    · exact pos_of_mem_descBlockList e Λ M htail

private theorem count_descBlockList {P : Type*} [DecidableEq P] [Fintype P]
    (e : Fin (Fintype.card P) ≃ P) (Λ : P → ℝ) (M r : ℕ) (p : P) :
    (descBlockList e Λ M r).count p =
      if (e.symm p : ℕ) < r then
        (if 0 < Λ p then ((e.symm p : ℕ) + 1) * (M + 1) else 0)
      else 0 := by
  induction r with
  | zero => simp [descBlockList]
  | succ r ih =>
    simp only [descBlockList, List.count_append, ih]
    by_cases hr : r < Fintype.card P
    · simp only [hr, ↓reduceDIte, List.count_replicate]
      by_cases heq : e ⟨r, hr⟩ = p
      · have hval : (e.symm p : ℕ) = r :=
          congrArg Fin.val (show e.symm p = ⟨r, hr⟩ by rw [← heq, Equiv.symm_apply_apply])
        simp [heq, hval]
      · have hne : (e.symm p : ℕ) ≠ r := fun hval ↦
          heq (by simpa using congrArg e (Fin.ext hval : e.symm p = ⟨r, hr⟩).symm)
        simp [heq, show ((e.symm p : ℕ) < r + 1) ↔ ((e.symm p : ℕ) < r) by omega]
    · have hlt_card : (e.symm p : ℕ) < Fintype.card P := (e.symm p).isLt
      simp [hr, show (e.symm p : ℕ) < r by omega, show (e.symm p : ℕ) < r + 1 by omega]

private theorem exists_append_descBlockList {P : Type*} [Fintype P]
    (e : Fin (Fintype.card P) ≃ P) (Λ : P → ℝ) (M : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    ∃ u : List P, descBlockList e Λ M n = u ++ descBlockList e Λ M m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨u, hu⟩ := ih (Nat.le_add_right m d)
    exact ⟨(if hr : m + d < Fintype.card P then
        List.replicate (if 0 < Λ (e ⟨m + d, hr⟩) then (m + d + 1) * (M + 1) else 0)
          (e ⟨m + d, hr⟩) else []) ++ u, by rw [Nat.add_succ, descBlockList, hu, List.append_assoc]⟩

private theorem prefixCount_prependPrefix_list_of_le {P : Type*} [DecidableEq P]
    (l : List P) (t : ℕ → P) {k : ℕ} (hk : k ≤ l.length) (p : P) :
    prefixCount (prependPrefix (fun i : Fin l.length ↦ l[i]) t) k p = (l.take k).count p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < l.length := Nat.lt_of_succ_le hk
    rw [prefixCount_succ, ih hlt.le, prependPrefix_of_lt _ _ hlt, Fin.getElem_fin,
      List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.count_append,
      List.count_singleton]
    by_cases hkp : l[k] = p <;> simp [hkp]

private theorem count_take_le_count {P : Type*} [DecidableEq P] (xs : List P) (k : ℕ) (p : P) :
    (xs.take k).count p ≤ xs.count p := by
  conv_rhs => rw [← List.take_append_drop k xs, List.count_append]
  omega

/-- Combinatorial existence of a `k₀`-offset lattice prefix `w` whose entries all have positive
frequency `0 < Λ (w i)` and whose symbol multiplicities build a safety margin `M + 1` between
every pair `b < a` in `P`. -/
theorem exists_offsetLatticePrefix_margin {P : Type*} [PartialOrder P] [DecidableEq P] [Fintype P]
    {Λ : P → ℝ} (hΛ : IsProbabilityVector Λ) (hord : AgreesWithOrder Λ) {k₀ : P → ℕ}
    (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a) (M : ℕ) :
    ∃ (L : ℕ) (w : Fin L → P),
      (∀ i : Fin L, 0 < Λ (w i)) ∧ IsOffsetLatticePrefix k₀ w ∧
        ∀ ⦃a b : P⦄, b < a →
          Multiset.count b (prefixMultiset w) + (M + 1) ≤ Multiset.count a (prefixMultiset w) := by
  obtain ⟨e, he⟩ := Order.exists_linearExtension P
  let l : List P := descBlockList e Λ M (Fintype.card P)
  let w : Fin l.length → P := fun i ↦ l[i]
  have hcount_full : ∀ p : P, l.count p =
      if 0 < Λ p then ((e.symm p : ℕ) + 1) * (M + 1) else 0 := fun p ↦ by
    simpa [l, (e.symm p).isLt] using count_descBlockList e Λ M (Fintype.card P) p
  have hmult_eq : ∀ p : P, Multiset.count p (prefixMultiset w) = l.count p := fun p ↦ by
    have h1 := prefixCount_prependPrefix_le w (fun _ ↦ p) le_rfl p
    rw [prefixCount_prependPrefix_list_of_le l _ le_rfl p, List.take_length] at h1
    rw [count_prefixMultiset, h1]; congr 1; ext i; simp
  have hmargin : ∀ ⦃a b : P⦄, b < a → l.count b + (M + 1) ≤ l.count a := fun a b hba ↦ by
    have hpos_a : 0 < Λ a := (hΛ.nonneg b).trans_lt ((agreesWithOrder_iff Λ).mp hord hba)
    have hlt_idx : (e.symm b : ℕ) < (e.symm a : ℕ) := lt_of_le_of_ne (he hba.le)
      (fun h ↦ hba.ne (e.symm.injective (Fin.ext h)))
    rw [hcount_full a, ite_eq_left_iff.mpr fun h ↦ absurd hpos_a h, hcount_full b]
    have hb_le : (if 0 < Λ b then ((e.symm b : ℕ) + 1) * (M + 1) else 0) ≤
        ((e.symm b : ℕ) + 1) * (M + 1) := by split_ifs <;> omega
    have hmul : ((e.symm b : ℕ) + 1) * (M + 1) + (M + 1) ≤ ((e.symm a : ℕ) + 1) * (M + 1) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (M + 1)
        (show (e.symm b : ℕ) + 2 ≤ (e.symm a : ℕ) + 1 by omega)
    omega
  refine ⟨l.length, w, fun i ↦ pos_of_mem_descBlockList e Λ M (List.getElem_mem i.isLt), ?_,
    fun a b hba ↦ by rw [hmult_eq b, hmult_eq a]; exact hmargin hba⟩
  rw [isOffsetLatticePrefix_iff]
  intro a b hba k hk
  obtain ⟨p₀, _⟩ := hΛ.exists_pos
  have hcnt_eq : ∀ q : P,
      (Finset.univ.filter fun i : Fin l.length ↦ (i : ℕ) < k ∧ w i = q).card =
        (l.take k).count q := fun q ↦ by
    rw [← prefixCount_prependPrefix_le w (fun _ ↦ p₀) hk q,
      prefixCount_prependPrefix_list_of_le l _ hk q]
  rw [hcnt_eq b, hcnt_eq a]
  have hlt_idx : (e.symm b : ℕ) < (e.symm a : ℕ) := lt_of_le_of_ne (he hba.le)
    (fun h ↦ hba.ne (e.symm.injective (Fin.ext h)))
  have hm_le : (e.symm b : ℕ) + 1 ≤ Fintype.card P := (e.symm b).isLt
  obtain ⟨u, hu⟩ := exists_append_descBlockList e Λ M hm_le
  have hlow_b : (descBlockList e Λ M ((e.symm b : ℕ) + 1)).count b = l.count b := by
    rw [count_descBlockList, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_self _) h, hcount_full]
  have hlow_a : (descBlockList e Λ M ((e.symm b : ℕ) + 1)).count a = 0 := by
    rw [count_descBlockList, ite_eq_right_iff.mpr fun h ↦ by omega]
  have hu_b : u.count b = 0 := by
    have htot : l.count b = u.count b + (descBlockList e Λ M ((e.symm b : ℕ) + 1)).count b := by
      simpa [l, List.count_append] using congrArg (List.count b) hu
    omega
  have hu_a : u.count a = l.count a := by
    have htot : l.count a = u.count a + (descBlockList e Λ M ((e.symm b : ℕ) + 1)).count a := by
      simpa [l, List.count_append] using congrArg (List.count a) hu
    omega
  have hkb_le := hk₀ hba; have hmarg_ab := hmargin hba
  change ((descBlockList e Λ M (Fintype.card P)).take k).count b + k₀ b ≤
    ((descBlockList e Λ M (Fintype.card P)).take k).count a + k₀ a
  rw [hu]
  rcases le_or_gt k u.length with hku | hku
  · rw [List.take_append_of_le_length hku]
    have := (count_take_le_count u k b).trans_eq hu_b; omega
  · rw [List.take_append, List.take_of_length_le hku.le, List.count_append, List.count_append,
      hu_b, hu_a]
    have := (count_take_le_count (descBlockList e Λ M ((e.symm b : ℕ) + 1)) (k - u.length) b
      |>.trans_eq hlow_b)
    omega

/-- **Theorem 2, Step 1 (`arXiv:2210.08543`, offset version)**: on any finite poset `P`, if `Λ`
agrees with the partial order and `b < a → k₀ b ≤ k₀ a`, then `offsetLatticeSequences P k₀` has
strictly positive Bernoulli measure. -/
theorem measure_offsetLatticeSequences_pos {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [MeasurableSingletonClass P] {Λ : P → ℝ}
    (hΛ : IsProbabilityVector Λ) (hord : AgreesWithOrder Λ) {k₀ : P → ℕ}
    (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a) :
    0 < bernoulliSeqMeasure hΛ (offsetLatticeSequences P k₀) := by
  classical
  obtain ⟨M, hM_pos⟩ := exists_pos_tailGoodEvent hΛ hord k₀
  obtain ⟨L, w, hw_pos, hw_pref, hw_margin⟩ := exists_offsetLatticePrefix_margin hΛ hord hk₀ M
  have hsub : prefixCyl w ∩ (shiftTail L) ⁻¹' (tailGoodEvent k₀ M) ⊆
      offsetLatticeSequences P k₀ := by
    rintro x ⟨hx_cyl, hx_tail⟩
    rw [← prependPrefix_shiftTail_eq hx_cyl, mem_offsetLatticeSequences, isOffsetLatticeSeq_iff]
    let t := shiftTail L x
    have htail_mem : t ∈ tailGoodEvent k₀ M := hx_tail
    change ∀ ⦃a b : P⦄, b < a → ∀ n : ℕ,
      prefixCount (prependPrefix w t) n b + k₀ b ≤ prefixCount (prependPrefix w t) n a + k₀ a
    intro a b hba n
    rcases le_or_gt n L with hn | hn
    · rw [prefixCount_prependPrefix_le w t hn b, prefixCount_prependPrefix_le w t hn a]
      exact (isOffsetLatticePrefix_iff k₀ w).mp hw_pref hba n hn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn.le
      rw [prefixCount_prependPrefix_ge w t m b, prefixCount_prependPrefix_ge w t m a]
      have hmarg := hw_margin hba; have hkb_le := hk₀ hba
      rcases lt_or_ge m M with hm | hm
      · have := prefixCount_le t m b; omega
      · have := htail_mem hba m hm; omega
  have hcyl_pos : 0 < ∏ i : Fin L, ENNReal.ofReal (Λ (w i)) := by
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ (ENNReal.ofReal_pos.mpr (hw_pos i)).ne'
  refine (ENNReal.mul_pos hcyl_pos.ne' hM_pos.ne').trans_le ?_
  rw [← bernoulliSeqMeasure_prefixCyl_inter_shiftTail hΛ w (measurableSet_tailGoodEvent k₀ M)]
  exact measure_mono hsub

/-- Necessary and sufficient condition for `offsetLatticeSequences P k₀` to have strictly positive
Bernoulli measure under `AgreesWithOrder Λ`. -/
theorem measure_offsetLatticeSequences_pos_iff {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [MeasurableSingletonClass P] {Λ : P → ℝ}
    (hΛ : IsProbabilityVector Λ) (hord : AgreesWithOrder Λ) (k₀ : P → ℕ) :
    0 < bernoulliSeqMeasure hΛ (offsetLatticeSequences P k₀) ↔
      ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a := by
  refine ⟨fun hpos ↦ ?_, measure_offsetLatticeSequences_pos hΛ hord⟩
  by_contra hnot
  rw [offsetLatticeSequences_eq_empty_of_not_le hnot, measure_empty] at hpos
  exact lt_irrefl 0 hpos

/-- **Theorem 2, Step 1 (`arXiv:2210.08543`)**: on any finite poset `P`, if `Λ` agrees with the
partial order, then `latticeSequences P` has strictly positive Bernoulli measure. -/
theorem measure_latticeSequences_pos {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [MeasurableSingletonClass P] {Λ : P → ℝ}
    (hΛ : IsProbabilityVector Λ) (hord : AgreesWithOrder Λ) :
    0 < bernoulliSeqMeasure hΛ (latticeSequences P) := by
  rw [latticeSequences_eq_offset_zero]
  exact measure_offsetLatticeSequences_pos hΛ hord fun _ _ _ ↦ le_rfl

/-- On `Fin 2`, `AgreesWithOrder Λ` is equivalent to `Λ 0 < Λ 1`. -/
theorem agreesWithOrder_fin2_iff (Λ : Fin 2 → ℝ) : AgreesWithOrder Λ ↔ Λ 0 < Λ 1 := by
  simp [Fin.forall_fin_two]

/-- Two-point poset (`Fin 2`) specialization (`main.tex`, line 179): if `Λ 0 < Λ 1`, then
`latticeSequences (Fin 2)` has strictly positive Bernoulli measure. -/
theorem measure_latticeSequences_fin2_pos {Λ : Fin 2 → ℝ}
    (hΛ : IsProbabilityVector Λ) (h01 : Λ 0 < Λ 1) :
    0 < bernoulliSeqMeasure hΛ (latticeSequences (Fin 2)) :=
  measure_latticeSequences_pos hΛ ((agreesWithOrder_fin2_iff Λ).mpr h01)

end Positivity

/-! ### 4. Conditioned Bernoulli measures on offset and standard lattice sequences -/

section ConditionedBernoulli

variable {P : Type*} [PartialOrder P] [Fintype P] [MeasurableSpace P] {Λ : P → ℝ}

/-- The Bernoulli measure `bernoulliSeqMeasure hΛ` conditioned on `offsetLatticeSequences P k₀`. -/
def offsetLatticeBernoulliMeasure (hΛ : IsProbabilityVector Λ) (k₀ : P → ℕ) : Measure (ℕ → P) :=
  (bernoulliSeqMeasure hΛ)[|offsetLatticeSequences P k₀]

/-- Definitional unfolding of `offsetLatticeBernoulliMeasure`. -/
theorem offsetLatticeBernoulliMeasure_def (hΛ : IsProbabilityVector Λ) (k₀ : P → ℕ) :
    offsetLatticeBernoulliMeasure hΛ k₀ =
      (bernoulliSeqMeasure hΛ)[|offsetLatticeSequences P k₀] := by rfl

/-- The Bernoulli measure `bernoulliSeqMeasure hΛ` conditioned on `latticeSequences P`. -/
def latticeBernoulliMeasure (hΛ : IsProbabilityVector Λ) : Measure (ℕ → P) :=
  (bernoulliSeqMeasure hΛ)[|latticeSequences P]

/-- Definitional unfolding of `latticeBernoulliMeasure`. -/
theorem latticeBernoulliMeasure_def (hΛ : IsProbabilityVector Λ) :
    latticeBernoulliMeasure hΛ = (bernoulliSeqMeasure hΛ)[|latticeSequences P] := by rfl

/-- `latticeBernoulliMeasure` is the zero-offset specialization of
`offsetLatticeBernoulliMeasure`. -/
@[simp]
theorem latticeBernoulliMeasure_eq_offset_zero (hΛ : IsProbabilityVector Λ) :
    latticeBernoulliMeasure hΛ = offsetLatticeBernoulliMeasure hΛ (fun _ ↦ 0) := by
  rw [latticeBernoulliMeasure_def, offsetLatticeBernoulliMeasure_def,
    latticeSequences_eq_offset_zero]

variable [MeasurableSingletonClass P]

/-- Explicit evaluation of `offsetLatticeBernoulliMeasure` on any set `s`. -/
theorem offsetLatticeBernoulliMeasure_apply (hΛ : IsProbabilityVector Λ) (k₀ : P → ℕ)
    (s : Set (ℕ → P)) :
    offsetLatticeBernoulliMeasure hΛ k₀ s =
      (bernoulliSeqMeasure hΛ (offsetLatticeSequences P k₀))⁻¹ *
        bernoulliSeqMeasure hΛ (offsetLatticeSequences P k₀ ∩ s) := by
  rw [offsetLatticeBernoulliMeasure_def, cond_apply (measurableSet_offsetLatticeSequences k₀)]

/-- Explicit evaluation of `latticeBernoulliMeasure` on any set `s`. -/
theorem latticeBernoulliMeasure_apply (hΛ : IsProbabilityVector Λ) (s : Set (ℕ → P)) :
    latticeBernoulliMeasure hΛ s =
      (bernoulliSeqMeasure hΛ (latticeSequences P))⁻¹ *
        bernoulliSeqMeasure hΛ (latticeSequences P ∩ s) := by
  rw [latticeBernoulliMeasure_def, cond_apply measurableSet_latticeSequences]

/-- Under `AgreesWithOrder Λ` and `b < a → k₀ b ≤ k₀ a`, `offsetLatticeBernoulliMeasure hΛ k₀`
is a probability measure. -/
theorem isProbabilityMeasure_offsetLatticeBernoulliMeasure (hΛ : IsProbabilityVector Λ)
    (hord : AgreesWithOrder Λ) {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a) :
    IsProbabilityMeasure (offsetLatticeBernoulliMeasure hΛ k₀) := by
  rw [offsetLatticeBernoulliMeasure_def]
  exact (isSetCentral_cond (isSeqCentral_bernoulliSeqMeasure hΛ)
    (measurableSet_offsetLatticeSequences k₀)
    (measure_offsetLatticeSequences_pos hΛ hord hk₀) (measure_ne_top _ _)).1

/-- Under `AgreesWithOrder Λ`, `latticeBernoulliMeasure hΛ` is a probability measure. -/
theorem isProbabilityMeasure_latticeBernoulliMeasure (hΛ : IsProbabilityVector Λ)
    (hord : AgreesWithOrder Λ) : IsProbabilityMeasure (latticeBernoulliMeasure hΛ) := by
  rw [latticeBernoulliMeasure_eq_offset_zero]
  exact isProbabilityMeasure_offsetLatticeBernoulliMeasure hΛ hord fun _ _ _ ↦ le_rfl

/-- Under `AgreesWithOrder Λ` and `b < a → k₀ b ≤ k₀ a`, `offsetLatticeBernoulliMeasure hΛ k₀`
is `k₀`-offset lattice central. -/
theorem isOffsetLatticeCentral_offsetLatticeBernoulliMeasure (hΛ : IsProbabilityVector Λ)
    (hord : AgreesWithOrder Λ) {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a) :
    IsOffsetLatticeCentral P k₀ (offsetLatticeBernoulliMeasure hΛ k₀) := by
  rw [isOffsetLatticeCentral_def, offsetLatticeBernoulliMeasure_def]
  exact (isSetCentral_cond (isSeqCentral_bernoulliSeqMeasure hΛ)
    (measurableSet_offsetLatticeSequences k₀)
    (measure_offsetLatticeSequences_pos hΛ hord hk₀) (measure_ne_top _ _)).2

/-- Under `AgreesWithOrder Λ`, `latticeBernoulliMeasure hΛ` is central on `latticeSequences P`. -/
theorem isLatticeCentral_latticeBernoulliMeasure (hΛ : IsProbabilityVector Λ)
    (hord : AgreesWithOrder Λ) : IsLatticeCentral P (latticeBernoulliMeasure hΛ) := by
  rw [isLatticeCentral_eq_offset_zero, latticeBernoulliMeasure_eq_offset_zero]
  exact isOffsetLatticeCentral_offsetLatticeBernoulliMeasure hΛ hord fun _ _ _ ↦ le_rfl

/-- Under `AgreesWithOrder Λ` and `b < a → k₀ b ≤ k₀ a`, `offsetLatticeBernoulliMeasure hΛ k₀`
is tail ergodic. -/
theorem isTailErgodic_offsetLatticeBernoulliMeasure (hΛ : IsProbabilityVector Λ)
    (hord : AgreesWithOrder Λ) {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a) :
    IsTailErgodic (offsetLatticeBernoulliMeasure hΛ k₀) := by
  rw [offsetLatticeBernoulliMeasure_def]
  exact isTailErgodic_cond (isTailErgodic_bernoulliSeqMeasure hΛ)
    (measurableSet_offsetLatticeSequences k₀)
    (measure_offsetLatticeSequences_pos hΛ hord hk₀) (measure_ne_top _ _)

/-- Under `AgreesWithOrder Λ`, `latticeBernoulliMeasure hΛ` is tail ergodic. -/
theorem isTailErgodic_latticeBernoulliMeasure (hΛ : IsProbabilityVector Λ)
    (hord : AgreesWithOrder Λ) : IsTailErgodic (latticeBernoulliMeasure hΛ) := by
  rw [latticeBernoulliMeasure_eq_offset_zero]
  exact isTailErgodic_offsetLatticeBernoulliMeasure hΛ hord fun _ _ _ ↦ le_rfl

/-- Under `AgreesWithOrder Λ` and `b < a → k₀ b ≤ k₀ a`, `offsetLatticeBernoulliMeasure hΛ k₀`
has empirical frequencies `Λ`. -/
theorem hasEmpiricalFreqs_offsetLatticeBernoulliMeasure (hΛ : IsProbabilityVector Λ)
    (hord : AgreesWithOrder Λ) {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a) :
    HasEmpiricalFreqs (offsetLatticeBernoulliMeasure hΛ k₀) Λ := by
  rw [offsetLatticeBernoulliMeasure_def]
  exact hasEmpiricalFreqs_cond (hasEmpiricalFreqs_bernoulliSeqMeasure hΛ)
    (measurableSet_offsetLatticeSequences k₀)
    (measure_offsetLatticeSequences_pos hΛ hord hk₀) (measure_ne_top _ _)

/-- Under `AgreesWithOrder Λ`, `latticeBernoulliMeasure hΛ` has empirical frequencies `Λ`. -/
theorem hasEmpiricalFreqs_latticeBernoulliMeasure (hΛ : IsProbabilityVector Λ)
    (hord : AgreesWithOrder Λ) : HasEmpiricalFreqs (latticeBernoulliMeasure hΛ) Λ := by
  rw [latticeBernoulliMeasure_eq_offset_zero]
  exact hasEmpiricalFreqs_offsetLatticeBernoulliMeasure hΛ hord fun _ _ _ ↦ le_rfl

end ConditionedBernoulli

end Papers.arxiv_2210_08543
