module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob van den Berg, Henk Don, "An OSSS-type
   inequality for uniformly drawn subsets of fixed size", arXiv:2210.16100,
   https://arxiv.org/abs/2210.16100. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Fixed-Size Uniform Slice Measures, Pivotality, Decision Trees, and Discrete Russo Formula

Foundational configuration spaces, uniform fixed-weight probability laws, site flips and swaps,
pivotality predicates, adaptive decision trees, revealments, the discrete Margulis–Russo identity,
and fair Bernoulli domination on finite Boolean configuration spaces $E \to \mathrm{Bool}$.

## Main declarations

- `Papers.arxiv_2210_16100.hammingWeight`, `Papers.arxiv_2210_16100.sliceSet`,
  `Papers.arxiv_2210_16100.sliceFinset`, `Papers.arxiv_2210_16100.kOutOfEMeasure`,
  `Papers.arxiv_2210_16100.kOutOfEProb`: Hamming weight, $k$-slices, and $k$-out-of-$E$ law.
- `Papers.arxiv_2210_16100.flipSite`, `Papers.arxiv_2210_16100.swapSites`,
  `Papers.arxiv_2210_16100.ExclusivelyIn`, `Papers.arxiv_2210_16100.IsPivotal`,
  `Papers.arxiv_2210_16100.IsZeroPivotal`, `Papers.arxiv_2210_16100.IsPivotalPair`,
  `Papers.arxiv_2210_16100.zeroPivotalInfluence`, `Papers.arxiv_2210_16100.zeroPivotalCount`.
- `Papers.arxiv_2210_16100.DecisionTree`, `Papers.arxiv_2210_16100.queryPrefix`,
  `Papers.arxiv_2210_16100.querySeq`, `Papers.arxiv_2210_16100.queriedFinset`,
  `Papers.arxiv_2210_16100.DeterminesAt`, `Papers.arxiv_2210_16100.stoppingTime`,
  `Papers.arxiv_2210_16100.IsRevealed`, `Papers.arxiv_2210_16100.revealment`,
  `Papers.arxiv_2210_16100.avgRevealment`.
- `Papers.arxiv_2210_16100.kOutOfEProb_succ_sub_eq`,
  `Papers.arxiv_2210_16100.kOutOfEProb_succ_sub_eq_sum_influence`,
  `Papers.arxiv_2210_16100.halfBernoulliProb`,
  `Papers.arxiv_2210_16100.kOutOfEProb_half_le_two_mul_bernoulli`,
  `Papers.arxiv_2210_16100.kOutOfEProb_half_le_two_mul_bernoulli_of_isLowerSet`.

## Source correspondence

- `\label{Intr}`, `\label{backgr}`: `hammingWeight`, `sliceSet`, `sliceFinset`, `flipSite`,
  `swapSites`, `ExclusivelyIn`, `IsPivotal`, `IsZeroPivotal`, `IsPivotalPair`,
  `zeroPivotalInfluence`, `zeroPivotalCount`, `IsRevealed`, `revealment`, `avgRevealment`.
- `\label{PkE-def}`: `kOutOfEMeasure`, `kOutOfEProb`, `kOutOfEProb_eq_card_filter_div`,
  `kOutOfEProb_singleton`.
- `\label{def-tau}`, `\label{def-tau-2-n}`: `DecisionTree`,
  `queryPrefix`, `querySeq`, `querySeq_zero`, `querySeq_succ`, `queriedFinset`, `DeterminesAt`,
  `stoppingTime`, `le_stoppingTime_iff_of_eqOn`, `stoppingTime_eq_iff_of_eqOn`,
  `sum_revealment_eq_sum_stoppingTime`.
- `\label{lem-russo}`, `\label{russo-ineq}`: `kOutOfEProb_succ_sub_eq`,
  `kOutOfEProb_succ_sub_eq_sum_influence`, `kOutOfEProb_mono_k_of_isUpperSet`.
- `\label{triv-obs}`: `halfBernoulliProb`, `kOutOfEProb_half_le_two_mul_bernoulli`,
  `kOutOfEProb_half_le_two_mul_bernoulli_of_isLowerSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_16100

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Boolean configurations, Hamming weight, and the $k$-out-of-$E$ distribution -/

section SliceAndMeasure

/-- Hamming weight $|\omega| = |\{e \in E \mid \omega(e) = \mathrm{true}\}|$ of a Boolean
configuration $\omega : E \to \mathrm{Bool}$. -/
def hammingWeight {E : Type*} [Fintype E] (ω : E → Bool) : ℕ :=
  (Finset.univ.filter fun e ↦ ω e = true).card

/-- Definitional expansion of `hammingWeight`. -/
theorem hammingWeight_def {E : Type*} [Fintype E] (ω : E → Bool) :
    hammingWeight ω = (Finset.univ.filter fun e ↦ ω e = true).card := rfl

/-- The all-`false` configuration has Hamming weight $0$. -/
@[simp, grind =]
theorem hammingWeight_false {E : Type*} [Fintype E] :
    hammingWeight (fun _ : E ↦ false) = 0 := by simp [hammingWeight_def]

/-- The all-`true` configuration has Hamming weight $|E|$. -/
@[simp, grind =]
theorem hammingWeight_true {E : Type*} [Fintype E] :
    hammingWeight (fun _ : E ↦ true) = Fintype.card E := by simp [hammingWeight_def]

/-- Every configuration $\omega : E \to \mathrm{Bool}$ satisfies $|\omega| \le |E|$. -/
theorem hammingWeight_le_card {E : Type*} [Fintype E] (ω : E → Bool) :
    hammingWeight ω ≤ Fintype.card E := by
  rw [hammingWeight_def, ← Finset.card_univ]; exact Finset.card_filter_le _ _

/-- Global spin-flip complements the Hamming weight: $|\neg \omega| = |E| - |\omega|$. -/
@[simp, grind =]
theorem hammingWeight_flipConfig {E : Type*} [Fintype E] (ω : E → Bool) :
    hammingWeight (ProbabilityTheory.flipConfig ω) = Fintype.card E - hammingWeight ω := by
  classical
  rw [hammingWeight_def, hammingWeight_def]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
    (p := fun e ↦ ω e = true)
  have hfalse : (Finset.univ.filter fun e : E ↦ ProbabilityTheory.flipConfig ω e = true) =
      Finset.univ.filter fun e : E ↦ ¬(ω e = true) := by ext e; simp
  rw [hfalse]
  rw [Finset.card_univ] at hpart
  omega

/-- Reindexing along a bijection $\pi : E' \simeq E$ preserves Hamming weight. -/
@[simp, grind =]
theorem hammingWeight_comp_equiv {E E' : Type*} [Fintype E] [Fintype E']
    (ω : E → Bool) (π : E' ≃ E) :
    hammingWeight (ω ∘ π) = hammingWeight ω := by
  rw [hammingWeight_def, hammingWeight_def]
  refine Finset.card_bij (fun e' _ ↦ π e') (fun _ he' ↦ by simpa using he')
    (fun _ _ _ _ h ↦ π.injective h) fun e he ↦ ⟨π.symm e, by simpa using he, π.apply_symm_apply e⟩

/-- Fixed-weight slice $\Omega_{k,E} = \{\omega : E \to \mathrm{Bool} \mid |\omega| = k\}$ as a
subset of $E \to \mathrm{Bool}$. -/
def sliceSet (E : Type*) [Fintype E] (k : ℕ) : Set (E → Bool) := {ω | hammingWeight ω = k}

/-- Definitional expansion of `sliceSet`. -/
theorem sliceSet_def (E : Type*) [Fintype E] (k : ℕ) :
    sliceSet E k = {ω | hammingWeight ω = k} := rfl

/-- Fixed-weight slice $\Omega_{k,E}$ as a `Finset` of configurations. -/
noncomputable def sliceFinset (E : Type*) [Fintype E] (k : ℕ) : Finset (E → Bool) := by
  classical
  let _ : Fintype (E → Bool) := Fintype.ofFinite (E → Bool)
  exact Finset.univ.filter fun ω ↦ hammingWeight ω = k

/-- Definitional expansion of `sliceFinset`. -/
theorem sliceFinset_def (E : Type*) [Fintype E] (k : ℕ) :
    sliceFinset E k =
      @Finset.filter (E → Bool) (fun ω ↦ hammingWeight ω = k) _
        (@Finset.univ (E → Bool) (Fintype.ofFinite (E → Bool))) := rfl

/-- Membership in `sliceSet E k` holds iff `hammingWeight ω = k`. -/
@[simp, grind =]
theorem mem_sliceSet_iff {E : Type*} [Fintype E] {k : ℕ} {ω : E → Bool} :
    ω ∈ sliceSet E k ↔ hammingWeight ω = k := Iff.rfl

/-- Membership in `sliceFinset E k` holds iff `hammingWeight ω = k`. -/
@[simp, grind =]
theorem mem_sliceFinset_iff {E : Type*} [Fintype E] {k : ℕ} {ω : E → Bool} :
    ω ∈ sliceFinset E k ↔ hammingWeight ω = k := by
  rw [sliceFinset_def, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨@Finset.mem_univ _ (Fintype.ofFinite _) ω, h⟩⟩

/-- Coercing `sliceFinset E k` to `Set (E → Bool)` recovers `sliceSet E k`. -/
@[simp, grind =]
theorem coe_sliceFinset (E : Type*) [Fintype E] (k : ℕ) :
    (sliceFinset E k : Set (E → Bool)) = sliceSet E k := by ext ω; simp

private noncomputable def configEquivFinset (E : Type*) [Fintype E] : (E → Bool) ≃ Finset E := by
  classical
  exact { toFun := fun ω ↦ Finset.univ.filter fun e ↦ ω e = true
          invFun := fun s e ↦ decide (e ∈ s)
          left_inv := fun ω ↦ by ext e; cases h : ω e <;> simp [h]
          right_inv := fun s ↦ by ext e; simp }

/-- Cardinality of `sliceFinset E k` equals $\binom{|E|}{k}$. -/
@[simp, grind =]
theorem card_sliceFinset (E : Type*) [Fintype E] (k : ℕ) :
    (sliceFinset E k).card = (Fintype.card E).choose k := by
  classical
  rw [← Finset.card_univ (α := E), ← Finset.card_powersetCard k (Finset.univ : Finset E)]
  refine Finset.card_bij (fun ω _ ↦ configEquivFinset E ω) (fun ω hω ↦ ?_)
    (fun _ _ _ _ h ↦ (configEquivFinset E).injective h) fun s hs ↦ ?_
  · rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simpa [configEquivFinset, hammingWeight_def] using hω⟩
  · refine ⟨(configEquivFinset E).symm s, ?_, (configEquivFinset E).apply_symm_apply s⟩
    rw [mem_sliceFinset_iff, hammingWeight_def]
    have hcard : ((configEquivFinset E) ((configEquivFinset E).symm s)).card = k := by
      rw [(configEquivFinset E).apply_symm_apply]; exact (Finset.mem_powersetCard.mp hs).2
    simpa [configEquivFinset] using hcard

/-- Set cardinality `Set.ncard` of `sliceSet E k` equals $\binom{|E|}{k}$. -/
@[simp, grind =]
theorem ncard_sliceSet (E : Type*) [Fintype E] (k : ℕ) :
    (sliceSet E k).ncard = (Fintype.card E).choose k := by
  rw [← coe_sliceFinset, Set.ncard_coe_finset, card_sliceFinset]

/-- Whenever $k \le |E|$, the fixed-weight slice `sliceSet E k` is nonempty. -/
theorem sliceSet_nonempty {E : Type*} [Fintype E] {k : ℕ} (hk : k ≤ Fintype.card E) :
    (sliceSet E k).Nonempty := by
  rw [← coe_sliceFinset, Finset.coe_nonempty, ← Finset.card_pos, card_sliceFinset]
  exact Nat.choose_pos hk

/-- Uniform $k$-out-of-$E$ probability measure $P_{k,E}$ on $E \to \mathrm{Bool}$. -/
noncomputable def kOutOfEMeasure (E : Type*) [Fintype E] (k : ℕ) : Measure (E → Bool) :=
  ProbabilityTheory.uniformOn (sliceSet E k)

/-- Definitional expansion of `kOutOfEMeasure`. -/
theorem kOutOfEMeasure_def (E : Type*) [Fintype E] (k : ℕ) :
    kOutOfEMeasure E k = ProbabilityTheory.uniformOn (sliceSet E k) := rfl

/-- Real-valued probability $P_{k,E}(A)$ of an event $A \subseteq (E \to \mathrm{Bool})$. -/
noncomputable def kOutOfEProb (E : Type*) [Fintype E] (k : ℕ) (A : Set (E → Bool)) : ℝ :=
  (kOutOfEMeasure E k).real A

/-- Definitional expansion of `kOutOfEProb`. -/
theorem kOutOfEProb_def (E : Type*) [Fintype E] (k : ℕ) (A : Set (E → Bool)) :
    kOutOfEProb E k A = (kOutOfEMeasure E k).real A := rfl

/-- Whenever $k \le |E|$, `kOutOfEMeasure E k` is a probability measure. -/
theorem isProbabilityMeasure_kOutOfEMeasure {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) : IsProbabilityMeasure (kOutOfEMeasure E k) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) (sliceSet_nonempty hk)

/-- For every $k$, `kOutOfEMeasure E k` is a finite measure (either $0$ or a probability
measure). -/
instance instIsFiniteMeasureKOutOfEMeasure (E : Type*) [Fintype E] (k : ℕ) :
    IsFiniteMeasure (kOutOfEMeasure E k) := by
  rw [kOutOfEMeasure_def]; infer_instance

/-- Combinatorial ratio formula $P_{k,E}(A) = |\Omega_{k,E} \cap A| / \binom{|E|}{k}$. -/
theorem kOutOfEProb_eq_card_filter_div (E : Type*) [Fintype E] (k : ℕ)
    (A : Set (E → Bool)) [DecidablePred (· ∈ A)] :
    kOutOfEProb E k A =
      (((sliceFinset E k).filter (· ∈ A)).card : ℝ) / ((Fintype.card E).choose k : ℝ) := by
  classical
  let _ : Fintype (E → Bool) := Fintype.ofFinite (E → Bool)
  let tA : Finset (E → Bool) := (sliceFinset E k).filter (· ∈ A)
  have hinter : sliceSet E k ∩ A = (tA : Set (E → Bool)) := by
    ext ω; simp [tA]
  rw [kOutOfEProb_def, kOutOfEMeasure_def, measureReal_def,
    ← ProbabilityTheory.uniformOn_inter_self (Set.toFinite (sliceSet E k)),
    hinter, ← coe_sliceFinset, ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div,
    card_sliceFinset]
  have hsub : sliceFinset E k ∩ tA = tA :=
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  rw [hsub]
  simp [tA]

/-- Point mass of a single configuration $\omega \in \{0, 1\}^E$ under $P_{k,E}$:
$1 / \binom{|E|}{k}$ if $|\omega| = k$, and $0$ otherwise. -/
theorem kOutOfEProb_singleton {E : Type*} [Fintype E] {k : ℕ} (_hk : k ≤ Fintype.card E)
    (ω : E → Bool) :
    kOutOfEProb E k {ω} =
      if hammingWeight ω = k then 1 / ((Fintype.card E).choose k : ℝ) else 0 := by
  classical
  rw [kOutOfEProb_eq_card_filter_div]
  by_cases hω : hammingWeight ω = k
  · have hflt : (sliceFinset E k).filter (· ∈ ({ω} : Set (E → Bool))) = {ω} := by
      ext σ
      simp only [Finset.mem_filter, mem_sliceFinset_iff, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hω, h⟩⟩
    rw [hflt, ite_eq_left_iff.mpr fun h ↦ absurd hω h, Finset.card_singleton, Nat.cast_one]
  · have hflt : (sliceFinset E k).filter (· ∈ ({ω} : Set (E → Bool))) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, mem_sliceFinset_iff, Set.mem_singleton_iff,
        Finset.notMem_empty, iff_false, not_and]
      rintro hσ rfl; exact hω hσ
    rw [hflt, ite_eq_right_iff.mpr fun h ↦ absurd h hω, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Every $k$-out-of-$E$ event probability is nonnegative. -/
theorem kOutOfEProb_nonneg {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool)) :
    0 ≤ kOutOfEProb E k A := by rw [kOutOfEProb_def]; exact measureReal_nonneg

/-- Every $k$-out-of-$E$ event probability is at most $1$. -/
theorem kOutOfEProb_le_one {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool)) :
    kOutOfEProb E k A ≤ 1 := by
  classical
  rw [kOutOfEProb_eq_card_filter_div]
  by_cases hchoose : (Fintype.card E).choose k = 0
  · simp [hchoose]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hchoose))]
    exact_mod_cast (Finset.card_filter_le (sliceFinset E k) (· ∈ A)).trans_eq (card_sliceFinset E k)

/-- The empty event has probability $0$ under $P_{k,E}$. -/
@[simp, grind =]
theorem kOutOfEProb_empty (E : Type*) [Fintype E] (k : ℕ) : kOutOfEProb E k ∅ = 0 := by
  simp [kOutOfEProb_def]

/-- Whenever $k \le |E|$, the full configuration space has probability $1$ under $P_{k,E}$. -/
@[simp, grind =]
theorem kOutOfEProb_univ {E : Type*} [Fintype E] {k : ℕ} (hk : k ≤ Fintype.card E) :
    kOutOfEProb E k Set.univ = 1 := by
  let _ := isProbabilityMeasure_kOutOfEMeasure hk; simp [kOutOfEProb_def]

/-- Complement rule $P_{k,E}(A^c) = 1 - P_{k,E}(A)$ for $k \le |E|$. -/
theorem kOutOfEProb_compl {E : Type*} [Fintype E] {k : ℕ} (hk : k ≤ Fintype.card E)
    (A : Set (E → Bool)) : kOutOfEProb E k Aᶜ = 1 - kOutOfEProb E k A := by
  let _ := isProbabilityMeasure_kOutOfEMeasure hk
  rw [kOutOfEProb_def, kOutOfEProb_def, probReal_compl_eq_one_sub (Set.toFinite A).measurableSet]

/-- Event monotonicity of $P_{k,E}$. -/
theorem kOutOfEProb_mono {E : Type*} [Fintype E] (k : ℕ) {A B : Set (E → Bool)} (hAB : A ⊆ B) :
    kOutOfEProb E k A ≤ kOutOfEProb E k B := by
  rw [kOutOfEProb_def, kOutOfEProb_def, kOutOfEMeasure_def]
  exact measureReal_mono hAB (measure_ne_top _ _)

/-- Finite subadditivity $P_{k,E}(A \cup B) \le P_{k,E}(A) + P_{k,E}(B)$. -/
theorem kOutOfEProb_union_le {E : Type*} [Fintype E] (k : ℕ) (A B : Set (E → Bool)) :
    kOutOfEProb E k (A ∪ B) ≤ kOutOfEProb E k A + kOutOfEProb E k B :=
  measureReal_union_le A B

/-- Finite-sum expectation formula for $P_{k,E}$ when $k \le |E|$. -/
theorem integral_kOutOfEMeasure_eq_sum {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (f : (E → Bool) → ℝ) :
    ∫ ω, f ω ∂(kOutOfEMeasure E k) =
      ((Fintype.card E).choose k : ℝ)⁻¹ * ∑ ω ∈ sliceFinset E k, f ω := by
  classical
  let _ : Fintype (E → Bool) := Fintype.ofFinite (E → Bool)
  let _ := isProbabilityMeasure_kOutOfEMeasure hk
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, ← kOutOfEProb_def, kOutOfEProb_singleton hk, one_div]
  rw [Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : E → Bool ↦ hammingWeight ω = k)]
  have hzero : ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool ↦ ¬hammingWeight ω = k),
      (if hammingWeight ω = k then ((Fintype.card E).choose k : ℝ)⁻¹ else 0) * f ω = 0 :=
    Finset.sum_eq_zero fun ω hω ↦ by simp [(Finset.mem_filter.mp hω).2]
  rw [hzero, add_zero]
  refine Finset.sum_congr ?_ fun ω hω ↦ by simp [mem_sliceFinset_iff.mp hω]
  ext ω; simp

/-- Reindexing coordinates along $\pi : E' \simeq E$ pushes `kOutOfEMeasure E' k` forward to
`kOutOfEMeasure E k`. -/
theorem map_piCongrLeft_kOutOfEMeasure {E E' : Type*} [Fintype E] [Fintype E']
    (π : E' ≃ E) (k : ℕ) :
    (kOutOfEMeasure E' k).map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) π) =
      kOutOfEMeasure E k := by
  classical
  let _ : Fintype (E → Bool) := Fintype.ofFinite (E → Bool)
  let ev := MeasurableEquiv.piCongrLeft (fun _ : E ↦ Bool) π
  have hcard : Fintype.card E' = Fintype.card E := Fintype.card_congr π
  by_cases hk : k ≤ Fintype.card E
  · have hk' : k ≤ Fintype.card E' := hcard ▸ hk
    ext s hs
    let fs : Finset (E → Bool) := s.toFinset
    rw [Measure.map_apply ev.measurable hs]
    have hs1 : ev ⁻¹' s = ⋃ ω ∈ fs, ({ev.symm ω} : Set (E' → Bool)) := by
      ext ω'
      simp only [fs, Set.mem_preimage, Set.mem_iUnion, Set.mem_toFinset, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨ev ω', h, (ev.symm_apply_apply ω').symm⟩,
        fun ⟨ω, hω, h⟩ ↦ by subst h; simpa using hω⟩
    have hs2 : s = ⋃ ω ∈ fs, ({ω} : Set (E → Bool)) := by ext ω; simp [fs]
    have hlhs : kOutOfEMeasure E' k (ev ⁻¹' s) =
        ∑ ω ∈ fs, kOutOfEMeasure E' k {ev.symm ω} := by
      rw [hs1]
      exact measure_biUnion_finset
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr (ev.symm.injective.ne hab))
        (fun _ _ ↦ measurableSet_singleton _)
    have hrhs : kOutOfEMeasure E k s = ∑ ω ∈ fs, kOutOfEMeasure E k {ω} := by
      rw [hs2]
      exact measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hwt : hammingWeight (ev.symm ω) = hammingWeight ω := by
      have heq : (ev.symm ω : E' → Bool) = ω ∘ π := by
        ext e'
        have happ := MeasurableEquiv.piCongrLeft_apply_apply π (β := fun _ : E ↦ Bool)
          (ev.symm ω) e'
        change ev (ev.symm ω) (π e') = ev.symm ω e' at happ
        rw [ev.apply_symm_apply] at happ
        exact happ.symm
      rw [heq, hammingWeight_comp_equiv]
    let _ := isProbabilityMeasure_kOutOfEMeasure hk
    let _ := isProbabilityMeasure_kOutOfEMeasure hk'
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    change kOutOfEProb E' k {ev.symm ω} = kOutOfEProb E k {ω}
    rw [kOutOfEProb_singleton hk', kOutOfEProb_singleton hk, hwt, hcard]
  · have hk' : ¬(k ≤ Fintype.card E') := hcard ▸ hk
    have hemp : sliceSet E k = ∅ := by
      ext ω; simp only [mem_sliceSet_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hk (h ▸ hammingWeight_le_card ω)
    have hemp' : sliceSet E' k = ∅ := by
      ext ω'; simp only [mem_sliceSet_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hk' (h ▸ hammingWeight_le_card ω')
    simp [kOutOfEMeasure_def, hemp, hemp']

/-- Reindexing invariance of `kOutOfEProb` along $\pi : E' \simeq E$. -/
theorem kOutOfEProb_preimage_piCongrLeft {E E' : Type*} [Fintype E] [Fintype E']
    (π : E' ≃ E) (k : ℕ) (A : Set (E → Bool)) :
    kOutOfEProb E' k (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) π ⁻¹' A) =
      kOutOfEProb E k A := by
  rw [kOutOfEProb_def, kOutOfEProb_def, measureReal_def, measureReal_def,
    ← Measure.map_apply (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) π).measurable
      (Set.toFinite A).measurableSet,
    map_piCongrLeft_kOutOfEMeasure]

/-- Global spin-flip symmetry $P_{k,E}(\neg^{-1}(A)) = P_{|E|-k,E}(A)$ for $k \le |E|$. -/
theorem kOutOfEProb_preimage_flipConfig {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (A : Set (E → Bool)) :
    kOutOfEProb E k (ProbabilityTheory.flipConfig ⁻¹' A) =
      kOutOfEProb E (Fintype.card E - k) A := by
  classical
  rw [kOutOfEProb_eq_card_filter_div, kOutOfEProb_eq_card_filter_div, Nat.choose_symm hk]
  congr 2
  refine Finset.card_bij (fun ω _ ↦ ProbabilityTheory.flipConfig ω)
    (fun ω hω ↦ ?_) (fun _ _ _ _ h ↦ by simpa using congr_arg ProbabilityTheory.flipConfig h)
    fun ω hω ↦ ⟨ProbabilityTheory.flipConfig ω, ?_, ProbabilityTheory.flipConfig_flipConfig ω⟩
  · rw [Finset.mem_filter, mem_sliceFinset_iff] at hω ⊢; exact ⟨by simp [hω.1], hω.2⟩
  · rw [Finset.mem_filter, mem_sliceFinset_iff] at hω ⊢
    rw [hammingWeight_flipConfig, hω.1]; exact ⟨by omega, by simpa using hω.2⟩

end SliceAndMeasure

/-! ### Coordinate flips, swaps, pivotality, and $0$-pivotal influences -/

section Pivotality

/-- Single-site spin flip $\omega^{(e)}$ negating coordinate $e \in E$. -/
noncomputable def flipSite {E : Type*} (ω : E → Bool) (e : E) : E → Bool :=
  ProbabilityTheory.setCoord ω e (!ω e)

/-- Definitional expansion of `flipSite`. -/
theorem flipSite_def {E : Type*} (ω : E → Bool) (e : E) :
    flipSite ω e = ProbabilityTheory.setCoord ω e (!ω e) := rfl

/-- Evaluating `flipSite ω e` at $e$ yields $\neg \omega(e)$. -/
@[simp, grind =]
theorem flipSite_same {E : Type*} (ω : E → Bool) (e : E) :
    flipSite ω e e = !ω e := by simp [flipSite_def]

/-- Evaluating `flipSite ω e` at $f \ne e$ leaves $\omega(f)$ unchanged. -/
@[grind =]
theorem flipSite_of_ne {E : Type*} (ω : E → Bool) {e f : E} (h : f ≠ e) :
    flipSite ω e f = ω f := ProbabilityTheory.setCoord_of_ne _ _ h

/-- Flipping coordinate $e$ twice recovers $\omega$. -/
@[simp, grind =]
theorem flipSite_flipSite {E : Type*} (ω : E → Bool) (e : E) :
    flipSite (flipSite ω e) e = ω := by
  ext f; by_cases hfe : f = e
  · subst hfe; simp
  · simp [flipSite_of_ne _ hfe]

/-- If $\omega(e) = \mathrm{false}$, flipping $e$ increases the configuration pointwise. -/
theorem le_flipSite_of_eq_false {E : Type*} {ω : E → Bool} {e : E} (h : ω e = false) :
    ω ≤ flipSite ω e := by rw [flipSite_def, h]; exact ProbabilityTheory.le_setCoord_true ω e

/-- If $\omega(e) = \mathrm{true}$, flipping $e$ decreases the configuration pointwise. -/
theorem flipSite_le_of_eq_true {E : Type*} {ω : E → Bool} {e : E} (h : ω e = true) :
    flipSite ω e ≤ ω := by rw [flipSite_def, h]; exact ProbabilityTheory.setCoord_false_le ω e

/-- Flipping a closed coordinate $\omega(e) = \mathrm{false}$ increments Hamming weight by $1$. -/
theorem hammingWeight_flipSite_of_eq_false {E : Type*} [Fintype E] {ω : E → Bool} {e : E}
    (h : ω e = false) : hammingWeight (flipSite ω e) = hammingWeight ω + 1 := by
  classical
  rw [hammingWeight_def, hammingWeight_def]
  have hins : (Finset.univ.filter fun f : E ↦ flipSite ω e f = true) =
      insert e (Finset.univ.filter fun f : E ↦ ω f = true) := by
    ext f; by_cases hfe : f = e
    · subst hfe; simp [h]
    · simp [flipSite_of_ne _ hfe, hfe]
  rw [hins, Finset.card_insert_of_notMem (by simp [h])]

/-- Flipping an open coordinate $\omega(e) = \mathrm{true}$ decrements Hamming weight by $1$. -/
theorem hammingWeight_flipSite_of_eq_true {E : Type*} [Fintype E] {ω : E → Bool} {e : E}
    (h : ω e = true) : hammingWeight (flipSite ω e) = hammingWeight ω - 1 := by
  have h1 := hammingWeight_flipSite_of_eq_false (ω := flipSite ω e) (e := e) (by simp [h])
  rw [flipSite_flipSite] at h1; omega

/-- Two-site swap $\omega^{(e,f)}$ exchanging coordinates $e$ and $f$. -/
noncomputable def swapSites {E : Type*} (ω : E → Bool) (e f : E) : E → Bool := by
  classical exact ω ∘ Equiv.swap e f

/-- Definitional expansion of `swapSites`. -/
theorem swapSites_def {E : Type*} (ω : E → Bool) (e f : E) :
    swapSites ω e f = ω ∘ @Equiv.swap E (Classical.decEq E) e f := rfl

/-- Evaluating `swapSites ω e f` at $e$ returns $\omega(f)$. -/
@[simp, grind =]
theorem swapSites_left {E : Type*} (ω : E → Bool) (e f : E) :
    swapSites ω e f e = ω f := by classical simp [swapSites_def]

/-- Evaluating `swapSites ω e f` at $f$ returns $\omega(e)$. -/
@[simp, grind =]
theorem swapSites_right {E : Type*} (ω : E → Bool) (e f : E) :
    swapSites ω e f f = ω e := by classical simp [swapSites_def]

/-- Evaluating `swapSites ω e f` away from $e$ and $f$ returns $\omega(g)$. -/
@[grind =]
theorem swapSites_of_ne {E : Type*} (ω : E → Bool) {e f g : E} (hge : g ≠ e) (hgf : g ≠ f) :
    swapSites ω e f g = ω g := by
  classical simp [swapSites_def, Equiv.swap_apply_of_ne_of_ne hge hgf]

/-- Swapping a coordinate with itself is the identity on configurations. -/
@[simp, grind =]
theorem swapSites_self {E : Type*} (ω : E → Bool) (e : E) :
    swapSites ω e e = ω := by classical ext g; simp [swapSites_def]

/-- Symmetry `swapSites ω e f = swapSites ω f e` in the swapped pair. -/
theorem swapSites_comm {E : Type*} (ω : E → Bool) (e f : E) :
    swapSites ω e f = swapSites ω f e := by classical simp [swapSites_def, Equiv.swap_comm]

/-- Applying the same two-site swap twice recovers $\omega$. -/
@[simp, grind =]
theorem swapSites_swapSites {E : Type*} (ω : E → Bool) (e f : E) :
    swapSites (swapSites ω e f) e f = ω := by classical ext g; simp [swapSites_def]

/-- Two-site swaps preserve Hamming weight: $|\omega^{(e,f)}| = |\omega|$. -/
@[simp, grind =]
theorem hammingWeight_swapSites {E : Type*} [Fintype E] (ω : E → Bool) (e f : E) :
    hammingWeight (swapSites ω e f) = hammingWeight ω := by
  classical rw [swapSites_def]; exact hammingWeight_comp_equiv ω (Equiv.swap e f)

/-- Membership in `sliceSet E k` is invariant under `swapSites`. -/
@[grind =]
theorem swapSites_mem_sliceSet_iff {E : Type*} [Fintype E] {k : ℕ} (ω : E → Bool) (e f : E) :
    swapSites ω e f ∈ sliceSet E k ↔ ω ∈ sliceSet E k := by simp

/-- Measure-preserving invariance of $P_{k,E}$ under two-site coordinate swaps. -/
@[simp]
theorem kOutOfEProb_preimage_swapSites {E : Type*} [Fintype E] (k : ℕ)
    (e f : E) (A : Set (E → Bool)) :
    kOutOfEProb E k ((fun ω ↦ swapSites ω e f) ⁻¹' A) = kOutOfEProb E k A := by
  classical
  have hpre : (fun ω : E → Bool ↦ swapSites ω e f) ⁻¹' A =
      MeasurableEquiv.piCongrLeft (fun _ : E ↦ Bool) (Equiv.swap e f) ⁻¹' A := by
    ext ω
    have heq : MeasurableEquiv.piCongrLeft (fun _ : E ↦ Bool) (Equiv.swap e f) ω =
        swapSites ω e f := by
      ext g
      have hswap := MeasurableEquiv.piCongrLeft_apply_apply (Equiv.swap e f)
        (β := fun _ : E ↦ Bool) ω (Equiv.swap e f g)
      rw [Equiv.swap_apply_self] at hswap
      exact hswap
    simp [heq]
  rw [hpre, kOutOfEProb_preimage_piCongrLeft]

/-- When $\omega(e) = \mathrm{false}$ and $\omega(f) = \mathrm{true}$, swapping $e$ and $f$ is
pointwise dominated by `flipSite ω e`. -/
theorem swapSites_le_flipSite_of_false_true {E : Type*} {ω : E → Bool} {e f : E}
    (he : ω e = false) (hf : ω f = true) : swapSites ω e f ≤ flipSite ω e := by
  intro g; by_cases hge : g = e
  · subst hge; simp [he, hf]
  · rw [flipSite_of_ne _ hge]
    by_cases hgf : g = f
    · subst hgf; simp [he, hf]
    · rw [swapSites_of_ne _ hge hgf]

/-- Exclusive membership predicate asserting that exactly one of $x$ and $y$ belongs to $B$. -/
def ExclusivelyIn {Ω : Type*} (x y : Ω) (B : Set Ω) : Prop :=
  (x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B)

/-- Definitional expansion of `ExclusivelyIn`. -/
theorem exclusivelyIn_def {Ω : Type*} (x y : Ω) (B : Set Ω) :
    ExclusivelyIn x y B = ((x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B)) := rfl

/-- `ExclusivelyIn x y B` holds iff $x \in B$ and $y \in B$ have opposite truth values. -/
@[simp, grind =]
theorem exclusivelyIn_iff_not_iff {Ω : Type*} {x y : Ω} {B : Set Ω} :
    ExclusivelyIn x y B ↔ ¬(x ∈ B ↔ y ∈ B) := by rw [exclusivelyIn_def]; tauto

/-- Symmetry of `ExclusivelyIn` in $(x, y)$. -/
theorem exclusivelyIn_symm {Ω : Type*} {x y : Ω} {B : Set Ω} :
    ExclusivelyIn x y B ↔ ExclusivelyIn y x B := by simp [iff_comm]

/-- Irreflexivity of `ExclusivelyIn`. -/
theorem not_exclusivelyIn_self {Ω : Type*} (x : Ω) (B : Set Ω) : ¬ExclusivelyIn x x B := by simp

/-- Complement invariance of `ExclusivelyIn`. -/
@[grind =]
theorem exclusivelyIn_compl {Ω : Type*} (x y : Ω) (B : Set Ω) :
    ExclusivelyIn x y Bᶜ ↔ ExclusivelyIn x y B := by
  rw [exclusivelyIn_def, exclusivelyIn_def]; simp; tauto

/-- Site pivotality of $e \in E$ for $A$ in configuration $\omega$. -/
def IsPivotal {E : Type*} (A : Set (E → Bool)) (ω : E → Bool) (e : E) : Prop :=
  ExclusivelyIn ω (flipSite ω e) A

/-- Definitional expansion of `IsPivotal`. -/
theorem isPivotal_def {E : Type*} (A : Set (E → Bool)) (ω : E → Bool) (e : E) :
    IsPivotal A ω e = ExclusivelyIn ω (flipSite ω e) A := rfl

/-- `IsPivotal A ω e` holds iff membership in $A$ changes upon flipping coordinate $e$. -/
@[simp, grind =]
theorem isPivotal_iff_not_iff {E : Type*} {A : Set (E → Bool)} {ω : E → Bool} {e : E} :
    IsPivotal A ω e ↔ ¬(ω ∈ A ↔ flipSite ω e ∈ A) := by simp [isPivotal_def]

/-- Flipping coordinate $e$ preserves pivotality of $e$ for $A$. -/
@[grind =]
theorem isPivotal_flipSite_self {E : Type*} (A : Set (E → Bool)) (ω : E → Bool) (e : E) :
    IsPivotal A (flipSite ω e) e ↔ IsPivotal A ω e := by
  rw [isPivotal_def, isPivotal_def, flipSite_flipSite, exclusivelyIn_symm]

/-- Complementing the event $A$ preserves pivotality of every site $e$. -/
@[grind =]
theorem isPivotal_compl {E : Type*} (A : Set (E → Bool)) (ω : E → Bool) (e : E) :
    IsPivotal Aᶜ ω e ↔ IsPivotal A ω e := by rw [isPivotal_def, isPivotal_def, exclusivelyIn_compl]

/-- A site $e \in E$ is $0$-pivotal for $A$ in $\omega$ if $e$ is pivotal and $\omega(e) =
\mathrm{false}$. -/
def IsZeroPivotal {E : Type*} (A : Set (E → Bool)) (ω : E → Bool) (e : E) : Prop :=
  IsPivotal A ω e ∧ ω e = false

/-- Definitional expansion of `IsZeroPivotal`. -/
theorem isZeroPivotal_def {E : Type*} (A : Set (E → Bool)) (ω : E → Bool) (e : E) :
    IsZeroPivotal A ω e = (IsPivotal A ω e ∧ ω e = false) := rfl

/-- Unfolding equivalence for `IsZeroPivotal`. -/
@[simp, grind =]
theorem isZeroPivotal_iff {E : Type*} {A : Set (E → Bool)} {ω : E → Bool} {e : E} :
    IsZeroPivotal A ω e ↔ ExclusivelyIn ω (flipSite ω e) A ∧ ω e = false := by
  rw [isZeroPivotal_def, isPivotal_def]

/-- For an increasing event $A$, $e$ is $0$-pivotal in $\omega$ iff $\omega \notin A$,
$\omega^{(e)} \in A$, and $\omega(e) = \mathrm{false}$. -/
theorem isZeroPivotal_of_isUpperSet_iff {E : Type*} {A : Set (E → Bool)} (hA : IsUpperSet A)
    {ω : E → Bool} {e : E} :
    IsZeroPivotal A ω e ↔ ω ∉ A ∧ flipSite ω e ∈ A ∧ ω e = false := by
  rw [isZeroPivotal_def, isPivotal_def, exclusivelyIn_def]
  refine ⟨fun ⟨hor, he⟩ ↦ ?_, fun ⟨hnA, hfA, he⟩ ↦ ⟨Or.inr ⟨hnA, hfA⟩, he⟩⟩
  rcases hor with ⟨hωA, hnfA⟩ | ⟨hnA, hfA⟩
  · exact absurd (hA (le_flipSite_of_eq_false he) hωA) hnfA
  · exact ⟨hnA, hfA, he⟩

/-- Pair pivotality of $(e, f)$ for $A$ in $\omega$. -/
def IsPivotalPair {E : Type*} (A : Set (E → Bool)) (ω : E → Bool) (e f : E) : Prop :=
  e ≠ f ∧ ExclusivelyIn ω (swapSites ω e f) A

/-- Definitional expansion of `IsPivotalPair`. -/
theorem isPivotalPair_def {E : Type*} (A : Set (E → Bool)) (ω : E → Bool) (e f : E) :
    IsPivotalPair A ω e f = (e ≠ f ∧ ExclusivelyIn ω (swapSites ω e f) A) := rfl

/-- `IsPivotalPair A ω e f` holds iff `ExclusivelyIn ω (swapSites ω e f) A`. -/
@[simp, grind =]
theorem isPivotalPair_iff_exclusivelyIn {E : Type*} {A : Set (E → Bool)} {ω : E → Bool}
    {e f : E} : IsPivotalPair A ω e f ↔ ExclusivelyIn ω (swapSites ω e f) A := by
  rw [isPivotalPair_def]
  refine ⟨And.right, fun hex ↦ ⟨?_, hex⟩⟩
  rintro rfl; rw [swapSites_self] at hex; exact not_exclusivelyIn_self ω A hex

/-- Symmetry of `IsPivotalPair` in $(e, f)$. -/
theorem isPivotalPair_symm {E : Type*} {A : Set (E → Bool)} {ω : E → Bool} {e f : E} :
    IsPivotalPair A ω e f ↔ IsPivotalPair A ω f e := by
  rw [isPivotalPair_iff_exclusivelyIn, isPivotalPair_iff_exclusivelyIn, swapSites_comm]

/-- $0$-pivotal influence $I_{k,E}^A(e) = P_{k,E}(\{\omega \mid \mathrm{IsZeroPivotal}\, A\,
\omega\, e\})$. -/
noncomputable def zeroPivotalInfluence {E : Type*} [Fintype E] (k : ℕ)
    (A : Set (E → Bool)) (e : E) : ℝ :=
  kOutOfEProb E k {ω | IsZeroPivotal A ω e}

/-- Definitional expansion of `zeroPivotalInfluence`. -/
theorem zeroPivotalInfluence_def {E : Type*} [Fintype E] (k : ℕ)
    (A : Set (E → Bool)) (e : E) :
    zeroPivotalInfluence k A e = kOutOfEProb E k {ω | IsZeroPivotal A ω e} := rfl

/-- Nonnegativity $0 \le I_{k,E}^A(e)$ of the $0$-pivotal influence. -/
theorem zeroPivotalInfluence_nonneg {E : Type*} [Fintype E] (k : ℕ)
    (A : Set (E → Bool)) (e : E) : 0 ≤ zeroPivotalInfluence k A e := kOutOfEProb_nonneg k _

/-- Upper bound $I_{k,E}^A(e) \le 1$ on the $0$-pivotal influence. -/
theorem zeroPivotalInfluence_le_one {E : Type*} [Fintype E] (k : ℕ)
    (A : Set (E → Bool)) (e : E) : zeroPivotalInfluence k A e ≤ 1 := kOutOfEProb_le_one k _

/-- Number $N_A^0(\omega)$ of coordinates $e \in E$ that are $0$-pivotal for $A$ in $\omega$. -/
noncomputable def zeroPivotalCount {E : Type*} [Fintype E]
    (A : Set (E → Bool)) (ω : E → Bool) : ℕ := by
  classical exact (Finset.univ.filter fun e ↦ IsZeroPivotal A ω e).card

/-- Definitional expansion of `zeroPivotalCount`. -/
theorem zeroPivotalCount_def {E : Type*} [Fintype E]
    (A : Set (E → Bool)) (ω : E → Bool) :
    zeroPivotalCount A ω =
      (@Finset.filter E (fun e ↦ IsZeroPivotal A ω e)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card := rfl

/-- Upper bound $N_A^0(\omega) \le |E|$ on the number of $0$-pivotal coordinates. -/
theorem zeroPivotalCount_le_card {E : Type*} [Fintype E]
    (A : Set (E → Bool)) (ω : E → Bool) : zeroPivotalCount A ω ≤ Fintype.card E := by
  classical rw [zeroPivotalCount_def, ← Finset.card_univ]; exact Finset.card_filter_le _ _

/-- Linearity of expectation $E_{k,E}[N_A^0] = \sum_{e \in E} I_{k,E}^A(e)$ for $k \le |E|$. -/
theorem integral_zeroPivotalCount_eq_sum {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (A : Set (E → Bool)) :
    ∫ ω, (zeroPivotalCount A ω : ℝ) ∂(kOutOfEMeasure E k) =
      ∑ e : E, zeroPivotalInfluence k A e := by
  classical
  rw [integral_kOutOfEMeasure_eq_sum hk]
  have hsum : ∑ ω ∈ sliceFinset E k, (zeroPivotalCount A ω : ℝ) =
      ∑ e : E, (((sliceFinset E k).filter fun ω ↦ IsZeroPivotal A ω e).card : ℝ) := by
    have hcard : ∀ ω : E → Bool, (zeroPivotalCount A ω : ℝ) =
        ∑ e : E, if IsZeroPivotal A ω e then (1 : ℝ) else 0 := fun ω ↦ by
      rw [zeroPivotalCount_def, Finset.card_filter]; push_cast; rfl
    simp_rw [hcard]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [zeroPivotalInfluence_def, kOutOfEProb_eq_card_filter_div, div_eq_inv_mul]; rfl

end Pivotality

/-! ### Adaptive decision trees, stopping time $\tau$, and revealments -/

section DecisionTrees

/-- Adaptive decision tree $T = (e_1, \phi)$ over a finite ground set $E$. -/
structure DecisionTree (E : Type*) [Fintype E] where
  /-- First queried element $e_1 \in E$. -/
  first : E
  /-- Adaptive selection functions $\phi_{m+1}$ choosing the next unexamined element of $E$
  from a prefix of $1 \le m < |E|$ distinct queried elements and their revealed values. -/
  next : ∀ {m : ℕ}, 1 ≤ m → m < Fintype.card E →
    ∀ (es : Fin m ↪ E), (Fin m → Bool) → {e : E // ∀ i : Fin m, e ≠ es i}

/-- Existence of a decision tree on $E$ implies $1 \le |E|$. -/
theorem DecisionTree.card_pos {E : Type*} [Fintype E] (T : DecisionTree E) :
    1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨T.first⟩

/-- Adaptive prefix embedding ${\bf e}_{[t]} : \mathrm{Fin}\, t \hookrightarrow E$ of the first
$t \le |E|$ distinct coordinates queried by decision tree $T$ on configuration $\omega$. -/
def queryPrefix {E : Type*} [Fintype E] (T : DecisionTree E) (ω : E → Bool) :
    ∀ (t : ℕ), t ≤ Fintype.card E → (Fin t ↪ E)
  | 0, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | 1, _ => ⟨fun _ ↦ T.first, fun i j _ ↦ Subsingleton.elim i j⟩
  | m + 2, ht =>
      let es := queryPrefix T ω (m + 1) (Nat.le_of_succ_le ht)
      let nxt := T.next (Nat.succ_pos m) ht es (fun i ↦ ω (es i))
      ⟨Fin.snoc (es : Fin (m + 1) → E) nxt.1, by
        intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · exact fun _ ↦ rfl
        · intro hij
          rw [Fin.snoc_last (α := fun _ ↦ E), Fin.snoc_castSucc (α := fun _ ↦ E)] at hij
          exact absurd hij (nxt.2 j')
        · intro hij
          rw [Fin.snoc_last (α := fun _ ↦ E), Fin.snoc_castSucc (α := fun _ ↦ E)] at hij
          exact absurd hij.symm (nxt.2 i')
        · intro hij
          rw [Fin.snoc_castSucc (α := fun _ ↦ E), Fin.snoc_castSucc (α := fun _ ↦ E)] at hij
          exact congrArg Fin.castSucc (es.injective hij)⟩

/-- Definitional unfolding of `queryPrefix` at step $1$. -/
@[simp, grind =]
theorem queryPrefix_one_apply {E : Type*} [Fintype E] (T : DecisionTree E)
    (ω : E → Bool) (ht : 1 ≤ Fintype.card E) (i : Fin 1) :
    queryPrefix T ω 1 ht i = T.first := rfl

/-- Stepwise prefix compatibility of `queryPrefix` on `i.castSucc`. -/
@[grind =]
theorem queryPrefix_succ_castSucc {E : Type*} [Fintype E] (T : DecisionTree E)
    (ω : E → Bool) {m : ℕ} (ht : m + 1 ≤ Fintype.card E) (i : Fin m) :
    queryPrefix T ω (m + 1) ht i.castSucc = queryPrefix T ω m (Nat.le_of_succ_le ht) i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ k => exact Fin.snoc_castSucc (α := fun _ ↦ E) _ _ i

/-- Stepwise selection rule of `queryPrefix` at `Fin.last m` for $1 \le m < |E|$. -/
theorem queryPrefix_succ_last {E : Type*} [Fintype E] (T : DecisionTree E)
    (ω : E → Bool) {m : ℕ} (hm : 1 ≤ m) (ht : m < Fintype.card E) :
    queryPrefix T ω (m + 1) ht (Fin.last m) =
      (T.next hm ht (queryPrefix T ω m ht.le)
        (fun i ↦ ω (queryPrefix T ω m ht.le i))).1 := by
  cases m with
  | zero => omega
  | succ k => exact Fin.snoc_last (α := fun _ ↦ E) _ _

/-- Monotone prefix restriction of `queryPrefix` for $s \le t \le |E|$. -/
theorem queryPrefix_castLE {E : Type*} [Fintype E] (T : DecisionTree E)
    (ω : E → Bool) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ Fintype.card E) (i : Fin s) :
    queryPrefix T ω s (hst.trans ht) i = queryPrefix T ω t ht ⟨i.1, lt_of_lt_of_le i.2 hst⟩ := by
  induction t with
  | zero =>
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hst
      subst hs0; exact Fin.elim0 i
  | succ m ih =>
      rcases eq_or_lt_of_le hst with rfl | hlt
      · rfl
      · have hsm : s ≤ m := Nat.lt_succ_iff.mp hlt
        rw [ih hsm (Nat.le_of_succ_le ht)]
        exact (queryPrefix_succ_castSucc T ω ht ⟨i.1, lt_of_lt_of_le i.2 hsm⟩).symm

/-- Full adaptive query bijection ${\bf e} : \mathrm{Fin}\, |E| \simeq E$ on configuration
$\omega$. -/
noncomputable def querySeq {E : Type*} [Fintype E] (T : DecisionTree E) (ω : E → Bool) :
    Fin (Fintype.card E) ≃ E :=
  Equiv.ofBijective (queryPrefix T ω (Fintype.card E) le_rfl)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(queryPrefix T ω (Fintype.card E) le_rfl).injective, Fintype.card_fin _⟩)

/-- Definitional evaluation of `querySeq` via the full-length `queryPrefix`. -/
theorem querySeq_def {E : Type*} [Fintype E] (T : DecisionTree E) (ω : E → Bool)
    (i : Fin (Fintype.card E)) :
    querySeq T ω i = queryPrefix T ω (Fintype.card E) le_rfl i := rfl

/-- `queryPrefix T ω t ht i` agrees with `querySeq T ω` at $\langle i, i < |E| \rangle$. -/
@[simp, grind =]
theorem queryPrefix_apply_eq_querySeq {E : Type*} [Fintype E] (T : DecisionTree E)
    (ω : E → Bool) {t : ℕ} (ht : t ≤ Fintype.card E) (i : Fin t) :
    queryPrefix T ω t ht i = querySeq T ω ⟨i.1, lt_of_lt_of_le i.2 ht⟩ :=
  queryPrefix_castLE T ω ht le_rfl i

/-- The initial queried element ($0$-indexed) of `querySeq T ω` is `T.first`. -/
@[simp, grind =]
theorem querySeq_zero {E : Type*} [Fintype E] (T : DecisionTree E) (ω : E → Bool)
    (h : 0 < Fintype.card E) : querySeq T ω ⟨0, h⟩ = T.first := by
  rw [← queryPrefix_apply_eq_querySeq T ω h ⟨0, Nat.zero_lt_one⟩, queryPrefix_one_apply]

/-- Inductive selection formula for the $(m+1)$-st queried element ($0$-indexed at $m$). -/
theorem querySeq_succ {E : Type*} [Fintype E] (T : DecisionTree E) (ω : E → Bool)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m < Fintype.card E) :
    querySeq T ω ⟨m, hm⟩ =
      (T.next hm1 hm (queryPrefix T ω m hm.le)
        (fun i ↦ ω (queryPrefix T ω m hm.le i))).1 := by
  have h1 := queryPrefix_apply_eq_querySeq T ω (Nat.succ_le_of_lt hm) (Fin.last m)
  exact h1.symm.trans (queryPrefix_succ_last T ω hm1 hm)

/-- Finite set ${\bf e}_{[t]} \subseteq E$ of coordinates queried during the first $t$ steps. -/
noncomputable def queriedFinset {E : Type*} [Fintype E] (T : DecisionTree E)
    (ω : E → Bool) (t : ℕ) : Finset E :=
  (Finset.univ.filter fun i : Fin (Fintype.card E) ↦ i.1 < t).map (querySeq T ω).toEmbedding

/-- Definitional expansion of `queriedFinset`. -/
theorem queriedFinset_def {E : Type*} [Fintype E] (T : DecisionTree E)
    (ω : E → Bool) (t : ℕ) :
    queriedFinset T ω t =
      (Finset.univ.filter fun i : Fin (Fintype.card E) ↦ i.1 < t).map
        (querySeq T ω).toEmbedding := rfl

/-- Membership in `queriedFinset T ω t` holds iff $e = {\bf e}_i$ for some $i < t$. -/
@[simp, grind =]
theorem mem_queriedFinset_iff {E : Type*} [Fintype E] {T : DecisionTree E}
    {ω : E → Bool} {t : ℕ} {e : E} :
    e ∈ queriedFinset T ω t ↔ ∃ i : Fin (Fintype.card E), i.1 < t ∧ querySeq T ω i = e := by
  rw [queriedFinset_def, Finset.mem_map]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]

/-- Every element in the image of `queryPrefix T ω t ht` belongs to `queriedFinset T ω t`. -/
theorem queryPrefix_mem_queriedFinset {E : Type*} [Fintype E] (T : DecisionTree E)
    (ω : E → Bool) {t : ℕ} (ht : t ≤ Fintype.card E) (i : Fin t) :
    queryPrefix T ω t ht i ∈ queriedFinset T ω t :=
  mem_queriedFinset_iff.mpr
    ⟨⟨i.1, lt_of_lt_of_le i.2 ht⟩, i.2, (queryPrefix_apply_eq_querySeq T ω ht i).symm⟩

/-- Monotonicity of `queriedFinset T ω t` in the step parameter $t$. -/
theorem queriedFinset_mono {E : Type*} [Fintype E] (T : DecisionTree E) (ω : E → Bool)
    {s t : ℕ} (hst : s ≤ t) : queriedFinset T ω s ⊆ queriedFinset T ω t := fun _ he ↦ by
  rcases mem_queriedFinset_iff.mp he with ⟨i, hi, rfl⟩
  exact mem_queriedFinset_iff.mpr ⟨i, lt_of_lt_of_le hi hst, rfl⟩

/-- At time $0$, no coordinates have been queried. -/
@[simp, grind =]
theorem queriedFinset_zero {E : Type*} [Fintype E] (T : DecisionTree E) (ω : E → Bool) :
    queriedFinset T ω 0 = ∅ := by ext e; simp

/-- Stepwise expansion of `queriedFinset` for $t < |E|$. -/
theorem queriedFinset_succ {E : Type*} [Fintype E] [DecidableEq E]
    (T : DecisionTree E) (ω : E → Bool) {t : ℕ} (ht : t < Fintype.card E) :
    queriedFinset T ω (t + 1) = insert (querySeq T ω ⟨t, ht⟩) (queriedFinset T ω t) := by
  ext e; simp only [mem_queriedFinset_iff, Finset.mem_insert]
  refine ⟨fun ⟨i, hi, he⟩ ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with h_eq | h_lt
    · left
      have hfin : i = ⟨t, ht⟩ := Fin.ext h_eq
      rw [← hfin, he]
    · exact Or.inr ⟨i, h_lt, he⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨⟨t, ht⟩, Nat.lt_succ_self t, rfl⟩
    · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

/-- At step $|E|$, `queriedFinset` exhausts `Finset.univ`. -/
@[simp, grind =]
theorem queriedFinset_card_eq_univ {E : Type*} [Fintype E] (T : DecisionTree E) (ω : E → Bool) :
    queriedFinset T ω (Fintype.card E) = Finset.univ := by
  ext e; simp only [mem_queriedFinset_iff, Finset.mem_univ, iff_true]
  exact ⟨(querySeq T ω).symm e, ((querySeq T ω).symm e).2, (querySeq T ω).apply_symm_apply e⟩

/-- Cardinality of `queriedFinset T ω t` equals $\min(t, |E|)$. -/
@[simp, grind =]
theorem card_queriedFinset {E : Type*} [Fintype E] (T : DecisionTree E)
    (ω : E → Bool) (t : ℕ) :
    (queriedFinset T ω t).card = min t (Fintype.card E) := by
  rw [queriedFinset_def, Finset.card_map]
  by_cases ht : t ≤ Fintype.card E
  · rw [Nat.min_eq_left ht]
    have hbij : (Finset.univ.filter fun i : Fin (Fintype.card E) ↦ i.1 < t).card =
        (Finset.univ : Finset (Fin t)).card :=
      Finset.card_bij (fun (i : Fin (Fintype.card E)) (hi : i ∈ Finset.univ.filter
          fun j : Fin (Fintype.card E) ↦ j.1 < t) ↦
          (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin t))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin t → ℕ) h))
        fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  · push Not at ht; rw [Nat.min_eq_right ht.le]
    have hall : (Finset.univ.filter fun i : Fin (Fintype.card E) ↦ i.1 < t) = Finset.univ := by
      ext i; simp [lt_trans i.2 ht]
    rw [hall, Finset.card_univ, Fintype.card_fin]

/-- Causality of `queryPrefix` under agreement on `queriedFinset T ω t`. -/
theorem queryPrefix_eq_of_eqOn {E : Type*} [Fintype E] (T : DecisionTree E)
    {ω ω' : E → Bool} {t : ℕ} (ht : t ≤ Fintype.card E)
    (heq : ∀ e ∈ queriedFinset T ω t, ω' e = ω e) :
    queryPrefix T ω' t ht = queryPrefix T ω t ht := by
  induction t with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
      cases m with
      | zero => ext i; rfl
      | succ k =>
          have hm : k + 1 ≤ Fintype.card E := Nat.le_of_succ_le ht
          have heq_m : ∀ e ∈ queriedFinset T ω (k + 1), ω' e = ω e :=
            fun e he ↦ heq e (queriedFinset_mono T ω (Nat.le_succ _) he)
          have hpref : queryPrefix T ω' (k + 1) hm = queryPrefix T ω (k + 1) hm := ih hm heq_m
          have hval : (fun i : Fin (k + 1) ↦ ω' (queryPrefix T ω' (k + 1) hm i)) =
              (fun i : Fin (k + 1) ↦ ω (queryPrefix T ω (k + 1) hm i)) := by
            ext i; rw [hpref]; exact heq_m _ (queryPrefix_mem_queriedFinset T ω hm i)
          ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · rw [queryPrefix_succ_last T ω' (Nat.succ_pos k) ht,
              queryPrefix_succ_last T ω (Nat.succ_pos k) ht]
            have hlt : k + 1 < Fintype.card E := ht
            have hpref' : queryPrefix T ω' (k + 1) hlt.le = queryPrefix T ω (k + 1) hlt.le := hpref
            have hval' : (fun i : Fin (k + 1) ↦ ω' (queryPrefix T ω' (k + 1) hlt.le i)) =
                (fun i : Fin (k + 1) ↦ ω (queryPrefix T ω (k + 1) hlt.le i)) := hval
            rw [hval', hpref']
          · rw [queryPrefix_succ_castSucc, queryPrefix_succ_castSucc, hpref]

/-- Causality of the next queried coordinate ($0$-indexed at $t < |E|$) under agreement on
`queriedFinset T ω t`. -/
theorem querySeq_eq_of_eqOn {E : Type*} [Fintype E] (T : DecisionTree E)
    {ω ω' : E → Bool} {t : ℕ} (ht : t < Fintype.card E)
    (heq : ∀ e ∈ queriedFinset T ω t, ω' e = ω e) :
    querySeq T ω' ⟨t, ht⟩ = querySeq T ω ⟨t, ht⟩ := by
  cases t with
  | zero => simp
  | succ k =>
      have hpref := queryPrefix_eq_of_eqOn T ht.le heq
      rw [querySeq_succ T ω' (Nat.succ_pos k) ht, querySeq_succ T ω (Nat.succ_pos k) ht]
      have hval : (fun i : Fin (k + 1) ↦ ω' (queryPrefix T ω' (k + 1) ht.le i)) =
          (fun i : Fin (k + 1) ↦ ω (queryPrefix T ω (k + 1) ht.le i)) := by
        ext i; rw [hpref]; exact heq _ (queryPrefix_mem_queriedFinset T ω ht.le i)
      rw [hval, hpref]

/-- Causality of `queriedFinset` under agreement on `queriedFinset T ω t`. -/
theorem queriedFinset_eq_of_eqOn {E : Type*} [Fintype E] (T : DecisionTree E)
    {ω ω' : E → Bool} {t : ℕ} (ht : t ≤ Fintype.card E)
    (heq : ∀ e ∈ queriedFinset T ω t, ω' e = ω e) :
    queriedFinset T ω' t = queriedFinset T ω t := by
  have hpref := queryPrefix_eq_of_eqOn T ht heq
  ext e; simp only [mem_queriedFinset_iff]
  refine ⟨fun ⟨i, hi, he⟩ ↦ ⟨i, hi, ?_⟩, fun ⟨i, hi, he⟩ ↦ ⟨i, hi, ?_⟩⟩
  · have h1 := queryPrefix_apply_eq_querySeq T ω' ht ⟨i.1, hi⟩
    have h2 := queryPrefix_apply_eq_querySeq T ω ht ⟨i.1, hi⟩
    rw [hpref] at h1; exact h2.symm.trans (h1.trans he)
  · have h1 := queryPrefix_apply_eq_querySeq T ω' ht ⟨i.1, hi⟩
    have h2 := queryPrefix_apply_eq_querySeq T ω ht ⟨i.1, hi⟩
    rw [hpref] at h1; exact h1.symm.trans (h2.trans he)

/-- Predicate asserting that after $t$ queries ($1 \le t \le |E|$), $\omega|_{{\bf e}_{[t]}}$
uniquely determines whether $\omega \in A$. -/
def DeterminesAt {E : Type*} [Fintype E] (A : Set (E → Bool)) (T : DecisionTree E)
    (ω : E → Bool) (t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ Fintype.card E ∧
    ∀ ω' : E → Bool, (∀ e ∈ queriedFinset T ω t, ω' e = ω e) → (ω' ∈ A ↔ ω ∈ A)

/-- Definitional expansion of `DeterminesAt`. -/
theorem determinesAt_def {E : Type*} [Fintype E] (A : Set (E → Bool)) (T : DecisionTree E)
    (ω : E → Bool) (t : ℕ) :
    DeterminesAt A T ω t =
      (1 ≤ t ∧ t ≤ Fintype.card E ∧
        ∀ ω' : E → Bool, (∀ e ∈ queriedFinset T ω t, ω' e = ω e) → (ω' ∈ A ↔ ω ∈ A)) := rfl

/-- Unfolding equivalence for `DeterminesAt`. -/
@[simp, grind =]
theorem determinesAt_iff {E : Type*} [Fintype E] {A : Set (E → Bool)} {T : DecisionTree E}
    {ω : E → Bool} {t : ℕ} :
    DeterminesAt A T ω t ↔
      1 ≤ t ∧ t ≤ Fintype.card E ∧
        ∀ ω' : E → Bool, (∀ e ∈ queriedFinset T ω t, ω' e = ω e) → (ω' ∈ A ↔ ω ∈ A) :=
  Iff.rfl

/-- Examining all $|E|$ coordinates always determines membership in $A$. -/
theorem determinesAt_card {E : Type*} [Fintype E] (A : Set (E → Bool)) (T : DecisionTree E)
    (ω : E → Bool) : DeterminesAt A T ω (Fintype.card E) := by
  refine ⟨T.card_pos, le_rfl, fun ω' heq ↦ ?_⟩
  have hω : ω' = ω := by ext e; exact heq e (by simp)
  rw [hω]

/-- Causality of `DeterminesAt` under agreement on `queriedFinset T ω t`. -/
theorem determinesAt_iff_of_eqOn {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) {ω ω' : E → Bool} {t : ℕ} (ht : t ≤ Fintype.card E)
    (heq : ∀ e ∈ queriedFinset T ω t, ω' e = ω e) :
    DeterminesAt A T ω' t ↔ DeterminesAt A T ω t := by
  have hfin := queriedFinset_eq_of_eqOn T ht heq
  simp only [determinesAt_iff, hfin]
  refine ⟨fun ⟨h1, h2, hall⟩ ↦ ⟨h1, h2, fun σ hσ ↦ ?_⟩,
    fun ⟨h1, h2, hall⟩ ↦ ⟨h1, h2, fun σ hσ ↦ ?_⟩⟩
  · have hω_mem : ω ∈ A ↔ ω' ∈ A := hall ω fun e he ↦ (heq e he).symm
    exact (hall σ fun e he ↦ (hσ e he).trans (heq e he).symm).trans hω_mem.symm
  · have hω'_mem : ω' ∈ A ↔ ω ∈ A := hall ω' heq
    exact (hall σ fun e he ↦ (hσ e he).trans (heq e he)).trans hω'_mem.symm

/-- Stopping time $\tau(\omega)$ of decision tree $T$ for event $A$. -/
noncomputable def stoppingTime {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) (ω : E → Bool) : ℕ := by
  classical exact Nat.find ⟨Fintype.card E, determinesAt_card A T ω⟩

/-- Definitional expansion of `stoppingTime`. -/
theorem stoppingTime_def {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) (ω : E → Bool) :
    stoppingTime A T ω =
      @Nat.find (DeterminesAt A T ω) (fun _ ↦ Classical.propDecidable _)
        ⟨Fintype.card E, determinesAt_card A T ω⟩ := rfl

/-- The stopping time $\tau(\omega)$ satisfies `DeterminesAt A T ω (stoppingTime A T ω)`. -/
theorem determinesAt_stoppingTime {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) (ω : E → Bool) :
    DeterminesAt A T ω (stoppingTime A T ω) := by
  classical rw [stoppingTime_def]; exact Nat.find_spec ⟨Fintype.card E, determinesAt_card A T ω⟩

/-- Lower bound $1 \le \tau(\omega)$ on the stopping time. -/
theorem one_le_stoppingTime {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) (ω : E → Bool) : 1 ≤ stoppingTime A T ω :=
  (determinesAt_stoppingTime A T ω).1

/-- Upper bound $\tau(\omega) \le |E|$ on the stopping time. -/
theorem stoppingTime_le_card {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) (ω : E → Bool) : stoppingTime A T ω ≤ Fintype.card E :=
  (determinesAt_stoppingTime A T ω).2.1

/-- Minimality of $\tau(\omega)$ among all determination times. -/
theorem stoppingTime_le_of_determinesAt {E : Type*} [Fintype E] {A : Set (E → Bool)}
    {T : DecisionTree E} {ω : E → Bool} {t : ℕ} (ht : DeterminesAt A T ω t) :
    stoppingTime A T ω ≤ t := by
  classical rw [stoppingTime_def]; exact Nat.find_min' ⟨Fintype.card E, determinesAt_card A T ω⟩ ht

/-- Agreement on the coordinates queried up to time $\tau(\omega)$ preserves membership in $A$. -/
theorem mem_iff_of_eqOn_stoppingTime {E : Type*} [Fintype E] {A : Set (E → Bool)}
    {T : DecisionTree E} {ω ω' : E → Bool}
    (heq : ∀ e ∈ queriedFinset T ω (stoppingTime A T ω), ω' e = ω e) : ω' ∈ A ↔ ω ∈ A :=
  (determinesAt_stoppingTime A T ω).2.2 ω' heq

/-- Measurability of $\{t \le \tau\}$ with respect to ${\bf X}_{{\bf e}_{[t-1]}}$: if $t \le |E|$
and $\omega'$ agrees with $\omega$ on `queriedFinset T ω (t - 1)`, then
$t \le \tau(\omega') \leftrightarrow t \le \tau(\omega)$. -/
theorem le_stoppingTime_iff_of_eqOn {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) {ω ω' : E → Bool} {t : ℕ} (ht : t ≤ Fintype.card E)
    (heq : ∀ e ∈ queriedFinset T ω (t - 1), ω' e = ω e) :
    t ≤ stoppingTime A T ω' ↔ t ≤ stoppingTime A T ω := by
  have ht1 : t - 1 ≤ Fintype.card E := (Nat.sub_le t 1).trans ht
  suffices ∀ s < t, DeterminesAt A T ω' s ↔ DeterminesAt A T ω s by
    refine ⟨fun h' ↦ ?_, fun h ↦ ?_⟩ <;> by_contra hlt <;> push Not at hlt
    · exact absurd (h'.trans (stoppingTime_le_of_determinesAt
        ((this _ hlt).mpr (determinesAt_stoppingTime A T ω)))) (not_le_of_gt hlt)
    · exact absurd (h.trans (stoppingTime_le_of_determinesAt
        ((this _ hlt).mp (determinesAt_stoppingTime A T ω')))) (not_le_of_gt hlt)
  intro s hs
  have hs_le : s ≤ t - 1 := Nat.le_sub_one_of_lt hs
  exact determinesAt_iff_of_eqOn A T (hs_le.trans ht1)
    fun e he ↦ heq e (queriedFinset_mono T ω hs_le he)

/-- Measurability of $\{\tau = t\}$ with respect to ${\bf X}_{{\bf e}_{[t]}}$ for $t \le |E|$. -/
theorem stoppingTime_eq_iff_of_eqOn {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) {ω ω' : E → Bool} {t : ℕ} (ht : t ≤ Fintype.card E)
    (heq : ∀ e ∈ queriedFinset T ω t, ω' e = ω e) :
    stoppingTime A T ω' = t ↔ stoppingTime A T ω = t := by
  have hle : t ≤ stoppingTime A T ω' ↔ t ≤ stoppingTime A T ω :=
    le_stoppingTime_iff_of_eqOn A T ht fun e he ↦
      heq e (queriedFinset_mono T ω (Nat.sub_le t 1) he)
  have hd : DeterminesAt A T ω' t ↔ DeterminesAt A T ω t := determinesAt_iff_of_eqOn A T ht heq
  exact ⟨fun h' ↦ le_antisymm
      (stoppingTime_le_of_determinesAt (hd.mp (h' ▸ determinesAt_stoppingTime A T ω')))
      (hle.mp h'.symm.le),
    fun h ↦ le_antisymm
      (stoppingTime_le_of_determinesAt (hd.mpr (h ▸ determinesAt_stoppingTime A T ω)))
      (hle.mpr h.symm.le)⟩

/-- Predicate asserting that coordinate $e \in E$ is queried at or before $\tau(\omega)$. -/
def IsRevealed {E : Type*} [Fintype E] (A : Set (E → Bool)) (T : DecisionTree E)
    (ω : E → Bool) (e : E) : Prop :=
  e ∈ queriedFinset T ω (stoppingTime A T ω)

/-- Definitional expansion of `IsRevealed`. -/
theorem isRevealed_def {E : Type*} [Fintype E] (A : Set (E → Bool)) (T : DecisionTree E)
    (ω : E → Bool) (e : E) :
    IsRevealed A T ω e = (e ∈ queriedFinset T ω (stoppingTime A T ω)) := rfl

/-- `IsRevealed A T ω e` holds iff $e$ is queried at some $0$-indexed step $i < \tau(\omega)$. -/
@[simp, grind =]
theorem isRevealed_iff_exists_lt_stoppingTime {E : Type*} [Fintype E] {A : Set (E → Bool)}
    {T : DecisionTree E} {ω : E → Bool} {e : E} :
    IsRevealed A T ω e ↔
      ∃ i : Fin (Fintype.card E), i.1 < stoppingTime A T ω ∧ querySeq T ω i = e := by
  rw [isRevealed_def, mem_queriedFinset_iff]

/-- Revealment probability $\delta_e(A, T)$ of coordinate $e$ under $P_{k,E}$. -/
noncomputable def revealment {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool))
    (T : DecisionTree E) (e : E) : ℝ :=
  kOutOfEProb E k {ω | IsRevealed A T ω e}

/-- Definitional expansion of `revealment`. -/
theorem revealment_def {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool))
    (T : DecisionTree E) (e : E) : revealment k A T e = kOutOfEProb E k {ω | IsRevealed A T ω e} :=
  rfl

/-- Nonnegativity $0 \le \delta_e(A, T)$ of revealment probabilities. -/
theorem revealment_nonneg {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool))
    (T : DecisionTree E) (e : E) : 0 ≤ revealment k A T e := kOutOfEProb_nonneg k _

/-- Upper bound $\delta_e(A, T) \le 1$ on revealment probabilities. -/
theorem revealment_le_one {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool))
    (T : DecisionTree E) (e : E) : revealment k A T e ≤ 1 := kOutOfEProb_le_one k _

/-- Average revealment per coordinate $\bar{\delta}(A, T) = \frac{1}{|E|} \sum_{e \in E}
\delta_e(A, T)$. -/
noncomputable def avgRevealment {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool))
    (T : DecisionTree E) : ℝ :=
  (1 / (Fintype.card E : ℝ)) * ∑ e : E, revealment k A T e

/-- Definitional expansion of `avgRevealment`. -/
theorem avgRevealment_def {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool))
    (T : DecisionTree E) :
    avgRevealment k A T = (1 / (Fintype.card E : ℝ)) * ∑ e : E, revealment k A T e := rfl

/-- Nonnegativity $0 \le \bar{\delta}(A, T)$ of the average revealment. -/
theorem avgRevealment_nonneg {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool))
    (T : DecisionTree E) : 0 ≤ avgRevealment k A T := by
  rw [avgRevealment_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ revealment_nonneg k A T e)

/-- Upper bound $\bar{\delta}(A, T) \le 1$ on the average revealment. -/
theorem avgRevealment_le_one {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool))
    (T : DecisionTree E) : avgRevealment k A T ≤ 1 := by
  rw [avgRevealment_def, one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr T.card_pos), mul_one]
  exact (Finset.sum_le_sum fun e _ ↦ revealment_le_one k A T e).trans_eq (by simp)

/-- Decomposition of each coordinate revealment into disjoint step events. -/
theorem revealment_eq_sum_step {E : Type*} [Fintype E] (k : ℕ) (A : Set (E → Bool))
    (T : DecisionTree E) (e : E) :
    revealment k A T e =
      ∑ i : Fin (Fintype.card E),
        kOutOfEProb E k {ω | i.1 < stoppingTime A T ω ∧ querySeq T ω i = e} := by
  let f : Fin (Fintype.card E) → Set (E → Bool) :=
    fun i ↦ {ω | i.1 < stoppingTime A T ω ∧ querySeq T ω i = e}
  have hunion : {ω : E → Bool | IsRevealed A T ω e} = ⋃ i ∈ Finset.univ, f i := by
    ext ω; simp [f]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (Fintype.card E)))) f :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦
      hij ((querySeq T ω).injective (hi.2.trans hj.2.symm))
  rw [revealment_def, kOutOfEProb_def, hunion,
    measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)
      (fun _ _ ↦ measure_ne_top _ _)]
  rfl

/-- Total revealment equals the double sum over steps and coordinates of step-query
probabilities. -/
theorem sum_revealment_eq_sum_stoppingTime {E : Type*} [Fintype E] (k : ℕ)
    (A : Set (E → Bool)) (T : DecisionTree E) :
    ∑ e : E, revealment k A T e =
      ∑ i : Fin (Fintype.card E), ∑ e : E,
        kOutOfEProb E k {ω | i.1 < stoppingTime A T ω ∧ querySeq T ω i = e} := by
  simp_rw [revealment_eq_sum_step]; exact Finset.sum_comm

/-- Whenever $k \le |E|$, `T.first` has revealment $1$. -/
theorem revealment_first_eq_one {E : Type*} [Fintype E] {k : ℕ} (hk : k ≤ Fintype.card E)
    (A : Set (E → Bool)) (T : DecisionTree E) : revealment k A T T.first = 1 := by
  have huniv : {ω : E → Bool | IsRevealed A T ω T.first} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, isRevealed_iff_exists_lt_stoppingTime, Set.mem_univ,
      iff_true]
    exact ⟨⟨0, T.card_pos⟩, one_le_stoppingTime A T ω, querySeq_zero T ω T.card_pos⟩
  rw [revealment_def, huniv, kOutOfEProb_univ hk]

/-- For $k \le |E|$, total revealment across all coordinates is at least $1$. -/
theorem one_le_sum_revealment {E : Type*} [Fintype E] {k : ℕ} (hk : k ≤ Fintype.card E)
    (A : Set (E → Bool)) (T : DecisionTree E) : 1 ≤ ∑ e : E, revealment k A T e := by
  rw [← revealment_first_eq_one hk A T]
  exact Finset.single_le_sum (fun e _ ↦ revealment_nonneg k A T e) (Finset.mem_univ T.first)

/-- For $k \le |E|$, average revealment is at least $1 / |E|$. -/
theorem one_div_card_le_avgRevealment {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (A : Set (E → Bool)) (T : DecisionTree E) :
    1 / (Fintype.card E : ℝ) ≤ avgRevealment k A T := by
  rw [avgRevealment_def]
  exact le_mul_of_one_le_right (by positivity) (one_le_sum_revealment hk A T)

end DecisionTrees

/-! ### Discrete Margulis–Russo identity and fair Bernoulli comparison -/

section RussoAndBernoulli

private lemma card_filter_prod_fst {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ((s ×ˢ t).filter fun p ↦ P p.1 p.2).card = ∑ a ∈ s, (t.filter fun b ↦ P a b).card := by
  rw [← Finset.card_sigma]
  exact Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
      exact Finset.mem_sigma.mpr ⟨(Finset.mem_product.mp hp1).1,
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp1).2, hp2⟩⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.ext_iff.mp h).2))
    fun x hx ↦ ⟨(x.1, x.2), by
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx1, (Finset.mem_filter.mp hx2).1⟩,
          (Finset.mem_filter.mp hx2).2⟩, rfl⟩

/-- Discrete Margulis–Russo identity in influence-sum form for $k + 1 \le |E|$ and increasing
events $A$. -/
theorem kOutOfEProb_succ_sub_eq_sum_influence {E : Type*} [Fintype E] {k : ℕ}
    (hk : k + 1 ≤ Fintype.card E) {A : Set (E → Bool)} (hA : IsUpperSet A) :
    kOutOfEProb E (k + 1) A - kOutOfEProb E k A =
      (1 / ((Fintype.card E - k : ℕ) : ℝ)) * ∑ e : E, zeroPivotalInfluence k A e := by
  classical
  let n := Fintype.card E
  have hkn : k ≤ n := Nat.le_of_succ_le hk
  have hnk_pos : 0 < n - k := by omega
  let pairs0 : Finset ((E → Bool) × E) :=
    ((sliceFinset E k).filter (· ∈ A) ×ˢ (Finset.univ : Finset E)).filter fun p ↦ p.1 p.2 = false
  let pairsPiv : Finset (E × (E → Bool)) :=
    ((Finset.univ : Finset E) ×ˢ sliceFinset E k).filter fun p ↦ IsZeroPivotal A p.2 p.1
  let pairs1 : Finset ((E → Bool) × E) :=
    ((sliceFinset E (k + 1)).filter (· ∈ A) ×ˢ (Finset.univ : Finset E)).filter
      fun q ↦ q.1 q.2 = true
  have hbij : pairs0.card + pairsPiv.card = pairs1.card := by
    let pairsPiv' : Finset ((E → Bool) × E) :=
      (sliceFinset E k ×ˢ (Finset.univ : Finset E)).filter fun p ↦ IsZeroPivotal A p.1 p.2
    have hswapP : pairsPiv.card = pairsPiv'.card :=
      Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp1).2, Finset.mem_univ _⟩, hp2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
        fun p hp ↦ ⟨(p.2, p.1), by
          rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp hp1).1⟩, hp2⟩, rfl⟩
    have hdisj : Disjoint pairs0 pairsPiv' := Finset.disjoint_left.mpr fun p hp0 hpp ↦
      ((isZeroPivotal_of_isUpperSet_iff hA).mp (Finset.mem_filter.mp hpp).2).1
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp0).1).1).2
    rw [hswapP, ← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_bij (fun p _ ↦ (flipSite p.1 p.2, p.2))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) fun q hq ↦ ?_
    · rcases Finset.mem_union.mp hp with hp0 | hpp
      · rcases Finset.mem_filter.mp hp0 with ⟨hp_mem, hp_false⟩
        rcases Finset.mem_filter.mp (Finset.mem_product.mp hp_mem).1 with ⟨hp_sl, hpA⟩
        have hwt := mem_sliceFinset_iff.mp hp_sl
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_,
          hA (le_flipSite_of_eq_false hp_false) hpA⟩, Finset.mem_univ _⟩, by simp [hp_false]⟩
        rw [mem_sliceFinset_iff, hammingWeight_flipSite_of_eq_false hp_false, hwt]
      · rcases Finset.mem_filter.mp hpp with ⟨hp_mem, hpiv⟩
        have hwt := mem_sliceFinset_iff.mp (Finset.mem_product.mp hp_mem).1
        rcases (isZeroPivotal_of_isUpperSet_iff hA).mp hpiv with ⟨_, hfA, hp_false⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, hfA⟩,
          Finset.mem_univ _⟩, by simp [hp_false]⟩
        rw [mem_sliceFinset_iff, hammingWeight_flipSite_of_eq_false hp_false, hwt]
    · injection heq with hω he
      have hflip := congrArg (fun σ ↦ flipSite σ p₁.2) hω
      change flipSite (flipSite p₁.1 p₁.2) p₁.2 = flipSite (flipSite p₂.1 p₂.2) p₁.2 at hflip
      rw [he, flipSite_flipSite, flipSite_flipSite] at hflip
      exact Prod.ext hflip he
    · rcases Finset.mem_filter.mp hq with ⟨hq_mem, hq_true⟩
      rcases Finset.mem_filter.mp (Finset.mem_product.mp hq_mem).1 with ⟨hq_sl, hqA⟩
      have hwt := mem_sliceFinset_iff.mp hq_sl
      let ω := flipSite q.1 q.2
      have hω_false : ω q.2 = false := by simp [ω, hq_true]
      have hω_slice : ω ∈ sliceFinset E k := by
        rw [mem_sliceFinset_iff, hammingWeight_flipSite_of_eq_true hq_true, hwt]; omega
      have hflip_back : flipSite ω q.2 = q.1 := flipSite_flipSite q.1 q.2
      refine ⟨(ω, q.2), Finset.mem_union.mpr ?_, Prod.ext hflip_back rfl⟩
      by_cases hωA : ω ∈ A
      · exact Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hω_slice, hωA⟩, Finset.mem_univ _⟩,
            hω_false⟩)
      · exact Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hω_slice, Finset.mem_univ _⟩,
            (isZeroPivotal_of_isUpperSet_iff hA).mpr ⟨hωA, hflip_back.symm ▸ hqA, hω_false⟩⟩)
  have hcard0 : pairs0.card = ((sliceFinset E k).filter (· ∈ A)).card * (n - k) := by
    rw [card_filter_prod_fst ((sliceFinset E k).filter (· ∈ A)) Finset.univ
      (fun ω e ↦ ω e = false)]
    have hconst : ∀ ω ∈ (sliceFinset E k).filter (· ∈ A),
        (Finset.univ.filter fun e : E ↦ ω e = false).card = n - k := by
      intro ω hω
      have hwt := mem_sliceFinset_iff.mp (Finset.mem_filter.mp hω).1
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
        (p := fun e ↦ ω e = true)
      have hfalse : (Finset.univ.filter fun e : E ↦ ω e = false) =
          Finset.univ.filter fun e : E ↦ ¬(ω e = true) := by ext e; cases ω e <;> simp
      rw [hfalse]; rw [hammingWeight_def] at hwt; rw [Finset.card_univ] at hpart; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcard1 : pairs1.card = ((sliceFinset E (k + 1)).filter (· ∈ A)).card * (k + 1) := by
    rw [card_filter_prod_fst ((sliceFinset E (k + 1)).filter (· ∈ A)) Finset.univ
      (fun ω e ↦ ω e = true)]
    have hconst : ∀ ω ∈ (sliceFinset E (k + 1)).filter (· ∈ A),
        (Finset.univ.filter fun e : E ↦ ω e = true).card = k + 1 := fun ω hω ↦
      mem_sliceFinset_iff.mp (Finset.mem_filter.mp hω).1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcardPiv : (pairsPiv.card : ℝ) =
      ((n.choose k : ℕ) : ℝ) * ∑ e : E, zeroPivotalInfluence k A e := by
    rw [card_filter_prod_fst Finset.univ (sliceFinset E k) (fun e ω ↦ IsZeroPivotal A ω e)]
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [zeroPivotalInfluence_def, kOutOfEProb_eq_card_filter_div]
    have hpos : ((n.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    change (((sliceFinset E k).filter fun ω ↦ IsZeroPivotal A ω e).card : ℝ) =
      (n.choose k : ℝ) *
        ((((sliceFinset E k).filter (· ∈ {ω | IsZeroPivotal A ω e})).card : ℝ) /
          (n.choose k : ℝ))
    rw [mul_div_cancel₀ _ hpos]; rfl
  have hcount : (((sliceFinset E k).filter (· ∈ A)).card : ℝ) * ((n - k : ℕ) : ℝ) +
      (pairsPiv.card : ℝ) =
      (((sliceFinset E (k + 1)).filter (· ∈ A)).card : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    rw [hcard0, hcard1] at hbij; exact_mod_cast hbij
  have hchoose_id : ((n.choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((n.choose k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hc0 : ((n.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnk_pos.ne'
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [kOutOfEProb_eq_card_filter_div, kOutOfEProb_eq_card_filter_div]
  change ((((sliceFinset E (k + 1)).filter (· ∈ A)).card : ℝ) / (n.choose (k + 1) : ℝ)) -
      ((((sliceFinset E k).filter (· ∈ A)).card : ℝ) / (n.choose k : ℝ)) =
    (1 / ((n - k : ℕ) : ℝ)) * ∑ e : E, zeroPivotalInfluence k A e
  have h_rhs : (((sliceFinset E (k + 1)).filter (· ∈ A)).card : ℝ) / (n.choose (k + 1) : ℝ) =
      ((((sliceFinset E (k + 1)).filter (· ∈ A)).card : ℝ) * ((k + 1 : ℕ) : ℝ)) /
        ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) := by
    rw [← hchoose_id]; exact (mul_div_mul_right _ _ hk1_ne).symm
  rw [h_rhs, ← hcount, hcardPiv]; field_simp; ring

/-- Discrete Margulis–Russo identity in integral form for $k + 1 \le |E|$ and increasing events
$A$. -/
theorem kOutOfEProb_succ_sub_eq {E : Type*} [Fintype E] {k : ℕ}
    (hk : k + 1 ≤ Fintype.card E) {A : Set (E → Bool)} (hA : IsUpperSet A) :
    kOutOfEProb E (k + 1) A - kOutOfEProb E k A =
      (1 / ((Fintype.card E - k : ℕ) : ℝ)) *
        ∫ ω, (zeroPivotalCount A ω : ℝ) ∂(kOutOfEMeasure E k) := by
  rw [integral_zeroPivotalCount_eq_sum (Nat.le_of_succ_le hk) A,
    kOutOfEProb_succ_sub_eq_sum_influence hk hA]

/-- Slice monotonicity $P_{k_1,E}(A) \le P_{k_2,E}(A)$ for $k_1 \le k_2 \le |E|$ and increasing
$A$. -/
theorem kOutOfEProb_mono_k_of_isUpperSet {E : Type*} [Fintype E] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ Fintype.card E) {A : Set (E → Bool)} (hA : IsUpperSet A) :
    kOutOfEProb E k₁ A ≤ kOutOfEProb E k₂ A := by
  induction k₂ with
  | zero =>
      have hk0 : k₁ = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0; exact le_rfl
  | succ m ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      · refine (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk₂)).trans ?_
        have hdiff := kOutOfEProb_succ_sub_eq_sum_influence hk₂ hA
        have hnn : 0 ≤ (1 / ((Fintype.card E - m : ℕ) : ℝ)) * ∑ e : E, zeroPivotalInfluence m A e :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ zeroPivotalInfluence_nonneg m A e)
        linarith

/-- Fair independent Bernoulli probability $P_{1/2}(A)$ on $E \to \mathrm{Bool}$. -/
noncomputable def halfBernoulliProb (E : Type*) (A : Set (E → Bool)) : ℝ :=
  (ProbabilityTheory.bernoulliHomMeasure E ⟨1 / 2, by norm_num, by norm_num⟩).real A

/-- Definitional expansion of `halfBernoulliProb`. -/
theorem halfBernoulliProb_def (E : Type*) (A : Set (E → Bool)) :
    halfBernoulliProb E A =
      (ProbabilityTheory.bernoulliHomMeasure E ⟨1 / 2, by norm_num, by norm_num⟩).real A := rfl

/-- Uniform counting formula $P_{1/2}(A) = |A| / 2^{|E|}$ for fair Bernoulli percolation. -/
theorem halfBernoulliProb_eq_card_div (E : Type*) [Fintype E] (A : Set (E → Bool)) :
    halfBernoulliProb E A =
      (Nat.card {ω : E → Bool // ω ∈ A} : ℝ) / (2 : ℝ) ^ Fintype.card E := by
  classical
  let _ : Fintype (E → Bool) := Fintype.ofFinite (E → Bool)
  let sA : Finset (E → Bool) := Finset.univ.filter (· ∈ A)
  have hsA : (sA : Set (E → Bool)) = A := by ext ω; simp [sA]
  have hp : halfBernoulliProb E A =
      (ProbabilityTheory.bernoulliProdMeasure
        (fun _ : E ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))).real
          (sA : Set (E → Bool)) := by
    rw [hsA]; rfl
  rw [hp, ProbabilityTheory.bernoulliProdMeasure_real_apply_finset]
  have hconst : ∀ ω ∈ sA,
      (∏ i : E, (((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) ^ (ω i).toNat *
        (1 - ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)) ^ (1 - (ω i).toNat))) =
        ((2 : ℝ) ^ Fintype.card E)⁻¹ := by
    intro ω _
    have hterm : ∀ i : E,
        (((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) ^ (ω i).toNat *
          (1 - ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)) ^ (1 - (ω i).toNat)) =
          (2 : ℝ)⁻¹ := fun i ↦ by cases ω i <;> norm_num
    simp_rw [hterm]; rw [Finset.prod_const, Finset.card_univ, inv_pow]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 1
  have hncard : Nat.card {ω : E → Bool // ω ∈ A} = sA.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype sA (by intro ω; simp [sA])]
  exact_mod_cast hncard.symm

/-- Spin-flip invariance $P_{1/2}(\neg^{-1}(A)) = P_{1/2}(A)$ of fair Bernoulli percolation. -/
theorem halfBernoulliProb_preimage_flipConfig (E : Type*) [Finite E] (A : Set (E → Bool)) :
    halfBernoulliProb E (ProbabilityTheory.flipConfig ⁻¹' A) = halfBernoulliProb E A := by
  let _ : Fintype E := Fintype.ofFinite E
  rw [halfBernoulliProb_eq_card_div, halfBernoulliProb_eq_card_div]; congr 1
  have heq : {ω : E → Bool // ω ∈ ProbabilityTheory.flipConfig ⁻¹' A} ≃
      {ω : E → Bool // ω ∈ A} :=
    { toFun := fun x ↦ ⟨ProbabilityTheory.flipConfig x.1, x.2⟩
      invFun := fun x ↦ ⟨ProbabilityTheory.flipConfig x.1, by simp [x.2]⟩
      left_inv := fun x ↦ Subtype.ext (ProbabilityTheory.flipConfig_flipConfig x.1)
      right_inv := fun x ↦ Subtype.ext (ProbabilityTheory.flipConfig_flipConfig x.1) }
  exact_mod_cast Nat.card_congr heq

/-- Fair Bernoulli domination $P_{|E|/2,E}(A) \le 2 P_{1/2}(A)$ for even $|E| \ge 2$ and
increasing events $A$. -/
theorem kOutOfEProb_half_le_two_mul_bernoulli {E : Type*} [Fintype E]
    (hEven : Even (Fintype.card E)) (_hCard : 2 ≤ Fintype.card E)
    {A : Set (E → Bool)} (hA : IsUpperSet A) :
    kOutOfEProb E (Fintype.card E / 2) A ≤ 2 * halfBernoulliProb E A := by
  classical
  let _ : Fintype (E → Bool) := Fintype.ofFinite (E → Bool)
  let n := Fintype.card E
  rcases hEven with ⟨m, hm⟩
  have hn : n = 2 * m := by omega
  rw [show n / 2 = m by omega]
  have hpart_all : (2 : ℝ) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose n).symm
  have hupper_half : (2 : ℝ) ^ n ≤ 2 * ∑ k ∈ Finset.Ico m (n + 1), (n.choose k : ℝ) := by
    have hsplit := (Finset.sum_range_add_sum_Ico (fun k ↦ (n.choose k : ℝ))
      (by omega : m ≤ n + 1)).symm
    have hle_symm : ∑ k ∈ Finset.range m, (n.choose k : ℝ) ≤
        ∑ k ∈ Finset.Ico m (n + 1), (n.choose k : ℝ) := by
      have hinj : ∑ k ∈ Finset.range m, (n.choose k : ℝ) =
          ∑ k ∈ Finset.Ico (m + 1) (n + 1), (n.choose k : ℝ) :=
        Finset.sum_bij (fun k _ ↦ n - k)
          (fun k hk ↦ Finset.mem_Ico.mpr ⟨by rw [Finset.mem_range] at hk; omega,
            by rw [Finset.mem_range] at hk; omega⟩)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega),
            by rw [Finset.mem_Ico] at hj; omega⟩)
          fun k hk ↦ by
            rw [Finset.mem_range] at hk; exact_mod_cast (Nat.choose_symm (by omega : k ≤ n)).symm
      exact hinj.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico (Nat.le_succ m) le_rfl) fun _ _ _ ↦ by positivity)
    linarith
  let sA : Finset (E → Bool) := Finset.univ.filter (· ∈ A)
  have hsA_card : Nat.card {ω : E → Bool // ω ∈ A} = sA.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype sA (by intro ω; simp [sA])]
  have hA_decomp : ∑ k ∈ Finset.Ico m (n + 1), (((sliceFinset E k).filter (· ∈ A)).card : ℝ) ≤
      (sA.card : ℝ) := by
    have hcard_le := Finset.card_le_card (show (Finset.Ico m (n + 1)).biUnion
        (fun k ↦ (sliceFinset E k).filter (· ∈ A)) ⊆ sA from fun ω hω ↦ by
      rcases Finset.mem_biUnion.mp hω with ⟨_, _, hkω⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hkω).2⟩)
    rw [Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun ω h1 h2 ↦ hne
      ((mem_sliceFinset_iff.mp (Finset.mem_filter.mp h1).1).symm.trans
        (mem_sliceFinset_iff.mp (Finset.mem_filter.mp h2).1)))] at hcard_le
    exact_mod_cast hcard_le
  have hsum_lb : kOutOfEProb E m A * ∑ k ∈ Finset.Ico m (n + 1), (n.choose k : ℝ) ≤
      (sA.card : ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hA_decomp
    rcases Finset.mem_Ico.mp hk with ⟨hkm, hkn'⟩
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hkn'
    have hmono := kOutOfEProb_mono_k_of_isUpperSet hkm hkn hA
    rw [kOutOfEProb_eq_card_filter_div E k A] at hmono
    exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hkn))).mp hmono
  rw [halfBernoulliProb_eq_card_div, hsA_card, mul_div_assoc',
    le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  calc
    kOutOfEProb E m A * (2 : ℝ) ^ n
      ≤ kOutOfEProb E m A * (2 * ∑ k ∈ Finset.Ico m (n + 1), (n.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left hupper_half (kOutOfEProb_nonneg m A)
    _ = 2 * (kOutOfEProb E m A * ∑ k ∈ Finset.Ico m (n + 1), (n.choose k : ℝ)) := by ring
    _ ≤ 2 * (sA.card : ℝ) := mul_le_mul_of_nonneg_left hsum_lb (by norm_num)

/-- Dual fair Bernoulli domination $P_{|E|/2,E}(A) \le 2 P_{1/2}(A)$ for decreasing events
(`IsLowerSet A`). -/
theorem kOutOfEProb_half_le_two_mul_bernoulli_of_isLowerSet {E : Type*} [Fintype E]
    (hEven : Even (Fintype.card E)) (hCard : 2 ≤ Fintype.card E)
    {A : Set (E → Bool)} (hA : IsLowerSet A) :
    kOutOfEProb E (Fintype.card E / 2) A ≤ 2 * halfBernoulliProb E A := by
  have hUpper : IsUpperSet (ProbabilityTheory.flipConfig ⁻¹' A) :=
    ProbabilityTheory.isUpperSet_preimage_flipConfig.mpr hA
  have hsub : Fintype.card E - Fintype.card E / 2 = Fintype.card E / 2 := by
    rcases hEven with ⟨m, hm⟩; omega
  have h1 := kOutOfEProb_half_le_two_mul_bernoulli hEven hCard hUpper
  rwa [kOutOfEProb_preimage_flipConfig (Nat.div_le_self _ _), hsub,
    halfBernoulliProb_preimage_flipConfig] at h1

end RussoAndBernoulli

end Papers.arxiv_2210_16100
