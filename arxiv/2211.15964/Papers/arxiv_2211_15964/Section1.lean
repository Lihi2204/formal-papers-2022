module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. L. S. Prakasa Rao, "Remarks on some conditional generalized Borel-Cantelli lemmas",
arXiv:2211.15964 (2022-11-29), https://arxiv.org/abs/2211.15964.
Original paper copyright (c) 2022 B. L. S. Prakasa Rao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.BorelCantelli.Subsigma

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Conditional Borel–Cantelli Lemmas and Independence Criteria (`arXiv:2211.15964`, Section 1)

Lean 4 formalization of Section 1 of B. L. S. Prakasa Rao, *Remarks on some conditional
generalized Borel-Cantelli lemmas* (`arXiv:2211.15964`, 2022-11-29), built over
`MeasureTheory.condSetProb` and `ProbabilityTheory.IsCondIndepEventFamily` from
`PaperLib.Probability.BorelCantelli.Subsigma`.

## Main declarations

- Classical Borel–Cantelli lemmas:
  - `Papers.arxiv_2211_15964.theorem_1_1_summable`,
    `Papers.arxiv_2211_15964.theorem_1_1`
  - `Papers.arxiv_2211_15964.theorem_1_2_repaired`,
    `Papers.arxiv_2211_15964.theorem_1_2_literal_counterexample`
- Conditional independence predicates and bridges:
  - `Papers.arxiv_2211_15964.IsPrefixCondIndepEvents`,
    `Papers.arxiv_2211_15964.isPrefixCondIndepEvents_def`,
    `Papers.arxiv_2211_15964.isPrefixCondIndepEvents_iff`,
    `Papers.arxiv_2211_15964.isPrefixCondIndepEvents_of_isCondIndepEventFamily`,
    `Papers.arxiv_2211_15964.condSetProb_bot`,
    `Papers.arxiv_2211_15964.isCondIndepEventFamily_bot_iff_iIndepSet`
  - `Papers.arxiv_2211_15964.IsCondIndepRealSeq`,
    `Papers.arxiv_2211_15964.isCondIndepRealSeq_def`,
    `Papers.arxiv_2211_15964.isCondIndepRealSeq_iff`,
    `Papers.arxiv_2211_15964.isCondIndepRealSeq_of_iCondIndepFun`
- Conditional generalized Borel–Cantelli lemmas and witness:
  - `Papers.arxiv_2211_15964.theorem_1_3`,
    `Papers.arxiv_2211_15964.theorem_1_4`,
    `Papers.arxiv_2211_15964.theorem_1_4_real`,
    `Papers.arxiv_2211_15964.theorem_1_5`,
    `Papers.arxiv_2211_15964.theorem_1_6`,
    `Papers.arxiv_2211_15964.summable_condSetProb_compl_inter_iff_ae`,
    `Papers.arxiv_2211_15964.tsum_condSetProb_inter_compl_eq`,
    `Papers.arxiv_2211_15964.theorem_1_7`,
    `Papers.arxiv_2211_15964.witness_theorem_1_5`

## Source correspondence

- `main.tex` (Section 1, lines 221–325):
  - Theorem 1.1 (`main.tex:229`): `theorem_1_1`, `theorem_1_1_summable`.
  - Theorem 1.2 (`main.tex:231`, repaired): `theorem_1_2_repaired`,
    `theorem_1_2_literal_counterexample`.
  - Eq (1.1) (`main.tex:233–237`): `IsPrefixCondIndepEvents`,
    `isPrefixCondIndepEvents_of_isCondIndepEventFamily`,
    `isCondIndepEventFamily_bot_iff_iIndepSet`.
  - Eq (1.2) (`main.tex:239–245`): `IsCondIndepRealSeq`, `isCondIndepRealSeq_of_iCondIndepFun`.
  - Theorem 1.3 (`main.tex:253–257`): `theorem_1_3`.
  - Theorem 1.4 (`main.tex:261–264`): `theorem_1_4`, `theorem_1_4_real`.
  - Theorem 1.5 (`main.tex:268–300`): `theorem_1_5`.
  - Theorem 1.6 (`main.tex:306–313`): `theorem_1_6`.
  - Theorem 1.7 and telescoping identity (`main.tex:315–323`):
    `tsum_condSetProb_inter_compl_eq`, `theorem_1_7`.

## Formalization Notes

- In `main.tex:231` (Theorem 1.2, Second Borel-Cantelli Lemma), the source text prints
  $\sum_{n=1}^\infty P(A_n) < \infty$ in place of $\sum_{n=1}^\infty P(A_n) = \infty$.
  `theorem_1_2_repaired` formalizes the corrected divergent-sum statement, and
  `theorem_1_2_literal_counterexample` exhibits independent positive-probability events
  disproving the literal `< \infty` wording; this is documented in `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2211_15964

private lemma limsup_succ_eq {Ω : Type*} (A : ℕ → Set Ω) :
    limsup (fun n ↦ A (n + 1)) atTop = limsup A atTop := by
  ext ω
  simp only [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  exact ⟨fun h n ↦ let ⟨m, _, hAm⟩ := h n; ⟨m + 1, by omega, hAm⟩,
    fun h n ↦ let ⟨m, hm, hAm⟩ := h (n + 1); ⟨m - 1, by omega,
      by rwa [Nat.sub_add_cancel (by omega)]⟩⟩

private lemma biInter_Icc_one_eq_range {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) :
    (⋂ i ∈ Finset.Icc 1 n, A i) = ⋂ k ∈ Finset.range n, A (k + 1) := by
  ext ω
  simp only [Set.mem_iInter, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun h k hk ↦ h (k + 1) ⟨Nat.succ_pos k, hk⟩, fun h i hi ↦ ?_⟩
  have := h (i - 1) (by omega)
  rwa [Nat.sub_add_cancel hi.1] at this

private lemma prod_Icc_one_eq_range {α : Type*} [CommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, f i = ∏ k ∈ Finset.range n, f (k + 1) := by
  have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hin⟩ ↦ ⟨i - 1, by omega, Nat.sub_add_cancel h1⟩,
      fun ⟨k, hk, hki⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIcc, Finset.prod_image (fun _ _ _ _ h ↦ Nat.succ_injective h)]

section ClassicalBorelCantelli

/-- Real-measure summability form of the first Borel–Cantelli lemma on a probability space:
if `∑ n, P.real (A (n + 1))` converges, then `P (limsup A atTop) = 0`. -/
theorem theorem_1_1_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hsum : Summable (fun n : ℕ ↦ P.real (A (n + 1)))) :
    P (limsup A atTop) = 0 :=
  limsup_succ_eq A ▸ measure_limsup_eq_zero_of_summable_measureReal hsum

/-- First Borel–Cantelli lemma on a probability space: if `∑' n, P (A (n + 1)) < ∞`, then
`P (limsup A atTop) = 0`. -/
theorem theorem_1_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hsum : (∑' n : ℕ, P (A (n + 1))) < ∞) :
    P (limsup A atTop) = 0 :=
  theorem_1_1_summable (ENNReal.summable_toReal hsum.ne)

/-- Repaired second Borel–Cantelli lemma on a probability space (correcting the `< \infty` typo in
the source text, as documented in `README.md#formalization-notes`): if `A_n` are measurable for
`n ≥ 1`,
`n ↦ A (n + 1)` is mutually independent under `P`, and `∑' n, P (A (n + 1)) = ∞`, then
`P (limsup A atTop) = 1`. -/
theorem theorem_1_2_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (hindep : iIndepSet (fun n : ℕ ↦ A (n + 1)) P)
    (hdiv : (∑' n : ℕ, P (A (n + 1))) = ∞) :
    P (limsup A atTop) = 1 := by
  have hpair : Pairwise (fun i j ↦ IndepSet (A (i + 1)) (A (j + 1)) P) := fun _ _ hij ↦
    (IndepSet_iff_Indep _ _ P).mpr (((iIndepSet_iff_iIndep _ P).mp hindep).indep hij)
  rw [← limsup_succ_eq A]
  exact measure_limsup_eq_one_of_pairwise_indepSet
    (fun n ↦ hA (n + 1) (Nat.le_add_left 1 n)) hpair hdiv

/-- Counterexample disproving the literal `< \infty` phrasing of the second Borel–Cantelli lemma in
`main.tex:231` (documented in `README.md#formalization-notes`): on `ℕ → Bool` equipped with
independent Bernoulli
coordinates of parameter `(1 / 2) ^ (n + 1)`, the mutually independent cylinder events `A (n + 1)`
have positive probability, convergent measure sum `< ∞`, and `P (limsup A atTop) = 0 ≠ 1`. -/
theorem theorem_1_2_literal_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : ℕ → Set Ω),
      (∀ n ≥ 1, MeasurableSet (A n)) ∧
      (∀ n ≥ 1, 0 < P (A n)) ∧
      iIndepSet (fun n : ℕ ↦ A (n + 1)) P ∧
      (∑' n : ℕ, P (A (n + 1))) < ∞ ∧
      P (limsup A atTop) = 0 ∧ P (limsup A atTop) ≠ 1 := by
  classical
  let q : ℕ → unitInterval := fun n ↦
    ⟨(1 / 2 : ℝ) ^ (n + 1), pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun n ↦ bernoulliMeasure true false (q n)
  let A : ℕ → Set (ℕ → Bool) := fun n ↦ {x : ℕ → Bool | x n = true}
  have hA_meas : ∀ n ≥ 1, MeasurableSet (A n) := fun n _ ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply n)
  have hP_eval : ∀ n, P (A n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
    rw [show A n = (fun x : ℕ → Bool ↦ x n) ⁻¹' {true} from rfl,
      ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton true),
      Measure.infinitePi_map_eval, ← ofReal_measureReal (h := measure_ne_top _ _),
      bernoulliMeasure_real_apply_of_mem_of_notMem (q n) (measurableSet_singleton true)
        (Set.mem_singleton true) (by decide)]
  have hindep_all : iIndepSet A P := by
    have hfun := iIndepFun_infinitePi (P := fun n ↦ bernoulliMeasure true false (q n))
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
    rw [iIndepSet_iff]
    intro S f hf
    have h_ex : ∀ i ∈ S, ∃ s : Set Bool, MeasurableSet s ∧
        f i = (fun x : ℕ → Bool ↦ x i) ⁻¹' s := by
      intro i hi
      rcases measurableSet_generateFrom_singleton_iff.mp (hf i hi) with h | h | h | h
      · exact ⟨∅, MeasurableSet.empty, h⟩
      · exact ⟨{true}, measurableSet_singleton true, h⟩
      · exact ⟨{true}ᶜ, (measurableSet_singleton true).compl, h⟩
      · exact ⟨Set.univ, MeasurableSet.univ, h⟩
    choose s hs hfeq using h_ex
    let s' (i : ℕ) : Set Bool := if hi : i ∈ S then s i hi else Set.univ
    have h1 : (⋂ i ∈ S, f i) = ⋂ i ∈ S, (fun x : ℕ → Bool ↦ x i) ⁻¹' s' i :=
      Set.iInter₂_congr fun i hi ↦ by simp only [s', hi, ↓reduceDIte, hfeq i hi]
    have h2 : (∏ i ∈ S, P (f i)) = ∏ i ∈ S, P ((fun x : ℕ → Bool ↦ x i) ⁻¹' s' i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp only [s', hi, ↓reduceDIte, hfeq i hi]
    rw [h1, h2]
    exact hfun.measure_inter_preimage_eq_mul S fun i hi ↦ by
      simp only [s', hi, ↓reduceDIte]; exact hs i hi
  have hindep : iIndepSet (fun n : ℕ ↦ A (n + 1)) P :=
    iIndepSet.precomp (s := A) Nat.succ_injective hindep_all
  have hsum_real : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ by omega)
  have hsum_lt : (∑' n : ℕ, P (A (n + 1))) < ∞ := by
    have h_eq : (fun n : ℕ ↦ P (A (n + 1))) =
        fun n ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)) := by
      ext n; exact hP_eval (n + 1)
    rw [h_eq, lt_top_iff_ne_top]
    exact hsum_real.tsum_ofReal_ne_top
  have hlim0 : P (limsup A atTop) = 0 := theorem_1_1 hsum_lt
  exact ⟨ℕ → Bool, inferInstance, P, inferInstance, A, hA_meas,
    fun n _ ↦ by rw [hP_eval n]; exact ENNReal.ofReal_pos.mpr (pow_pos (by norm_num) _),
    hindep, hsum_lt, hlim0, by rw [hlim0]; exact zero_ne_one⟩

end ClassicalBorelCantelli

section ConditionalIndependenceDefs

/-- Prefix conditional independence of an event sequence `A : ℕ → Set Ω` given `ℱ`: for every
`n ≥ 1`,
`condSetProb ℱ P (⋂ i ∈ Finset.Icc 1 n, A i) =ᵐ[P] ∏ i ∈ Finset.Icc 1 n, condSetProb ℱ P (A i)`. -/
@[expose] def IsPrefixCondIndepEvents {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (A : ℕ → Set Ω) : Prop :=
  ∀ n ≥ 1, condSetProb ℱ P (⋂ i ∈ Finset.Icc 1 n, A i) =ᵐ[P]
    ∏ i ∈ Finset.Icc 1 n, condSetProb ℱ P (A i)

/-- Definitional equality unfolding `IsPrefixCondIndepEvents`. -/
theorem isPrefixCondIndepEvents_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (A : ℕ → Set Ω) :
    IsPrefixCondIndepEvents ℱ P A =
      (∀ n ≥ 1, condSetProb ℱ P (⋂ i ∈ Finset.Icc 1 n, A i) =ᵐ[P]
        ∏ i ∈ Finset.Icc 1 n, condSetProb ℱ P (A i)) := rfl

@[simp, grind =]
theorem isPrefixCondIndepEvents_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {A : ℕ → Set Ω} :
    IsPrefixCondIndepEvents ℱ P A ↔
      ∀ n ≥ 1, condSetProb ℱ P (⋂ i ∈ Finset.Icc 1 n, A i) =ᵐ[P]
        ∏ i ∈ Finset.Icc 1 n, condSetProb ℱ P (A i) := Iff.rfl

/-- Any family of events `k ↦ A (k + 1)` that is conditionally independent given `ℱ` satisfies
prefix conditional independence `IsPrefixCondIndepEvents ℱ P A`. -/
theorem isPrefixCondIndepEvents_of_isCondIndepEventFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {A : ℕ → Set Ω}
    (h : IsCondIndepEventFamily ℱ P (fun k ↦ A (k + 1))) :
    IsPrefixCondIndepEvents ℱ P A := by
  rw [isPrefixCondIndepEvents_iff]
  intro n _
  rw [biInter_Icc_one_eq_range, prod_Icc_one_eq_range]
  exact (isCondIndepEventFamily_iff.mp h) (Finset.range n)

/-- Conditional event probability given the trivial $\sigma$-algebra `⊥` equals the constant
real probability `P.real A` when `A` is measurable on a probability space. -/
theorem condSetProb_bot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    condSetProb (⊥ : MeasurableSpace Ω) P A = fun _ ↦ P.real A := by
  ext ω
  rw [condSetProb_apply, condExp_bot, integral_indicator_one hA]

private lemma isCondIndepEventFamily_condSetProb_inter_compl_ae {Ω ι : Type*}
    {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hℱ : ℱ ≤ mΩ) {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (h_ind : IsCondIndepEventFamily ℱ P A) :
    ∀ (S T : Finset ι), Disjoint S T →
      condSetProb ℱ P ((⋂ i ∈ S, (A i)ᶜ) ∩ ⋂ j ∈ T, A j) =ᵐ[P]
        (∏ i ∈ S, condSetProb ℱ P (A i)ᶜ) * ∏ j ∈ T, condSetProb ℱ P (A j) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro T _
    simpa using isCondIndepEventFamily_iff.mp h_ind T
  | @insert a S' ha ih =>
    intro T hdisj
    have haT := (Finset.disjoint_insert_left.mp hdisj).1
    have hST := (Finset.disjoint_insert_left.mp hdisj).2
    let E : Set Ω := (⋂ i ∈ S', (A i)ᶜ) ∩ ⋂ j ∈ T, A j
    have hE : MeasurableSet E := (Finset.measurableSet_biInter S' fun i _ ↦
      (hA i).compl).inter (Finset.measurableSet_biInter T fun j _ ↦ hA j)
    have hadd := condSetProb_add_ae ℱ P (hE.inter (hA a).compl) (hE.inter (hA a))
      (disjoint_compl_left.mono Set.inter_subset_right Set.inter_subset_right)
    rw [show (E ∩ (A a)ᶜ) ∪ (E ∩ A a) = E by ext ω; by_cases hω : ω ∈ A a <;> simp [hω]] at hadd
    have h1 : (⋂ i ∈ insert a S', (A i)ᶜ) ∩ ⋂ j ∈ T, A j = E ∩ (A a)ᶜ := by
      ext ω; simp [E, Set.mem_inter_iff]; tauto
    have h2 : (⋂ i ∈ S', (A i)ᶜ) ∩ ⋂ j ∈ insert a T, A j = E ∩ A a := by
      ext ω; simp [E, Set.mem_inter_iff]; tauto
    have ih2 := ih (insert a T) (Finset.disjoint_insert_right.mpr ⟨ha, hST⟩)
    rw [h2] at ih2
    rw [h1]
    filter_upwards [hadd, ih T hST, ih2, condSetProb_compl_ae hℱ (hA a)] with ω haω h1ω h2ω hcω
    simp only [E, Finset.prod_apply, Finset.prod_insert ha, Finset.prod_insert haT,
      Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply] at haω h1ω h2ω hcω ⊢
    rw [hcω]
    linarith

/-- Specialization to `ℱ = ⊥`: conditional independence of measurable events given `⊥` is
equivalent to mutual independence `ProbabilityTheory.iIndepSet`, without assuming
`StandardBorelSpace`. -/
theorem isCondIndepEventFamily_bot_iff_iIndepSet {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    IsCondIndepEventFamily (⊥ : MeasurableSpace Ω) P A ↔ iIndepSet A P := by
  classical
  constructor
  · intro h_ind
    rw [iIndepSet_iff]
    intro S f hf
    by_cases h_empty : ∃ i ∈ S, f i = ∅
    · obtain ⟨i, hiS, hi0⟩ := h_empty
      have h_lhs : (⋂ j ∈ S, f j) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
          have := Set.mem_iInter₂.mp hω i hiS
          rw [hi0] at this
          exact this
      rw [h_lhs, measure_empty]
      exact (Finset.prod_eq_zero hiS (by rw [hi0, measure_empty])).symm
    · have h_choice : ∀ i ∈ S, f i = Set.univ ∨ f i = A i ∨ f i = (A i)ᶜ := fun i hi ↦ by
        rcases measurableSet_generateFrom_singleton_iff.mp (hf i hi) with h | h | h | h
        · exact False.elim (h_empty ⟨i, hi, h⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      let S' := S.filter (fun i ↦ f i ≠ Set.univ)
      let T := S'.filter (fun i ↦ f i = A i)
      let U := S' \ T
      have h_disj : Disjoint U T := disjoint_sdiff_self_left
      have hU_eq : ∀ i ∈ U, f i = (A i)ᶜ := fun i hi ↦ by
        have hiS' : i ∈ S' := (Finset.mem_sdiff.mp hi).1
        have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
        have hiS : i ∈ S := (Finset.mem_filter.mp hiS').1
        have hne : f i ≠ Set.univ := (Finset.mem_filter.mp hiS').2
        have hneA : f i ≠ A i := fun heq ↦ hiT (Finset.mem_filter.mpr ⟨hiS', heq⟩)
        rcases h_choice i hiS with h | h | h
        · exact False.elim (hne h)
        · exact False.elim (hneA h)
        · exact h
      have h_inter_eq : (⋂ i ∈ S, f i) = (⋂ i ∈ U, (A i)ᶜ) ∩ ⋂ j ∈ T, A j := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_inter_iff]
        constructor
        · intro h
          refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
          · rw [← hU_eq i hi]
            exact h i (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
          · rw [← (Finset.mem_filter.mp hj).2]
            exact h j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
        · rintro ⟨hUω, hTω⟩ i hi
          by_cases h_univ : f i = Set.univ
          · rw [h_univ]; trivial
          · have hiS' : i ∈ S' := Finset.mem_filter.mpr ⟨hi, h_univ⟩
            by_cases h_Ai : f i = A i
            · rw [h_Ai]; exact hTω i (Finset.mem_filter.mpr ⟨hiS', h_Ai⟩)
            · have hiU : i ∈ U :=
                Finset.mem_sdiff.mpr ⟨hiS', fun ht ↦ h_Ai (Finset.mem_filter.mp ht).2⟩
              rw [hU_eq i hiU]
              exact hUω i hiU
      have h_prod_eq : (∏ i ∈ S, P (f i)) = (∏ i ∈ U, P (A i)ᶜ) * ∏ j ∈ T, P (A j) := by
        have hS'_eq : ∏ i ∈ S, P (f i) = ∏ i ∈ S', P (f i) :=
          (Finset.prod_filter_of_ne (p := fun i ↦ f i ≠ Set.univ) fun i _ hne ↦ by
            by_contra hcon
            rw [hcon] at hne
            exact hne measure_univ).symm
        rw [hS'_eq, ← Finset.prod_sdiff (s₁ := T) (s₂ := S') (Finset.filter_subset _ _)]
        congr 1
        · exact Finset.prod_congr rfl fun i hi ↦ by rw [hU_eq i hi]
        · exact Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      have h_prod_real_eq :
          (∏ i ∈ S, P.real (f i)) = (∏ i ∈ U, P.real (A i)ᶜ) * ∏ j ∈ T, P.real (A j) := by
        have hS'_eq : ∏ i ∈ S, P.real (f i) = ∏ i ∈ S', P.real (f i) :=
          (Finset.prod_filter_of_ne (p := fun i ↦ f i ≠ Set.univ) fun i _ hne ↦ by
            by_contra hcon
            rw [hcon] at hne
            exact hne probReal_univ).symm
        rw [hS'_eq, ← Finset.prod_sdiff (s₁ := T) (s₂ := S') (Finset.filter_subset _ _)]
        congr 1
        · exact Finset.prod_congr rfl fun i hi ↦ by rw [hU_eq i hi]
        · exact Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      have h_meas_lhs : MeasurableSet ((⋂ i ∈ U, (A i)ᶜ) ∩ ⋂ j ∈ T, A j) :=
        (Finset.measurableSet_biInter U fun i _ ↦ (hA i).compl).inter
          (Finset.measurableSet_biInter T fun j _ ↦ hA j)
      have hae := isCondIndepEventFamily_condSetProb_inter_compl_ae bot_le hA h_ind U T h_disj
      have hae_const :
          (fun _ : Ω ↦ P.real ((⋂ i ∈ U, (A i)ᶜ) ∩ ⋂ j ∈ T, A j)) =ᵐ[P]
            fun _ : Ω ↦ (∏ i ∈ U, P.real (A i)ᶜ) * ∏ j ∈ T, P.real (A j) := by
        filter_upwards [hae] with ω hω
        simp only [Finset.prod_apply, Pi.mul_apply, condSetProb_bot h_meas_lhs] at hω
        have h_u : ∀ i ∈ U, condSetProb (⊥ : MeasurableSpace Ω) P (A i)ᶜ ω = P.real (A i)ᶜ :=
          fun i _ ↦ congrFun (condSetProb_bot (hA i).compl) ω
        have h_t : ∀ j ∈ T, condSetProb (⊥ : MeasurableSpace Ω) P (A j) ω = P.real (A j) :=
          fun j _ ↦ congrFun (condSetProb_bot (hA j)) ω
        rw [Finset.prod_congr rfl h_u, Finset.prod_congr rfl h_t] at hω
        exact hω
      obtain ⟨ω₀, hω₀⟩ := hae_const.exists
      have h_real_eq : P.real (⋂ i ∈ S, f i) = ∏ i ∈ S, P.real (f i) := by
        rw [h_inter_eq, h_prod_real_eq]
        exact hω₀
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _)
        (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top P _), ENNReal.toReal_prod]
      simpa only [← measureReal_def] using h_real_eq
  · intro h_indep
    rw [isCondIndepEventFamily_iff]
    intro S
    have h_meas_inter : MeasurableSet (⋂ i ∈ S, A i) :=
      Finset.measurableSet_biInter S fun i _ ↦ hA i
    have h_eq := (iIndepSet_iff A P).mp h_indep S (f := A)
      (fun i _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (A i)))
    have h_real : P.real (⋂ i ∈ S, A i) = ∏ i ∈ S, P.real (A i) := by
      have htr := congrArg ENNReal.toReal h_eq
      rwa [ENNReal.toReal_prod] at htr
    refine EventuallyEq.of_eq ?_
    ext ω
    simp only [Finset.prod_apply, condSetProb_bot h_meas_inter]
    rw [Finset.prod_congr rfl fun i _ ↦ congrFun (condSetProb_bot (hA i)) ω]
    exact h_real

/-- Conditional independence of a sequence of real random variables `X : ℕ → Ω → ℝ` given `ℱ`,
characterized via conditional joint cumulative distribution factorization over finite prefixes
`1 ≤ i ≤ n`. -/
@[expose] def IsCondIndepRealSeq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ n ≥ 1, ∀ x : ℕ → ℝ,
    condSetProb ℱ P (⋂ i ∈ Finset.Icc 1 n, {ω | X i ω ≤ x i}) =ᵐ[P]
      ∏ i ∈ Finset.Icc 1 n, condSetProb ℱ P {ω | X i ω ≤ x i}

/-- Definitional equality unfolding `IsCondIndepRealSeq`. -/
theorem isCondIndepRealSeq_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (X : ℕ → Ω → ℝ) :
    IsCondIndepRealSeq ℱ P X =
      (∀ n ≥ 1, ∀ x : ℕ → ℝ,
        condSetProb ℱ P (⋂ i ∈ Finset.Icc 1 n, {ω | X i ω ≤ x i}) =ᵐ[P]
          ∏ i ∈ Finset.Icc 1 n, condSetProb ℱ P {ω | X i ω ≤ x i}) := rfl

@[simp, grind =]
theorem isCondIndepRealSeq_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {X : ℕ → Ω → ℝ} :
    IsCondIndepRealSeq ℱ P X ↔
      ∀ n ≥ 1, ∀ x : ℕ → ℝ,
        condSetProb ℱ P (⋂ i ∈ Finset.Icc 1 n, {ω | X i ω ≤ x i}) =ᵐ[P]
          ∏ i ∈ Finset.Icc 1 n, condSetProb ℱ P {ω | X i ω ≤ x i} := Iff.rfl

/-- Conditional independence `ProbabilityTheory.iCondIndepFun` of `(fun k ↦ X (k + 1))` given `ℱ`
on a standard Borel space implies `IsCondIndepRealSeq ℱ P X`. -/
theorem isCondIndepRealSeq_of_iCondIndepFun {Ω : Type*} {ℱ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hℱ : ℱ ≤ mΩ) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i ≥ 1, Measurable (X i))
    (hind : iCondIndepFun ℱ hℱ (fun k : ℕ ↦ X (k + 1)) P) :
    IsCondIndepRealSeq ℱ P X := by
  rw [isCondIndepRealSeq_iff]
  intro n _ x
  have hiff := (iCondIndepFun_iff_condExp_inter_preimage_eq_mul (m' := ℱ) (hm' := hℱ)
    (fun _ ↦ inferInstance) (fun k : ℕ ↦ X (k + 1))
    (fun k ↦ hX (k + 1) (Nat.le_add_left 1 k)) (μ := P)).mp hind
  have hspec := hiff (Finset.range n) (sets := fun k ↦ Set.Iic (x (k + 1)))
    (fun k _ ↦ measurableSet_Iic)
  rw [biInter_Icc_one_eq_range (fun i ↦ {ω | X i ω ≤ x i}),
    prod_Icc_one_eq_range (fun i ↦ condSetProb ℱ P {ω | X i ω ≤ x i})]
  simp only [condSetProb_def]
  exact hspec

end ConditionalIndependenceDefs

section ConditionalGeneralizedBorelCantelli

/-- Conditional first Borel–Cantelli lemma: if `ℱ ≤ mΩ`, `A n` is measurable for `n ≥ 1`, and
`∑ n, condSetProb ℱ P (A (n + 1)) ω` is almost surely summable, then
`condSetProb ℱ P (limsup A atTop) =ᵐ[P] 0` and `P (limsup A atTop) = 0`. -/
theorem theorem_1_3 {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hℱ : ℱ ≤ mΩ) {A : ℕ → Set Ω}
    (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (hsum : ∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb ℱ P (A (n + 1)) ω)) :
    condSetProb ℱ P (limsup A atTop) =ᵐ[P] 0 ∧ P (limsup A atTop) = 0 := by
  rw [← limsup_succ_eq A]
  exact condSetProb_limsup_eq_zero_of_summable_ae hℱ
    (fun n ↦ hA (n + 1) (Nat.le_add_left 1 n)) hsum

/-- Conditional `m`-step generalized Borel–Cantelli lemma: if `ℱ ≤ mΩ`, `A n` is measurable for
`n ≥ 1`, `condSetProb ℱ P (A (n + 1)) ω → 0` almost surely, and for some `m : ℕ` the `m`-step
first-entry conditional series is almost surely summable, then
`condSetProb ℱ P (limsup A atTop) =ᵐ[P] 0` and `P (limsup A atTop) = 0`. -/
theorem theorem_1_5 {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hℱ : ℱ ≤ mΩ) {A : ℕ → Set Ω}
    (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ condSetProb ℱ P (A (n + 1)) ω) atTop (𝓝 0))
    (hchain : ∃ m : ℕ, ∀ᵐ ω ∂P, Summable (fun n ↦
      condSetProb ℱ P ((⋂ r ∈ Finset.range m, (A (n + 1 + r))ᶜ) ∩ A (n + 1 + m)) ω)) :
    condSetProb ℱ P (limsup A atTop) =ᵐ[P] 0 ∧ P (limsup A atTop) = 0 := by
  obtain ⟨m, hm⟩ := hchain
  have hm' : ∀ᵐ ω ∂P, Summable (fun n ↦
      condSetProb ℱ P ((⋂ r ∈ Finset.range m, (A (n + r + 1))ᶜ) ∩ A (n + m + 1)) ω) := by
    filter_upwards [hm] with ω hω
    simpa only [Nat.add_right_comm] using hω
  rw [← limsup_succ_eq A]
  exact condSetProb_limsup_eq_zero_of_tendsto_zero_of_summable_chain hℱ
    (fun n ↦ hA (n + 1) (Nat.le_add_left 1 n)) m htend hm'

/-- Unconditional `m`-step generalized Borel–Cantelli lemma on a probability space: if `A n` is
measurable for `n ≥ 1`, `P (A (n + 1)) → 0`, and for some `m : ℕ` the `m`-step entry series
`∑' n, P ((⋂ r ∈ Finset.range m, (A (n + 1 + r))ᶜ) ∩ A (n + 1 + m))` is finite, then
`P (limsup A atTop) = 0`. -/
theorem theorem_1_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (htend : Tendsto (fun n ↦ P (A (n + 1))) atTop (𝓝 0))
    (hchain : ∃ m : ℕ, (∑' n : ℕ,
      P ((⋂ r ∈ Finset.range m, (A (n + 1 + r))ᶜ) ∩ A (n + 1 + m))) ≠ ∞) :
    P (limsup A atTop) = 0 := by
  obtain ⟨m, hm⟩ := hchain
  have htend_real : Tendsto (fun n ↦ P.real (A (n + 1))) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ (P (A (n + 1))).toReal) atTop (𝓝 0)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
  have htend_ce : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ condSetProb (⊥ : MeasurableSpace Ω) P (A (n + 1)) ω) atTop (𝓝 0) :=
    ae_of_all _ fun ω ↦ by
      simpa only [condSetProb_bot (hA _ (Nat.le_add_left 1 _))] using htend_real
  have hsum_ce : ∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb (⊥ : MeasurableSpace Ω) P
      ((⋂ r ∈ Finset.range m, (A (n + 1 + r))ᶜ) ∩ A (n + 1 + m)) ω) := by
    have hsum_real := ENNReal.summable_toReal hm
    refine ae_of_all _ fun ω ↦ hsum_real.congr fun n ↦ ?_
    have hCn : MeasurableSet ((⋂ r ∈ Finset.range m, (A (n + 1 + r))ᶜ) ∩ A (n + 1 + m)) :=
      (Finset.measurableSet_biInter _ fun r _ ↦
        (hA (n + 1 + r) (by omega)).compl).inter (hA (n + 1 + m) (by omega))
    exact (congrFun (condSetProb_bot hCn) ω).symm
  exact (theorem_1_5 bot_le hA htend_ce ⟨m, hsum_ce⟩).2

/-- Real-measure variant of the unconditional `m`-step generalized Borel–Cantelli lemma on a
probability space. -/
theorem theorem_1_4_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (htend : Tendsto (fun n ↦ P.real (A (n + 1))) atTop (𝓝 0))
    (hchain : ∃ m : ℕ, Summable (fun n : ℕ ↦
      P.real ((⋂ r ∈ Finset.range m, (A (n + 1 + r))ᶜ) ∩ A (n + 1 + m)))) :
    P (limsup A atTop) = 0 := by
  obtain ⟨m, hm⟩ := hchain
  have htend_enn : Tendsto (fun n ↦ P (A (n + 1))) atTop (𝓝 0) := by
    have h_eq : (fun n ↦ P (A (n + 1))) = fun n ↦ ENNReal.ofReal (P.real (A (n + 1))) := by
      ext n; exact (ofReal_measureReal (h := measure_ne_top P _)).symm
    rw [h_eq, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp htend
  have hchain_enn : (∑' n : ℕ, P ((⋂ r ∈ Finset.range m, (A (n + 1 + r))ᶜ) ∩ A (n + 1 + m))) ≠ ∞ :=
    (tsum_measure_ne_top_iff_summable_measureReal _).mpr hm
  exact theorem_1_4 hA htend_enn ⟨m, hchain_enn⟩

/-- Conditional `1`-step generalized Borel–Cantelli lemma (`m = 1` specialization): if `ℱ ≤ mΩ`,
`A n` is measurable for `n ≥ 1`, `condSetProb ℱ P (A (n + 1)) ω → 0` almost surely, and
`∑ n, condSetProb ℱ P ((A (n + 1))ᶜ ∩ A (n + 2)) ω` is almost surely summable, then
`condSetProb ℱ P (limsup A atTop) =ᵐ[P] 0` and `P (limsup A atTop) = 0`. -/
theorem theorem_1_6 {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hℱ : ℱ ≤ mΩ) {A : ℕ → Set Ω}
    (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ condSetProb ℱ P (A (n + 1)) ω) atTop (𝓝 0))
    (hchain : ∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb ℱ P ((A (n + 1))ᶜ ∩ A (n + 2)) ω)) :
    condSetProb ℱ P (limsup A atTop) =ᵐ[P] 0 ∧ P (limsup A atTop) = 0 := by
  refine theorem_1_5 hℱ hA htend ⟨1, ?_⟩
  filter_upwards [hchain] with ω hω
  simpa only [Finset.range_one, Finset.mem_singleton, Set.iInter_iInter_eq_left, add_zero] using hω

private lemma condSetProb_inter_compl_sub_ae {Ω : Type*}
    {ℱ : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} (hA : ∀ n ≥ 1, MeasurableSet (A n)) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      condSetProb ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ) ω -
        condSetProb ℱ P ((A (n + 1))ᶜ ∩ A (n + 2)) ω =
        condSetProb ℱ P (A (n + 1)) ω - condSetProb ℱ P (A (n + 2)) ω := by
  refine ae_all_iff.mpr fun n ↦ ?_
  have h1 := hA (n + 1) (by omega)
  have h2 := hA (n + 2) (by omega)
  have h_split1 : A (n + 1) = (A (n + 1) ∩ A (n + 2)) ∪ (A (n + 1) ∩ (A (n + 2))ᶜ) := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have h_split2 : A (n + 2) = (A (n + 1) ∩ A (n + 2)) ∪ ((A (n + 1))ᶜ ∩ A (n + 2)) := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have h_add1 := condSetProb_add_ae ℱ P (h1.inter h2) (h1.inter h2.compl)
    (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
  have h_add2 := condSetProb_add_ae ℱ P (h1.inter h2) (h1.compl.inter h2)
    (disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left)
  rw [← h_split1] at h_add1
  rw [← h_split2] at h_add2
  filter_upwards [h_add1, h_add2] with ω hw1 hw2
  simp only [Pi.add_apply] at hw1 hw2
  linarith

/-- Almost-sure equivalence between summability of backward transitions
`condSetProb ℱ P ((A (n + 1))ᶜ ∩ A (n + 2)) ω` and forward transitions
`condSetProb ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ) ω` when `condSetProb ℱ P (A (n + 1)) ω → 0` a.s. -/
theorem summable_condSetProb_compl_inter_iff_ae {Ω : Type*} {ℱ : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ condSetProb ℱ P (A (n + 1)) ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P,
      Summable (fun n ↦ condSetProb ℱ P ((A (n + 1))ᶜ ∩ A (n + 2)) ω) ↔
        Summable (fun n ↦ condSetProb ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ) ω) := by
  have hunn := ae_all_iff.mpr fun n ↦ condSetProb_nonneg_ae ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ)
  have hvnn := ae_all_iff.mpr fun n ↦ condSetProb_nonneg_ae ℱ P ((A (n + 1))ᶜ ∩ A (n + 2))
  filter_upwards [htend, condSetProb_inter_compl_sub_ae (ℱ := ℱ) hA, hunn, hvnn]
    with ω hω_lim hω_diff hω_unn hω_vnn
  let a : ℕ → ℝ := fun n ↦ condSetProb ℱ P (A (n + 1)) ω
  let u : ℕ → ℝ := fun n ↦ condSetProb ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ) ω
  let v : ℕ → ℝ := fun n ↦ condSetProb ℱ P ((A (n + 1))ᶜ ∩ A (n + 2)) ω
  have h_part : ∀ N : ℕ, (∑ k ∈ Finset.range N, u k) - ∑ k ∈ Finset.range N, v k = a 0 - a N :=
    fun N ↦ by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ hω_diff k]
      simpa only [a] using Finset.sum_range_sub' a N
  constructor
  · intro hv_sum
    have h_tend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, u k) atTop
        (𝓝 ((∑' k, v k) + a 0)) := by
      have h_eq : (fun N ↦ ∑ k ∈ Finset.range N, u k) =
          fun N ↦ (∑ k ∈ Finset.range N, v k) + a 0 - a N := funext fun N ↦ by
        linarith [h_part N]
      rw [h_eq]
      simpa only [sub_zero] using (hv_sum.hasSum.tendsto_sum_nat.add tendsto_const_nhds).sub hω_lim
    obtain ⟨C, hC⟩ := h_tend.bddAbove_range
    exact summable_of_sum_range_le hω_unn fun N ↦ hC ⟨N, rfl⟩
  · intro hu_sum
    have h_tend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, v k) atTop
        (𝓝 ((∑' k, u k) - a 0)) := by
      have h_eq : (fun N ↦ ∑ k ∈ Finset.range N, v k) =
          fun N ↦ (∑ k ∈ Finset.range N, u k) - a 0 + a N := funext fun N ↦ by
        linarith [h_part N]
      rw [h_eq]
      simpa only [add_zero] using (hu_sum.hasSum.tendsto_sum_nat.sub tendsto_const_nhds).add hω_lim
    obtain ⟨C, hC⟩ := h_tend.bddAbove_range
    exact summable_of_sum_range_le hω_vnn fun N ↦ hC ⟨N, rfl⟩

/-- Telescoping conditional series identity when `condSetProb ℱ P (A (n + 1)) ω → 0` a.s. and
the forward exit series `condSetProb ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ) ω` is a.s. summable:
`∑' n, condSetProb ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ) ω` equals
`condSetProb ℱ P (A 1) ω + ∑' n, condSetProb ℱ P ((A (n + 1))ᶜ ∩ A (n + 2)) ω` almost surely. -/
theorem tsum_condSetProb_inter_compl_eq {Ω : Type*} {ℱ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ condSetProb ℱ P (A (n + 1)) ω) atTop (𝓝 0))
    (hsum : ∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ) ω)) :
    ∀ᵐ ω ∂P,
      ∑' n : ℕ, condSetProb ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ) ω =
        condSetProb ℱ P (A 1) ω +
          ∑' n : ℕ, condSetProb ℱ P ((A (n + 1))ᶜ ∩ A (n + 2)) ω := by
  filter_upwards [htend, hsum, condSetProb_inter_compl_sub_ae (ℱ := ℱ) hA,
    summable_condSetProb_compl_inter_iff_ae (ℱ := ℱ) hA htend]
    with ω hω_lim hω_usum hω_diff hω_iff
  have hω_vsum := hω_iff.mpr hω_usum
  let a : ℕ → ℝ := fun n ↦ condSetProb ℱ P (A (n + 1)) ω
  have h_part : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, condSetProb ℱ P (A (k + 1) ∩ (A (k + 2))ᶜ) ω) =
        (a 0 + ∑ k ∈ Finset.range N, condSetProb ℱ P ((A (k + 1))ᶜ ∩ A (k + 2)) ω) - a N := by
    intro N
    have hdiff :
        (∑ k ∈ Finset.range N, condSetProb ℱ P (A (k + 1) ∩ (A (k + 2))ᶜ) ω) -
          ∑ k ∈ Finset.range N, condSetProb ℱ P ((A (k + 1))ᶜ ∩ A (k + 2)) ω = a 0 - a N := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ hω_diff k]
      simpa only [a] using Finset.sum_range_sub' a N
    linarith
  have h_lhs := hω_usum.hasSum.tendsto_sum_nat
  have h_rhs : Tendsto (fun N ↦
      (a 0 + ∑ k ∈ Finset.range N, condSetProb ℱ P ((A (k + 1))ᶜ ∩ A (k + 2)) ω) - a N) atTop
      (𝓝 (a 0 + ∑' k, condSetProb ℱ P ((A (k + 1))ᶜ ∩ A (k + 2)) ω)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.add hω_vsum.hasSum.tendsto_sum_nat).sub hω_lim
  exact tendsto_nhds_unique h_lhs (h_rhs.congr fun N ↦ (h_part N).symm)

/-- Conditional generalized Borel–Cantelli lemma for exit transitions: if `ℱ ≤ mΩ`, `A n` is
measurable for `n ≥ 1`, `condSetProb ℱ P (A (n + 1)) ω → 0` almost surely, and
`∑ n, condSetProb ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ) ω` is almost surely summable, then
`condSetProb ℱ P (limsup A atTop) =ᵐ[P] 0` and `P (limsup A atTop) = 0`. -/
theorem theorem_1_7 {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hℱ : ℱ ≤ mΩ) {A : ℕ → Set Ω}
    (hA : ∀ n ≥ 1, MeasurableSet (A n))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ condSetProb ℱ P (A (n + 1)) ω) atTop (𝓝 0))
    (hsum : ∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb ℱ P (A (n + 1) ∩ (A (n + 2))ᶜ) ω)) :
    condSetProb ℱ P (limsup A atTop) =ᵐ[P] 0 ∧ P (limsup A atTop) = 0 := by
  have h_vsum : ∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb ℱ P ((A (n + 1))ᶜ ∩ A (n + 2)) ω) := by
    filter_upwards [hsum, summable_condSetProb_compl_inter_iff_ae (ℱ := ℱ) hA htend]
      with ω hu hiff
    exact hiff.mpr hu
  exact theorem_1_6 hℱ hA htend h_vsum

end ConditionalGeneralizedBorelCantelli

section SeparationWitness

private lemma condSetProb_comap_fst_prod_singleton {β : Type*} [MeasurableSpace β]
    (μ₁ : Measure Bool) [IsFiniteMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    {T : Set β} (hT : MeasurableSet T) :
    condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
      (({true} : Set Bool) ×ˢ T) =ᵐ[μ₁.prod μ₂] fun ω ↦ if ω.1 then μ₂.real T else 0 := by
  let instProd : MeasurableSpace (Bool × β) := Prod.instMeasurableSpace
  let m : MeasurableSpace (Bool × β) := MeasurableSpace.comap Prod.fst inferInstance
  let E : Set (Bool × β) := ({true} : Set Bool) ×ˢ T
  let g : Bool × β → ℝ := fun ω ↦ if ω.1 then μ₂.real T else 0
  have hE : @MeasurableSet (Bool × β) instProd E := (measurableSet_singleton true).prod hT
  have hm : m ≤ instProd := measurable_fst.comap_le
  have hg_sm : StronglyMeasurable[m] g := (Measurable.comp (f := Prod.fst)
    (g := fun b : Bool ↦ if b then μ₂.real T else 0) measurable_from_top
    (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg_int : Integrable g (μ₁.prod μ₂) := Integrable.of_mem_Icc (min 0 (μ₂.real T))
    (max 0 (μ₂.real T)) (hg_sm.mono hm).aestronglyMeasurable.aemeasurable
    (ae_of_all _ fun ω ↦ by by_cases h : ω.1 <;> simp [g, h])
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hE)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases hS with ⟨B, hB, rfl⟩
  have hg_ind : Set.indicator (B ×ˢ Set.univ) g =
      Set.indicator ((B ∩ {true}) ×ˢ Set.univ) (fun _ ↦ μ₂.real T) := by
    ext ω; dsimp only [Set.indicator, g]; split_ifs <;> simp_all
  have hlhs : ∫ ω in B ×ˢ Set.univ, g ω ∂μ₁.prod μ₂ = μ₁.real (B ∩ {true}) * μ₂.real T := by
    rw [← integral_indicator (hB.prod MeasurableSet.univ), hg_ind,
      integral_indicator ((hB.inter (measurableSet_singleton true)).prod MeasurableSet.univ),
      setIntegral_const, smul_eq_mul, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
      ← measureReal_def]
  have hrhs : ∫ ω in B ×ˢ Set.univ, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₁.prod μ₂ =
      μ₁.real (B ∩ {true}) * μ₂.real T := by
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
      show (B ×ˢ Set.univ) ∩ E = (B ∩ {true}) ×ˢ T by ext ω; simp [E, and_assoc, and_left_comm],
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change ∫ ω in Prod.fst ⁻¹' B, g ω ∂μ₁.prod μ₂ =
    ∫ ω in Prod.fst ⁻¹' B, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₁.prod μ₂
  rw [show (Prod.fst : Bool × β → Bool) ⁻¹' B = B ×ˢ Set.univ by ext ω; simp, hlhs, hrhs]

/-- Joint non-vacuity and separation witness for the conditional `m`-step generalized Borel–Cantelli
theorem on `Bool × ℝ` equipped with `P = bernoulliMeasure (1/2) × volume.restrict [0, 1]` and
strict sub-$\sigma$-algebra `⊥ < ℱ < Prod.instMeasurableSpace`: the conditional hypotheses hold
jointly for `m = 1` (yielding `condSetProb ℱ P (limsup A atTop) =ᵐ[P] 0` and
`P (limsup A atTop) = 0`), while both `∑' n, P (A (n + 1)) = ∞` and the almost-sure divergence
`¬ ∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb ℱ P (A (n + 1)) ω)` separate it from the classical and
conditional first Borel–Cantelli lemmas. -/
theorem witness_theorem_1_5 :
    let μ₁ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let μ₂ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let P : Measure (Bool × ℝ) := μ₁.prod μ₂
    let A : ℕ → Set (Bool × ℝ) :=
      fun n ↦ ({true} : Set Bool) ×ˢ Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))
    IsProbabilityMeasure P ∧
      ⊥ < MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance ∧
      MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance <
        Prod.instMeasurableSpace ∧
      (∀ n ≥ 1, MeasurableSet (A n)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ condSetProb
        (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance) P (A (n + 1)) ω)
        atTop (𝓝 0)) ∧
      (∃ m : ℕ, ∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb
        (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance) P
        ((⋂ r ∈ Finset.range m, (A (n + 1 + r))ᶜ) ∩ A (n + 1 + m)) ω)) ∧
      (∑' n : ℕ, P (A (n + 1))) = ∞ ∧
      ¬ (∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb
        (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance) P (A (n + 1)) ω)) ∧
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance) P
        (limsup A atTop) =ᵐ[P] 0 ∧
      P (limsup A atTop) = 0 := by
  intro μ₁ μ₂ P A
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]⟩
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have h_bot_lt : ⊥ < MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance := by
    refine lt_of_le_of_ne bot_le fun h_eq ↦ ?_
    have h_m : MeasurableSet[MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance]
        (({true} : Set Bool) ×ˢ Set.univ) :=
      ⟨{true}, measurableSet_singleton true, by ext ω; simp⟩
    rw [← h_eq] at h_m
    rcases MeasurableSpace.measurableSet_bot_iff.mp h_m with h0 | h1
    · have : (true, (0 : ℝ)) ∈ (({true} : Set Bool) ×ˢ (Set.univ : Set ℝ)) := by simp
      rw [h0] at this; exact this
    · have : (false, (0 : ℝ)) ∈ (Set.univ : Set (Bool × ℝ)) := trivial
      rw [← h1] at this; simp at this
  have h_lt_top : MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance <
      Prod.instMeasurableSpace := by
    refine lt_of_le_of_ne measurable_fst.comap_le fun h_eq ↦ ?_
    have h_m : MeasurableSet ((Set.univ : Set Bool) ×ˢ Set.Ioc (0 : ℝ) 1) :=
      MeasurableSet.univ.prod measurableSet_Ioc
    rw [← h_eq] at h_m
    rcases h_m with ⟨B, _, hB⟩
    have ht1 : (true, (1 / 2 : ℝ)) ∈ Prod.fst ⁻¹' B := by
      rw [hB]; simp only [Set.mem_prod, Set.mem_univ, Set.mem_Ioc, true_and]; norm_num
    have ht2 : (true, (2 : ℝ)) ∈ Prod.fst ⁻¹' B := ht1
    rw [hB] at ht2
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_Ioc, true_and] at ht2
    linarith
  have hA_meas : ∀ n ≥ 1, MeasurableSet (A n) := fun n _ ↦
    (measurableSet_singleton true).prod measurableSet_Ioc
  have h_snd_eval : ∀ k : ℕ, μ₂.real (Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) :=
    fun k ↦ by
      have hsub : Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
        intro x ⟨hx0, hx1⟩
        have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact ⟨hx0.le, hx1.trans (div_le_one_of_le₀ hk (by positivity))⟩
      rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left hsub, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity)]
  have h_ce_An : ∀ n : ℕ,
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance) P
        (A (n + 1)) =ᵐ[P] fun ω ↦ if ω.1 then 1 / ((n : ℝ) + 2) else 0 :=
    fun n ↦ by
      have h_sing := condSetProb_comap_fst_prod_singleton μ₁ μ₂
        (T := Set.Ioc (0 : ℝ) (1 / (((n + 1 : ℕ) : ℝ) + 1))) measurableSet_Ioc
      filter_upwards [h_sing] with ω hω
      have h_eval :
          μ₂.real (Set.Ioc (0 : ℝ) (1 / (((n + 1 : ℕ) : ℝ) + 1))) = 1 / ((n : ℝ) + 2) := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h_snd_eval (n + 1)
      change condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
        (({true} : Set Bool) ×ˢ Set.Ioc (0 : ℝ) (1 / (((n + 1 : ℕ) : ℝ) + 1))) ω = _
      rw [hω, h_eval]
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ condSetProb
      (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance) P (A (n + 1)) ω)
      atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr h_ce_An] with ω hω
    have h_eq : (fun n : ℕ ↦ condSetProb
        (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance) P (A (n + 1)) ω) =
        fun n : ℕ ↦ if ω.1 then 1 / ((n : ℝ) + 2) else 0 := funext hω
    rw [h_eq]
    by_cases h1 : ω.1
    · simp only [h1, ↓reduceIte]
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact tendsto_const_nhds
  have hchain : ∃ m : ℕ, ∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb
      (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance) P
      ((⋂ r ∈ Finset.range m, (A (n + 1 + r))ᶜ) ∩ A (n + 1 + m)) ω) := by
    refine ⟨1, ae_of_all _ fun ω ↦ ?_⟩
    have h_empty : ∀ n : ℕ,
        (⋂ r ∈ Finset.range 1, (A (n + 1 + r))ᶜ) ∩ A (n + 1 + 1) = ∅ := fun n ↦ by
      simp only [Finset.range_one, Finset.mem_singleton, Set.iInter_iInter_eq_left, add_zero]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro h_not ⟨hx1, hx2, hx3⟩
      apply h_not
      refine ⟨hx1, hx2, hx3.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
      push_cast; linarith
    simp_rw [h_empty, condSetProb_empty, Pi.zero_apply]
    exact summable_zero
  have h_mu1_true : μ₁.real ({true} : Set Bool) = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩ (measurableSet_singleton true)
      (Set.mem_singleton true) (by decide)
  have h_P_An : ∀ n : ℕ, P (A (n + 1)) = ENNReal.ofReal ((1 / 2 : ℝ) * (1 / ((n : ℝ) + 2))) :=
    fun n ↦ by
      rw [← ofReal_measureReal (h := measure_ne_top P _), measureReal_def, Measure.prod_prod,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, h_mu1_true,
        show μ₂.real (Set.Ioc (0 : ℝ) (1 / (((n + 1 : ℕ) : ℝ) + 1))) = 1 / ((n : ℝ) + 2) by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
            using h_snd_eval (n + 1)]
  have h_harm_div : ¬ Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 2) : ℝ)) := fun hs ↦
    Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hs))
  have h_div_P : (∑' n : ℕ, P (A (n + 1))) = ∞ := by
    by_contra hne
    have hsum := (ENNReal.summable_toReal hne).congr fun n ↦ by
      rw [h_P_An n, ENNReal.toReal_ofReal (by positivity)]
    have hsum' : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 2) : ℝ)) :=
      (hsum.mul_left 2).congr fun n ↦ by ring
    exact h_harm_div hsum'
  have h_not_ae_sum : ¬ (∀ᵐ ω ∂P, Summable (fun n ↦ condSetProb
      (MeasurableSpace.comap (Prod.fst : Bool × ℝ → Bool) inferInstance) P (A (n + 1)) ω)) := by
    intro h_ae
    have h_pos : 0 < P (({true} : Set Bool) ×ˢ (Set.univ : Set ℝ)) := by
      rw [Measure.prod_prod, measure_univ, mul_one,
        ← ofReal_measureReal (h := measure_ne_top μ₁ _), h_mu1_true]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    have h_bad : ∀ᵐ ω ∂P, ω ∉ (({true} : Set Bool) ×ˢ (Set.univ : Set ℝ)) := by
      filter_upwards [h_ae, ae_all_iff.mpr h_ce_An] with ω hs he hmem
      have h1 : ω.1 = true := hmem.1
      exact h_harm_div (hs.congr fun n ↦ by simpa [h1] using he n)
    have h_null : P (({true} : Set Bool) ×ˢ (Set.univ : Set ℝ)) = 0 :=
      measure_mono_null (fun _ h ↦ not_not.mpr h) (ae_iff.mp h_bad)
    exact h_pos.ne' h_null
  obtain ⟨h_ce0, h_P0⟩ := theorem_1_5 measurable_fst.comap_le hA_meas htend hchain
  exact ⟨hP_prob, h_bot_lt, h_lt_top, hA_meas, htend, hchain, h_div_P, h_not_ae_sum, h_ce0, h_P0⟩

end SeparationWitness

end Papers.arxiv_2211_15964

end
