module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of random assignment process", arXiv:2201.11390, https://arxiv.org/abs/2201.11390.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2201_11390.TailQuantile

import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations

/-!
# Greedy Assignment Bounds and Monotonicity of Expected Maxima

This module formalizes Section 3 of Mikhail Lifshits and Arman Tadevosian's
*"On the maximum of random assignment process"* (`arXiv:2201.11390`), establishing finite-$n$
comparisons between the expected maximum of $n$ i.i.d. random variables $\mathbb{E}[M_n]$ and the
expected maximum of the $n \times n$ i.i.d. random assignment process $\mathbb{E}[\mathcal{M}_n]$:

1. **Monotonicity of $\mathbb{E}[M_n]$**: `expectedIIDMax_mono` and `expectedIIDMax_succ_le`.
2. **Row-maximum upper bound**: `assignmentMax_le_sum_iidMax` and
   `expectedAssignmentMax_le_mul_expectedIIDMax`.
3. **Greedy permutation $\pi^*$ and greedy lower bound**: deterministic column selection
   `greedyCol`, available column sets `greedyAvail` of cardinality $n - i$, greedy permutation
   `greedyPerm`, greedy row maxima `greedyRowMax`, and `sum_greedyRowMax_le_assignmentMax`.
4. **Distribution of greedy row maxima and finite-$n$ lower bounds**: exact CDF and upper-tail
   laws `cdf_greedyRowMax` and `measureReal_greedyRowMax_ge` ($L_i \stackrel{d}{=} M_{n-i}$),
   `integral_greedyRowMax_eq_expectedIIDMax`, `sum_expectedIIDMax_le_expectedAssignmentMax`,
   `repaired_split_lower_bound`, and the counterexample `line384_shiftedExp_counterexample`
   showing that the literal display on line 384 of `main.tex` without brackets on $\delta n$ fails
   at finite $n$.

## Main declarations

- `Papers.arxiv_2201_11390.expectedIIDMax_mono`,
  `Papers.arxiv_2201_11390.expectedIIDMax_succ_le`.
- `Papers.arxiv_2201_11390.assignmentMax_le_sum_iidMax`,
  `Papers.arxiv_2201_11390.expectedAssignmentMax_le_mul_expectedIIDMax`.
- `Papers.arxiv_2201_11390.greedyCol`, `Papers.arxiv_2201_11390.greedyAvail`,
  `Papers.arxiv_2201_11390.greedyPerm`, `Papers.arxiv_2201_11390.greedyRowMax`,
  `Papers.arxiv_2201_11390.sum_greedyRowMax_le_assignmentMax`.
- `Papers.arxiv_2201_11390.cdf_greedyRowMax`,
  `Papers.arxiv_2201_11390.measureReal_greedyRowMax_ge`,
  `Papers.arxiv_2201_11390.integral_greedyRowMax_eq_expectedIIDMax`,
  `Papers.arxiv_2201_11390.sum_expectedIIDMax_le_expectedAssignmentMax`,
  `Papers.arxiv_2201_11390.repaired_split_lower_bound`,
  `Papers.arxiv_2201_11390.line384_shiftedExp_counterexample`.

## Source correspondence

Corresponds to Section 3 of Mikhail Lifshits and Arman Tadevosian,
*"On the maximum of random assignment process"* (`arXiv:2201.11390`).

## Formalization Notes

- On line 384 of `main.tex`, the second term in the lower bound
  $\sum_{i=1}^n \mathbb{E} M_i \ge (n - [\delta n]) \mathbb{E} M_{[\delta n]} + \delta n\,
  \mathbb{E} M_1$ omits the integer-part brackets on $\delta n$; when $\mathbb{E} M_1 > 0$ and
  $[\delta n] < \delta n$, the literal display can fail (witnessed by
  `line384_shiftedExp_counterexample` for `expMeasure 1` shifted by $+10$ at $n = 2$,
  $\delta = 99/100$), while the bracketed inequality `repaired_split_lower_bound` holds and
  preserves the asymptotic conclusion because $([\delta n] - \delta n)\mathbb{E} M_1 = O(1)$.
-/

@[expose] public section

namespace Papers.arxiv_2201_11390

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Monotonicity of expected i.i.d. maxima -/

/-- Monotonicity of the expected i.i.d. maximum: $\mathbb{E}[M_m] \le \mathbb{E}[M_n]$ whenever
$1 \le m \le n$ and $\mu$ has a finite first moment. -/
theorem expectedIIDMax_mono {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≤ n) :
    expectedIIDMax μ m ≤ expectedIIDMax μ n := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let Y : Fin m → (Fin n → ℝ) → ℝ := fun i x ↦ x (Fin.castLE hmn i)
  have hindepY : ProbabilityTheory.iIndepFun Y P :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
      (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).precomp
      (Fin.castLEEmb hmn).injective
  have hlawY : ∀ i : Fin m, ProbabilityTheory.HasLaw (Y i) μ P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) (Fin.castLE hmn i)).hasLaw
  have hYM : ∫ x, iidMax Y x ∂P = expectedIIDMax μ m :=
    integral_iidMax_eq_expectedIIDMax hindepY hlawY
  have hle : ∀ x : Fin n → ℝ, iidMax Y x ≤ iidMax (fun i (x : Fin n → ℝ) ↦ x i) x := by
    intro x
    simp only [iidMax_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left, Y]
    intro i
    exact Finset.le_sup' (fun j : Fin n ↦ x j) (Finset.mem_univ (Fin.castLE hmn i))
  have hintY : Integrable (iidMax Y) P := integrable_iidMax hlawY hint
  have hintN : Integrable (iidMax (fun i (x : Fin n → ℝ) ↦ x i)) P :=
    integrable_iidMax (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw) hint
  rw [← hYM, expectedIIDMax_def]
  exact integral_mono hintY hintN hle

/-- Successor monotonicity of the expected i.i.d. maximum:
$\mathbb{E}[M_n] \le \mathbb{E}[M_{n+1}]$. -/
theorem expectedIIDMax_succ_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (n : ℕ) [NeZero n] :
    expectedIIDMax μ n ≤ expectedIIDMax μ (n + 1) :=
  expectedIIDMax_mono hint (Nat.le_succ n)

/-! ### 2. Row-maximum upper bound -/

/-- Deterministic upper bound: the assignment maximum $\mathcal{M}_n$ is at most the sum of the
$n$ row maxima $\sum_{i=1}^n M_n^{(i)}$. -/
theorem assignmentMax_le_sum_iidMax {n : ℕ} [NeZero n] {Ω : Type*}
    (X : Fin n → Fin n → Ω → ℝ) (ω : Ω) :
    assignmentMax X ω ≤ ∑ i : Fin n, iidMax (X i) ω := by
  rw [assignmentMax_apply, Finset.sup'_le_iff]
  intro π _
  rw [ProbabilityTheory.matchingCost_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [iidMax_apply]
  exact Finset.le_sup' (fun j : Fin n ↦ X i j ω) (Finset.mem_univ (π i))

/-- Finite-$n$ expectation upper bound:
$\mathbb{E}[\mathcal{M}_n] \le n \, \mathbb{E}[M_n]$. -/
theorem expectedAssignmentMax_le_mul_expectedIIDMax (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {n : ℕ} [NeZero n] :
    expectedAssignmentMax μ n ≤ (n : ℝ) * expectedIIDMax μ n := by
  let P : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ : Fin n × Fin n ↦ μ
  let X : Fin n → Fin n → (Fin n × Fin n → ℝ) → ℝ := fun i j x ↦ x (i, j)
  have hindepAll : ProbabilityTheory.iIndepFun (Function.uncurry X) P := by
    refine (ProbabilityTheory.iIndepFun_congr fun ⟨r, c⟩ ↦
      Eventually.of_forall fun _ ↦ rfl).mp ?_
    exact ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n × Fin n ↦ μ)
      (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlawAll : ∀ i j, ProbabilityTheory.HasLaw (X i j) μ P :=
    fun i j ↦ (measurePreserving_eval (fun _ : Fin n × Fin n ↦ μ) (i, j)).hasLaw
  have hintA : Integrable (assignmentMax X) P := integrable_assignmentMax hlawAll hint
  have hintRow : ∀ i : Fin n, Integrable (iidMax (X i)) P :=
    fun i ↦ integrable_iidMax (hlawAll i) hint
  have hsumInt : Integrable (fun x ↦ ∑ i : Fin n, iidMax (X i) x) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hintRow i
  have hmono : ∫ x, assignmentMax X x ∂P ≤ ∫ x, ∑ i : Fin n, iidMax (X i) x ∂P :=
    integral_mono hintA hsumInt (assignmentMax_le_sum_iidMax X)
  have hrowEq : ∀ i : Fin n, ∫ x, iidMax (X i) x ∂P = expectedIIDMax μ n := by
    intro i
    have hindepRow : ProbabilityTheory.iIndepFun (X i) P :=
      hindepAll.precomp (g := fun j : Fin n ↦ (i, j)) fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2
    exact integral_iidMax_eq_expectedIIDMax hindepRow (hlawAll i)
  rw [expectedAssignmentMax_def]
  calc
    ∫ x, assignmentMax X x ∂P
        ≤ ∫ x, ∑ i : Fin n, iidMax (X i) x ∂P := hmono
    _ = ∑ i : Fin n, ∫ x, iidMax (X i) x ∂P :=
        integral_finsetSum Finset.univ fun i _ ↦ hintRow i
    _ = ∑ _i : Fin n, expectedIIDMax μ n := Finset.sum_congr rfl fun i _ ↦ hrowEq i
    _ = (n : ℝ) * expectedIIDMax μ n := by simp [nsmul_eq_mul]

/-! ### 3. Deterministic greedy permutation and row maxima -/

/-- Greedy column selection on a matrix $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathbb{R}$:
at row $i$, chooses the least available column (not chosen in rows $j < i$) maximizing $w_{i, c}$.
-/
noncomputable def greedyCol {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) : Fin n :=
  let used : Finset (Fin n) := (Finset.Iio i).attach.image fun ⟨j, _⟩ ↦ greedyCol w j
  let avail : Finset (Fin n) := Finset.univ \ used
  have hcard : used.card ≤ i.val := by
    calc
      used.card ≤ (Finset.Iio i).attach.card := Finset.card_image_le
      _ = (Finset.Iio i).card := Finset.card_attach
      _ = i.val := Fin.card_Iio i
  have havail : avail.Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_pos_of_lt (hcard.trans_lt i.isLt)
  let m : ℝ := avail.sup' havail (fun c ↦ w i c)
  have hopt : (avail.filter (fun c ↦ w i c = m)).Nonempty := by
    obtain ⟨c, hc, hcm⟩ := Finset.exists_mem_eq_sup' havail (fun c ↦ w i c)
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcm.symm⟩⟩
  (avail.filter (fun c ↦ w i c = m)).min' hopt
termination_by i.val
decreasing_by
  simp_wf
  exact Finset.mem_Iio.mp ‹_›

/-- Columns still available at row $i$ of the greedy procedure. -/
noncomputable def greedyAvail {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ \ ((Finset.Iio i).attach.image fun ⟨j, _⟩ ↦ greedyCol w j)

/-- Unfolding of `greedyAvail`. -/
lemma greedyAvail_def {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) :
    greedyAvail w i = Finset.univ \ ((Finset.Iio i).attach.image fun ⟨j, _⟩ ↦ greedyCol w j) :=
  rfl

/-- At every row $i \in \mathrm{Fin}\,n$, the set of available columns `greedyAvail w i` is
nonempty. -/
theorem greedyAvail_nonempty {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) :
    (greedyAvail w i).Nonempty := by
  have hcard : ((Finset.Iio i).attach.image fun ⟨j, _⟩ ↦ greedyCol w j).card ≤ i.val := by
    calc
      ((Finset.Iio i).attach.image fun ⟨j, _⟩ ↦ greedyCol w j).card
          ≤ (Finset.Iio i).attach.card := Finset.card_image_le
      _ = (Finset.Iio i).card := Finset.card_attach
      _ = i.val := Fin.card_Iio i
  rw [greedyAvail_def, ← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin]
  exact Nat.sub_pos_of_lt (hcard.trans_lt i.isLt)

private lemma greedyCol_eq_min' {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) :
    greedyCol w i =
      ((greedyAvail w i).filter (fun c ↦
        w i c = (greedyAvail w i).sup' (greedyAvail_nonempty w i) (fun c ↦ w i c))).min'
        (by
          obtain ⟨c, hc, hcm⟩ :=
            Finset.exists_mem_eq_sup' (greedyAvail_nonempty w i) (fun c ↦ w i c)
          exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcm.symm⟩⟩) := by
  conv_lhs => rw [greedyCol]
  rfl

/-- The greedily chosen column `greedyCol w i` belongs to `greedyAvail w i`. -/
theorem greedyCol_mem_greedyAvail {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) :
    greedyCol w i ∈ greedyAvail w i := by
  rw [greedyCol_eq_min']
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- Distinct rows receive distinct columns under the greedy column selection `greedyCol w`. -/
theorem greedyCol_injective {n : ℕ} (w : Fin n → Fin n → ℝ) :
    Function.Injective (greedyCol w) := by
  intro j₁ j₂ heq
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exfalso
    have hmem := greedyCol_mem_greedyAvail w j₂
    rw [greedyAvail_def, Finset.mem_sdiff] at hmem
    refine hmem.2 (Finset.mem_image.mpr ?_)
    exact ⟨⟨j₁, Finset.mem_Iio.mpr hlt⟩, Finset.mem_attach _ _, heq⟩
  · rfl
  · exfalso
    have hmem := greedyCol_mem_greedyAvail w j₁
    rw [greedyAvail_def, Finset.mem_sdiff] at hmem
    refine hmem.2 (Finset.mem_image.mpr ?_)
    exact ⟨⟨j₂, Finset.mem_Iio.mpr hgt⟩, Finset.mem_attach _ _, heq.symm⟩

/-- The greedy permutation $\pi^* \in \mathfrak{S}_n$ constructed from a weight matrix $w$. -/
noncomputable def greedyPerm {n : ℕ} (w : Fin n → Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (greedyCol w) ((Finite.injective_iff_bijective).mp (greedyCol_injective w))

/-- Evaluation of `greedyPerm w` at row $i$ equals `greedyCol w i`. -/
@[simp, grind =]
lemma greedyPerm_apply {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) :
    greedyPerm w i = greedyCol w i := rfl

/-- Function-level unfolding of `greedyPerm w`. -/
lemma greedyPerm_def {n : ℕ} (w : Fin n → Fin n → ℝ) :
    greedyPerm w =
      Equiv.ofBijective (greedyCol w)
        ((Finite.injective_iff_bijective).mp (greedyCol_injective w)) :=
  rfl

/-- The greedy row maximum $L_i(w) = w(i, \pi^*(i))$. -/
noncomputable def greedyRowMax {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  w i (greedyCol w i)

/-- Unfolding of `greedyRowMax`. -/
@[simp, grind =]
lemma greedyRowMax_apply {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) :
    greedyRowMax w i = w i (greedyCol w i) := rfl

/-- Function-level unfolding of `greedyRowMax w`. -/
lemma greedyRowMax_def {n : ℕ} (w : Fin n → Fin n → ℝ) :
    greedyRowMax w = fun i ↦ w i (greedyCol w i) := rfl

/-- At row $i$, the greedy row value equals the maximum over the available columns
`greedyAvail w i`. -/
theorem greedyRowMax_eq_sup' {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) :
    greedyRowMax w i = (greedyAvail w i).sup' (greedyAvail_nonempty w i) (fun c ↦ w i c) := by
  rw [greedyRowMax_apply]
  have hmem : greedyCol w i ∈ (greedyAvail w i).filter (fun c ↦
      w i c = (greedyAvail w i).sup' (greedyAvail_nonempty w i) (fun c ↦ w i c)) := by
    rw [greedyCol_eq_min']
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- At row $i$, the number of available columns `greedyAvail w i` is exactly $n - i$. -/
theorem card_greedyAvail {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) :
    (greedyAvail w i).card = n - i.val := by
  have hinj : Function.Injective (fun p : Finset.Iio i ↦ greedyCol w p.1) :=
    fun p₁ p₂ h ↦ Subtype.ext (greedyCol_injective w h)
  have himg : ((Finset.Iio i).attach.image fun ⟨j, _⟩ ↦ greedyCol w j).card = i.val := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Fin.card_Iio]
  rw [greedyAvail_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, himg]

/-- The matching cost of `greedyPerm` equals the sum of the greedy row maxima. -/
theorem matchingCost_greedyPerm {n : ℕ} (w : Fin n → Fin n → ℝ) :
    ProbabilityTheory.matchingCost w (greedyPerm w) = ∑ i : Fin n, greedyRowMax w i := by
  simp [ProbabilityTheory.matchingCost_apply, greedyRowMax_apply]

/-- Deterministic lower bound: the sum of greedy row maxima is at most the assignment maximum
$\mathcal{M}_n$. -/
theorem sum_greedyRowMax_le_assignmentMax {n : ℕ} {Ω : Type*}
    (X : Fin n → Fin n → Ω → ℝ) (ω : Ω) :
    ∑ i : Fin n, greedyRowMax (fun r c ↦ X r c ω) i ≤ assignmentMax X ω := by
  let w : Fin n → Fin n → ℝ := fun r c ↦ X r c ω
  rw [← matchingCost_greedyPerm w, assignmentMax_apply]
  exact Finset.le_sup'
    (fun π : Equiv.Perm (Fin n) ↦ ProbabilityTheory.matchingCost w π)
    (Finset.mem_univ (greedyPerm w))

/-! ### 4. Measurability, independence from earlier rows, and law of $L_i$ -/

private lemma greedyCol_congr_lt {n : ℕ} {w₁ w₂ : Fin n → Fin n → ℝ} :
    ∀ k : ℕ, k ≤ n →
      (∀ r : Fin n, r.val < k → ∀ c : Fin n, w₁ r c = w₂ r c) →
      ∀ j : Fin n, j.val < k → greedyCol w₁ j = greedyCol w₂ j := by
  intro k _ hagree j hjk
  induction hval : j.val using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    have hused : ((Finset.Iio j).attach.image fun ⟨r, _⟩ ↦ greedyCol w₁ r) =
        ((Finset.Iio j).attach.image fun ⟨r, _⟩ ↦ greedyCol w₂ r) := by
      ext c
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Iio]
      constructor <;> rintro ⟨r, hrj, rfl⟩
      · have hr_lt : r.val < m := hval ▸ Fin.lt_def.mp hrj
        have hrk : r.val < k := (Fin.lt_def.mp hrj).trans hjk
        exact ⟨r, hrj, (ih r.val hr_lt r hrk rfl).symm⟩
      · have hr_lt : r.val < m := hval ▸ Fin.lt_def.mp hrj
        have hrk : r.val < k := (Fin.lt_def.mp hrj).trans hjk
        exact ⟨r, hrj, ih r.val hr_lt r hrk rfl⟩
    have havail : greedyAvail w₁ j = greedyAvail w₂ j := by
      rw [greedyAvail_def, greedyAvail_def, hused]
    have hrow : ∀ c : Fin n, w₁ j c = w₂ j c := hagree j hjk
    have hrowFun : w₁ j = w₂ j := funext hrow
    rw [greedyCol_eq_min' w₁ j, greedyCol_eq_min' w₂ j]
    congr 1
    ext c
    simp only [Finset.mem_filter, havail, hrowFun]

private lemma greedyAvail_congr_lt {n : ℕ} {w₁ w₂ : Fin n → Fin n → ℝ} (i : Fin n)
    (hagree : ∀ r : Fin n, r < i → ∀ c : Fin n, w₁ r c = w₂ r c) :
    greedyAvail w₁ i = greedyAvail w₂ i := by
  have hcol : ∀ j : Fin n, j.val < i.val → greedyCol w₁ j = greedyCol w₂ j :=
    greedyCol_congr_lt i.val i.isLt.le (fun r hr c ↦ hagree r hr c)
  rw [greedyAvail_def, greedyAvail_def]
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Iio]
  constructor <;> rintro ⟨j, hj, rfl⟩
  · exact ⟨j, hj, (hcol j hj).symm⟩
  · exact ⟨j, hj, hcol j hj⟩

private lemma measurable_greedyCol_and_avail_nat {n : ℕ} :
    ∀ k : ℕ, ∀ i : Fin n, i.val = k →
      Measurable (fun w : Fin n → Fin n → ℝ ↦ greedyCol w i) ∧
        ∀ T : Finset (Fin n), MeasurableSet {w : Fin n → Fin n → ℝ | greedyAvail w i = T} := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hik
    have ih' : ∀ j : Fin n, j ∈ Finset.Iio i →
        Measurable (fun w : Fin n → Fin n → ℝ ↦ greedyCol w j) := fun j hj ↦
      (ih j.val (hik ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hj)) j rfl).1
    have hT : ∀ T : Finset (Fin n),
        MeasurableSet {w : Fin n → Fin n → ℝ | greedyAvail w i = T} := by
      intro T
      have heq : {w : Fin n → Fin n → ℝ | greedyAvail w i = T} =
          (⋂ c ∈ T, ⋂ j ∈ Finset.Iio i,
            {w : Fin n → Fin n → ℝ | greedyCol w j ≠ c}) ∩
          (⋂ c ∈ Finset.univ \ T, ⋃ j ∈ Finset.Iio i,
            {w : Fin n → Fin n → ℝ | greedyCol w j = c}) := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
          Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_Iio]
        rw [Finset.ext_iff]
        constructor
        · intro h
          refine ⟨fun c hcT j hji heq ↦ ?_, fun c hcnotT ↦ ?_⟩
          · have hmem : c ∈ greedyAvail w i := (h c).mpr hcT
            rw [greedyAvail_def, Finset.mem_sdiff] at hmem
            exact hmem.2 (Finset.mem_image.mpr ⟨⟨j, Finset.mem_Iio.mpr hji⟩,
              Finset.mem_attach _ _, heq⟩)
          · have hmem : c ∉ greedyAvail w i := fun hmem ↦ hcnotT ((h c).mp hmem)
            rw [greedyAvail_def, Finset.mem_sdiff] at hmem
            have hmem' : c ∈ (Finset.Iio i).attach.image fun ⟨j, _⟩ ↦ greedyCol w j := by
              by_contra hnot
              exact hmem ⟨Finset.mem_univ c, hnot⟩
            obtain ⟨⟨j, hj⟩, _, heq⟩ := Finset.mem_image.mp hmem'
            exact ⟨j, Finset.mem_Iio.mp hj, heq⟩
        · rintro ⟨h1, h2⟩ c
          rw [greedyAvail_def, Finset.mem_sdiff]
          constructor
          · intro hc
            by_contra hcT
            obtain ⟨j, hji, heq⟩ := h2 c hcT
            exact hc.2 (Finset.mem_image.mpr ⟨⟨j, Finset.mem_Iio.mpr hji⟩,
              Finset.mem_attach _ _, heq⟩)
          · intro hcT
            refine ⟨Finset.mem_univ c, ?_⟩
            rw [Finset.mem_image]
            rintro ⟨⟨j, hj⟩, _, heq⟩
            exact h1 c hcT j (Finset.mem_Iio.mp hj) heq
      rw [heq]
      refine MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.biInter (Finset.countable_toSet T) fun c _ ↦
          MeasurableSet.biInter (Finset.countable_toSet (Finset.Iio i)) fun j hj ↦ ?_
        exact ((ih' j hj) (measurableSet_singleton c)).compl
      · refine MeasurableSet.biInter (Finset.countable_toSet (Finset.univ \ T)) fun c _ ↦
          MeasurableSet.biUnion (Finset.countable_toSet (Finset.Iio i)) fun j hj ↦ ?_
        exact (ih' j hj) (measurableSet_singleton c)
    have hcol : Measurable (fun w : Fin n → Fin n → ℝ ↦ greedyCol w i) := by
      refine measurable_to_countable' fun c ↦ ?_
      have hpre : ((fun w : Fin n → Fin n → ℝ ↦ greedyCol w i) ⁻¹' ({c} : Set (Fin n))) =
          ⋃ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T ↦ c ∈ T),
            ({w : Fin n → Fin n → ℝ | greedyAvail w i = T} ∩
              (⋂ c' ∈ T, {w : Fin n → Fin n → ℝ | w i c' ≤ w i c}) ∩
              (⋂ c' ∈ T.filter (· < c), {w : Fin n → Fin n → ℝ | w i c' < w i c})) := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · intro hwc
          refine ⟨greedyAvail w i, ?_, ⟨rfl, ?_⟩, ?_⟩
          · rw [← hwc]; exact greedyCol_mem_greedyAvail w i
          · intro c' hc'
            rw [← hwc]
            have hle : w i c' ≤ greedyRowMax w i := by
              rw [greedyRowMax_eq_sup']
              exact Finset.le_sup' (fun d ↦ w i d) hc'
            simpa [greedyRowMax_apply] using hle
          · intro c' hc'
            by_contra! hle
            have hsup : w i c =
                (greedyAvail w i).sup' (greedyAvail_nonempty w i) (fun d ↦ w i d) := by
              rw [← hwc, ← greedyRowMax_apply w i, greedyRowMax_eq_sup']
            have hsup' : w i c' =
                (greedyAvail w i).sup' (greedyAvail_nonempty w i) (fun d ↦ w i d) :=
              le_antisymm (Finset.le_sup' (fun d ↦ w i d) hc'.1) (hsup ▸ hle)
            have hc'_mem : c' ∈ (greedyAvail w i).filter (fun d ↦
                w i d = (greedyAvail w i).sup' (greedyAvail_nonempty w i) (fun d ↦ w i d)) :=
              Finset.mem_filter.mpr ⟨hc'.1, hsup'⟩
            have hmin : greedyCol w i ≤ c' := by
              rw [greedyCol_eq_min']
              exact Finset.min'_le _ c' hc'_mem
            rw [hwc] at hmin
            exact hc'.2.not_ge hmin
        · rintro ⟨T, hcT, ⟨rfl, hmax⟩, hmin⟩
          have hc_filt : c ∈ (greedyAvail w i).filter (fun d ↦
              w i d = (greedyAvail w i).sup' (greedyAvail_nonempty w i) (fun d ↦ w i d)) := by
            refine Finset.mem_filter.mpr ⟨hcT, ?_⟩
            exact le_antisymm (Finset.le_sup' (fun d ↦ w i d) hcT)
              (Finset.sup'_le _ _ fun d hd ↦ hmax d hd)
          have hle1 : greedyCol w i ≤ c := by
            rw [greedyCol_eq_min']
            exact Finset.min'_le _ c hc_filt
          have hle2 : c ≤ greedyCol w i := by
            by_contra! hlt
            have hcol_mem : greedyCol w i ∈ greedyAvail w i := greedyCol_mem_greedyAvail w i
            have hcol_lt : w i (greedyCol w i) < w i c := hmin (greedyCol w i) ⟨hcol_mem, hlt⟩
            have hle_sup : w i c ≤ greedyRowMax w i := by
              rw [greedyRowMax_eq_sup']
              exact Finset.le_sup' (fun d ↦ w i d) hcT
            exact hcol_lt.not_ge (by simpa [greedyRowMax_apply] using hle_sup)
          exact le_antisymm hle1 hle2
      rw [hpre]
      refine MeasurableSet.biUnion
        (Finset.countable_toSet ((Finset.univ : Finset (Finset (Fin n))).filter (fun T ↦ c ∈ T)))
        fun T _ ↦ ?_
      refine MeasurableSet.inter (MeasurableSet.inter (hT T) ?_) ?_
      · refine MeasurableSet.biInter (Finset.countable_toSet T) fun c' _ ↦ ?_
        exact measurableSet_le ((measurable_pi_apply c').comp (measurable_pi_apply i))
          ((measurable_pi_apply c).comp (measurable_pi_apply i))
      · refine MeasurableSet.biInter (Finset.countable_toSet (T.filter (· < c))) fun c' _ ↦ ?_
        exact measurableSet_lt ((measurable_pi_apply c').comp (measurable_pi_apply i))
          ((measurable_pi_apply c).comp (measurable_pi_apply i))
    exact ⟨hcol, hT⟩

private lemma measurable_greedyCol_and_avail {n : ℕ} (i : Fin n) :
    Measurable (fun w : Fin n → Fin n → ℝ ↦ greedyCol w i) ∧
      ∀ T : Finset (Fin n), MeasurableSet {w : Fin n → Fin n → ℝ | greedyAvail w i = T} :=
  measurable_greedyCol_and_avail_nat i.val i rfl

/-- Measurability of `w ↦ greedyCol w i` on the matrix space `Fin n → Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_greedyCol {n : ℕ} (i : Fin n) :
    Measurable (fun w : Fin n → Fin n → ℝ ↦ greedyCol w i) :=
  (measurable_greedyCol_and_avail i).1

/-- Measurability of the event `{w | greedyAvail w i = T}` on the matrix space. -/
theorem measurableSet_greedyAvail_eq {n : ℕ} (i : Fin n) (T : Finset (Fin n)) :
    MeasurableSet {w : Fin n → Fin n → ℝ | greedyAvail w i = T} :=
  (measurable_greedyCol_and_avail i).2 T

/-- Measurability of `w ↦ greedyRowMax w i` on the matrix space `Fin n → Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_greedyRowMax_matrix {n : ℕ} (i : Fin n) :
    Measurable (fun w : Fin n → Fin n → ℝ ↦ greedyRowMax w i) := by
  have heq : (fun w : Fin n → Fin n → ℝ ↦ greedyRowMax w i) =
      fun w ↦ ∑ c : Fin n, if greedyCol w i = c then w i c else 0 := by
    funext w
    rw [greedyRowMax_apply]
    simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
  exact Measurable.ite ((measurable_greedyCol i) (measurableSet_singleton c))
    ((measurable_pi_apply c).comp (measurable_pi_apply i)) measurable_const

/-- Measurability of `ω ↦ greedyRowMax (fun r c ↦ X r c ω) i` whenever all matrix entries
`X r c` are measurable. -/
@[fun_prop]
theorem measurable_greedyRowMax {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Fin n → Ω → ℝ} (hX : ∀ r c, Measurable (X r c)) (i : Fin n) :
    Measurable (fun ω ↦ greedyRowMax (fun r c ↦ X r c ω) i) :=
  (measurable_greedyRowMax_matrix i).comp (measurable_pi_iff.mpr fun r ↦
    measurable_pi_iff.mpr fun c ↦ hX r c)

/-- Almost-everywhere measurability of `ω ↦ greedyRowMax (fun r c ↦ X r c ω) i` whenever all
matrix entries `X r c` are a.e. measurable. -/
theorem aemeasurable_greedyRowMax {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Fin n → Ω → ℝ} (hX : ∀ r c, AEMeasurable (X r c) P) (i : Fin n) :
    AEMeasurable (fun ω ↦ greedyRowMax (fun r c ↦ X r c ω) i) P := by
  let Y : Fin n → Fin n → Ω → ℝ := fun r c ↦ (hX r c).mk (X r c)
  have hYm : ∀ r c, Measurable (Y r c) := fun r c ↦ (hX r c).measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ r c : Fin n, X r c ω = Y r c ω :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ (hX r c).ae_eq_mk
  refine (measurable_greedyRowMax hYm i).aemeasurable.congr ?_
  filter_upwards [hae] with ω hω
  have hmat : (fun r c ↦ Y r c ω) = (fun r c ↦ X r c ω) :=
    funext fun r ↦ funext fun c ↦ (hω r c).symm
  rw [hmat]

private lemma cdf_greedyRowMax_aux {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : Fin n → Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun (Function.uncurry X) P)
    (hlaw : ∀ r c, ProbabilityTheory.HasLaw (X r c) μ P)
    (hX : ∀ r c, Measurable (X r c)) (i : Fin n) (x : ℝ) :
    ProbabilityTheory.cdf (P.map fun ω ↦ greedyRowMax (fun r c ↦ X r c ω) i) x =
      ProbabilityTheory.cdf μ x ^ (n - i.val) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let L : Ω → ℝ := fun ω ↦ greedyRowMax (fun r c ↦ X r c ω) i
  have hLm : Measurable L := measurable_greedyRowMax hX i
  rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hLm measurableSet_Iic]
  let S₁ : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < i
  let S₂ : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = i
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    (Finset.mem_filter.mp hp1).2.ne (Finset.mem_filter.mp hp2).2
  have hindepPair : ProbabilityTheory.IndepFun
      (fun ω (p : S₁) ↦ X p.1.1 p.1.2 ω) (fun ω (p : S₂) ↦ X p.1.1 p.1.2 ω) P :=
    hindep.indepFun_finset S₁ S₂ hdisj fun p ↦ hX p.1 p.2
  let ext : (S₁ → ℝ) → (Fin n → Fin n → ℝ) := fun z r c ↦
    if hr : r < i then z ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩ else 0
  have hext : Measurable ext := by
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    by_cases hr : r < i
    · simp only [ext, dite_eq_left hr]
      exact measurable_pi_apply _
    · simp only [ext, dite_eq_right hr]
      exact measurable_const
  have havail_eq : ∀ ω : Ω, greedyAvail (fun r c ↦ X r c ω) i =
      greedyAvail (ext fun p : S₁ ↦ X p.1.1 p.1.2 ω) i := by
    intro ω
    refine greedyAvail_congr_lt i fun r hr c ↦ ?_
    simp [ext, hr]
  let cards : Finset (Finset (Fin n)) := Finset.powersetCard (n - i.val) Finset.univ
  let A : Finset (Fin n) → Set Ω := fun T ↦ {ω | greedyAvail (fun r c ↦ X r c ω) i = T}
  let B : Finset (Fin n) → Set Ω := fun T ↦ {ω | ∀ c ∈ T, X i c ω ≤ x}
  have hA_meas : ∀ T : Finset (Fin n), MeasurableSet (A T) := by
    intro T
    have hpre : A T = (fun ω (p : S₁) ↦ X p.1.1 p.1.2 ω) ⁻¹'
        (ext ⁻¹' {w : Fin n → Fin n → ℝ | greedyAvail w i = T}) := by
      ext ω
      simp [A, havail_eq ω]
    rw [hpre]
    have hS1m : Measurable (fun ω (p : S₁) ↦ X p.1.1 p.1.2 ω) :=
      measurable_pi_iff.mpr fun p ↦ hX p.1.1 p.1.2
    exact hS1m (hext (measurableSet_greedyAvail_eq i T))
  have hB_meas : ∀ T : Finset (Fin n), MeasurableSet (B T) := by
    intro T
    have hB_eq : B T = ⋂ c ∈ T, {ω : Ω | X i c ω ≤ x} := by
      ext ω; simp [B]
    rw [hB_eq]
    exact MeasurableSet.biInter (Finset.countable_toSet T) fun c _ ↦ (hX i c) measurableSet_Iic
  have hAB_indep : ∀ T : Finset (Fin n), P (A T ∩ B T) = P (A T) * P (B T) := by
    intro T
    have hpreA : A T = (fun ω (p : S₁) ↦ X p.1.1 p.1.2 ω) ⁻¹'
        (ext ⁻¹' {w : Fin n → Fin n → ℝ | greedyAvail w i = T}) := by
      ext ω; simp [A, havail_eq ω]
    have hpreB : B T = (fun ω (p : S₂) ↦ X p.1.1 p.1.2 ω) ⁻¹'
        {z : S₂ → ℝ | ∀ c ∈ T, z ⟨(i, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ ≤ x} := by
      ext ω; simp [B]
    have hm1 : MeasurableSet (ext ⁻¹' {w : Fin n → Fin n → ℝ | greedyAvail w i = T}) :=
      hext (measurableSet_greedyAvail_eq i T)
    have hm2 : MeasurableSet
        {z : S₂ → ℝ | ∀ c ∈ T, z ⟨(i, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ ≤ x} := by
      have hset_eq :
          {z : S₂ → ℝ | ∀ c ∈ T,
            z ⟨(i, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ ≤ x} =
          ⋂ c ∈ T, {z : S₂ → ℝ |
            z ⟨(i, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ ≤ x} := by
        ext z; simp
      rw [hset_eq]
      exact MeasurableSet.biInter (Finset.countable_toSet T) fun c _ ↦
        (measurable_pi_apply _) measurableSet_Iic
    rw [hpreA, hpreB]
    exact hindepPair.measure_inter_preimage_eq_mul _ _ hm1 hm2
  have hB_prob : ∀ T ∈ cards, P (B T) = μ (Set.Iic x) ^ (n - i.val) := by
    intro T hT
    have hTcard : T.card = n - i.val := (Finset.mem_powersetCard.mp hT).2
    let idx : Finset (Fin n × Fin n) := T.image fun c ↦ (i, c)
    have hB_inter : B T = ⋂ p ∈ idx, (Function.uncurry X) p ⁻¹' Set.Iic x := by
      ext ω
      simp [B, idx]
    rw [hB_inter, hindep.measure_inter_preimage_eq_mul idx (sets := fun _ ↦ Set.Iic x)
      fun _ _ ↦ measurableSet_Iic]
    have hprod : (∏ p ∈ idx, P (Function.uncurry X p ⁻¹' Set.Iic x)) =
        ∏ _p ∈ idx, μ (Set.Iic x) :=
      Finset.prod_congr rfl fun p _ ↦ (hlaw p.1 p.2).measure_eq measurableSet_Iic
    have hidxCard : idx.card = T.card :=
      Finset.card_image_of_injective T fun c₁ c₂ h ↦ (Prod.ext_iff.mp h).2
    rw [hprod, Finset.prod_const, hidxCard, hTcard]
  have hpart : (⋃ T ∈ cards, A T) = Set.univ := by
    refine Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion₂.mpr ?_
    refine ⟨greedyAvail (fun r c ↦ X r c ω) i, ?_, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_greedyAvail _ i⟩
  have hpart_disj : PairwiseDisjoint (↑cards : Set (Finset (Fin n))) A := by
    intro T₁ _ T₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨h1, h2⟩
    exact hne (h1.symm.trans h2)
  have hsumA : (∑ T ∈ cards, P (A T)) = 1 := by
    rw [← measure_biUnion_finset hpart_disj fun T _ ↦ hA_meas T, hpart, measure_univ]
  have hL_eq : L ⁻¹' Set.Iic x = ⋃ T ∈ cards, (A T ∩ B T) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, L, Set.mem_iUnion, Set.mem_inter_iff, A, B]
    constructor
    · intro hle
      let T := greedyAvail (fun r c ↦ X r c ω) i
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_greedyAvail _ i⟩, rfl,
        fun c hc ↦ ?_⟩
      have hsup : greedyRowMax (fun r c ↦ X r c ω) i =
          T.sup' (greedyAvail_nonempty _ i) (fun d ↦ X i d ω) :=
        greedyRowMax_eq_sup' (fun r c ↦ X r c ω) i
      exact (Finset.le_sup' (fun d ↦ X i d ω) hc).trans (hsup.symm.trans_le hle)
    · rintro ⟨T, _, rfl, hle⟩
      rw [greedyRowMax_eq_sup']
      exact Finset.sup'_le _ _ fun c hc ↦ hle c hc
  have hAB_disj : PairwiseDisjoint (↑cards : Set (Finset (Fin n))) (fun T ↦ A T ∩ B T) :=
    fun T₁ h1 T₂ h2 hne ↦ (hpart_disj h1 h2 hne).mono Set.inter_subset_left Set.inter_subset_left
  have hP_eq : P (L ⁻¹' Set.Iic x) = μ (Set.Iic x) ^ (n - i.val) := by
    rw [hL_eq, measure_biUnion_finset hAB_disj fun T _ ↦ (hA_meas T).inter (hB_meas T)]
    calc
      ∑ T ∈ cards, P (A T ∩ B T)
          = ∑ T ∈ cards, P (A T) * P (B T) := Finset.sum_congr rfl fun T _ ↦ hAB_indep T
      _ = ∑ T ∈ cards, P (A T) * μ (Set.Iic x) ^ (n - i.val) :=
          Finset.sum_congr rfl fun T hT ↦ by rw [hB_prob T hT]
      _ = (∑ T ∈ cards, P (A T)) * μ (Set.Iic x) ^ (n - i.val) := (Finset.sum_mul _ _ _).symm
      _ = μ (Set.Iic x) ^ (n - i.val) := by rw [hsumA, one_mul]
  rw [measureReal_def, hP_eq, ENNReal.toReal_pow, ← measureReal_def, ProbabilityTheory.cdf_eq_real]

/-- Cumulative distribution function of the greedy row maximum $L_i$:
$\mathrm{cdf}(L_i)(x) = \mathrm{cdf}(\mu)(x)^{n - i}$. -/
theorem cdf_greedyRowMax {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : Fin n → Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun (Function.uncurry X) P)
    (hlaw : ∀ r c, ProbabilityTheory.HasLaw (X r c) μ P) (i : Fin n) (x : ℝ) :
    ProbabilityTheory.cdf (P.map fun ω ↦ greedyRowMax (fun r c ↦ X r c ω) i) x =
      ProbabilityTheory.cdf μ x ^ (n - i.val) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : Fin n → Fin n → Ω → ℝ := fun r c ↦ (hlaw r c).aemeasurable.mk (X r c)
  have hYm : ∀ r c, Measurable (Y r c) := fun r c ↦ (hlaw r c).aemeasurable.measurable_mk
  have hae : ∀ r c : Fin n, X r c =ᵐ[P] Y r c := fun r c ↦ (hlaw r c).aemeasurable.ae_eq_mk
  have hindepY : ProbabilityTheory.iIndepFun (Function.uncurry Y) P :=
    hindep.congr fun ⟨r, c⟩ ↦ hae r c
  have hlawY : ∀ r c, ProbabilityTheory.HasLaw (Y r c) μ P :=
    fun r c ↦ (hlaw r c).congr (hae r c).symm
  have haeAll : ∀ᵐ ω ∂P, ∀ r c : Fin n, X r c ω = Y r c ω :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ hae r c
  have hLeq : (fun ω ↦ greedyRowMax (fun r c ↦ X r c ω) i) =ᵐ[P]
      (fun ω ↦ greedyRowMax (fun r c ↦ Y r c ω) i) := by
    filter_upwards [haeAll] with ω hω
    have hmat : (fun r c ↦ X r c ω) = (fun r c ↦ Y r c ω) :=
      funext fun r ↦ funext fun c ↦ hω r c
    rw [hmat]
  rw [Measure.map_congr hLeq]
  exact cdf_greedyRowMax_aux hindepY hlawY hYm i x

/-- Distributional equality $L_i \stackrel{d}{=} M_{n-i}$: the greedy row maximum $L_i$ has the
same law as the canonical i.i.d. maximum of $n - i$ variables with law $\mu$. -/
theorem hasLaw_greedyRowMax_pi {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : Fin n → Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun (Function.uncurry X) P)
    (hlaw : ∀ r c, ProbabilityTheory.HasLaw (X r c) μ P) (i : Fin n) :
    let _ : NeZero (n - i.val) := ⟨Nat.sub_ne_zero_of_lt i.isLt⟩
    ProbabilityTheory.HasLaw (fun ω ↦ greedyRowMax (fun r c ↦ X r c ω) i)
      ((Measure.pi fun _ : Fin (n - i.val) ↦ μ).map
        (iidMax fun j (x : Fin (n - i.val) → ℝ) ↦ x j)) P := by
  let _ : NeZero (n - i.val) := ⟨Nat.sub_ne_zero_of_lt i.isLt⟩
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae : AEMeasurable (fun ω ↦ greedyRowMax (fun r c ↦ X r c ω) i) P :=
    aemeasurable_greedyRowMax (fun r c ↦ (hlaw r c).aemeasurable) i
  refine ⟨hae, ?_⟩
  have hprob1 : IsProbabilityMeasure (P.map fun ω ↦ greedyRowMax (fun r c ↦ X r c ω) i) :=
    inferInstance
  let ν : Measure (Fin (n - i.val) → ℝ) := Measure.pi fun _ : Fin (n - i.val) ↦ μ
  have hm_iid : Measurable (iidMax fun j (x : Fin (n - i.val) → ℝ) ↦ x j) :=
    measurable_iidMax fun j ↦ measurable_pi_apply j
  have hprob2 : IsProbabilityMeasure
      (ν.map (iidMax fun j (x : Fin (n - i.val) → ℝ) ↦ x j)) :=
    inferInstance
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [cdf_greedyRowMax hindep hlaw i x]
  have hindep_pi : ProbabilityTheory.iIndepFun
      (fun j (z : Fin (n - i.val) → ℝ) ↦ z j) ν :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw_pi : ∀ j : Fin (n - i.val),
      ProbabilityTheory.HasLaw (fun z : Fin (n - i.val) → ℝ ↦ z j) μ ν :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin (n - i.val) ↦ μ) j).hasLaw
  have hcdf_pi := TauCeti.Probability.cdf_max_iid hindep_pi hlaw_pi x
  simpa [iidMax_def, Fintype.card_fin] using hcdf_pi.symm

/-- Exact upper-tail probability of the greedy row maximum $L_i$:
$\mathbb{P}(L_i \ge r) = 1 - (1 - \mu([r, \infty)))^{n - i}$. -/
theorem measureReal_greedyRowMax_ge {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : Fin n → Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun (Function.uncurry X) P)
    (hlaw : ∀ r c, ProbabilityTheory.HasLaw (X r c) μ P) (i : Fin n) (r : ℝ) :
    P.real {ω | r ≤ greedyRowMax (fun row col ↦ X row col ω) i} =
      1 - (1 - μ.real (Set.Ici r)) ^ (n - i.val) := by
  let _ : NeZero (n - i.val) := ⟨Nat.sub_ne_zero_of_lt i.isLt⟩
  have hlawL := hasLaw_greedyRowMax_pi hindep hlaw i
  have h1 : P.real {ω | r ≤ greedyRowMax (fun row col ↦ X row col ω) i} =
      ((Measure.pi fun _ : Fin (n - i.val) ↦ μ).map
        (iidMax fun j (x : Fin (n - i.val) → ℝ) ↦ x j)).real (Set.Ici r) :=
    hlawL.measureReal_eq measurableSet_Ici
  have hm_iid : Measurable (iidMax fun j (x : Fin (n - i.val) → ℝ) ↦ x j) :=
    measurable_iidMax fun j ↦ measurable_pi_apply j
  rw [h1, map_measureReal_apply hm_iid measurableSet_Ici]
  exact measureReal_pi_iidMax_ge μ r

/-- Expectation equality $\mathbb{E}[L_i] = \mathbb{E}[M_{n-i}]$. -/
theorem integral_greedyRowMax_eq_expectedIIDMax {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : Fin n → Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun (Function.uncurry X) P)
    (hlaw : ∀ r c, ProbabilityTheory.HasLaw (X r c) μ P) (i : Fin n) :
    let _ : NeZero (n - i.val) := ⟨Nat.sub_ne_zero_of_lt i.isLt⟩
    ∫ ω, greedyRowMax (fun r c ↦ X r c ω) i ∂P = expectedIIDMax μ (n - i.val) := by
  let _ : NeZero (n - i.val) := ⟨Nat.sub_ne_zero_of_lt i.isLt⟩
  have hlawL := hasLaw_greedyRowMax_pi hindep hlaw i
  have h1 : ∫ ω, greedyRowMax (fun r c ↦ X r c ω) i ∂P =
      ∫ y : ℝ, id y ∂((Measure.pi fun _ : Fin (n - i.val) ↦ μ).map
        (iidMax fun j (x : Fin (n - i.val) → ℝ) ↦ x j)) :=
    hlawL.integral_eq
  have hm_iid : Measurable (iidMax fun j (x : Fin (n - i.val) → ℝ) ↦ x j) :=
    measurable_iidMax fun j ↦ measurable_pi_apply j
  rw [h1, integral_map hm_iid.aemeasurable aestronglyMeasurable_id]
  simp only [id_eq]
  rfl

/-- Finite-$n$ greedy lower bound:
$\sum_{k=0}^{n-1} \mathbb{E}[M_{k+1}] \le \mathbb{E}[\mathcal{M}_n]$. -/
theorem sum_expectedIIDMax_le_expectedAssignmentMax (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (n : ℕ) :
    (∑ k ∈ Finset.range n, expectedIIDMax μ (k + 1)) ≤ expectedAssignmentMax μ n := by
  let P : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ : Fin n × Fin n ↦ μ
  let X : Fin n → Fin n → (Fin n × Fin n → ℝ) → ℝ := fun i j x ↦ x (i, j)
  have hindep : ProbabilityTheory.iIndepFun (Function.uncurry X) P := by
    refine (ProbabilityTheory.iIndepFun_congr fun ⟨r, c⟩ ↦
      Eventually.of_forall fun _ ↦ rfl).mp ?_
    exact ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n × Fin n ↦ μ)
      (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i j, ProbabilityTheory.HasLaw (X i j) μ P :=
    fun i j ↦ (measurePreserving_eval (fun _ : Fin n × Fin n ↦ μ) (i, j)).hasLaw
  have hintL : ∀ i : Fin n, Integrable (fun x ↦ greedyRowMax (fun r c ↦ X r c x) i) P := by
    intro i
    let _ : NeZero (n - i.val) := ⟨Nat.sub_ne_zero_of_lt i.isLt⟩
    have hlawL := hasLaw_greedyRowMax_pi hindep hlaw i
    have hintIID : Integrable (iidMax fun j (z : Fin (n - i.val) → ℝ) ↦ z j)
        (Measure.pi fun _ : Fin (n - i.val) ↦ μ) :=
      integrable_iidMax
        (fun j ↦ (measurePreserving_eval (fun _ : Fin (n - i.val) ↦ μ) j).hasLaw) hint
    have hm_iid : Measurable (iidMax fun j (z : Fin (n - i.val) → ℝ) ↦ z j) :=
      measurable_iidMax fun j ↦ measurable_pi_apply j
    have hintMap : Integrable (id : ℝ → ℝ)
        ((Measure.pi fun _ : Fin (n - i.val) ↦ μ).map
          (iidMax fun j (z : Fin (n - i.val) → ℝ) ↦ z j)) :=
      (integrable_map_measure aestronglyMeasurable_id hm_iid.aemeasurable).mpr hintIID
    exact hlawL.integrable hintMap
  have hsumL_int : Integrable (fun x ↦ ∑ i : Fin n, greedyRowMax (fun r c ↦ X r c x) i) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hintL i
  have hintA : Integrable (assignmentMax X) P := integrable_assignmentMax hlaw hint
  have hmono : ∫ x, (∑ i : Fin n, greedyRowMax (fun r c ↦ X r c x) i) ∂P ≤
      ∫ x, assignmentMax X x ∂P :=
    integral_mono hsumL_int hintA (sum_greedyRowMax_le_assignmentMax X)
  have hsum_eq : (∑ k ∈ Finset.range n, expectedIIDMax μ (k + 1)) =
      ∑ i : Fin n, ∫ x, greedyRowMax (fun r c ↦ X r c x) i ∂P := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ expectedIIDMax μ (k + 1))]
    have hrev : (∑ i : Fin n, expectedIIDMax μ (i.val + 1)) =
        ∑ i : Fin n, expectedIIDMax μ (i.rev.val + 1) :=
      (Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ expectedIIDMax μ (i.val + 1))).symm
    rw [hrev]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_rev : i.rev.val + 1 = n - i.val := by
      rw [Fin.val_rev]
      omega
    let _ : NeZero (n - i.val) := ⟨Nat.sub_ne_zero_of_lt i.isLt⟩
    have hint_eq := integral_greedyRowMax_eq_expectedIIDMax hindep hlaw i
    rw [hint_eq]
    congr 1
  rw [hsum_eq, ← integral_finsetSum Finset.univ fun i _ ↦ hintL i]
  exact hmono.trans_eq (expectedAssignmentMax_def μ n).symm

/-- Repaired finite-$n$ lower bound splitting the sum $\sum_{m=1}^n \mathbb{E}[M_m]$ at
$k = \lfloor \delta n \rfloor$: for $1 \le k \le n$,
$(n - k)\mathbb{E}[M_k] + k \mathbb{E}[M_1] \le \mathbb{E}[\mathcal{M}_n]$. -/
theorem repaired_split_lower_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {n : ℕ} {δ : ℝ}
    (hk1 : 1 ≤ Nat.floor (δ * n)) (hkn : Nat.floor (δ * n) ≤ n) :
    let k := Nat.floor (δ * n)
    ((n - k : ℕ) : ℝ) * @expectedIIDMax μ k ⟨by omega⟩ + (k : ℝ) * expectedIIDMax μ 1 ≤
      expectedAssignmentMax μ n := by
  let k := Nat.floor (δ * n)
  let _ : NeZero k := ⟨by omega⟩
  have hsplit : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k n) := Finset.disjoint_left.mpr fun m h1 h2 ↦
    (Finset.mem_range.mp h1).not_ge (Finset.mem_Ico.mp h2).1
  have hlow : (k : ℝ) * expectedIIDMax μ 1 ≤ ∑ m ∈ Finset.range k, expectedIIDMax μ (m + 1) := by
    calc
      (k : ℝ) * expectedIIDMax μ 1 = ∑ _m ∈ Finset.range k, expectedIIDMax μ 1 := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range k, expectedIIDMax μ (m + 1) :=
        Finset.sum_le_sum fun m _ ↦ expectedIIDMax_mono hint (by omega)
  have hhigh : ((n - k : ℕ) : ℝ) * expectedIIDMax μ k ≤
      ∑ m ∈ Finset.Ico k n, expectedIIDMax μ (m + 1) := by
    calc
      ((n - k : ℕ) : ℝ) * expectedIIDMax μ k = ∑ _m ∈ Finset.Ico k n, expectedIIDMax μ k := by
        simp [Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.Ico k n, expectedIIDMax μ (m + 1) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        exact expectedIIDMax_mono hint (by have := (Finset.mem_Ico.mp hm).1; omega)
  calc
    ((n - k : ℕ) : ℝ) * expectedIIDMax μ k + (k : ℝ) * expectedIIDMax μ 1
        ≤ (∑ m ∈ Finset.Ico k n, expectedIIDMax μ (m + 1)) +
            (∑ m ∈ Finset.range k, expectedIIDMax μ (m + 1)) := add_le_add hhigh hlow
    _ = ∑ m ∈ Finset.range n, expectedIIDMax μ (m + 1) := by
        rw [add_comm, hsplit, Finset.sum_union hdisj]
    _ ≤ expectedAssignmentMax μ n := sum_expectedIIDMax_le_expectedAssignmentMax μ hint n

/-! ### 5. Counterexample to the unbracketed line-384 split display -/

/-- Counterexample to the literal inequality on line 384 of
`main.tex`
($\sum_{i=1}^n \mathbb{E}[M_i] \ge (n - [\delta n]) \mathbb{E}[M_{[\delta n]}] +
\delta n \, \mathbb{E}[M_1]$): for $\mu = \mathrm{Exp}(1)$ shifted by $+10$ (which satisfies
$\mathbb{E}|X| < \infty$, $g(p) \to \infty$ as $p \to 0^+$, and slow variation of $g$ at $0^+$),
at $n = 2$ and $\delta = 99/100$ we have $M_1 + M_2 \le 23 < 32.78$. -/
theorem line384_shiftedExp_counterexample :
    let μ := (ProbabilityTheory.expMeasure 1).map (fun x : ℝ ↦ x + 10)
    let k := Nat.floor ((99 / 100 : ℝ) * 2)
    IsProbabilityMeasure μ ∧ Integrable id μ ∧
      Tendsto (tailQuantile μ) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ) ∧
      (∑ j ∈ Finset.range 2, expectedIIDMax μ (j + 1)) <
        ((2 - k : ℕ) : ℝ) * @expectedIIDMax μ k ⟨(Nat.floor_pos.mpr (by norm_num)).ne'⟩ +
          ((99 / 100 : ℝ) * 2) * expectedIIDMax μ 1 := by
  let shift : ℝ → ℝ := fun x ↦ x + 10
  let μ : Measure ℝ := (ProbabilityTheory.expMeasure 1).map shift
  let k : ℕ := Nat.floor ((99 / 100 : ℝ) * 2)
  have hk_eq : k = 1 := by
    change Nat.floor ((99 / 100 : ℝ) * 2) = 1
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hprob_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hmeas_shift : Measurable shift := measurable_id.add_const 10
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  have hint_exp : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure 1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure one_pos 1
  have hint_shift : Integrable shift (ProbabilityTheory.expMeasure 1) :=
    hint_exp.add (integrable_const 10)
  have hint_μ : Integrable id μ :=
    (integrable_map_measure aestronglyMeasurable_id hmeas_shift.aemeasurable).mpr hint_shift
  have htail_μ : ∀ r : ℝ,
      μ.real (Set.Ici r) = if 10 ≤ r then Real.exp (-(r - 10)) else 1 := by
    intro r
    have hpre : shift ⁻¹' Set.Ici r = Set.Ici (r - 10) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ici, shift]
      constructor <;> intro h <;> linarith
    rw [map_measureReal_apply hmeas_shift measurableSet_Ici, hpre]
    have hns : (ProbabilityTheory.expMeasure 1) {r - 10} = 0 :=
      measure_singleton (r - 10)
    rw [← measureReal_congr (MeasureTheory.Ioi_ae_eq_Ici' hns),
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos (r - 10)]
    by_cases hr : 10 ≤ r
    · rw [ite_eq_left (sub_nonneg.mpr hr), ite_eq_left hr, one_mul]
    · rw [ite_eq_right (not_le.mpr (sub_neg.mpr (not_le.mp hr))), ite_eq_right hr]
  have hquant : ∀ p : ℝ, 0 < p → p < 1 → tailQuantile μ p = 10 - Real.log p := by
    intro p hp0 hp1
    have hset : {r : ℝ | μ.real (Set.Ici r) ≤ p} = Set.Ici (10 - Real.log p) := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, htail_μ r]
      have hlog_neg : Real.log p < 0 := Real.log_neg hp0 hp1
      by_cases hr : 10 ≤ r
      · rw [ite_eq_left hr, ← Real.le_log_iff_exp_le hp0]
        constructor <;> intro h <;> linarith
      · rw [ite_eq_right hr]
        constructor <;> intro h
        · exact absurd h hp1.not_ge
        · linarith
    rw [tailQuantile_def, hset, csInf_Ici]
  have hlim_top : Tendsto (tailQuantile μ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hlog_top : Tendsto (fun p : ℝ ↦ 10 - Real.log p) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have hneg : Tendsto (fun p : ℝ ↦ -Real.log p) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left _ 10 hneg
    refine hlog_top.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    exact (hquant p hp.1 hp.2).symm
  have hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ) := by
    have hsv_inv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ 10 + Real.log x) :=
      (Asymptotics.isSlowlyVarying_const (by norm_num : (0 : ℝ) < 10)).add
        Asymptotics.isSlowlyVarying_log
    have hsv0 : Asymptotics.IsSlowlyVaryingAtZero (fun p : ℝ ↦ 10 - Real.log p) := by
      refine (Asymptotics.isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp hsv_inv).congr ?_
      filter_upwards [self_mem_nhdsWithin] with p _
      rw [Real.log_inv, sub_eq_add_neg]
    refine hsv0.congr ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    exact (hquant p hp.1 hp.2).symm
  have hexp1 : expectedIIDMax μ 1 = 11 := by
    have heq1 : (fun ω : ℝ ↦ iidMax (fun (_ : Fin 1) x ↦ x) ω) = id := by
      funext ω
      simp [iidMax_apply]
    have hid : expectedIIDMax μ 1 = ∫ x : ℝ, id x ∂μ := by
      have hind := integral_iidMax_eq_expectedIIDMax (P := μ)
        (X := fun (_ : Fin 1) (x : ℝ) ↦ x) ProbabilityTheory.iIndepFun.of_subsingleton
        (fun _ ↦ ProbabilityTheory.HasLaw.id)
      rw [← hind, heq1]
    rw [hid, integral_map hmeas_shift.aemeasurable aestronglyMeasurable_id]
    have hmean : ∫ x, x ∂(ProbabilityTheory.expMeasure 1) = 1 := by
      simp
    calc
      ∫ x, shift x ∂(ProbabilityTheory.expMeasure 1)
          = ∫ x, x ∂(ProbabilityTheory.expMeasure 1) +
              ∫ _x, (10 : ℝ) ∂(ProbabilityTheory.expMeasure 1) :=
          integral_add hint_exp (integrable_const 10)
      _ = 1 + 10 := by simp [hmean]
      _ = 11 := by norm_num
  have hexp2 : expectedIIDMax μ 2 ≤ 12 := by
    let P2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.expMeasure 1
    let Y : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ shift (x i)
    have hindepY : ProbabilityTheory.iIndepFun Y P2 :=
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ ProbabilityTheory.expMeasure 1)
        (X := fun _ ↦ shift) fun _ ↦ hmeas_shift.aemeasurable
    have hlaw_shift : ProbabilityTheory.HasLaw shift μ (ProbabilityTheory.expMeasure 1) :=
      ProbabilityTheory.hasLaw_map hmeas_shift.aemeasurable
    have hlawY : ∀ i : Fin 2, ProbabilityTheory.HasLaw (Y i) μ P2 :=
      fun i ↦ hlaw_shift.fun_comp
        (measurePreserving_eval (fun _ : Fin 2 ↦ ProbabilityTheory.expMeasure 1) i).hasLaw
    have hYM : ∫ x, iidMax Y x ∂P2 = expectedIIDMax μ 2 :=
      integral_iidMax_eq_expectedIIDMax hindepY hlawY
    have hintY : Integrable (iidMax Y) P2 := integrable_iidMax hlawY hint_μ
    have hcoord_law : ∀ i : Fin 2, ProbabilityTheory.HasLaw (fun x : Fin 2 → ℝ ↦ x i)
        (ProbabilityTheory.expMeasure 1) P2 :=
      fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ ProbabilityTheory.expMeasure 1) i).hasLaw
    have hint0 : Integrable (fun x : Fin 2 → ℝ ↦ x 0) P2 := (hcoord_law 0).integrable hint_exp
    have hint1 : Integrable (fun x : Fin 2 → ℝ ↦ x 1) P2 := (hcoord_law 1).integrable hint_exp
    have hintRHS : Integrable (fun x : Fin 2 → ℝ ↦ x 0 + x 1 + 10) P2 :=
      (hint0.add hint1).add (integrable_const 10)
    have hae0 : ∀ᵐ x ∂P2, 0 < x 0 :=
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hcoord_law 0)
    have hae1 : ∀ᵐ x ∂P2, 0 < x 1 :=
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hcoord_law 1)
    have hae_le : iidMax Y ≤ᵐ[P2] fun x : Fin 2 → ℝ ↦ x 0 + x 1 + 10 := by
      filter_upwards [hae0, hae1] with x hx0 hx1
      rw [iidMax_apply, Finset.sup'_le_iff]
      intro i _
      fin_cases i
      · dsimp [Y, shift]; linarith
      · dsimp [Y, shift]; linarith
    have hmono : ∫ x, iidMax Y x ∂P2 ≤ ∫ x, (x 0 + x 1 + 10) ∂P2 :=
      integral_mono_ae hintY hintRHS hae_le
    have hmean0 : ∫ x : Fin 2 → ℝ, x 0 ∂P2 = 1 := by
      rw [(hcoord_law 0).integral_eq]
      simp
    have hmean1 : ∫ x : Fin 2 → ℝ, x 1 ∂P2 = 1 := by
      rw [(hcoord_law 1).integral_eq]
      simp
    have hRHS_eq : ∫ x : Fin 2 → ℝ, (x 0 + x 1 + 10) ∂P2 = 12 := by
      have hadd1 : ∫ x : Fin 2 → ℝ, (x 0 + x 1 + 10) ∂P2 =
          (∫ x : Fin 2 → ℝ, (x 0 + x 1) ∂P2) + ∫ _x : Fin 2 → ℝ, (10 : ℝ) ∂P2 :=
        integral_add (hint0.add hint1) (integrable_const 10)
      have hadd2 : ∫ x : Fin 2 → ℝ, (x 0 + x 1) ∂P2 =
          (∫ x : Fin 2 → ℝ, x 0 ∂P2) + ∫ x : Fin 2 → ℝ, x 1 ∂P2 :=
        integral_add hint0 hint1
      rw [hadd1, hadd2, hmean0, hmean1]
      simp only [integral_const, probReal_univ, smul_eq_mul]
      norm_num
    rw [← hYM]
    exact hmono.trans_eq hRHS_eq
  have hineq : (∑ j ∈ Finset.range 2, expectedIIDMax μ (j + 1)) <
      let _ : NeZero k := ⟨(Nat.floor_pos.mpr (by norm_num)).ne'⟩
      ((2 - k : ℕ) : ℝ) * expectedIIDMax μ k + ((99 / 100 : ℝ) * 2) * expectedIIDMax μ 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hsum_le : expectedIIDMax μ (0 + 1) + expectedIIDMax μ (1 + 1) ≤ 11 + 12 :=
      add_le_add (by simpa using hexp1.le) hexp2
    have hk_term :
        (let _ : NeZero k := ⟨(Nat.floor_pos.mpr (by norm_num)).ne'⟩
        ((2 - k : ℕ) : ℝ) * expectedIIDMax μ k) = 11 := by
      let _ : NeZero k := ⟨(Nat.floor_pos.mpr (by norm_num)).ne'⟩
      have hsub : expectedIIDMax μ k = expectedIIDMax μ 1 := by
        have h : ∀ (m : ℕ) [NeZero m], m = 1 → expectedIIDMax μ m = expectedIIDMax μ 1 := by
          rintro _ _ rfl
          rfl
        exact h k hk_eq
      dsimp only
      rw [hsub, hexp1, hk_eq]
      norm_num
    dsimp only
    rw [hk_term, hexp1]
    linarith
  exact ⟨hprob_μ, hint_μ, hlim_top, hsv, hineq⟩

end Papers.arxiv_2201_11390
