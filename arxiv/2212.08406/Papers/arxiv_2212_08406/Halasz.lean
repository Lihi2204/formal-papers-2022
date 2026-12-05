module

/- Source paper attribution (adapted work):
   Adapted from: Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro,
   "Antichain Codes", arXiv:2212.08406v1 (2022-12-16), https://arxiv.org/abs/2212.08406v1.
   Copyright (c) 2022 the authors, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2212_08406.MainTheorem

/-!
# Halász's Theorem and the Sárközy–Szemerédi Theorem via Antichain Codes

Formalization of Section 1 (`lines 124–147`) of Benjamin Gunby, Xiaoyu He, Bhargav Narayanan,
and Sam Spiro, *Antichain Codes* (`arXiv:2212.08406`,
`Temp_Antichains.tex`), deriving Halász's Littlewood--Offord
anticoncentration inequality (`\label{thm:Halazs}`) and the Sárközy--Szemerédi `r = 1`
corollary from the antichain code upper bound
`Papers.«arxiv-2212.08406».antichain_isDistCode_card_bound`:

1. **Bernoulli-cube measure and Littlewood--Offord concentration**:
   defines `Papers.«arxiv-2212.08406».bernoulliCubeMeasure` on `Fin n → ℝ`, computes
   point-concentration probabilities as subset-sum counts divided by `2 ^ n`
   (`Papers.«arxiv-2212.08406».bernoulliCubeMeasure_real_eq_card_div`), defines
   `Papers.«arxiv-2212.08406».littlewoodOffordConcentration`, and proves attainment,
   nonnegativity, upper bound `≤ 1`, sign-flip/absolute-value invariance, and restriction
   monotonicity onto arbitrary coordinate subsets `S : Finset (Fin n)`.
2. **Universality bridge for arbitrary probability spaces**:
   transfers point-concentration probabilities and their supremum from any mutually independent
   family of fair `{0, 1}`-valued Bernoulli random variables on an arbitrary `[MeasurableSpace Ω]`
   to `bernoulliCubeMeasure n` and `littlewoodOffordConcentration` via
   `ProbabilityTheory.iIndepFun.hasLaw_pi`.
3. **Sign-flip invariance and Halász's theorem (`\label{thm:Halazs}`)**:
   makes explicit the tacit `x ≠ y` exclusion (and `a i ≠ 0` at `r = 0`, automatic from `x = {i}`,
   `y = ∅` for `1 ≤ r`), shows that passing from `a` to `fun i ↦ |a i|` preserves both
   `littlewoodOffordConcentration` and the disjoint-subset sum condition, shows every level set
   `{x : Finset (Fin n) | ∑ i ∈ x, |a i| = α}` is an antichain and a distance-`(2r + 1)` code,
   and deduces `Papers.«arxiv-2212.08406».halasz_theorem`,
   `Papers.«arxiv-2212.08406».halasz_theorem_of_one_le`,
   `Papers.«arxiv-2212.08406».halasz_theorem_iIndepFun`, and
   `Papers.«arxiv-2212.08406».halasz_theorem_isBigO`.
4. **Sárközy--Szemerédi theorem (`r = 1`) and non-vacuity witnesses**:
   proves equivalence between the `r = 1` Halász condition and injectivity when `∀ i, 0 < a i`,
   deduces `Papers.«arxiv-2212.08406».sarkozy_szemeredi_theorem` unconditionally for arbitrary
   injective real vectors (possibly with mixed signs or `0`) by restricting to the larger of
   `{i | 0 < a i}` and `{i | a i < 0}`, and gives concrete non-vacuity and sharpness witnesses.

## Main declarations

* `Papers.«arxiv-2212.08406».bernoulliCubeMeasure`,
  `Papers.«arxiv-2212.08406».bernoulliCubeMeasure_def`,
  `Papers.«arxiv-2212.08406».instIsProbabilityMeasure_bernoulliCubeMeasure`,
  `Papers.«arxiv-2212.08406».bernoulliCubeMeasure_real_eq_card_div`.
* `Papers.«arxiv-2212.08406».littlewoodOffordConcentration`,
  `Papers.«arxiv-2212.08406».littlewoodOffordConcentration_def`,
  `Papers.«arxiv-2212.08406».littlewoodOffordConcentration_nonneg`,
  `Papers.«arxiv-2212.08406».littlewoodOffordConcentration_le_one`,
  `Papers.«arxiv-2212.08406».bernoulliCubeMeasure_real_le_littlewoodOffordConcentration`,
  `Papers.«arxiv-2212.08406».exists_eq_littlewoodOffordConcentration`,
  `Papers.«arxiv-2212.08406».littlewoodOffordConcentration_neg`,
  `Papers.«arxiv-2212.08406».littlewoodOffordConcentration_abs`,
  `Papers.«arxiv-2212.08406».littlewoodOffordConcentration_le_restrict`.
* `Papers.«arxiv-2212.08406».iIndepFun_bernoulli_measureReal_eq`,
  `Papers.«arxiv-2212.08406».iSup_iIndepFun_bernoulli_eq`,
  `Papers.«arxiv-2212.08406».iIndepFun_bernoulli_measureReal_le`.
* `Papers.«arxiv-2212.08406».halasz_theorem`,
  `Papers.«arxiv-2212.08406».halasz_theorem_of_one_le`,
  `Papers.«arxiv-2212.08406».halasz_theorem_iIndepFun`,
  `Papers.«arxiv-2212.08406».halasz_theorem_isBigO`.
* `Papers.«arxiv-2212.08406».halasz_condition_one_iff_injective_of_pos`,
  `Papers.«arxiv-2212.08406».sarkozy_szemeredi_theorem`,
  `Papers.«arxiv-2212.08406».sarkozy_szemeredi_theorem_iIndepFun`.
* `Papers.«arxiv-2212.08406».two_pow_halasz_condition`,
  `Papers.«arxiv-2212.08406».littlewoodOffordConcentration_two_pow`,
  `Papers.«arxiv-2212.08406».halasz_two_pow_witness`,
  `Papers.«arxiv-2212.08406».halasz_iIndepFun_witness`,
  `Papers.«arxiv-2212.08406».littlewoodOffordConcentration_zero`,
  `Papers.«arxiv-2212.08406».not_halasz_condition_one_pair`.

## Source correspondence

From `Temp_Antichains.tex` (`arXiv:2212.08406`, Section 1):

* `lines 124–126`: `Papers.«arxiv-2212.08406».bernoulliCubeMeasure`,
  `Papers.«arxiv-2212.08406».littlewoodOffordConcentration`,
  `Papers.«arxiv-2212.08406».iSup_iIndepFun_bernoulli_eq`.
* Theorem 1.2 (`\label{thm:Halazs}`, `lines 131–136`) and its proof (`lines 140–147`):
  `Papers.«arxiv-2212.08406».halasz_theorem`,
  `Papers.«arxiv-2212.08406».halasz_theorem_of_one_le`,
  `Papers.«arxiv-2212.08406».halasz_theorem_iIndepFun`,
  `Papers.«arxiv-2212.08406».halasz_theorem_isBigO`.
* `line 137` (Sárközy--Szemerédi `r = 1` corollary):
  `Papers.«arxiv-2212.08406».halasz_condition_one_iff_injective_of_pos`,
  `Papers.«arxiv-2212.08406».sarkozy_szemeredi_theorem`,
  `Papers.«arxiv-2212.08406».sarkozy_szemeredi_theorem_iIndepFun`.

## Formalization notes

In Section 1 (`Temp_Antichains.tex`, `arXiv:2212.08406`, `line 137`), the remark states without a
positivity assumption that the `r = 1` case of Theorem 1.2 (`\label{thm:Halazs}`) is equivalent
to saying `a i ≠ a j` for `i ≠ j`. Even under the standing assumption `a i ≠ 0` (`line 124`), the
disjoint-sum condition also excludes `a i + a j = 0`, failing for `![1, -1]`
(`Papers.«arxiv-2212.08406».not_halasz_condition_one_pair`). Under `∀ i, 0 < a i` (the
sign-normalized regime inside the proof at `line 141`), the equivalence holds
(`Papers.«arxiv-2212.08406».halasz_condition_one_iff_injective_of_pos`), and Sárközy--Szemerédi's
theorem (`Papers.«arxiv-2212.08406».sarkozy_szemeredi_theorem`) still holds unconditionally for
every injective real vector via majority-sign coordinate restriction.
-/

public section

namespace Papers.arxiv_2212_08406

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma sum_sdiff_add_sum_inter_eq {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (x y : Finset α) (f : α → M) :
    ∑ i ∈ x \ y, f i + ∑ i ∈ x ∩ y, f i = ∑ i ∈ x, f i := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]

/-! ### 1. Bernoulli-cube measure and Littlewood--Offord concentration -/

section Concentration

private noncomputable def fairBernoulli : Measure ℝ :=
  bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩

private lemma fairBernoulli_singleton_one : fairBernoulli {1} = (2⁻¹ : ℝ≥0∞) := by
  rw [fairBernoulli, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1)
    (Set.mem_singleton 1) (by simp)]
  norm_num [ENNReal.coe_nnreal_eq]
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private lemma fairBernoulli_singleton_zero : fairBernoulli {0} = (2⁻¹ : ℝ≥0∞) := by
  rw [fairBernoulli, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton 0)
    (by simp) (Set.mem_singleton 0)]
  norm_num [unitInterval.symm, ENNReal.coe_nnreal_eq]
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- The canonical fair Bernoulli product measure on the discrete hypercube `{0, 1} ^ n ⊆ ℝ ^ n`.
-/
noncomputable def bernoulliCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩

/-- Definitional expansion of `Papers.«arxiv-2212.08406».bernoulliCubeMeasure`. -/
theorem bernoulliCubeMeasure_def (n : ℕ) :
    bernoulliCubeMeasure n =
      Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩ := by
  unfold bernoulliCubeMeasure
  rfl

/-- `Papers.«arxiv-2212.08406».bernoulliCubeMeasure n` is a probability measure. -/
instance instIsProbabilityMeasure_bernoulliCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (bernoulliCubeMeasure n) := by
  unfold bernoulliCubeMeasure
  infer_instance

private def cubeVec {n : ℕ} (x : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ x then 1 else 0

private lemma cubeVec_injective (n : ℕ) : Function.Injective (cubeVec (n := n)) := by
  intro x y hxy
  ext i
  have hi := congrFun hxy i
  dsimp [cubeVec] at hi
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [hx, hy] at hi ⊢

private lemma sum_cubeVec_mul {n : ℕ} (x : Finset (Fin n)) (a : Fin n → ℝ) :
    ∑ i : Fin n, cubeVec x i * a i = ∑ i ∈ x, a i := by
  have hterm : ∀ i : Fin n, cubeVec x i * a i = if i ∈ x then a i else 0 := fun i ↦ by
    by_cases hi : i ∈ x <;> simp [cubeVec, hi]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

private lemma bernoulliCubeMeasure_singleton_cubeVec {n : ℕ} (x : Finset (Fin n)) :
    bernoulliCubeMeasure n {cubeVec x} = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [bernoulliCubeMeasure_def, Measure.pi_singleton]
  have hfac : ∀ i : Fin n,
      bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩ {cubeVec x i} = (2⁻¹ : ℝ≥0∞) := by
    intro i
    by_cases hi : i ∈ x
    · simpa [cubeVec, hi, fairBernoulli] using fairBernoulli_singleton_one
    · simpa [cubeVec, hi, fairBernoulli] using fairBernoulli_singleton_zero
  simp_rw [hfac, Finset.prod_const, Finset.card_fin]

private lemma bernoulliCubeMeasure_cubeSet {n : ℕ} (F : Finset (Finset (Fin n))) :
    bernoulliCubeMeasure n ((F.image cubeVec : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      (#F : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
  classical
  rw [← sum_measure_singleton (s := F.image cubeVec),
    Finset.sum_image (fun x _ y _ h ↦ cubeVec_injective n h)]
  simp_rw [bernoulliCubeMeasure_singleton_cubeVec, Finset.sum_const, nsmul_eq_mul]

private lemma bernoulliCubeMeasure_eq_inter_cube {n : ℕ} (E : Set (Fin n → ℝ)) :
    bernoulliCubeMeasure n E =
      bernoulliCubeMeasure n
        (E ∩ ((Finset.univ.image (cubeVec (n := n)) : Finset (Fin n → ℝ)) :
          Set (Fin n → ℝ))) := by
  let S₀ : Finset (Fin n → ℝ) := Finset.univ.image (cubeVec (n := n))
  have hS₀_one : bernoulliCubeMeasure n (S₀ : Set (Fin n → ℝ)) = 1 := by
    change bernoulliCubeMeasure n
      (((Finset.univ : Finset (Finset (Fin n))).image cubeVec : Finset (Fin n → ℝ)) :
        Set (Fin n → ℝ)) = 1
    rw [bernoulliCubeMeasure_cubeSet, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    push_cast
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hdiff_null : bernoulliCubeMeasure n (E \ (S₀ : Set (Fin n → ℝ))) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) <| by
      rw [measure_compl S₀.measurableSet (measure_ne_top _ _), measure_univ, hS₀_one, tsub_self]
  have hadd :=
    MeasureTheory.measure_inter_add_sdiff E S₀.measurableSet (μ := bernoulliCubeMeasure n)
  rw [hdiff_null, add_zero] at hadd; exact hadd.symm

/-- Exact point-mass probability of a linear form under
`Papers.«arxiv-2212.08406».bernoulliCubeMeasure`:
`(bernoulliCubeMeasure n).real {e | ∑ i, e i * a i = α}` equals the fraction of subsets
`x : Finset (Fin n)` with `∑ i ∈ x, a i = α` divided by `2 ^ n`. -/
theorem bernoulliCubeMeasure_real_eq_card_div {n : ℕ} (a : Fin n → ℝ) (α : ℝ) :
    (bernoulliCubeMeasure n).real {e : Fin n → ℝ | ∑ i, e i * a i = α} =
      (#(Finset.univ.filter fun x : Finset (Fin n) ↦ ∑ i ∈ x, a i = α) : ℝ) / (2 : ℝ) ^ n := by
  classical
  let E : Set (Fin n → ℝ) := {e : Fin n → ℝ | ∑ i, e i * a i = α}
  let F : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun x : Finset (Fin n) ↦ ∑ i ∈ x, a i = α
  have hinter :
      E ∩ ((Finset.univ.image (cubeVec (n := n)) : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) =
        ((F.image cubeVec : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, F, Finset.mem_filter, E]
    constructor
    · rintro ⟨he, ⟨x, rfl⟩⟩; exact ⟨x, by simpa [sum_cubeVec_mul] using he, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨by simpa [sum_cubeVec_mul] using hx, ⟨x, rfl⟩⟩
  rw [measureReal_def, bernoulliCubeMeasure_eq_inter_cube E, hinter,
    bernoulliCubeMeasure_cubeSet, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, div_eq_mul_inv]

/-- The Littlewood--Offord concentration function `ρ(a)` of a real vector `a : Fin n → ℝ`: the
supremum over `α ∈ ℝ` of the probability that `∑ i, ε i * a i = α` under independent fair
`{0, 1}`-valued Bernoulli variables. -/
noncomputable def littlewoodOffordConcentration {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ⨆ α : ℝ, (bernoulliCubeMeasure n).real {e : Fin n → ℝ | ∑ i, e i * a i = α}

/-- Definitional expansion of `Papers.«arxiv-2212.08406».littlewoodOffordConcentration`. -/
theorem littlewoodOffordConcentration_def {n : ℕ} (a : Fin n → ℝ) :
    littlewoodOffordConcentration a =
      ⨆ α : ℝ, (bernoulliCubeMeasure n).real {e : Fin n → ℝ | ∑ i, e i * a i = α} := by
  unfold littlewoodOffordConcentration
  rfl

private lemma bddAbove_bernoulliCubeMeasure_real {n : ℕ} (a : Fin n → ℝ) :
    BddAbove (Set.range fun α : ℝ ↦
      (bernoulliCubeMeasure n).real {e : Fin n → ℝ | ∑ i, e i * a i = α}) :=
  ⟨1, by rintro _ ⟨α, rfl⟩; exact measureReal_le_one⟩

/-- Every single-point concentration probability is bounded above by
`Papers.«arxiv-2212.08406».littlewoodOffordConcentration a`. -/
theorem bernoulliCubeMeasure_real_le_littlewoodOffordConcentration {n : ℕ} (a : Fin n → ℝ)
    (α : ℝ) :
    (bernoulliCubeMeasure n).real {e : Fin n → ℝ | ∑ i, e i * a i = α} ≤
      littlewoodOffordConcentration a := by
  rw [littlewoodOffordConcentration_def]
  exact le_ciSup (bddAbove_bernoulliCubeMeasure_real a) α

/-- The supremum defining `Papers.«arxiv-2212.08406».littlewoodOffordConcentration a` is attained
at some real value `α`. -/
theorem exists_eq_littlewoodOffordConcentration {n : ℕ} (a : Fin n → ℝ) :
    ∃ α : ℝ,
      littlewoodOffordConcentration a =
        (bernoulliCubeMeasure n).real {e : Fin n → ℝ | ∑ i, e i * a i = α} := by
  classical
  let vals : Finset ℝ := (Finset.univ : Finset (Finset (Fin n))).image fun x ↦ ∑ i ∈ x, a i
  have hne : vals.Nonempty := ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, by simp⟩⟩
  obtain ⟨α₀, _, hα₀⟩ := Finset.exists_max_image vals
    (fun α ↦ (bernoulliCubeMeasure n).real {e : Fin n → ℝ | ∑ i, e i * a i = α}) hne
  refine ⟨α₀, le_antisymm ?_ (bernoulliCubeMeasure_real_le_littlewoodOffordConcentration a α₀)⟩
  refine ciSup_le fun α ↦ ?_
  by_cases hmem : α ∈ vals
  · exact hα₀ α hmem
  · have hemp : Finset.univ.filter (fun x : Finset (Fin n) ↦ ∑ i ∈ x, a i = α) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact hmem (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    rw [bernoulliCubeMeasure_real_eq_card_div, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    exact measureReal_nonneg

/-- `Papers.«arxiv-2212.08406».littlewoodOffordConcentration a` is always nonnegative. -/
theorem littlewoodOffordConcentration_nonneg {n : ℕ} (a : Fin n → ℝ) :
    0 ≤ littlewoodOffordConcentration a := by
  obtain ⟨α, hα⟩ := exists_eq_littlewoodOffordConcentration a
  exact hα ▸ measureReal_nonneg

/-- `Papers.«arxiv-2212.08406».littlewoodOffordConcentration a` is at most `1`. -/
theorem littlewoodOffordConcentration_le_one {n : ℕ} (a : Fin n → ℝ) :
    littlewoodOffordConcentration a ≤ 1 := by
  obtain ⟨α, hα⟩ := exists_eq_littlewoodOffordConcentration a
  exact hα ▸ measureReal_le_one

private lemma sum_flip_add_sum_eq_sum_symmDiff {n : ℕ} (S x : Finset (Fin n)) (a : Fin n → ℝ) :
    (∑ i ∈ x, if i ∈ S then -a i else a i) + ∑ i ∈ S, a i = ∑ i ∈ symmDiff x S, a i := by
  have h (T : Finset (Fin n)) (g : Fin n → ℝ) :
      ∑ i ∈ T, g i = ∑ i : Fin n, if i ∈ T then g i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h x _, h S a, h (symmDiff x S) a, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : i ∈ x <;> by_cases hs : i ∈ S <;> simp [Finset.mem_symmDiff, hx, hs]

private lemma symmDiff_cancel_right_local {α : Type*} [DecidableEq α] (x S : Finset α) :
    symmDiff (symmDiff x S) S = x := by
  ext i; simp only [Finset.mem_symmDiff]; tauto

private lemma littlewoodOffordConcentration_flip {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℝ) :
    littlewoodOffordConcentration (fun i ↦ if i ∈ S then -a i else a i) =
      littlewoodOffordConcentration a := by
  classical
  let b : Fin n → ℝ := fun i ↦ if i ∈ S then -a i else a i
  have hcard_shift : ∀ α : ℝ,
      #(Finset.univ.filter fun x : Finset (Fin n) ↦ ∑ i ∈ x, b i = α) =
        #(Finset.univ.filter fun y : Finset (Fin n) ↦ ∑ i ∈ y, a i = α + ∑ i ∈ S, a i) := by
    intro α
    refine Finset.card_bij (fun x _ ↦ symmDiff x S) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← sum_flip_add_sum_eq_sum_symmDiff, (Finset.mem_filter.mp hx).2]
    · intro x₁ _ x₂ _ heq
      have h := congrArg (fun z ↦ symmDiff z S) heq
      simpa only [symmDiff_cancel_right_local] using h
    · intro y hy
      refine ⟨symmDiff y S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        symmDiff_cancel_right_local y S⟩
      have hsum := sum_flip_add_sum_eq_sum_symmDiff S (symmDiff y S) a
      rw [symmDiff_cancel_right_local, (Finset.mem_filter.mp hy).2] at hsum
      linarith
  have hmeas_eq (α : ℝ) :
      (bernoulliCubeMeasure n).real {e : Fin n → ℝ | ∑ i, e i * b i = α} =
        (bernoulliCubeMeasure n).real {e : Fin n → ℝ | ∑ i, e i * a i = α + ∑ i ∈ S, a i} := by
    rw [bernoulliCubeMeasure_real_eq_card_div, bernoulliCubeMeasure_real_eq_card_div, hcard_shift]
  refine le_antisymm (ciSup_le fun α ↦ ?_) (ciSup_le fun β ↦ ?_)
  · rw [hmeas_eq α]; exact bernoulliCubeMeasure_real_le_littlewoodOffordConcentration a _
  · have hle := bernoulliCubeMeasure_real_le_littlewoodOffordConcentration b (β - ∑ i ∈ S, a i)
    have heq := hmeas_eq (β - ∑ i ∈ S, a i)
    rw [sub_add_cancel] at heq; exact heq ▸ hle

/-- Negating the coefficient vector preserves
`Papers.«arxiv-2212.08406».littlewoodOffordConcentration`. -/
@[simp]
theorem littlewoodOffordConcentration_neg {n : ℕ} (a : Fin n → ℝ) :
    littlewoodOffordConcentration (-a) = littlewoodOffordConcentration a := by
  have hfun : (-a) = fun i : Fin n ↦ if i ∈ (Finset.univ : Finset (Fin n)) then -a i else a i := by
    ext i; simp
  rw [hfun]
  exact littlewoodOffordConcentration_flip Finset.univ a

/-- Taking entrywise absolute values preserves
`Papers.«arxiv-2212.08406».littlewoodOffordConcentration`. -/
theorem littlewoodOffordConcentration_abs {n : ℕ} (a : Fin n → ℝ) :
    littlewoodOffordConcentration (fun i ↦ |a i|) = littlewoodOffordConcentration a := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ a i < 0
  have hfun : (fun i : Fin n ↦ |a i|) = fun i : Fin n ↦ if i ∈ S then -a i else a i := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi
    · exact abs_of_neg hi
    · exact abs_of_nonneg (not_lt.mp hi)
  rw [hfun]
  exact littlewoodOffordConcentration_flip S a

/-- Restriction monotonicity: restricting `a : Fin n → ℝ` to any coordinate subset
`S : Finset (Fin n)` does not decrease
`Papers.«arxiv-2212.08406».littlewoodOffordConcentration`. -/
theorem littlewoodOffordConcentration_le_restrict {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℝ) :
    littlewoodOffordConcentration a ≤
      littlewoodOffordConcentration (fun j : Fin #S ↦ a (S.equivFin.symm j).1) := by
  classical
  let b : Fin #S → ℝ := fun j ↦ a (S.equivFin.symm j).1
  let φ : Finset (Fin n) → Finset (Fin #S) := fun x ↦
    Finset.univ.filter fun j : Fin #S ↦ (S.equivFin.symm j).1 ∈ x
  have hsum_φ : ∀ x : Finset (Fin n), ∑ j ∈ φ x, b j = ∑ i ∈ x ∩ S, a i := by
    intro x
    have h1 : ∑ j ∈ φ x, b j = ∑ s : S, if s.1 ∈ x then a s.1 else 0 := by
      rw [Finset.sum_filter]
      exact Finset.sum_equiv S.equivFin.symm (by simp) fun j _ ↦ by simp [b]
    rw [h1, Finset.sum_coe_sort S (fun i ↦ if i ∈ x then a i else 0), ← Finset.sum_filter]
    congr 1; ext i; simp [Finset.mem_inter, and_comm]
  refine ciSup_le fun α ↦ ?_
  rw [bernoulliCubeMeasure_real_eq_card_div]
  let F₀ : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun x : Finset (Fin n) ↦ ∑ i ∈ x, a i = α
  have hmaps : ∀ x ∈ F₀, x \ S ∈ (Sᶜ : Finset (Fin n)).powerset := fun _ _ ↦
    Finset.mem_powerset.mpr fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  have heach : ∀ z ∈ (Sᶜ : Finset (Fin n)).powerset,
      (#{x ∈ F₀ | x \ S = z} : ℝ) ≤ (2 : ℝ) ^ #S * littlewoodOffordConcentration b := by
    intro z _
    let G : Finset (Finset (Fin #S)) :=
      Finset.univ.filter fun y : Finset (Fin #S) ↦ ∑ j ∈ y, b j = α - ∑ i ∈ z, a i
    have hcard_le : #{x ∈ F₀ | x \ S = z} ≤ #G := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        have hxF := hx.1
        dsimp only [F₀] at hxF; rw [Finset.mem_filter] at hxF
        dsimp only [G]; rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hpart := sum_sdiff_add_sum_inter_eq x S a
        rw [hxF.2, hx.2] at hpart
        rw [hsum_φ]; linarith
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
        have hsdiff : x₁ \ S = x₂ \ S := hx₁.2.trans hx₂.2.symm
        ext i
        by_cases hiS : i ∈ S
        · have hmem (w : Finset (Fin n)) : S.equivFin ⟨i, hiS⟩ ∈ φ w ↔ i ∈ w := by simp [φ]
          rw [← hmem x₁, heq, hmem x₂]
        · simp only [Finset.ext_iff, Finset.mem_sdiff] at hsdiff
          exact ⟨fun h ↦ (hsdiff i).1 ⟨h, hiS⟩ |>.1, fun h ↦ (hsdiff i).2 ⟨h, hiS⟩ |>.1⟩
    have hconc := bernoulliCubeMeasure_real_le_littlewoodOffordConcentration b (α - ∑ i ∈ z, a i)
    rw [bernoulliCubeMeasure_real_eq_card_div] at hconc
    change (#G : ℝ) / (2 : ℝ) ^ #S ≤ littlewoodOffordConcentration b at hconc
    have h2S : (0 : ℝ) < (2 : ℝ) ^ #S := by positivity
    exact (Nat.cast_le.mpr hcard_le).trans (by linarith [(div_le_iff₀ h2S).mp hconc])
  have hsum_nat : (#F₀ : ℝ) = ∑ z ∈ (Sᶜ : Finset (Fin n)).powerset,
      (#{x ∈ F₀ | x \ S = z} : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
  have hpow_card :
      (#((Sᶜ : Finset (Fin n)).powerset) : ℝ) * (2 : ℝ) ^ #S = (2 : ℝ) ^ n := by
    rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin]; push_cast
    rw [← pow_add, Nat.sub_add_cancel (by simpa [Fintype.card_fin] using S.card_le_univ)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  calc (#F₀ : ℝ) ≤ ∑ _z ∈ (Sᶜ : Finset (Fin n)).powerset,
        (2 : ℝ) ^ #S * littlewoodOffordConcentration b :=
      hsum_nat ▸ Finset.sum_le_sum fun z hz ↦ heach z hz
    _ = ((#((Sᶜ : Finset (Fin n)).powerset) : ℝ) * (2 : ℝ) ^ #S) *
          littlewoodOffordConcentration b := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = littlewoodOffordConcentration b * (2 : ℝ) ^ n := by rw [hpow_card, mul_comm]

end Concentration

/-! ### 2. Universality bridge for arbitrary probability spaces -/

section Universality

/-- Point-concentration probability for any independent family of fair `{0, 1}`-valued Bernoulli
random variables equals the canonical `Papers.«arxiv-2212.08406».bernoulliCubeMeasure`
probability. -/
theorem iIndepFun_bernoulli_measureReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (a : Fin n → ℝ) {ε : Fin n → Ω → ℝ}
    (hε : ∀ i, HasLaw (ε i) (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩) P)
    (hind : iIndepFun ε P) (α : ℝ) :
    P.real {ω | ∑ i, ε i ω * a i = α} =
      (bernoulliCubeMeasure n).real {e : Fin n → ℝ | ∑ i, e i * a i = α} := by
  have hlaw : HasLaw (fun ω i ↦ ε i ω) (bernoulliCubeMeasure n) P := by
    rw [bernoulliCubeMeasure_def]
    exact hind.hasLaw_pi hε
  have hm_sum : Measurable (fun e : Fin n → ℝ ↦ ∑ i, e i * a i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).mul measurable_const
  exact hlaw.measureReal_eq (hm_sum (measurableSet_singleton α))

/-- The supremum point-concentration probability for any independent family of fair
`{0, 1}`-valued Bernoulli random variables equals
`Papers.«arxiv-2212.08406».littlewoodOffordConcentration a`. -/
theorem iSup_iIndepFun_bernoulli_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (a : Fin n → ℝ) {ε : Fin n → Ω → ℝ}
    (hε : ∀ i, HasLaw (ε i) (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩) P)
    (hind : iIndepFun ε P) :
    (⨆ α : ℝ, P.real {ω | ∑ i, ε i ω * a i = α}) = littlewoodOffordConcentration a := by
  rw [littlewoodOffordConcentration_def]
  congr 1; ext α
  exact iIndepFun_bernoulli_measureReal_eq a hε hind α

/-- Any single-point concentration probability for independent fair Bernoulli random variables is
bounded above by `Papers.«arxiv-2212.08406».littlewoodOffordConcentration a`. -/
theorem iIndepFun_bernoulli_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (a : Fin n → ℝ) {ε : Fin n → Ω → ℝ}
    (hε : ∀ i, HasLaw (ε i) (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩) P)
    (hind : iIndepFun ε P) (α : ℝ) :
    P.real {ω | ∑ i, ε i ω * a i = α} ≤ littlewoodOffordConcentration a := by
  rw [iIndepFun_bernoulli_measureReal_eq a hε hind α]
  exact bernoulliCubeMeasure_real_le_littlewoodOffordConcentration a α

end Universality

/-! ### 3. Sign-flip invariance and Halász's theorem -/

section Halasz

private lemma halasz_condition_flip {n r : ℕ} (S : Finset (Fin n)) {a : Fin n → ℝ}
    (h : ∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 * r →
      ∑ i ∈ x, a i ≠ ∑ j ∈ y, a j) :
    ∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 * r →
      ∑ i ∈ x, (if i ∈ S then -a i else a i) ≠
        ∑ j ∈ y, (if j ∈ S then -a j else a j) := by
  classical
  let b : Fin n → ℝ := fun i ↦ if i ∈ S then -a i else a i
  intro x y hdisj hne hcard heq
  let x' : Finset (Fin n) := (x \ S) ∪ (y ∩ S)
  let y' : Finset (Fin n) := (y \ S) ∪ (x ∩ S)
  have hdisj' : Disjoint x' y' := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [x', y', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hi1 hi2
    rcases hi1 with ⟨hix, hiS⟩ | ⟨hiy, hiS⟩ <;> rcases hi2 with ⟨hiy', hiS'⟩ | ⟨hix', hiS'⟩
    · exact Finset.disjoint_left.mp hdisj hix hiy'
    · exact hiS hiS'
    · exact hiS' hiS
    · exact Finset.disjoint_left.mp hdisj hix' hiy
  have hne' : x' ≠ y' := by
    intro hxy
    apply hne; ext i
    have him : i ∈ x' ↔ i ∈ y' := by rw [hxy]
    simp only [x', y', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at him
    by_cases hiS : i ∈ S
    · simp only [hiS, not_true_eq_false, and_false, and_true, false_or] at him; exact him.symm
    · simp only [hiS, not_false_eq_true, and_true, and_false, or_false] at him; exact him
  have hdisj_sdiff_inter : ∀ u v : Finset (Fin n), Disjoint (u \ S) (v ∩ S) := fun _ _ ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hcard' : #x' + #y' ≤ 2 * r := by
    rw [Finset.card_union_of_disjoint (hdisj_sdiff_inter x y),
      Finset.card_union_of_disjoint (hdisj_sdiff_inter y x)]
    have hcx := Finset.card_sdiff_add_card_inter x S
    have hcy := Finset.card_sdiff_add_card_inter y S
    omega
  have hsum_b (z : Finset (Fin n)) : ∑ i ∈ z, b i = ∑ i ∈ z \ S, a i - ∑ i ∈ z ∩ S, a i := by
    have hsplit := (sum_sdiff_add_sum_inter_eq z S b).symm
    have hi : ∑ i ∈ z ∩ S, b i = -∑ i ∈ z ∩ S, a i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [b, (Finset.mem_inter.mp hi).2]
    have hd : ∑ i ∈ z \ S, b i = ∑ i ∈ z \ S, a i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [b, (Finset.mem_sdiff.mp hi).2]
    rw [hi, hd] at hsplit; linarith
  have heq' : ∑ i ∈ x', a i = ∑ j ∈ y', a j := by
    rw [Finset.sum_union (hdisj_sdiff_inter x y), Finset.sum_union (hdisj_sdiff_inter y x)]
    have hx_b := hsum_b x; have hy_b := hsum_b y
    dsimp [b] at hx_b hy_b; linarith
  exact h x' y' hdisj' hne' hcard' heq'

private lemma levelSet_isAntichain_of_pos {n : ℕ} {b : Fin n → ℝ} (hpos : ∀ i, 0 < b i) (α : ℝ) :
    IsAntichain (· ⊆ ·)
      ((Finset.univ.filter fun x : Finset (Fin n) ↦ ∑ i ∈ x, b i = α : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) := by
  intro x hx y hy hne hsub
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  have hsdiff : (y \ x).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h ↦ hne (Finset.Subset.antisymm hsub h)
  have hsum_add : ∑ i ∈ x, b i + ∑ i ∈ y \ x, b i = ∑ i ∈ y, b i := by
    rw [add_comm]
    exact Finset.sum_sdiff hsub
  have hdiff_pos : 0 < ∑ i ∈ y \ x, b i := Finset.sum_pos (fun i _ ↦ hpos i) hsdiff
  linarith [hx.2, hy.2]

private lemma levelSet_isDistCode_of_halasz {n r : ℕ} {b : Fin n → ℝ}
    (h : ∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 * r →
      ∑ i ∈ x, b i ≠ ∑ j ∈ y, b j) (α : ℝ) :
    IsDistCode (2 * r + 1)
      (Finset.univ.filter fun x : Finset (Fin n) ↦ ∑ i ∈ x, b i = α) := by
  rw [isDistCode_iff]
  intro x hx y hy hne
  rw [Finset.mem_filter] at hx hy
  by_contra hlt
  have hcard : #(x \ y) + #(y \ x) ≤ 2 * r := by
    have hsym : #(symmDiff x y) = #(x \ y) + #(y \ x) := by
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    omega
  have hdiff_ne : x \ y ≠ y \ x := by
    intro heq
    have hxy_empty : x \ y = ∅ := by
      have hdisj : Disjoint (x \ y) (x \ y) := by
        simpa [heq] using (disjoint_sdiff_sdiff (x := x) (y := y))
      exact disjoint_self.mp hdisj
    have hyx_empty : y \ x = ∅ := heq.symm.trans hxy_empty
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hxy_empty)
      (Finset.sdiff_eq_empty_iff_subset.mp hyx_empty))
  have hsum_diff : ∑ i ∈ x \ y, b i = ∑ j ∈ y \ x, b j := by
    have hx_split := sum_sdiff_add_sum_inter_eq x y b
    have hy_split := sum_sdiff_add_sum_inter_eq y x b
    rw [Finset.inter_comm y x] at hy_split
    linarith [hx.2, hy.2]
  exact h (x \ y) (y \ x) disjoint_sdiff_sdiff hdiff_ne hcard hsum_diff

/-- Halász's theorem: if a nonzero vector `a : Fin n → ℝ` (`n ≥ 1`) satisfies `∑ i ∈ x, a i ≠
∑ j ∈ y, a j` for all distinct disjoint subsets `x, y` with `#x + #y ≤ 2 * r`, then
`Papers.«arxiv-2212.08406».littlewoodOffordConcentration a ≤ C * n ^ (-(r + 1 / 2))` for a
constant `C > 0` depending only on `r`. -/
theorem halasz_theorem (r : ℕ) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ a : Fin n → ℝ, (∀ i, a i ≠ 0) →
      (∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 * r →
        ∑ i ∈ x, a i ≠ ∑ j ∈ y, a j) →
      littlewoodOffordConcentration a ≤ C * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by
  classical
  obtain ⟨C, hC, hbound⟩ := antichain_isDistCode_card_bound r
  refine ⟨C, hC, fun {n} hn a hne hhal ↦ ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ a i < 0
  let b : Fin n → ℝ := fun i ↦ |a i|
  have hb_eq : b = fun i ↦ if i ∈ S then -a i else a i := by
    ext i; simp only [b, S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi <;> [exact abs_of_neg hi; exact abs_of_nonneg (not_lt.mp hi)]
  have hb_pos : ∀ i, 0 < b i := fun i ↦ abs_pos.mpr (hne i)
  have hb_hal : ∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 * r →
      ∑ i ∈ x, b i ≠ ∑ j ∈ y, b j := hb_eq ▸ halasz_condition_flip S hhal
  rw [← littlewoodOffordConcentration_abs a]
  refine ciSup_le fun α ↦ ?_
  rw [bernoulliCubeMeasure_real_eq_card_div]
  let A : Finset (Finset (Fin n)) := Finset.univ.filter fun x : Finset (Fin n) ↦ ∑ i ∈ x, b i = α
  have hA := hbound hn A (levelSet_isAntichain_of_pos hb_pos α)
    (levelSet_isDistCode_of_halasz hb_hal α)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  linarith [hA]

/-- When `1 ≤ r` and `1 ≤ n`, Halász's theorem holds without an explicit nonvanishing hypothesis
on `a`, since taking `x = {i}` and `y = ∅` already implies `a i ≠ 0`. -/
theorem halasz_theorem_of_one_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ a : Fin n → ℝ,
      (∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 * r →
        ∑ i ∈ x, a i ≠ ∑ j ∈ y, a j) →
      littlewoodOffordConcentration a ≤ C * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by
  obtain ⟨C, hC, hbound⟩ := halasz_theorem r
  refine ⟨C, hC, fun {n} hn a hhal ↦ hbound hn a (fun i ↦ ?_) hhal⟩
  have hsing := hhal {i} ∅ (Finset.disjoint_empty_right _)
    (Finset.singleton_ne_empty i) (by simp; omega)
  simpa using hsing

/-- Halász's theorem formulated for any family of mutually independent fair `{0, 1}`-valued
Bernoulli random variables on an arbitrary measurable space, for `1 ≤ n` and any nonzero vector
`a : Fin n → ℝ` satisfying the Halász disjoint-sum condition of order `r`. -/
theorem halasz_theorem_iIndepFun (r : ℕ) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ},
      1 ≤ n → ∀ a : Fin n → ℝ, (∀ i, a i ≠ 0) →
        (∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 * r →
          ∑ i ∈ x, a i ≠ ∑ j ∈ y, a j) →
        ∀ {ε : Fin n → Ω → ℝ},
          (∀ i, HasLaw (ε i) (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩) P) →
          iIndepFun ε P →
          (⨆ α : ℝ, P.real {ω | ∑ i, ε i ω * a i = α}) ≤ C * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by
  obtain ⟨C, hC, hbound⟩ := halasz_theorem r
  refine ⟨C, hC, fun {Ω} _ {P} {n} hn a hne hhal {ε} hε hind ↦ ?_⟩
  rw [iSup_iIndepFun_bernoulli_eq a hε hind]
  exact hbound hn a hne hhal

end Halasz

/-! ### 4. Sárközy--Szemerédi (`r = 1`), asymptotic `IsBigO`, and non-vacuity witnesses -/

section SarkozySzemerediAndWitnesses

/-- When all entries of `a : Fin n → ℝ` are strictly positive, the `r = 1` Halász disjoint-sum
condition is equivalent to injectivity of `a`. -/
theorem halasz_condition_one_iff_injective_of_pos {n : ℕ} {a : Fin n → ℝ}
    (hpos : ∀ i, 0 < a i) :
    (∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 →
      ∑ i ∈ x, a i ≠ ∑ j ∈ y, a j) ↔
      Function.Injective a := by
  constructor
  · intro hhal i j hij
    by_contra hne
    have hsum := hhal {i} {j} (Finset.disjoint_singleton.mpr hne)
      (Finset.singleton_injective.ne hne) (by simp)
    simp [hij] at hsum
  · intro hinj x y hdisj hne hcard heq
    rcases y.eq_empty_or_nonempty with rfl | hy
    · have hpos_sum : 0 < ∑ i ∈ x, a i :=
        Finset.sum_pos (fun i _ ↦ hpos i) (Finset.nonempty_iff_ne_empty.mpr hne)
      simp at heq; linarith
    · rcases x.eq_empty_or_nonempty with rfl | hx
      · have hpos_sum : 0 < ∑ j ∈ y, a j := Finset.sum_pos (fun j _ ↦ hpos j) hy
        simp at heq; linarith
      · have hx1 : 1 ≤ #x := Finset.card_pos.mpr hx
        have hy1 : 1 ≤ #y := Finset.card_pos.mpr hy
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : #x = 1)
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : #y = 1)
        simp only [Finset.sum_singleton] at heq
        exact Finset.disjoint_singleton.mp hdisj (hinj heq)

private lemma restrict_rpow_neg_three_halves_le {n m : ℕ} (hn : 2 ≤ n) (hm : n - 1 ≤ 2 * m) :
    (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 8 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hm_pos_nat : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_real : (n : ℝ) / 4 ≤ (m : ℝ) := by
    have h2m : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * m + 1)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h4_rpow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hdiv_eq : ((n : ℝ) / 4) ^ (-(3 / 2 : ℝ)) = 8 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hn_pos.le (by norm_num), h4_rpow,
      inv_div, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, mul_comm]
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) hm_real (by norm_num)).trans_eq hdiv_eq

/-- Sárközy--Szemerédi theorem: for any `n ≥ 1` and any injective vector `a : Fin n → ℝ` (with
arbitrary signs, possibly including `0`),
`Papers.«arxiv-2212.08406».littlewoodOffordConcentration a ≤ C * n ^ (-(3 / 2))` for an absolute
constant `C > 0`. -/
theorem sarkozy_szemeredi_theorem :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ a : Fin n → ℝ, Function.Injective a →
      littlewoodOffordConcentration a ≤ C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  classical
  obtain ⟨C₁, hC₁, hHal⟩ := halasz_theorem 1
  refine ⟨max (8 * C₁) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {n} hn a hinj ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    calc
      littlewoodOffordConcentration a ≤ 1 := littlewoodOffordConcentration_le_one a
      _ ≤ max (8 * C₁) 1 := le_max_right _ _
      _ = max (8 * C₁) 1 * ((1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
  · have hn2 : 2 ≤ n := by omega
    let Spos : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < a i
    let Sneg : Finset (Fin n) := Finset.univ.filter fun i ↦ a i < 0
    let Szero : Finset (Fin n) := Finset.univ.filter fun i ↦ a i = 0
    have hSzero_card : #Szero ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦
      hinj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    have huniv_sub : (Finset.univ : Finset (Fin n)) ⊆ Spos ∪ Sneg ∪ Szero := fun i _ ↦ by
      rcases lt_trichotomy (a i) 0 with hi | hi | hi <;>
        simp [Spos, Sneg, Szero, hi]
    have hcard_split : n - 1 ≤ #Spos + #Sneg := by
      have hle := Finset.card_le_card huniv_sub
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have hu1 := Finset.card_union_le (Spos ∪ Sneg) Szero
      have hu2 := Finset.card_union_le Spos Sneg
      omega
    have apply_pos_side (S : Finset (Fin n)) (b : Fin #S → ℝ) (hS_card : n - 1 ≤ 2 * #S)
        (hconc : littlewoodOffordConcentration a ≤ littlewoodOffordConcentration b)
        (hb_pos : ∀ j, 0 < b j) (hb_inj : Function.Injective b) :
        littlewoodOffordConcentration a ≤ max (8 * C₁) 1 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hb_hal := (halasz_condition_one_iff_injective_of_pos hb_pos).mpr hb_inj
      have hb_bound : littlewoodOffordConcentration b ≤ C₁ * (#S : ℝ) ^ (-(3 / 2 : ℝ)) := by
        convert hHal (by omega : 1 ≤ #S) b (fun j ↦ (hb_pos j).ne') hb_hal using 2; norm_num
      have hrpow_le := restrict_rpow_neg_three_halves_le hn2 hS_card
      calc littlewoodOffordConcentration a ≤ littlewoodOffordConcentration b := hconc
        _ ≤ C₁ * (#S : ℝ) ^ (-(3 / 2 : ℝ)) := hb_bound
        _ ≤ (8 * C₁) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
              nlinarith [mul_le_mul_of_nonneg_left hrpow_le hC₁.le]
        _ ≤ max (8 * C₁) 1 * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    by_cases hcmp : #Sneg ≤ #Spos
    · refine apply_pos_side Spos _ (by omega) (littlewoodOffordConcentration_le_restrict Spos a)
        (fun j ↦ (Finset.mem_filter.mp (Spos.equivFin.symm j).2).2)
        (hinj.comp (Subtype.val_injective.comp Spos.equivFin.symm.injective))
    · let b₀ : Fin #Sneg → ℝ := fun j ↦ a (Sneg.equivFin.symm j).1
      refine apply_pos_side Sneg (-b₀) (by omega)
        ((littlewoodOffordConcentration_le_restrict Sneg a).trans_eq
          (littlewoodOffordConcentration_neg b₀).symm)
        (fun j ↦ neg_pos.mpr (Finset.mem_filter.mp (Sneg.equivFin.symm j).2).2)
        (neg_injective.comp (hinj.comp (Subtype.val_injective.comp Sneg.equivFin.symm.injective)))

/-- Sárközy--Szemerédi theorem for any mutually independent family of fair `{0, 1}`-valued
Bernoulli random variables on an arbitrary measurable space, for any `1 ≤ n` and any injective
vector `a : Fin n → ℝ`. -/
theorem sarkozy_szemeredi_theorem_iIndepFun :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ},
      1 ≤ n → ∀ a : Fin n → ℝ, Function.Injective a → ∀ {ε : Fin n → Ω → ℝ},
        (∀ i, HasLaw (ε i) (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩) P) →
        iIndepFun ε P →
        (⨆ α : ℝ, P.real {ω | ∑ i, ε i ω * a i = α}) ≤ C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hss⟩ := sarkozy_szemeredi_theorem
  refine ⟨C, hC, fun {Ω} _ {P} {n} hn a hinj {ε} hε hind ↦ ?_⟩
  rw [iSup_iIndepFun_bernoulli_eq a hε hind]
  exact hss hn a hinj

private lemma geom_sum_two_add_one (m : ℕ) : ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma sum_two_pow_lt_of_mem_sdiff {n : ℕ} {u v : Finset (Fin n)} {m : Fin n}
    (hum : m ∈ u \ v) (hlt : ∀ j ∈ v \ u, (j : ℕ) < (m : ℕ)) :
    ∑ j ∈ v \ u, 2 ^ (j : ℕ) < ∑ i ∈ u \ v, 2 ^ (i : ℕ) := by
  have hsub_range : (v \ u).image Fin.val ⊆ Finset.range (m : ℕ) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (hlt j hj)
  have hsum_v_le : ∑ j ∈ v \ u, 2 ^ (j : ℕ) ≤ ∑ k ∈ Finset.range (m : ℕ), 2 ^ k := by
    rw [← Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)]
    exact Finset.sum_le_sum_of_subset hsub_range
  have hgeom := geom_sum_two_add_one (m : ℕ)
  have hsum_u_ge : 2 ^ (m : ℕ) ≤ ∑ i ∈ u \ v, 2 ^ (i : ℕ) :=
    Finset.single_le_sum (f := fun i : Fin n ↦ 2 ^ (i : ℕ)) (fun _ _ ↦ Nat.zero_le _) hum
  omega

private lemma sum_two_pow_nat_injective {n : ℕ} :
    Function.Injective (fun x : Finset (Fin n) ↦ ∑ i ∈ x, 2 ^ (i : ℕ)) := by
  intro x y heq
  by_contra hne
  have hsd : (symmDiff x y).Nonempty := Finset.nonempty_iff_ne_empty.mpr
    fun h0 ↦ hne (symmDiff_eq_bot.mp h0)
  let m : Fin n := (symmDiff x y).max' hsd
  have hdiff_eq : ∑ i ∈ x \ y, 2 ^ (i : ℕ) = ∑ j ∈ y \ x, 2 ^ (j : ℕ) := by
    dsimp only at heq
    have hx := sum_sdiff_add_sum_inter_eq x y (fun i : Fin n ↦ 2 ^ (i : ℕ))
    have hy := sum_sdiff_add_sum_inter_eq y x (fun i : Fin n ↦ 2 ^ (i : ℕ))
    rw [Finset.inter_comm y x] at hy; omega
  have hlt_side (u v : Finset (Fin n)) (hum : m ∈ u \ v)
      (hsub : ∀ j ∈ v \ u, j ∈ symmDiff x y) :
      ∑ j ∈ v \ u, 2 ^ (j : ℕ) < ∑ i ∈ u \ v, 2 ^ (i : ℕ) :=
    sum_two_pow_lt_of_mem_sdiff hum fun j hj ↦ lt_of_le_of_ne (Finset.le_max' _ j (hsub j hj))
      (Fin.val_ne_of_ne fun h ↦ (Finset.mem_sdiff.mp hum).2 (h ▸ (Finset.mem_sdiff.mp hj).1))
  rcases Finset.mem_symmDiff.mp (Finset.max'_mem _ hsd) with ⟨hmx, hmy⟩ | ⟨hmy, hmx⟩
  · have hlt := hlt_side x y (Finset.mem_sdiff.mpr ⟨hmx, hmy⟩) fun j hj ↦
      Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hj))
    omega
  · have hlt := hlt_side y x (Finset.mem_sdiff.mpr ⟨hmy, hmx⟩) fun j hj ↦
      Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hj))
    omega

private lemma sum_two_pow_real_injective {n : ℕ} :
    Function.Injective (fun x : Finset (Fin n) ↦ ∑ i ∈ x, (2 : ℝ) ^ (i : ℕ)) := by
  intro x y hxy
  have hnat : ∑ i ∈ x, 2 ^ (i : ℕ) = ∑ j ∈ y, 2 ^ (j : ℕ) := by
    exact_mod_cast (by simpa using hxy :
      ((∑ i ∈ x, 2 ^ (i : ℕ) : ℕ) : ℝ) = ((∑ j ∈ y, 2 ^ (j : ℕ) : ℕ) : ℝ))
  exact sum_two_pow_nat_injective hnat

/-- The geometric progression `fun i : Fin n ↦ (2 : ℝ) ^ (i : ℕ)` satisfies nonvanishing and the
Halász disjoint-sum hypothesis for all `n, r : ℕ`. -/
theorem two_pow_halasz_condition (n r : ℕ) :
    (∀ i : Fin n, (2 : ℝ) ^ (i : ℕ) ≠ 0) ∧
      ∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 * r →
        ∑ i ∈ x, (2 : ℝ) ^ (i : ℕ) ≠ ∑ j ∈ y, (2 : ℝ) ^ (j : ℕ) :=
  ⟨fun i ↦ by positivity, fun _ _ _ hne _ heq ↦ hne (sum_two_pow_real_injective heq)⟩

/-- The geometric progression `fun i : Fin n ↦ (2 : ℝ) ^ (i : ℕ)` has exact Littlewood--Offord
concentration `1 / (2 : ℝ) ^ n`. -/
theorem littlewoodOffordConcentration_two_pow (n : ℕ) :
    littlewoodOffordConcentration (fun i : Fin n ↦ (2 : ℝ) ^ (i : ℕ)) = 1 / (2 : ℝ) ^ n := by
  let a : Fin n → ℝ := fun i ↦ (2 : ℝ) ^ (i : ℕ)
  refine le_antisymm (ciSup_le fun α ↦ ?_) ?_
  · rw [bernoulliCubeMeasure_real_eq_card_div]
    have hle1 : #(Finset.univ.filter fun x : Finset (Fin n) ↦ ∑ i ∈ x, a i = α) ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy ↦ sum_two_pow_real_injective
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hle1_r :
        (#(Finset.univ.filter fun x : Finset (Fin n) ↦ ∑ i ∈ x, a i = α) : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    exact div_le_div_of_nonneg_right hle1_r (by positivity)
  · have hle := bernoulliCubeMeasure_real_le_littlewoodOffordConcentration a 0
    rw [bernoulliCubeMeasure_real_eq_card_div] at hle
    have hfilt : (Finset.univ.filter fun x : Finset (Fin n) ↦ ∑ i ∈ x, a i = 0) = {∅} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hx ↦ sum_two_pow_real_injective (by simpa using hx), fun h ↦ by simp [h]⟩
    rwa [hfilt, Finset.card_singleton, Nat.cast_one] at hle

/-- Asymptotic `Asymptotics.IsBigO` formulation of Halász's theorem: uniformly over all nonzero
vectors `a : Fin n → ℝ` satisfying the Halász disjoint-sum hypothesis of order `r`, the supremum of
`Papers.«arxiv-2212.08406».littlewoodOffordConcentration a` is `O(n ^ (-(r + 1 / 2)))` as
`n → ∞`. -/
theorem halasz_theorem_isBigO (r : ℕ) :
    (fun n : ℕ ↦
      ⨆ a : {a : Fin n → ℝ // (∀ i, a i ≠ 0) ∧
        ∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 * r →
          ∑ i ∈ x, a i ≠ ∑ j ∈ y, a j},
        littlewoodOffordConcentration a.1) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by
  obtain ⟨C, hC, hbound⟩ := halasz_theorem r
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hsup_nonneg : 0 ≤
      ⨆ a : {a : Fin n → ℝ // (∀ i, a i ≠ 0) ∧
        ∀ x y : Finset (Fin n), Disjoint x y → x ≠ y → #x + #y ≤ 2 * r →
          ∑ i ∈ x, a i ≠ ∑ j ∈ y, a j},
        littlewoodOffordConcentration a.1 :=
    Real.iSup_nonneg fun a ↦ littlewoodOffordConcentration_nonneg a.1
  have hrhs_nonneg : 0 ≤ (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by positivity
  rw [Real.norm_of_nonneg hsup_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact Real.iSup_le (fun a ↦ hbound hn a.1 a.2.1 a.2.2) (by positivity)

/-- Concrete non-vacuity witness at `n = 5, r = 2`: `i ↦ (2 : ℝ) ^ (i : ℕ)` satisfies every
hypothesis of Halász's theorem, achieves concentration `1 / 32`, and witnesses
`1 / 32 ≤ C * (5 : ℝ) ^ (-((2 : ℝ) + 1 / 2))`. -/
theorem halasz_two_pow_witness :
    ∃ C > 0,
      (∀ i : Fin 5, (2 : ℝ) ^ (i : ℕ) ≠ 0) ∧
      (∀ x y : Finset (Fin 5), Disjoint x y → x ≠ y → #x + #y ≤ 2 * 2 →
        ∑ i ∈ x, (2 : ℝ) ^ (i : ℕ) ≠ ∑ j ∈ y, (2 : ℝ) ^ (j : ℕ)) ∧
      littlewoodOffordConcentration (fun i : Fin 5 ↦ (2 : ℝ) ^ (i : ℕ)) = 1 / 32 ∧
      (1 / 32 : ℝ) ≤ C * (5 : ℝ) ^ (-((2 : ℝ) + 1 / 2)) := by
  obtain ⟨C, hC, hbound⟩ := halasz_theorem 2
  obtain ⟨hne, hhal⟩ := two_pow_halasz_condition 5 2
  have hconc : littlewoodOffordConcentration (fun i : Fin 5 ↦ (2 : ℝ) ^ (i : ℕ)) = 1 / 32 := by
    simpa [show (2 : ℝ) ^ 5 = 32 by norm_num] using littlewoodOffordConcentration_two_pow 5
  have hup := hbound (n := 5) (by omega) (fun i : Fin 5 ↦ (2 : ℝ) ^ (i : ℕ)) hne hhal
  rw [hconc] at hup
  exact ⟨C, hC, hne, hhal, hconc, by simpa using hup⟩

/-- Concrete non-vacuity witness for `Papers.«arxiv-2212.08406».halasz_theorem_iIndepFun` at
`n = 5, r = 2`: on `Fin 5 → ℝ` equipped with `Papers.«arxiv-2212.08406».bernoulliCubeMeasure 5`,
the coordinate projections `fun i e ↦ e i` are mutually independent fair `{0, 1}`-valued Bernoulli
random variables, `fun i : Fin 5 ↦ (2 : ℝ) ^ (i : ℕ)` satisfies the `r = 2` Halász hypotheses, and
the supremum point-concentration probability equals `1 / 32` and satisfies the Halász upper bound.
-/
theorem halasz_iIndepFun_witness :
    ∃ C > 0,
      (∀ i : Fin 5,
        HasLaw (fun e : Fin 5 → ℝ ↦ e i)
          (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩) (bernoulliCubeMeasure 5)) ∧
      iIndepFun (fun (i : Fin 5) (e : Fin 5 → ℝ) ↦ e i) (bernoulliCubeMeasure 5) ∧
      (∀ i : Fin 5, (2 : ℝ) ^ (i : ℕ) ≠ 0) ∧
      (∀ x y : Finset (Fin 5), Disjoint x y → x ≠ y → #x + #y ≤ 2 * 2 →
        ∑ i ∈ x, (2 : ℝ) ^ (i : ℕ) ≠ ∑ j ∈ y, (2 : ℝ) ^ (j : ℕ)) ∧
      (⨆ α : ℝ, (bernoulliCubeMeasure 5).real
        {ω : Fin 5 → ℝ | ∑ i : Fin 5, ω i * (2 : ℝ) ^ (i : ℕ) = α}) = 1 / 32 ∧
      (⨆ α : ℝ, (bernoulliCubeMeasure 5).real
        {ω : Fin 5 → ℝ | ∑ i : Fin 5, ω i * (2 : ℝ) ^ (i : ℕ) = α}) ≤
        C * (5 : ℝ) ^ (-((2 : ℝ) + 1 / 2)) := by
  have hε : ∀ i : Fin 5,
      HasLaw (fun e : Fin 5 → ℝ ↦ e i)
        (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩) (bernoulliCubeMeasure 5) := fun i ↦ by
    rw [bernoulliCubeMeasure_def]
    exact ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 5 ↦ bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩)
        i).map_eq⟩
  have hind : iIndepFun (fun (i : Fin 5) (e : Fin 5 → ℝ) ↦ e i) (bernoulliCubeMeasure 5) := by
    rw [bernoulliCubeMeasure_def]
    exact iIndepFun_pi (X := fun _ : Fin 5 ↦ id) fun _ ↦ aemeasurable_id
  obtain ⟨C, hC, hbound⟩ := halasz_theorem_iIndepFun 2
  obtain ⟨hne, hhal⟩ := two_pow_halasz_condition 5 2
  have hsup : (⨆ α : ℝ, (bernoulliCubeMeasure 5).real
      {ω : Fin 5 → ℝ | ∑ i : Fin 5, ω i * (2 : ℝ) ^ (i : ℕ) = α}) = 1 / 32 := by
    rw [← littlewoodOffordConcentration_def]
    simpa [show (2 : ℝ) ^ 5 = 32 by norm_num] using littlewoodOffordConcentration_two_pow 5
  have hle := hbound (n := 5) (by omega) (fun i : Fin 5 ↦ (2 : ℝ) ^ (i : ℕ)) hne hhal hε hind
  exact ⟨C, hC, hε, hind, hne, hhal, hsup, by simpa using hle⟩

/-- Concrete sharpness witness for `r = 0`: the zero vector `fun _ : Fin n ↦ (0 : ℝ)` has
`Papers.«arxiv-2212.08406».littlewoodOffordConcentration` equal to `1`, showing why the
nonvanishing hypothesis `∀ i, a i ≠ 0` is required when `r = 0`. -/
@[simp]
theorem littlewoodOffordConcentration_zero (n : ℕ) :
    littlewoodOffordConcentration (fun _ : Fin n ↦ (0 : ℝ)) = 1 := by
  apply le_antisymm (littlewoodOffordConcentration_le_one _)
  have hle := bernoulliCubeMeasure_real_le_littlewoodOffordConcentration
    (fun _ : Fin n ↦ (0 : ℝ)) 0
  rw [bernoulliCubeMeasure_real_eq_card_div] at hle
  have hfilt : (Finset.univ.filter fun x : Finset (Fin n) ↦
      ∑ _i ∈ x, (0 : ℝ) = 0) = Finset.univ := by ext x; simp
  rw [hfilt, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hle
  have hpow : (((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) = 1 := by
    push_cast; exact div_self (by positivity)
  rwa [hpow] at hle

/-- Concrete negative witness at `n = 2, r = 1`: `![1, -1]` has nonzero distinct entries on
`Fin 2` yet fails the `r = 1` Halász disjoint-sum hypothesis (`x = {0, 1}, y = ∅`), witnessing why
a positivity assumption is needed for the `r = 1` equivalence while sign-splitting restores the
Sárközy--Szemerédi theorem unconditionally. -/
theorem not_halasz_condition_one_pair :
    (∀ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i ≠ 0) ∧
      Function.Injective (![1, -1] : Fin 2 → ℝ) ∧
      ¬ (∀ x y : Finset (Fin 2), Disjoint x y → x ≠ y → #x + #y ≤ 2 →
          ∑ i ∈ x, (![1, -1] : Fin 2 → ℝ) i ≠ ∑ j ∈ y, (![1, -1] : Fin 2 → ℝ) j) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij,
    fun h ↦ ?_⟩
  have hbad := h ({0, 1} : Finset (Fin 2)) ∅ (Finset.disjoint_empty_right _)
    (by decide) (by decide)
  norm_num [Fin.sum_univ_two] at hbad

end SarkozySzemerediAndWitnesses

end Papers.arxiv_2212_08406
