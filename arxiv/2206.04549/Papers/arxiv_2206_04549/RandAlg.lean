module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.MatrixNorms
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Costed Randomized Algorithms and Finite-Product Concentration

This module formalizes the costed randomized algorithm model (`RandAlg`), monadic probability
calculus, repetition boosting (`boostSuccess`), uniform hypercube sign sampling (`uniformSignVec`),
independent coordinate rounding (`indepRoundSignVec`), and finite-product Hoeffding and Bernstein
concentration inequalities used in `arXiv:2206.04549v1`.

1. **Costed randomized algorithms (`RandAlg`, `MeasRandAlg`, `RandAlg.pure`, `RandAlg.map`,
   `RandAlg.bind`, `RandAlg.prob`, `RandAlg.boostSuccess`)**: PMF- and measure-backed randomized
   computations with worst-case operation budgets, union and sequential composition bounds, and
   independent repetition boosting.
2. **Sign sampling and independent rounding (`RandAlg.uniformBoolPi`, `RandAlg.uniformSignVec`,
   `RandAlg.indepRoundSignVec`)**: uniform $\{\pm 1\}^n$ sampling and independent coordinatewise
   rounding on a target coordinate subset $T \subseteq \mathrm{Fin}\,n$.
3. **Finite-product Hoeffding and Bernstein inequalities
   (`prob_uniformSignVec_matVec_gt_le`, `prob_indepRoundSignVec_matVec_sub_gt_le`)**: union-bounded
   tail inequalities for matrix-vector products under uniform sign sampling and independent
   coordinate rounding.
4. **Non-vacuity witness (`witnessMatrix`)**: concrete $2 \times 3$ matrix verifying norm,
   sparsity, and concentration bounds.

## Main declarations

- `Papers.arxiv_2206_04549.RandAlg`, `Papers.arxiv_2206_04549.MeasRandAlg`,
  `Papers.arxiv_2206_04549.RandAlg.pure`, `Papers.arxiv_2206_04549.RandAlg.map`,
  `Papers.arxiv_2206_04549.RandAlg.bind`, `Papers.arxiv_2206_04549.RandAlg.prob`,
  `Papers.arxiv_2206_04549.RandAlg.boostSuccess`.
- `Papers.arxiv_2206_04549.RandAlg.uniformBoolPi`,
  `Papers.arxiv_2206_04549.RandAlg.uniformSignVec`,
  `Papers.arxiv_2206_04549.RandAlg.indepRoundSignVec`.
- `Papers.arxiv_2206_04549.prob_uniformSignVec_matVec_gt_le`,
  `Papers.arxiv_2206_04549.prob_indepRoundSignVec_matVec_sub_gt_le`.
- `Papers.arxiv_2206_04549.witnessMatrix`.

## Source correspondence

Corresponds to `arXiv:2206.04549v1` (`main.tex`), Sections 2--3
and Appendix A (Bernstein/Hoeffding concentration for uniform $\{\pm 1\}^n$ sampling and
independent coordinate rounding, plus repetition boosting).

## Formalization Notes

None.
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Costed Randomized Algorithms and Probability Calculus -/

section RandomizedAlgorithms

/-- A randomized algorithm returning a value in $\alpha$, packaged as a probability mass function
`dist` together with a worst-case operation count `maxOps`. -/
@[ext]
structure RandAlg (α : Type*) where
  /-- Output probability distribution. -/
  dist : PMF α
  /-- Worst-case operation count budget. -/
  maxOps : ℕ

namespace RandAlg

/-- Deterministic algorithm returning `x` with zero operations. -/
@[expose] noncomputable def pure {α : Type*} (x : α) : RandAlg α where
  dist := PMF.pure x
  maxOps := 0

@[simp] lemma pure_dist {α : Type*} (x : α) : (pure x).dist = PMF.pure x := by rfl
@[simp] lemma pure_maxOps {α : Type*} (x : α) : (pure x).maxOps = 0 := by rfl

/-- Deterministic post-processing of a randomized algorithm by `f` costing `ops` operations. -/
@[expose]
noncomputable def map {α β : Type*} (a : RandAlg α) (f : α → β) (ops : ℕ := 0) : RandAlg β where
  dist := a.dist.map f
  maxOps := a.maxOps + ops

@[simp] lemma map_dist {α β : Type*} (a : RandAlg α) (f : α → β) (ops : ℕ) :
    (a.map f ops).dist = a.dist.map f := by rfl
@[simp] lemma map_maxOps {α β : Type*} (a : RandAlg α) (f : α → β) (ops : ℕ) :
    (a.map f ops).maxOps = a.maxOps + ops := by rfl

/-- Sequential composition of randomized algorithms. -/
@[expose] noncomputable def bind {α β : Type*} (a : RandAlg α) (f : α → RandAlg β) : RandAlg β where
  dist := a.dist.bind (fun x ↦ (f x).dist)
  maxOps := a.maxOps + sSup ((fun x ↦ (f x).maxOps) '' a.dist.support)

@[simp] lemma bind_dist {α β : Type*} (a : RandAlg α) (f : α → RandAlg β) :
    (a.bind f).dist = a.dist.bind (fun x ↦ (f x).dist) := by rfl
@[simp] lemma bind_maxOps {α β : Type*} (a : RandAlg α) (f : α → RandAlg β) :
    (a.bind f).maxOps = a.maxOps + sSup ((fun x ↦ (f x).maxOps) '' a.dist.support) := by rfl

/-- Upper bound on `(a.bind f).maxOps` from a uniform bound on `(f x).maxOps`. -/
theorem bind_maxOps_le {α β : Type*} (a : RandAlg α) (f : α → RandAlg β) (B : ℕ)
    (hf : ∀ x ∈ a.dist.support, (f x).maxOps ≤ B) :
    (a.bind f).maxOps ≤ a.maxOps + B := by
  rw [bind_maxOps]
  refine Nat.add_le_add_left ?_ _
  rcases Set.eq_empty_or_nonempty ((fun x ↦ (f x).maxOps) '' a.dist.support) with h_empty | h_ne
  · simp [h_empty]
  · exact csSup_le h_ne (fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hf x hx)

/-- Probability that the output of `a : RandAlg α` satisfies predicate `p : α → Prop`. -/
@[expose] noncomputable def prob {α : Type*} (a : RandAlg α) (p : α → Prop) : ℝ :=
  (a.dist.toOuterMeasure {x | p x}).toReal

lemma prob_def {α : Type*} (a : RandAlg α) (p : α → Prop) :
    a.prob p = (a.dist.toOuterMeasure {x | p x}).toReal := by rfl

private lemma toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ s)).trans_eq (by simp [PMF.toOuterMeasure_apply])

private lemma toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (toOuterMeasure_le_one p s) ENNReal.one_lt_top)

/-- Probability is nonnegative. -/
theorem prob_nonneg {α : Type*} (a : RandAlg α) (p : α → Prop) : 0 ≤ a.prob p := by
  rw [prob_def]
  exact @ENNReal.toReal_nonneg (a.dist.toOuterMeasure {x | p x})

/-- Probability is at most $1$. -/
theorem prob_le_one {α : Type*} (a : RandAlg α) (p : α → Prop) : a.prob p ≤ 1 := by
  rw [prob_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one a.dist _)

/-- An event holding everywhere has probability $1$. -/
theorem prob_ge_of_forall {α : Type*} (a : RandAlg α) (p : α → Prop) (h : ∀ x, p x) :
    1 ≤ a.prob p := by
  rw [prob_def, Set.eq_univ_of_forall h]; simp [PMF.toOuterMeasure_apply, a.dist.tsum_coe]

@[simp] lemma prob_eq_one_of_forall {α : Type*} (a : RandAlg α) (p : α → Prop) (h : ∀ x, p x) :
    a.prob p = 1 :=
  le_antisymm (a.prob_le_one p) (a.prob_ge_of_forall p h)

/-- Monotonicity of `RandAlg.prob` under pointwise implication. -/
theorem prob_mono {α : Type*} (a : RandAlg α) {p q : α → Prop} (h : ∀ x, p x → q x) :
    a.prob p ≤ a.prob q :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top a.dist _)
    (a.dist.toOuterMeasure.mono fun x hx ↦ h x hx)

/-- Union bound for two events under `RandAlg.prob`. -/
theorem prob_union_le {α : Type*} (a : RandAlg α) (p q : α → Prop) :
    a.prob (fun x ↦ p x ∨ q x) ≤ a.prob p + a.prob q := by
  have hunion : {x | p x ∨ q x} = {x | p x} ∪ {x | q x} := by rfl
  rw [prob_def, prob_def, prob_def, hunion,
    ← ENNReal.toReal_add (toOuterMeasure_ne_top a.dist _) (toOuterMeasure_ne_top a.dist _)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top a.dist _, toOuterMeasure_ne_top a.dist _⟩)
    (MeasureTheory.measure_union_le _ _)

/-- Finite union bound over an index type `ι` under `RandAlg.prob`. -/
theorem prob_exists_le_sum {α ι : Type*} [Fintype ι] (a : RandAlg α) (p : ι → α → Prop) :
    a.prob (fun x ↦ ∃ i : ι, p i x) ≤ ∑ i : ι, a.prob (p i) := by
  classical
  have hgen : ∀ s : Finset ι,
      a.prob (fun x ↦ ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, a.prob (p i) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
      have hempty : ({x : α | False} : Set α) = ∅ := by rfl
      rw [prob_def, hempty]; simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have heq : (fun x ↦ ∃ j ∈ insert i s, p j x) = (fun x ↦ p i x ∨ ∃ j ∈ s, p j x) := by
        ext x; simp [Finset.mem_insert]
      rw [heq]; exact (a.prob_union_le (p i) (fun x ↦ ∃ j ∈ s, p j x)).trans (add_le_add le_rfl ih)
  simpa using hgen Finset.univ

/-- Complement probability identity `a.prob (fun x ↦ ¬ p x) = 1 - a.prob p`. -/
theorem prob_compl {α : Type*} (a : RandAlg α) (p : α → Prop) :
    a.prob (fun x ↦ ¬ p x) = 1 - a.prob p := by
  classical
  rw [prob_def, prob_def]
  have hadd : a.dist.toOuterMeasure {x | p x} + a.dist.toOuterMeasure {x | ¬ p x} = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    exact (tsum_congr fun x ↦ by by_cases hx : p x <;> simp [hx]).trans a.dist.tsum_coe
  have hsub : a.dist.toOuterMeasure {x | ¬ p x} = 1 - a.dist.toOuterMeasure {x | p x} := by
    rw [← hadd, ENNReal.add_sub_cancel_left (toOuterMeasure_ne_top a.dist _)]
  rw [hsub, ENNReal.toReal_sub_of_le (toOuterMeasure_le_one a.dist _) ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- Sequential composition lower bound for `RandAlg.bind`. -/
theorem prob_bind_ge {α β : Type*} (a : RandAlg α) (f : α → RandAlg β)
    (p : α → Prop) (q : β → Prop) (r : ℝ)
    (hf : ∀ x, p x → r ≤ (f x).prob q) :
    a.prob p * r ≤ (a.bind f).prob q := by
  classical
  rcases le_total r 0 with hr | hr
  · exact (mul_nonpos_of_nonneg_of_nonpos (a.prob_nonneg p) hr).trans ((a.bind f).prob_nonneg q)
  · rw [prob_def, prob_def, bind_dist, PMF.toOuterMeasure_bind_apply]
    have hsum : a.dist.toOuterMeasure {x | p x} * ENNReal.ofReal r ≤
        ∑' x, a.dist x * (f x).dist.toOuterMeasure {y | q y} := by
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun x ↦ ?_
      by_cases hx : p x
      · rw [Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_of_le_toReal (hf x hx)) (by positivity)
      · simp [hx]
    have hne : (∑' x, a.dist x * (f x).dist.toOuterMeasure {y | q y}) ≠ ⊤ := by
      have h1 : (∑' x, a.dist x * (1 : ℝ≥0∞)) = 1 := by simp
      have hle : (∑' x, a.dist x * (f x).dist.toOuterMeasure {y | q y}) ≤ 1 :=
        (tsum_le_tsum fun x ↦ mul_le_mul_of_nonneg_left
          (toOuterMeasure_le_one (f x).dist _) (by positivity)).trans_eq h1
      exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
    calc a.prob p * r
        = (a.dist.toOuterMeasure {x | p x}).toReal * (ENNReal.ofReal r).toReal := by
          rw [prob_def, ENNReal.toReal_ofReal hr]
      _ = (a.dist.toOuterMeasure {x | p x} * ENNReal.ofReal r).toReal := ENNReal.toReal_mul.symm
      _ ≤ (∑' x, a.dist x * (f x).dist.toOuterMeasure {y | q y}).toReal :=
          ENNReal.toReal_mono hne hsum

/-- Union-style sequential composition bound for `RandAlg.bind`: if `a` succeeds with probability
at least `1 - ε₁` and `f x` succeeds with probability at least `1 - ε₂` whenever `p x`, then
`a.bind f` succeeds with probability at least `1 - (ε₁ + ε₂)`. -/
theorem prob_bind_ge_one_sub {α β : Type*} (a : RandAlg α) (f : α → RandAlg β)
    (p : α → Prop) (q : β → Prop) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (ha : 1 - ε₁ ≤ a.prob p) (hf : ∀ x, p x → 1 - ε₂ ≤ (f x).prob q) :
    1 - (ε₁ + ε₂) ≤ (a.bind f).prob q := by
  rcases le_total 1 ε₁ with h1 | h1
  · have hnonpos : 1 - (ε₁ + ε₂) ≤ 0 := by linarith
    exact hnonpos.trans ((a.bind f).prob_nonneg q)
  · rcases le_total 1 ε₂ with h2 | h2
    · have hnonpos : 1 - (ε₁ + ε₂) ≤ 0 := by linarith
      exact hnonpos.trans ((a.bind f).prob_nonneg q)
    · have hmul := prob_bind_ge a f p q (1 - ε₂) hf
      have h1_le : (1 - ε₁) * (1 - ε₂) ≤ a.prob p * (1 - ε₂) :=
        mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h2)
      have hprod : 1 - (ε₁ + ε₂) ≤ (1 - ε₁) * (1 - ε₂) := by
        nlinarith [mul_nonneg hε₁ hε₂]
      linarith

/-- Probability of an event under `RandAlg.map`. -/
theorem prob_map {α β : Type*} (a : RandAlg α) (f : α → β) (ops : ℕ) (p : β → Prop) :
    (a.map f ops).prob p = a.prob (fun x ↦ p (f x)) := by
  rw [prob_def, prob_def, map_dist, PMF.toOuterMeasure_map_apply]; rfl

/-- Independent repetition booster: runs `alg` up to `R` times, checking each candidate with
`check` (costing `checkOps` operations per trial) and returning the first passing output. -/
noncomputable def boostSuccess {α : Type*} (alg : RandAlg α) (check : α → Bool)
    (checkOps : ℕ) : ℕ → RandAlg (Option α)
  | 0 => pure none
  | R + 1 =>
    (alg.map id checkOps).bind fun x ↦
      if check x then pure (some x) else boostSuccess alg check checkOps R

@[simp] lemma boostSuccess_zero {α : Type*} (alg : RandAlg α) (check : α → Bool) (checkOps : ℕ) :
    boostSuccess alg check checkOps 0 = pure none := by rfl

lemma boostSuccess_succ {α : Type*} (alg : RandAlg α) (check : α → Bool)
    (checkOps R : ℕ) :
    boostSuccess alg check checkOps (R + 1) =
      (alg.map id checkOps).bind fun x ↦
        if check x then pure (some x) else boostSuccess alg check checkOps R := by rfl

/-- Worst-case operation count of `boostSuccess alg check checkOps R`. -/
theorem boostSuccess_maxOps_le {α : Type*} (alg : RandAlg α) (check : α → Bool)
    (checkOps R : ℕ) :
    (boostSuccess alg check checkOps R).maxOps ≤ R * (alg.maxOps + checkOps) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [boostSuccess_succ]
    refine (bind_maxOps_le _ _ (R * (alg.maxOps + checkOps)) fun x _ ↦ ?_).trans ?_
    · split_ifs
      · simp
      · exact ih
    · simp only [map_maxOps, Nat.succ_mul]
      omega

private lemma prob_boostSuccess_eq {α : Type*} (alg : RandAlg α) (check : α → Bool)
    (checkOps R : ℕ) (P : α → Prop) :
    (boostSuccess alg check checkOps (R + 1)).prob (fun o ↦ ∃ x, o = some x ∧ P x) =
      alg.prob (fun x ↦ check x = true ∧ P x) +
        alg.prob (fun x ↦ check x ≠ true) *
          (boostSuccess alg check checkOps R).prob (fun o ↦ ∃ x, o = some x ∧ P x) := by
  classical
  let Q : Option α → Prop := fun o ↦ ∃ x, o = some x ∧ P x
  rw [prob_def, boostSuccess_succ, bind_dist, map_dist, PMF.map_id, PMF.toOuterMeasure_bind_apply]
  have htsum : (∑' x : α, alg.dist x *
      (if check x then pure (some x) else boostSuccess alg check checkOps R).dist.toOuterMeasure
        {o | Q o}) =
      alg.dist.toOuterMeasure {x | check x = true ∧ P x} +
        alg.dist.toOuterMeasure {x | check x ≠ true} *
          (boostSuccess alg check checkOps R).dist.toOuterMeasure {o | Q o} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_congr fun x ↦ ?_
    by_cases hcx : check x = true
    · have hite : (if check x then pure (some x) else boostSuccess alg check checkOps R) =
          pure (some x) := ite_eq_left_iff.mpr fun h ↦ absurd hcx h
      rw [hite, pure_dist]
      have hnot1 : x ∉ {x : α | check x ≠ true} := not_not.mpr hcx
      rw [Set.indicator_of_notMem hnot1, zero_mul, add_zero]
      by_cases hpx : P x
      · rw [PMF.toOuterMeasure_pure_apply]
        simp only [Q, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left', hpx, ↓reduceIte,
          mul_one]
        exact (Set.indicator_of_mem (⟨hcx, hpx⟩ : x ∈ {x | check x = true ∧ P x}) _).symm
      · rw [PMF.toOuterMeasure_pure_apply]
        simp only [Q, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left', hpx, ↓reduceIte,
          mul_zero]
        exact (Set.indicator_of_notMem
          (fun h : x ∈ {x | check x = true ∧ P x} ↦ hpx h.2) _).symm
    · have hite : (if check x then pure (some x) else boostSuccess alg check checkOps R) =
          boostSuccess alg check checkOps R := ite_eq_right_iff.mpr fun h ↦ absurd h hcx
      rw [hite]
      have hnot2 : x ∉ {x : α | check x = true ∧ P x} := fun h ↦ hcx h.1
      rw [Set.indicator_of_notMem hnot2, zero_add, Set.indicator_of_mem hcx]
  have hne1 : alg.dist.toOuterMeasure {x | check x = true ∧ P x} ≠ ⊤ :=
    toOuterMeasure_ne_top alg.dist _
  have hne2 : alg.dist.toOuterMeasure {x | check x ≠ true} *
      (boostSuccess alg check checkOps R).dist.toOuterMeasure {o | Q o} ≠ ⊤ :=
    ENNReal.mul_ne_top (toOuterMeasure_ne_top alg.dist _)
      (toOuterMeasure_ne_top (boostSuccess alg check checkOps R).dist _)
  rw [htsum, ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul]
  rfl

/-- Success probability amplification for `boostSuccess`: if each trial passes `check` with
probability at least `1 - p` (`0 ≤ p`) and `check x = true → P x`, then `R` trials find a witness
for `P` with probability at least `1 - p ^ R`. -/
theorem boostSuccess_prob_some_ge {α : Type*} (alg : RandAlg α) (check : α → Bool)
    (checkOps R : ℕ) (P : α → Prop) (hP : ∀ x, check x = true → P x)
    {p : ℝ} (hp0 : 0 ≤ p)
    (halg : 1 - p ≤ alg.prob (fun x ↦ check x = true)) :
    1 - p ^ R ≤ (boostSuccess alg check checkOps R).prob (fun o ↦ ∃ x, o = some x ∧ P x) := by
  induction R with
  | zero =>
    simp only [pow_zero, sub_self]
    exact (boostSuccess alg check checkOps 0).prob_nonneg _
  | succ R ih =>
    rw [prob_boostSuccess_eq]
    have heq_pred : (fun x : α ↦ check x = true ∧ P x) = (fun x : α ↦ check x = true) := by
      ext x; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hP x h⟩⟩
    have hq_eq : alg.prob (fun x ↦ check x = true ∧ P x) = alg.prob (fun x ↦ check x = true) := by
      rw [heq_pred]
    have hcompl : alg.prob (fun x ↦ check x ≠ true) = 1 - alg.prob (fun x ↦ check x = true) :=
      alg.prob_compl (fun x ↦ check x = true)
    rw [hq_eq, hcompl]
    set q : ℝ := alg.prob (fun x ↦ check x = true)
    set r : ℝ := (boostSuccess alg check checkOps R).prob (fun o ↦ ∃ x, o = some x ∧ P x)
    have h1mq : 0 ≤ 1 - q := sub_nonneg.mpr (alg.prob_le_one _)
    have hstep : q + (1 - q) * (1 - p ^ R) ≤ q + (1 - q) * r := by gcongr
    have hid : q + (1 - q) * (1 - p ^ R) = 1 - (1 - q) * p ^ R := by ring
    have hpow : (1 - q) * p ^ R ≤ p ^ (R + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hp0 R)
    linarith

/-- Soundness of `boostSuccess`: any `some x` output satisfies `check x = true` with probability
$1$. -/
theorem boostSuccess_prob_some_sound {α : Type*} (alg : RandAlg α) (check : α → Bool)
    (checkOps R : ℕ) :
    (boostSuccess alg check checkOps R).prob (fun o ↦ ∀ x, o = some x → check x = true) = 1 := by
  induction R with
  | zero =>
    rw [boostSuccess_zero]
    refine le_antisymm ((pure none).prob_le_one _) ?_
    rw [prob_def, pure_dist, PMF.toOuterMeasure_pure_apply]
    simp
  | succ R ih =>
    refine le_antisymm ((boostSuccess alg check checkOps (R + 1)).prob_le_one _) ?_
    rw [boostSuccess_succ]
    calc (1 : ℝ) = (alg.map id checkOps).prob (fun _ ↦ True) * 1 := by simp
      _ ≤ ((alg.map id checkOps).bind fun x ↦
            if check x then pure (some x) else boostSuccess alg check checkOps R).prob
            (fun o ↦ ∀ x, o = some x → check x = true) := by
          refine prob_bind_ge _ _ (fun _ ↦ True) _ 1 fun x _ ↦ ?_
          by_cases hcx : check x = true
          · have hite : (if check x then pure (some x) else boostSuccess alg check checkOps R) =
                pure (some x) := ite_eq_left_iff.mpr fun h ↦ absurd hcx h
            rw [hite, prob_def, pure_dist, PMF.toOuterMeasure_pure_apply]
            simp [hcx]
          · have hite : (if check x then pure (some x) else boostSuccess alg check checkOps R) =
                boostSuccess alg check checkOps R := ite_eq_right_iff.mpr fun h ↦ absurd h hcx
            rw [hite]
            exact ih.ge

/-- Uniform sampler over Boolean tuples `Fin n → Bool` with operation cost `n`. -/
@[expose] noncomputable def uniformBoolPi (n : ℕ) : RandAlg (Fin n → Bool) where
  dist := PMF.ofFintype (fun _ : Fin n → Bool ↦ ((2 : ℝ≥0∞) ^ n)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (pow_ne_zero n two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  maxOps := n

@[simp] lemma uniformBoolPi_maxOps (n : ℕ) : (uniformBoolPi n).maxOps = n := by rfl

/-- Uniform sampler over hypercube sign vectors `{-1, 1}^n` with operation cost `2 * n`. -/
@[expose] noncomputable def uniformSignVec (n : ℕ) : RandAlg (Fin n → ℝ) :=
  (uniformBoolPi n).map Discrepancy.signVecOfBool n

lemma uniformSignVec_def (n : ℕ) :
    uniformSignVec n = (uniformBoolPi n).map Discrepancy.signVecOfBool n := by rfl

@[simp] lemma uniformSignVec_maxOps (n : ℕ) : (uniformSignVec n).maxOps = 2 * n := by
  rw [uniformSignVec_def, map_maxOps, uniformBoolPi_maxOps, two_mul]

/-- Every sample from `RandAlg.uniformSignVec n` is a sign vector with probability $1$. -/
theorem prob_uniformSignVec_isSignVector (n : ℕ) :
    (uniformSignVec n).prob Discrepancy.IsSignVector = 1 := by
  rw [uniformSignVec_def, prob_map]
  exact (uniformBoolPi n).prob_eq_one_of_forall _ Discrepancy.isSignVector_signVecOfBool

end RandAlg

section MeasureRandomizedAlgorithms

open MeasureTheory

/-- A Borel probability-measure-backed randomized algorithm returning $\alpha$, paired with a
worst-case arithmetic operation budget `maxOps`. -/
@[ext]
structure MeasRandAlg (α : Type*) [MeasurableSpace α] where
  /-- Output Borel probability distribution. -/
  dist : Measure α
  /-- Proof that `dist` is a probability measure. -/
  isProb : IsProbabilityMeasure dist
  /-- Worst-case arithmetic operation count budget. -/
  maxOps : ℕ

/-- Borel probability-measure instance for `(a : MeasRandAlg α).dist`. -/
instance instIsProbabilityMeasureMeasRandAlgDist {α : Type*} [MeasurableSpace α]
    (a : MeasRandAlg α) : IsProbabilityMeasure a.dist := a.isProb

namespace MeasRandAlg

/-- Lift a PMF-backed `RandAlg` to a measure-backed `MeasRandAlg` preserving `maxOps`. -/
@[expose]
noncomputable def ofRandAlg {α : Type*} [MeasurableSpace α] (a : RandAlg α) : MeasRandAlg α where
  dist := a.dist.toMeasure
  isProb := inferInstance
  maxOps := a.maxOps

@[simp] lemma ofRandAlg_dist {α : Type*} [MeasurableSpace α] (a : RandAlg α) :
    (ofRandAlg a).dist = a.dist.toMeasure := by rfl

@[simp] lemma ofRandAlg_maxOps {α : Type*} [MeasurableSpace α] (a : RandAlg α) :
    (ofRandAlg a).maxOps = a.maxOps := by rfl

/-- Deterministic `MeasRandAlg` returning `x` with cost `ops` (default `0`). -/
@[expose] noncomputable def dirac {α : Type*} [MeasurableSpace α] (x : α) (ops : ℕ := 0) :
    MeasRandAlg α where
  dist := Measure.dirac x
  isProb := inferInstance
  maxOps := ops

@[simp] lemma dirac_dist {α : Type*} [MeasurableSpace α] (x : α) (ops : ℕ) :
    (dirac x ops).dist = Measure.dirac x := by rfl

@[simp] lemma dirac_maxOps {α : Type*} [MeasurableSpace α] (x : α) (ops : ℕ) :
    (dirac x ops).maxOps = ops := by rfl

/-- Wrap a Borel probability measure `μ` as a `MeasRandAlg` with budget `maxOps`. -/
@[expose] noncomputable def ofMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hμ : IsProbabilityMeasure μ) (maxOps : ℕ) : MeasRandAlg α where
  dist := μ
  isProb := hμ
  maxOps := maxOps

@[simp] lemma ofMeasure_dist {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hμ : IsProbabilityMeasure μ) (maxOps : ℕ) :
    (ofMeasure μ hμ maxOps).dist = μ := by rfl

@[simp] lemma ofMeasure_maxOps {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hμ : IsProbabilityMeasure μ) (maxOps : ℕ) :
    (ofMeasure μ hμ maxOps).maxOps = maxOps := by rfl

/-- Measurable deterministic post-processing of `a` by `f` costing `ops` operations. -/
@[expose] noncomputable def map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : MeasRandAlg α) (f : α → β) (hf : Measurable f) (ops : ℕ := 0) : MeasRandAlg β where
  dist := a.dist.map f
  isProb := have := a.isProb; ⟨by rw [Measure.map_apply hf .univ, Set.preimage_univ, measure_univ]⟩
  maxOps := a.maxOps + ops

@[simp] lemma map_dist {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : MeasRandAlg α) (f : α → β) (hf : Measurable f) (ops : ℕ) :
    (a.map f hf ops).dist = a.dist.map f := by rfl

@[simp] lemma map_maxOps {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : MeasRandAlg α) (f : α → β) (hf : Measurable f) (ops : ℕ) :
    (a.map f hf ops).maxOps = a.maxOps + ops := by rfl

/-- Independent product of `a` and `b` combined by measurable `f` costing `ops` operations. -/
@[expose] noncomputable def prodMap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (a : MeasRandAlg α) (b : MeasRandAlg β) (f : α → β → γ)
    (hf : Measurable (Function.uncurry f)) (ops : ℕ := 0) : MeasRandAlg γ where
  dist := (a.dist.prod b.dist).map (Function.uncurry f)
  isProb :=
    have := a.isProb
    have := b.isProb
    ⟨by rw [Measure.map_apply hf .univ, Set.preimage_univ, measure_univ]⟩
  maxOps := a.maxOps + b.maxOps + ops

@[simp] lemma prodMap_dist {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (a : MeasRandAlg α) (b : MeasRandAlg β) (f : α → β → γ)
    (hf : Measurable (Function.uncurry f)) (ops : ℕ) :
    (prodMap a b f hf ops).dist = (a.dist.prod b.dist).map (Function.uncurry f) := by rfl

@[simp] lemma prodMap_maxOps {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (a : MeasRandAlg α) (b : MeasRandAlg β) (f : α → β → γ)
    (hf : Measurable (Function.uncurry f)) (ops : ℕ) :
    (prodMap a b f hf ops).maxOps = a.maxOps + b.maxOps + ops := by rfl

/-- Sequential Markov-kernel composition of `a` and `K`. -/
@[expose] noncomputable def bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : MeasRandAlg α) (K : α → MeasRandAlg β)
    (hK : AEMeasurable (fun x ↦ (K x).dist) a.dist) : MeasRandAlg β where
  dist := a.dist.bind (fun x ↦ (K x).dist)
  isProb :=
    have := a.isProb
    MeasureTheory.isProbabilityMeasure_bind hK (.of_forall fun x ↦ (K x).isProb)
  maxOps := a.maxOps + sSup (Set.range fun x ↦ (K x).maxOps)

@[simp] lemma bind_dist {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : MeasRandAlg α) (K : α → MeasRandAlg β)
    (hK : AEMeasurable (fun x ↦ (K x).dist) a.dist) :
    (a.bind K hK).dist = a.dist.bind (fun x ↦ (K x).dist) := by rfl

@[simp] lemma bind_maxOps {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : MeasRandAlg α) (K : α → MeasRandAlg β)
    (hK : AEMeasurable (fun x ↦ (K x).dist) a.dist) :
    (a.bind K hK).maxOps = a.maxOps + sSup (Set.range fun x ↦ (K x).maxOps) := by rfl

/-- Upper bound on `(a.bind K hK).maxOps` from a uniform bound on `(K x).maxOps`. -/
theorem bind_maxOps_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : MeasRandAlg α) (K : α → MeasRandAlg β)
    (hK : AEMeasurable (fun x ↦ (K x).dist) a.dist) (B : ℕ)
    (hB : ∀ x, (K x).maxOps ≤ B) :
    (a.bind K hK).maxOps ≤ a.maxOps + B := by
  rw [bind_maxOps]
  refine Nat.add_le_add_left ?_ _
  rcases Set.eq_empty_or_nonempty (Set.range fun x ↦ (K x).maxOps) with h_empty | h_ne
  · simp [h_empty]
  · exact csSup_le h_ne (by rintro _ ⟨x, rfl⟩; exact hB x)

end MeasRandAlg

end MeasureRandomizedAlgorithms

end RandomizedAlgorithms

/-! ### Section 2: Independent Coordinate Rounding -/

section IndependentRounding

/-- Coordinatewise rounding probability for independent sign rounding on $T$. -/
noncomputable def roundBitProb {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n))
    (j : Fin n) (bit : Bool) : ℝ :=
  if j ∈ T then
    if bit then (1 + max (-1) (min 1 (x j))) / 2 else (1 - max (-1) (min 1 (x j))) / 2
  else if bit then 1 else 0

lemma roundBitProb_nonneg {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n))
    (j : Fin n) (bit : Bool) : 0 ≤ roundBitProb x T j bit := by
  unfold roundBitProb; split_ifs
  · linarith [le_max_left (-1) (min 1 (x j))]
  · linarith [max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 (x j))]
  · exact zero_le_one
  · exact le_rfl

lemma roundBitProb_sum {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n)) (j : Fin n) :
    roundBitProb x T j true + roundBitProb x T j false = 1 := by
  unfold roundBitProb; by_cases h : j ∈ T
  · simp [h]; ring
  · simp [h]

private lemma sum_prod_fin_bool :
    ∀ (n : ℕ) (h : Fin n → Bool → ℝ),
      (∑ b : Fin n → Bool, ∏ j : Fin n, h j (b j)) = ∏ j : Fin n, (h j true + h j false)
  | 0, h => by simp
  | n + 1, h => by
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun b ↦ (b 0, Fin.tail b)
        left_inv := fun p ↦ Prod.ext rfl (by simp)
        right_inv := fun b ↦ by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j }
    rw [← Equiv.sum_comp e (fun b ↦ ∏ j : Fin (n + 1), h j (b j))]
    have hcons : ∀ p : Bool × (Fin n → Bool),
        (∏ j : Fin (n + 1), h j (e p j)) = h 0 p.1 * ∏ j : Fin n, h j.succ (p.2 j) := fun p ↦
      Fin.prod_univ_succ (fun j ↦ h j (e p j))
    simp_rw [hcons, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_bool,
      sum_prod_fin_bool n (fun j ↦ h j.succ), Fin.prod_univ_succ]

lemma sum_ennreal_prod_fin_bool {n : ℕ} (w : Fin n → Bool → ℝ)
    (hw_nonneg : ∀ j bit, 0 ≤ w j bit) (hw_sum : ∀ j, w j true + w j false = 1) :
    (∑ b : Fin n → Bool, ENNReal.ofReal (∏ j : Fin n, w j (b j))) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ Finset.prod_nonneg fun j _ ↦ hw_nonneg j (b j)),
    sum_prod_fin_bool n w]
  simp [hw_sum]

/-- Product probability mass function over `Fin n → Bool` with coordinate marginals `w j`. -/
noncomputable def prodBoolPMF {n : ℕ} (w : Fin n → Bool → ℝ)
    (hw_nonneg : ∀ j bit, 0 ≤ w j bit) (hw_sum : ∀ j, w j true + w j false = 1) :
    PMF (Fin n → Bool) :=
  PMF.ofFintype (fun b : Fin n → Bool ↦ ENNReal.ofReal (∏ j : Fin n, w j (b j)))
    (sum_ennreal_prod_fin_bool w hw_nonneg hw_sum)

/-- Coordinatewise sign rounding map sending `j ∈ T` to `±1` and preserving `j ∉ T`. -/
def roundVecOfBool {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n))
    (b : Fin n → Bool) (j : Fin n) : ℝ :=
  if j ∈ T then Discrepancy.signVecOfBool b j else x j

/-- Independent randomized rounding algorithm: rounds each coordinate `j ∈ T` independently to `+1`
with probability `(1 + max (-1) (min 1 (x j))) / 2` and `-1` with probability
`(1 - max (-1) (min 1 (x j))) / 2`, leaving `j ∉ T` fixed at `x j`, with budget `4 * n`. -/
noncomputable def RandAlg.indepRoundSignVec {n : ℕ} (x : Fin n → ℝ)
    (T : Finset (Fin n)) : RandAlg (Fin n → ℝ) where
  dist := (prodBoolPMF (roundBitProb x T) (roundBitProb_nonneg x T)
    (roundBitProb_sum x T)).map (roundVecOfBool x T)
  maxOps := 4 * n

@[simp] lemma RandAlg.indepRoundSignVec_dist {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n)) :
    (RandAlg.indepRoundSignVec x T).dist =
      (prodBoolPMF (roundBitProb x T) (roundBitProb_nonneg x T)
        (roundBitProb_sum x T)).map (roundVecOfBool x T) := by rfl

@[simp] lemma RandAlg.indepRoundSignVec_maxOps {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n)) :
    (RandAlg.indepRoundSignVec x T).maxOps = 4 * n := by rfl

/-- With probability $1$, `indepRoundSignVec x T` outputs a vector in `{-1, 1}` on `T` and equal
to `x` off `T`. -/
theorem RandAlg.prob_indepRoundSignVec_spec {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n)) :
    (RandAlg.indepRoundSignVec x T).prob
        (fun v ↦ (∀ j ∈ T, v j = 1 ∨ v j = -1) ∧ (∀ j ∉ T, v j = x j)) = 1 := by
  rw [RandAlg.prob_def, RandAlg.indepRoundSignVec_dist, PMF.toOuterMeasure_map_apply]
  have huniv : (roundVecOfBool x T ⁻¹'
      {v : Fin n → ℝ | (∀ j ∈ T, v j = 1 ∨ v j = -1) ∧ (∀ j ∉ T, v j = x j)}) = Set.univ :=
    Set.eq_univ_of_forall fun b ↦
      ⟨fun j hj ↦ by simpa [roundVecOfBool, hj] using Discrepancy.isSignVector_signVecOfBool b j,
       fun j hj ↦ by simp [roundVecOfBool, hj]⟩
  rw [huniv]
  exact (⟨prodBoolPMF (roundBitProb x T) (roundBitProb_nonneg x T)
    (roundBitProb_sum x T), 0⟩ : RandAlg (Fin n → Bool)).prob_eq_one_of_forall _
    fun _ ↦ trivial

/-- When $x \in [-1, 1]^n$, `indepRoundSignVec x T` outputs a vector in $[-1, 1]^n$ with
probability $1$. -/
theorem RandAlg.prob_indepRoundSignVec_abs_le_one {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ j, |x j| ≤ 1) (T : Finset (Fin n)) :
    (RandAlg.indepRoundSignVec x T).prob (fun v ↦ ∀ j, |v j| ≤ 1) = 1 := by
  refine le_antisymm ((RandAlg.indepRoundSignVec x T).prob_le_one _) ?_
  calc (1 : ℝ)
      = (RandAlg.indepRoundSignVec x T).prob
          (fun v ↦ (∀ j ∈ T, v j = 1 ∨ v j = -1) ∧ (∀ j ∉ T, v j = x j)) :=
        (RandAlg.prob_indepRoundSignVec_spec x T).symm
    _ ≤ (RandAlg.indepRoundSignVec x T).prob (fun v ↦ ∀ j, |v j| ≤ 1) := by
        refine (RandAlg.indepRoundSignVec x T).prob_mono fun v ⟨hT, hnT⟩ j ↦ ?_
        by_cases hj : j ∈ T
        · rcases hT j hj with h1 | hm1
          · rw [h1, abs_one]
          · rw [hm1, abs_neg, abs_one]
        · rw [hnT j hj]; exact hx j

end IndependentRounding

/-! ### Section 3: Finite-Product Chernoff, Hoeffding, and Bernstein Inequalities -/

section Concentration

private lemma prodBoolPMF_sum_ge_le {n : ℕ} (w : Fin n → Bool → ℝ)
    (hw_nonneg : ∀ j bit, 0 ≤ w j bit) (hw_sum : ∀ j, w j true + w j false = 1)
    (f : Fin n → Bool → ℝ) (t : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((prodBoolPMF w hw_nonneg hw_sum).toOuterMeasure
      {b : Fin n → Bool | t ≤ ∑ j : Fin n, f j (b j)}).toReal ≤
      Real.exp (-lam * t) *
        ∏ j : Fin n, (w j true * Real.exp (lam * f j true) +
          w j false * Real.exp (lam * f j false)) := by
  classical
  let P : (Fin n → Bool) → ℝ := fun b ↦ ∏ j : Fin n, w j (b j)
  have hP_nn : ∀ b, 0 ≤ P b := fun b ↦ Finset.prod_nonneg fun j _ ↦ hw_nonneg j (b j)
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun b ↦ t ≤ ∑ j : Fin n, f j (b j)
  have hprob : ((prodBoolPMF w hw_nonneg hw_sum).toOuterMeasure
      {b : Fin n → Bool | t ≤ ∑ j : Fin n, f j (b j)}).toReal = ∑ b ∈ S, P b := by
    rw [PMF.toOuterMeasure_apply_fintype]
    simp_rw [Set.indicator_apply]
    have hsum_eq : (∑ b : Fin n → Bool,
        if b ∈ {b' : Fin n → Bool | t ≤ ∑ j : Fin n, f j (b' j)}
        then (prodBoolPMF w hw_nonneg hw_sum) b else 0) =
        ∑ b ∈ S, ENNReal.ofReal (P b) := by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext b; simp [S]) fun b _ ↦ rfl
    rw [hsum_eq, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun b _ ↦ ENNReal.toReal_ofReal (hP_nn b)
  have hpt : ∀ b ∈ S,
      P b ≤ Real.exp (-lam * t) * (P b * Real.exp (lam * ∑ j : Fin n, f j (b j))) := by
    intro b hb
    have htb : t ≤ ∑ j : Fin n, f j (b j) := (Finset.mem_filter.mp hb).2
    have hexp : 1 ≤ Real.exp (-lam * t) * Real.exp (lam * ∑ j : Fin n, f j (b j)) := by
      rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc P b = 1 * P b := (one_mul _).symm
      _ ≤ (Real.exp (-lam * t) * Real.exp (lam * ∑ j : Fin n, f j (b j))) * P b :=
          mul_le_mul_of_nonneg_right hexp (hP_nn b)
      _ = Real.exp (-lam * t) * (P b * Real.exp (lam * ∑ j : Fin n, f j (b j))) := by ring
  have hmgf : (∑ b : Fin n → Bool, P b * Real.exp (lam * ∑ j : Fin n, f j (b j))) =
      ∏ j : Fin n, (w j true * Real.exp (lam * f j true) +
        w j false * Real.exp (lam * f j false)) := by
    have hterm : ∀ b : Fin n → Bool,
        P b * Real.exp (lam * ∑ j : Fin n, f j (b j)) =
          ∏ j : Fin n, (w j (b j) * Real.exp (lam * f j (b j))) := fun b ↦ by
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp_rw [hterm]; exact sum_prod_fin_bool n (fun j bit ↦ w j bit * Real.exp (lam * f j bit))
  calc ((prodBoolPMF w hw_nonneg hw_sum).toOuterMeasure
        {b : Fin n → Bool | t ≤ ∑ j : Fin n, f j (b j)}).toReal
      = ∑ b ∈ S, P b := hprob
    _ ≤ ∑ b ∈ S, Real.exp (-lam * t) * (P b * Real.exp (lam * ∑ j : Fin n, f j (b j))) :=
        Finset.sum_le_sum hpt
    _ = Real.exp (-lam * t) * ∑ b ∈ S, P b * Real.exp (lam * ∑ j : Fin n, f j (b j)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-lam * t) *
          ∑ b : Fin n → Bool, P b * Real.exp (lam * ∑ j : Fin n, f j (b j)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun b ↦ mul_nonneg (hP_nn b) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp (-lam * t) *
          ∏ j : Fin n, (w j true * Real.exp (lam * f j true) +
            w j false * Real.exp (lam * f j false)) := by rw [hmgf]

private lemma uniformBoolPi_dist_eq_prodBoolPMF (n : ℕ) :
    (RandAlg.uniformBoolPi n).dist =
      prodBoolPMF (fun (_ : Fin n) (_ : Bool) ↦ (1 / 2 : ℝ))
        (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num) := by
  ext b
  rw [RandAlg.uniformBoolPi, prodBoolPMF, PMF.ofFintype_apply, PMF.ofFintype_apply]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat, ENNReal.inv_pow]

private lemma uniformBoolPi_weighted_tail_le {n : ℕ} (a : Fin n → ℝ)
    {V t : ℝ} (ha : ∑ j : Fin n, (a j) ^ 2 ≤ V) (hV : 0 < V) (ht : 0 ≤ t) :
    ((RandAlg.uniformBoolPi n).dist.toOuterMeasure
      {b : Fin n → Bool | t ≤ ∑ j : Fin n, a j * Discrepancy.signVecOfBool b j}).toReal ≤
      Real.exp (-t ^ 2 / (2 * V)) := by
  rw [uniformBoolPi_dist_eq_prodBoolPMF]
  let lam : ℝ := t / V
  have hchernoff := prodBoolPMF_sum_ge_le
    (fun (_ : Fin n) (_ : Bool) ↦ (1 / 2 : ℝ)) (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun j bit ↦ a j * Discrepancy.signVecOfBool (fun _ ↦ bit) j) t (div_nonneg ht hV.le)
  have hset : {b : Fin n → Bool |
      t ≤ ∑ j : Fin n, a j * Discrepancy.signVecOfBool (fun _ ↦ b j) j} =
      {b : Fin n → Bool | t ≤ ∑ j : Fin n, a j * Discrepancy.signVecOfBool b j} := by
    ext b; simp [Discrepancy.signVecOfBool_apply]
  rw [hset] at hchernoff
  have hfactor : ∀ j : Fin n,
      (1 / 2 : ℝ) * Real.exp (lam * (a j * Discrepancy.signVecOfBool (fun _ ↦ true) j)) +
        (1 / 2 : ℝ) * Real.exp (lam * (a j * Discrepancy.signVecOfBool (fun _ ↦ false) j)) ≤
        Real.exp ((lam * a j) ^ 2 / 2) := fun j ↦ by
    have hcosh : (1 / 2 : ℝ) * Real.exp (lam * (a j * Discrepancy.signVecOfBool (fun _ ↦ true) j)) +
        (1 / 2 : ℝ) * Real.exp (lam * (a j * Discrepancy.signVecOfBool (fun _ ↦ false) j)) =
        Real.cosh (lam * a j) := by
      simp [Discrepancy.signVecOfBool_apply, Real.cosh_eq]; ring
    rw [hcosh]; exact Real.cosh_le_exp_half_sq (lam * a j)
  have hprod :
      (∏ j : Fin n,
        ((1 / 2 : ℝ) * Real.exp (lam * (a j * Discrepancy.signVecOfBool (fun _ ↦ true) j)) +
          (1 / 2 : ℝ) * Real.exp (lam * (a j * Discrepancy.signVecOfBool (fun _ ↦ false) j)))) ≤
        Real.exp (lam ^ 2 / 2 * V) := by
    calc _ ≤ ∏ j : Fin n, Real.exp ((lam * a j) ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j _ ↦ hfactor j)
      _ = Real.exp (∑ j : Fin n, (lam * a j) ^ 2 / 2) := (Real.exp_sum Finset.univ _).symm
      _ = Real.exp (lam ^ 2 / 2 * ∑ j : Fin n, (a j) ^ 2) := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ Real.exp (lam ^ 2 / 2 * V) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (by positivity))
  calc ((prodBoolPMF _ _ _).toOuterMeasure
        {b : Fin n → Bool | t ≤ ∑ j : Fin n, a j * Discrepancy.signVecOfBool b j}).toReal
      ≤ Real.exp (-lam * t) * _ := hchernoff
    _ ≤ Real.exp (-lam * t) * Real.exp (lam ^ 2 / 2 * V) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-lam * t + lam ^ 2 / 2 * V) := (Real.exp_add _ _).symm
    _ = Real.exp (-t ^ 2 / (2 * V)) := by congr 1; dsimp [lam]; field_simp [hV.ne']; ring

private lemma prob_uniformSignVec_row_gt_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {V t : ℝ} (hV : ∀ i, rowL2NormSq A i ≤ V) (ht : 0 ≤ t) (i : Fin m) :
    (RandAlg.uniformSignVec n).prob (fun v ↦ t ≤ |matVec A v i|) ≤
      2 * Real.exp (-t ^ 2 / (2 * V)) := by
  have hVi_nonneg : 0 ≤ V := (rowL2NormSq_nonneg A i).trans (hV i)
  rcases lt_or_eq_of_le hVi_nonneg with hV_pos | rfl
  · rw [RandAlg.uniformSignVec_def, RandAlg.prob_map]
    have habs : (fun b : Fin n → Bool ↦ t ≤ |matVec A (Discrepancy.signVecOfBool b) i|) =
        (fun b : Fin n → Bool ↦
          t ≤ ∑ j : Fin n, A i j * Discrepancy.signVecOfBool b j ∨
            t ≤ ∑ j : Fin n, (-A i j) * Discrepancy.signVecOfBool b j) := by
      ext b; simp only [matVec_apply, neg_mul, Finset.sum_neg_distrib, le_abs]
    rw [habs]
    have hunion := (RandAlg.uniformBoolPi n).prob_union_le
      (fun b : Fin n → Bool ↦ t ≤ ∑ j : Fin n, A i j * Discrepancy.signVecOfBool b j)
      (fun b : Fin n → Bool ↦ t ≤ ∑ j : Fin n, (-A i j) * Discrepancy.signVecOfBool b j)
    have hVi' : ∑ j : Fin n, (A i j) ^ 2 ≤ V := (rowL2NormSq_apply A i).symm ▸ hV i
    have hpos_tail := uniformBoolPi_weighted_tail_le (A i) hVi' hV_pos ht
    have hneg_tail := uniformBoolPi_weighted_tail_le (fun j ↦ -A i j)
      (by simpa [neg_sq] using hVi') hV_pos ht
    change (RandAlg.uniformBoolPi n).prob _ ≤ _ at hpos_tail hneg_tail
    linarith
  · have hrow_zero : rowL2NormSq A i = 0 := le_antisymm (hV i) (rowL2NormSq_nonneg A i)
    have hentry_zero : ∀ j : Fin n, A i j = 0 := fun j ↦
      sq_eq_zero_iff.mp (le_antisymm
        ((Finset.single_le_sum (f := fun k : Fin n ↦ (A i k) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq
          ((rowL2NormSq_apply A i).symm.trans hrow_zero)) (sq_nonneg _))
    have hmat_zero : ∀ v : Fin n → ℝ, matVec A v i = 0 := fun v ↦ by
      simp [matVec_apply, hentry_zero]
    simp only [hmat_zero, abs_zero]
    rcases lt_or_eq_of_le ht with ht_pos | rfl
    · have hempty : (fun _ : Fin n → ℝ ↦ t ≤ (0 : ℝ)) = fun _ ↦ False := by
        ext; exact ⟨fun h ↦ (not_le_of_gt ht_pos) h, False.elim⟩
      rw [hempty]
      have hzero : (RandAlg.uniformSignVec n).prob (fun _ ↦ False) = 0 := by
        rw [RandAlg.prob_def]
        have hs : ({_x : Fin n → ℝ | False} : Set (Fin n → ℝ)) = ∅ := by rfl
        rw [hs]; simp
      rw [hzero]; positivity
    · simp

/-- Finite-product Hoeffding inequality for uniform sign vectors: if every row of $A$ has squared
$\ell_2$ norm at most $V$ and $0 \le t$, then
$\mathbb{P}_{v \sim \{\pm 1\}^n}[\exists i,\, t \le |(A v)_i|] \le 2 m \exp(-t^2 / (2 V))$. -/
theorem prob_uniformSignVec_matVec_gt_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {V t : ℝ} (hV : ∀ i, rowL2NormSq A i ≤ V) (ht : 0 ≤ t) :
    (RandAlg.uniformSignVec n).prob (fun v ↦ ∃ i : Fin m, t ≤ |matVec A v i|) ≤
      2 * m * Real.exp (-t ^ 2 / (2 * V)) := by
  calc (RandAlg.uniformSignVec n).prob (fun v ↦ ∃ i : Fin m, t ≤ |matVec A v i|)
      ≤ ∑ i : Fin m, (RandAlg.uniformSignVec n).prob (fun v ↦ t ≤ |matVec A v i|) :=
        (RandAlg.uniformSignVec n).prob_exists_le_sum _
    _ ≤ ∑ _i : Fin m, 2 * Real.exp (-t ^ 2 / (2 * V)) :=
        Finset.sum_le_sum fun i _ ↦ prob_uniformSignVec_row_gt_le A hV ht i
    _ = 2 * m * Real.exp (-t ^ 2 / (2 * V)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- When every row of $A$ has zero squared $\ell_2$ norm and $0 < t$, the probability that some row
of $A v$ has magnitude at least $t$ is $0$. -/
theorem prob_uniformSignVec_matVec_gt_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hV : ∀ i, rowL2NormSq A i = 0) {t : ℝ} (ht : 0 < t) :
    (RandAlg.uniformSignVec n).prob (fun v ↦ ∃ i : Fin m, t ≤ |matVec A v i|) = 0 := by
  refine le_antisymm ?_ ((RandAlg.uniformSignVec n).prob_nonneg _)
  have hrow : ∀ i : Fin m,
      (RandAlg.uniformSignVec n).prob (fun v ↦ t ≤ |matVec A v i|) = 0 := fun i ↦ by
    have hentry_zero : ∀ j : Fin n, A i j = 0 := fun j ↦
      sq_eq_zero_iff.mp (le_antisymm
        ((Finset.single_le_sum (f := fun k : Fin n ↦ (A i k) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq
          ((rowL2NormSq_apply A i).symm.trans (hV i))) (sq_nonneg _))
    have hmat_zero : ∀ v : Fin n → ℝ, matVec A v i = 0 := fun v ↦ by
      simp [matVec_apply, hentry_zero]
    have hempty : (fun v : Fin n → ℝ ↦ t ≤ |matVec A v i|) = fun _ ↦ False := by
      ext v; rw [hmat_zero v, abs_zero]; exact ⟨fun h ↦ (not_le_of_gt ht) h, False.elim⟩
    rw [hempty, RandAlg.prob_def]
    have hs : ({_x : Fin n → ℝ | False} : Set (Fin n → ℝ)) = ∅ := by rfl
    rw [hs]; simp
  calc (RandAlg.uniformSignVec n).prob (fun v ↦ ∃ i : Fin m, t ≤ |matVec A v i|)
      ≤ ∑ i : Fin m, (RandAlg.uniformSignVec n).prob (fun v ↦ t ≤ |matVec A v i|) :=
        (RandAlg.uniformSignVec n).prob_exists_le_sum _
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ hrow i

private lemma round_mgf_factor_le {n : ℕ} (x : Fin n → ℝ) (hx : ∀ j, |x j| ≤ 1)
    (T : Finset (Fin n)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hT : ∀ j ∈ T, 1 - δ ≤ |x j|)
    (a : Fin n → ℝ) (ha : ∀ j, |a j| ≤ 1) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam3 : 2 * lam < 3)
    (j : Fin n) :
    roundBitProb x T j true *
        Real.exp (lam * (a j * (roundVecOfBool x T (fun _ ↦ true) j - x j))) +
      roundBitProb x T j false *
        Real.exp (lam * (a j * (roundVecOfBool x T (fun _ ↦ false) j - x j))) ≤
      Real.exp (2 * δ * lam ^ 2 / (2 * (1 - 2 * lam / 3))) := by
  have hden_pos : 0 < 2 * (1 - 2 * lam / 3) := by linarith
  by_cases hj : j ∈ T
  · have hclamp : max (-1) (min 1 (x j)) = x j := by
      rw [min_eq_right (abs_le.mp (hx j)).2, max_eq_right (abs_le.mp (hx j)).1]
    have hp_true : roundBitProb x T j true = (1 + x j) / 2 := by simp [roundBitProb, hj, hclamp]
    have hp_false : roundBitProb x T j false = (1 - x j) / 2 := by simp [roundBitProb, hj, hclamp]
    have hp_true_nn : 0 ≤ (1 + x j) / 2 := hp_true ▸ roundBitProb_nonneg x T j true
    have hp_false_nn : 0 ≤ (1 - x j) / 2 := hp_false ▸ roundBitProb_nonneg x T j false
    have hv_true : roundVecOfBool x T (fun _ ↦ true) j - x j = 1 - x j := by
      simp [roundVecOfBool, hj, Discrepancy.signVecOfBool_apply]
    have hv_false : roundVecOfBool x T (fun _ ↦ false) j - x j = -1 - x j := by
      simp [roundVecOfBool, hj, Discrepancy.signVecOfBool_apply]
    have hu_le : ∀ s : ℝ, |s| = 1 → lam * (a j * (s - x j)) ≤ 2 * lam := fun s hs ↦ by
      have hsmx : |s - x j| ≤ 2 := (abs_sub s (x j)).trans (by linarith [hx j])
      calc lam * (a j * (s - x j)) ≤ |lam * (a j * (s - x j))| := le_abs_self _
        _ = lam * (|a j| * |s - x j|) := by rw [abs_mul, abs_mul, abs_of_nonneg hlam0]
        _ ≤ lam * (1 * 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul (ha j) hsmx (abs_nonneg _) zero_le_one) hlam0
        _ = 2 * lam := by ring
    have hexp1 := Real.exp_le_one_add_add_sq_div_of_le (hu_le 1 (by norm_num)) (by linarith) hlam3
    have hexp2 := Real.exp_le_one_add_add_sq_div_of_le
      (hu_le (-1) (by norm_num)) (by linarith) hlam3
    have hcomb :
        (1 + x j) / 2 * Real.exp (lam * (a j * (1 - x j))) +
          (1 - x j) / 2 * Real.exp (lam * (a j * (-1 - x j))) ≤
          1 + lam ^ 2 * (a j) ^ 2 * (1 - (x j) ^ 2) / (2 * (1 - 2 * lam / 3)) := by
      have hmul1 := mul_le_mul_of_nonneg_left hexp1 hp_true_nn
      have hmul2 := mul_le_mul_of_nonneg_left hexp2 hp_false_nn
      have hid :
          (1 + x j) / 2 * (1 + lam * (a j * (1 - x j)) +
            (lam * (a j * (1 - x j))) ^ 2 / (2 * (1 - 2 * lam / 3))) +
          (1 - x j) / 2 * (1 + lam * (a j * (-1 - x j)) +
            (lam * (a j * (-1 - x j))) ^ 2 / (2 * (1 - 2 * lam / 3))) =
          1 + lam ^ 2 * (a j) ^ 2 * (1 - (x j) ^ 2) / (2 * (1 - 2 * lam / 3)) := by ring
      linarith
    have hvar : (a j) ^ 2 * (1 - (x j) ^ 2) ≤ 2 * δ := by
      have ha_sq : (a j) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (a j)) (ha j) 2
      have hx_sq : (1 - δ) ^ 2 ≤ (x j) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (sub_nonneg.mpr hδ1) (hT j hj) 2
      have h1mx2_nn : 0 ≤ 1 - (x j) ^ 2 := by
        have hx1 : (x j) ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x j)) (hx j) 2
        linarith
      exact (mul_le_mul ha_sq (by linarith [sq_nonneg δ]) h1mx2_nn zero_le_one).trans_eq (one_mul _)
    have hnum : lam ^ 2 * (a j) ^ 2 * (1 - (x j) ^ 2) ≤ 2 * δ * lam ^ 2 := by
      calc lam ^ 2 * (a j) ^ 2 * (1 - (x j) ^ 2)
          = lam ^ 2 * ((a j) ^ 2 * (1 - (x j) ^ 2)) := by ring
        _ ≤ lam ^ 2 * (2 * δ) := mul_le_mul_of_nonneg_left hvar (sq_nonneg lam)
        _ = 2 * δ * lam ^ 2 := by ring
    rw [hp_true, hp_false, hv_true, hv_false]
    calc (1 + x j) / 2 * Real.exp (lam * (a j * (1 - x j))) +
          (1 - x j) / 2 * Real.exp (lam * (a j * (-1 - x j)))
        ≤ 1 + lam ^ 2 * (a j) ^ 2 * (1 - (x j) ^ 2) / (2 * (1 - 2 * lam / 3)) := hcomb
      _ ≤ 1 + 2 * δ * lam ^ 2 / (2 * (1 - 2 * lam / 3)) := by gcongr
      _ ≤ Real.exp (2 * δ * lam ^ 2 / (2 * (1 - 2 * lam / 3))) := by
          linarith [Real.add_one_le_exp (2 * δ * lam ^ 2 / (2 * (1 - 2 * lam / 3)))]
  · have hnot :
        roundBitProb x T j true *
            Real.exp (lam * (a j * (roundVecOfBool x T (fun _ ↦ true) j - x j))) +
          roundBitProb x T j false *
            Real.exp (lam * (a j * (roundVecOfBool x T (fun _ ↦ false) j - x j))) = 1 := by
      simp [roundBitProb, roundVecOfBool, hj]
    rw [hnot]
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (2 * δ * lam ^ 2 / (2 * (1 - 2 * lam / 3))) :=
          Real.exp_le_exp.mpr
            (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hδ0) (sq_nonneg lam)) hden_pos.le)

private lemma roundVecOfBool_eq_self_of_zero {n : ℕ} (x : Fin n → ℝ) (hx : ∀ j, |x j| ≤ 1)
    (T : Finset (Fin n)) (hT : ∀ j ∈ T, 1 ≤ |x j|) (b : Fin n → Bool)
    (hb : prodBoolPMF (roundBitProb x T) (roundBitProb_nonneg x T)
      (roundBitProb_sum x T) b ≠ 0) :
    roundVecOfBool x T b = x := by
  ext j; by_cases hj : j ∈ T
  · have habs1 : |x j| = 1 := le_antisymm (hx j) (hT j hj)
    have hprod_ne : (∏ k : Fin n, roundBitProb x T k (b k)) ≠ 0 := fun hzero ↦
      hb (by rw [prodBoolPMF, PMF.ofFintype_apply, hzero, ENNReal.ofReal_zero])
    have hbit_ne : roundBitProb x T j (b j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod_ne j (Finset.mem_univ j)
    rcases (abs_eq zero_le_one).mp habs1 with hx1 | hxm1
    · cases hbj : b j
      · exact absurd (by simp [roundBitProb, hj, hx1, hbj]) hbit_ne
      · simp [roundVecOfBool, hj, Discrepancy.signVecOfBool_apply, hbj, hx1]
    · cases hbj : b j
      · simp [roundVecOfBool, hj, Discrepancy.signVecOfBool_apply, hbj, hxm1]
      · exact absurd (by simp [roundBitProb, hj, hxm1, hbj]) hbit_ne
  · simp [roundVecOfBool, hj]

private lemma roundBoolPMF_weighted_sub_tail_le {n : ℕ} (x : Fin n → ℝ) (hx : ∀ j, |x j| ≤ 1)
    (T : Finset (Fin n)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hT : ∀ j ∈ T, 1 - δ ≤ |x j|)
    (a : Fin n → ℝ) (ha : ∀ j, |a j| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hpos : 0 < 2 * (n : ℝ) * δ + 2 * t / 3) :
    ((prodBoolPMF (roundBitProb x T) (roundBitProb_nonneg x T)
      (roundBitProb_sum x T)).toOuterMeasure
      {b : Fin n → Bool | t ≤ ∑ j : Fin n, a j * (roundVecOfBool x T b j - x j)}).toReal ≤
      Real.exp (-t ^ 2 / (2 * (2 * (n : ℝ) * δ + 2 * t / 3))) := by
  let V : ℝ := 2 * (n : ℝ) * δ
  have hV_nn : 0 ≤ V := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) hδ0
  rcases lt_or_eq_of_le hV_nn with hV_pos | hV_zero
  · let D : ℝ := V + 2 * t / 3
    have hD_pos : 0 < D := by dsimp [D]; linarith
    let lam : ℝ := t / D
    have hlam0 : 0 ≤ lam := div_nonneg ht hD_pos.le
    have hlam3 : 2 * lam < 3 := by
      dsimp [lam]; rw [mul_div_assoc', div_lt_iff₀ hD_pos]; dsimp [D]; linarith
    have hchernoff := prodBoolPMF_sum_ge_le
      (roundBitProb x T) (roundBitProb_nonneg x T) (roundBitProb_sum x T)
      (fun j bit ↦ a j * (roundVecOfBool x T (fun _ ↦ bit) j - x j)) t hlam0
    have hset : {b : Fin n → Bool |
        t ≤ ∑ j : Fin n, a j * (roundVecOfBool x T (fun _ ↦ b j) j - x j)} =
        {b : Fin n → Bool | t ≤ ∑ j : Fin n, a j * (roundVecOfBool x T b j - x j)} := by
      ext b; simp [roundVecOfBool, Discrepancy.signVecOfBool_apply]
    rw [hset] at hchernoff
    have hprod :
        (∏ j : Fin n,
          (roundBitProb x T j true *
              Real.exp (lam * (a j * (roundVecOfBool x T (fun _ ↦ true) j - x j))) +
            roundBitProb x T j false *
              Real.exp (lam * (a j * (roundVecOfBool x T (fun _ ↦ false) j - x j))))) ≤
          Real.exp (V * lam ^ 2 / (2 * (1 - 2 * lam / 3))) := by
      calc _ ≤ ∏ _j : Fin n, Real.exp (2 * δ * lam ^ 2 / (2 * (1 - 2 * lam / 3))) :=
            Finset.prod_le_prod₀
              (fun j _ ↦ add_nonneg
                (mul_nonneg (roundBitProb_nonneg x T j true) (Real.exp_pos _).le)
                (mul_nonneg (roundBitProb_nonneg x T j false) (Real.exp_pos _).le))
              (fun j _ ↦ round_mgf_factor_le x hx T hδ0 hδ1 hT a ha hlam0 hlam3 j)
        _ = Real.exp (∑ _j : Fin n, 2 * δ * lam ^ 2 / (2 * (1 - 2 * lam / 3))) :=
            (Real.exp_sum Finset.univ _).symm
        _ = Real.exp (V * lam ^ 2 / (2 * (1 - 2 * lam / 3))) := by
            congr 1; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [V]; ring
    have h1ml : 1 - 2 * lam / 3 = V / D := by
      dsimp [lam]; field_simp [hD_pos.ne']; dsimp [D]; ring
    have hn_ne : (n : ℝ) ≠ 0 := fun h ↦ by simp [V, h] at hV_pos
    have hδ_ne : δ ≠ 0 := fun h ↦ by simp [V, h] at hV_pos
    calc ((prodBoolPMF (roundBitProb x T) (roundBitProb_nonneg x T)
          (roundBitProb_sum x T)).toOuterMeasure
          {b : Fin n → Bool | t ≤ ∑ j : Fin n, a j * (roundVecOfBool x T b j - x j)}).toReal
        ≤ Real.exp (-lam * t) * _ := hchernoff
      _ ≤ Real.exp (-lam * t) * Real.exp (V * lam ^ 2 / (2 * (1 - 2 * lam / 3))) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = Real.exp (-lam * t + V * lam ^ 2 / (2 * (1 - 2 * lam / 3))) := (Real.exp_add _ _).symm
      _ = Real.exp (-t ^ 2 / (2 * (2 * (n : ℝ) * δ + 2 * t / 3))) := by
          congr 1; rw [h1ml]; dsimp [lam, D, V]; field_simp [hpos.ne', hn_ne, hδ_ne]; ring
  · have hV0 : 2 * (n : ℝ) * δ = 0 := hV_zero.symm
    have ht_pos : 0 < t := by linarith
    have hT1 : ∀ j ∈ T, 1 ≤ |x j| := fun j hj ↦ by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos j))
      have hδ_eq : δ = 0 := by
        rcases mul_eq_zero.mp hV0 with h2n | hδ
        · exact absurd ((mul_eq_zero.mp h2n).resolve_left two_ne_zero) hn_ne
        · exact hδ
      simpa [hδ_eq] using hT j hj
    have hprob_zero :
        ((prodBoolPMF (roundBitProb x T) (roundBitProb_nonneg x T)
          (roundBitProb_sum x T)).toOuterMeasure
          {b : Fin n → Bool |
            t ≤ ∑ j : Fin n, a j * (roundVecOfBool x T b j - x j)}).toReal = 0 := by
      rw [PMF.toOuterMeasure_apply_fintype]
      have hzero_sum : (∑ b : Fin n → Bool,
          {b' : Fin n → Bool |
            t ≤ ∑ j : Fin n, a j * (roundVecOfBool x T b' j - x j)}.indicator
            (prodBoolPMF (roundBitProb x T) (roundBitProb_nonneg x T)
              (roundBitProb_sum x T)) b) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hmem : t ≤ ∑ j : Fin n, a j * (roundVecOfBool x T b j - x j)
        · rw [Set.indicator_of_mem hmem]; by_contra hne
          rw [roundVecOfBool_eq_self_of_zero x hx T hT1 b hne] at hmem
          simp only [sub_self, mul_zero, Finset.sum_const_zero] at hmem
          exact (not_le_of_gt ht_pos) hmem
        · exact Set.indicator_of_notMem hmem _
      rw [hzero_sum, ENNReal.toReal_zero]
    rw [hprob_zero]; exact (Real.exp_pos _).le

private lemma prob_indepRoundSignVec_row_sub_gt_le {m n : ℕ}
    (x : Fin n → ℝ) (hx : ∀ j, |x j| ≤ 1) (T : Finset (Fin n))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hT : ∀ j ∈ T, 1 - δ ≤ |x j|)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ i j, |A i j| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hpos : 0 < 2 * (n : ℝ) * δ + 2 * t / 3) (i : Fin m) :
    (RandAlg.indepRoundSignVec x T).prob (fun v ↦ t ≤ |matVec A v i - matVec A x i|) ≤
      2 * Real.exp (-t ^ 2 / (2 * (2 * (n : ℝ) * δ + 2 * t / 3))) := by
  rw [RandAlg.prob_def, RandAlg.indepRoundSignVec_dist, PMF.toOuterMeasure_map_apply]
  let P : RandAlg (Fin n → Bool) :=
    ⟨prodBoolPMF (roundBitProb x T) (roundBitProb_nonneg x T) (roundBitProb_sum x T), 0⟩
  have hpre : (roundVecOfBool x T ⁻¹'
      {v : Fin n → ℝ | t ≤ |matVec A v i - matVec A x i|}) =
      {b : Fin n → Bool |
        t ≤ ∑ j : Fin n, A i j * (roundVecOfBool x T b j - x j) ∨
          t ≤ ∑ j : Fin n, (-A i j) * (roundVecOfBool x T b j - x j)} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, matVec_apply, ← Finset.sum_sub_distrib,
      ← mul_sub, neg_mul, Finset.sum_neg_distrib, le_abs]
  rw [hpre]
  have hunion := P.prob_union_le
    (fun b : Fin n → Bool ↦ t ≤ ∑ j : Fin n, A i j * (roundVecOfBool x T b j - x j))
    (fun b : Fin n → Bool ↦ t ≤ ∑ j : Fin n, (-A i j) * (roundVecOfBool x T b j - x j))
  have h1 := roundBoolPMF_weighted_sub_tail_le x hx T hδ0 hδ1 hT (A i) (hA i) ht hpos
  have hnegA : ∀ j : Fin n, |-A i j| ≤ 1 := fun j ↦ by simpa using hA i j
  have h2 := roundBoolPMF_weighted_sub_tail_le x hx T hδ0 hδ1 hT (fun j ↦ -A i j) hnegA ht hpos
  change P.prob _ ≤ _ at h1 h2; change P.prob _ ≤ _; linarith

/-- Finite-product Bernstein inequality for independent coordinate rounding: if $x \in [-1, 1]^n$,
$|x_j| \ge 1 - \delta$ on $T$, and $\mathrm{maxEntryNorm}(A) \le 1$, then for $0 \le t$ with
$0 < 2 n \delta + \frac{2}{3} t$,
$\mathbb{P}_{v \sim \mathrm{indepRound}(x, T)}[\exists i,\, t \le |(A v)_i - (A x)_i|] \le
2 m \exp\bigl(-t^2 / (2 (2 n \delta + \frac{2}{3} t))\bigr)$. -/
theorem prob_indepRoundSignVec_matVec_sub_gt_le {m n : ℕ}
    (x : Fin n → ℝ) (hx : ∀ j, |x j| ≤ 1) (T : Finset (Fin n))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hT : ∀ j ∈ T, 1 - δ ≤ |x j|)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ i j, |A i j| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hpos : 0 < 2 * (n : ℝ) * δ + 2 * t / 3) :
    (RandAlg.indepRoundSignVec x T).prob
        (fun v ↦ ∃ i : Fin m, t ≤ |matVec A v i - matVec A x i|) ≤
      2 * m * Real.exp (-t ^ 2 / (2 * (2 * (n : ℝ) * δ + 2 * t / 3))) := by
  calc (RandAlg.indepRoundSignVec x T).prob
        (fun v ↦ ∃ i : Fin m, t ≤ |matVec A v i - matVec A x i|)
      ≤ ∑ i : Fin m, (RandAlg.indepRoundSignVec x T).prob
          (fun v ↦ t ≤ |matVec A v i - matVec A x i|) :=
        (RandAlg.indepRoundSignVec x T).prob_exists_le_sum _
    _ ≤ ∑ _i : Fin m, 2 * Real.exp (-t ^ 2 / (2 * (2 * (n : ℝ) * δ + 2 * t / 3))) :=
        Finset.sum_le_sum fun i _ ↦
          prob_indepRoundSignVec_row_sub_gt_le x hx T hδ0 hδ1 hT A hA ht hpos i
    _ = 2 * m * Real.exp (-t ^ 2 / (2 * (2 * (n : ℝ) * δ + 2 * t / 3))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Concentration

/-! ### Section 4: Non-Vacuity Witness -/

section Witness

/-- Concrete $2 \times 3$ matrix witness $\begin{pmatrix} 1 & 0 & -1 \\ 0 & 1 & 1 \end{pmatrix}$
for norm, sparsity, and concentration checks. -/
@[expose] def witnessMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1
    else if i.1 = 0 ∧ j.1 = 2 then -1
    else if i.1 = 1 ∧ j.1 = 1 then 1
    else if i.1 = 1 ∧ j.1 = 2 then 1
    else 0

lemma abs_witnessMatrix_le_one (i : Fin 2) (j : Fin 3) : |witnessMatrix i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [witnessMatrix]

/-- `maxEntryNorm witnessMatrix = 1`. -/
theorem maxEntryNorm_witnessMatrix : maxEntryNorm witnessMatrix = 1 := by
  refine le_antisymm
    ((maxEntryNorm_le_iff witnessMatrix zero_le_one).mpr abs_witnessMatrix_le_one) ?_
  simpa [witnessMatrix] using abs_apply_le_maxEntryNorm witnessMatrix 0 0

lemma colL2Norm_witnessMatrix_two : colL2Norm witnessMatrix 2 = √2 := by
  rw [colL2Norm_apply, colL2NormSq_apply, Fin.sum_univ_two]; norm_num [witnessMatrix]

/-- `maxColL2Norm witnessMatrix = √2`. -/
theorem maxColL2Norm_witnessMatrix : maxColL2Norm witnessMatrix = √2 := by
  refine le_antisymm ?_
    (colL2Norm_witnessMatrix_two ▸ colL2Norm_le_maxColL2Norm witnessMatrix 2)
  rw [maxColL2Norm_le_iff witnessMatrix (Real.sqrt_nonneg 2)]
  intro j; fin_cases j
  · rw [colL2Norm_apply, colL2NormSq_apply, Fin.sum_univ_two]; norm_num [witnessMatrix]
  · rw [colL2Norm_apply, colL2NormSq_apply, Fin.sum_univ_two]; norm_num [witnessMatrix]
  · exact colL2Norm_witnessMatrix_two.le

/-- `matrixNnz witnessMatrix = 4`. -/
theorem matrixNnz_witnessMatrix : matrixNnz witnessMatrix = 4 := by
  rw [matrixNnz_def, Fin.sum_univ_three]
  have hc0 : colNnz witnessMatrix 0 = 1 :=
    (colNnz_apply witnessMatrix 0).trans <| Finset.card_eq_one.mpr
      ⟨0, Finset.ext fun i ↦ by fin_cases i <;> simp [witnessMatrix]⟩
  have hc1 : colNnz witnessMatrix 1 = 1 :=
    (colNnz_apply witnessMatrix 1).trans <| Finset.card_eq_one.mpr
      ⟨1, Finset.ext fun i ↦ by fin_cases i <;> simp [witnessMatrix]⟩
  have hc2 : colNnz witnessMatrix 2 = 2 :=
    (colNnz_apply witnessMatrix 2).trans <| Finset.card_eq_two.mpr
      ⟨0, 1, by decide, Finset.ext fun i ↦ by fin_cases i <;> simp [witnessMatrix]⟩
  omega

/-- Non-vacuity witness instantiating `prob_uniformSignVec_matVec_gt_le` on `witnessMatrix`. -/
theorem prob_uniformSignVec_witnessMatrix_le :
    (RandAlg.uniformSignVec 3).prob (fun v ↦ ∃ i : Fin 2, 3 ≤ |matVec witnessMatrix v i|) ≤
      4 * Real.exp (-9 / 4) := by
  have hrow : ∀ i : Fin 2, rowL2NormSq witnessMatrix i ≤ 2 := fun i ↦ by
    fin_cases i <;> norm_num [rowL2NormSq_apply, Fin.sum_univ_three, witnessMatrix]
  convert prob_uniformSignVec_matVec_gt_le witnessMatrix hrow (by norm_num : (0 : ℝ) ≤ 3) using 2
  · norm_num
  · congr 1; norm_num

/-- Non-vacuity witness showing the Hoeffding bound on `witnessMatrix` is strictly less than $1$. -/
theorem prob_uniformSignVec_witnessMatrix_lt_one :
    (RandAlg.uniformSignVec 3).prob (fun v ↦ ∃ i : Fin 2, 3 ≤ |matVec witnessMatrix v i|) < 1 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexpm1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ zero_lt_two hexp1
  have hexpm2 : Real.exp (-2) < 1 / 4 := by
    have hmul : Real.exp (-1) * Real.exp (-1) < (1 / 2) * (1 / 2) :=
      mul_lt_mul hexpm1 hexpm1.le (Real.exp_pos (-1)) (by norm_num)
    rw [← Real.exp_add] at hmul; norm_num at hmul; exact hmul
  have hexp_le : Real.exp (-9 / 4) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by norm_num)
  linarith [prob_uniformSignVec_witnessMatrix_le]

/-- Non-vacuity witness instantiating `prob_indepRoundSignVec_matVec_sub_gt_le` on
`witnessMatrix`. -/
theorem prob_indepRoundSignVec_witnessMatrix_le :
    let x : Fin 3 → ℝ := fun j ↦ if j = 0 then (1 / 2 : ℝ) else 1
    let T : Finset (Fin 3) := {0}
    (RandAlg.indepRoundSignVec x T).prob
        (fun v ↦ ∃ i : Fin 2, 3 ≤ |matVec witnessMatrix v i - matVec witnessMatrix x i|) ≤
      4 * Real.exp (-9 / 10) := by
  intro x T
  have hx : ∀ j : Fin 3, |x j| ≤ 1 := fun j ↦ by fin_cases j <;> norm_num [x]
  have hT : ∀ j ∈ T, 1 - (1 / 2 : ℝ) ≤ |x j| := fun j hj ↦ by
    rw [Finset.mem_singleton] at hj; subst hj; norm_num [x]
  convert prob_indepRoundSignVec_matVec_sub_gt_le x hx T
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hT
    witnessMatrix abs_witnessMatrix_le_one (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : 0 < 2 * ((3 : ℕ) : ℝ) * (1 / 2) + 2 * 3 / 3) using 2
  · norm_num
  · congr 1; norm_num

end Witness

attribute [nolint defsWithUnderscore] RandAlg.dist RandAlg.maxOps RandAlg.pure RandAlg.map
attribute [nolint defsWithUnderscore] RandAlg.bind RandAlg.prob RandAlg.boostSuccess
attribute [nolint defsWithUnderscore] MeasRandAlg.dist MeasRandAlg.maxOps MeasRandAlg.ofMeasure
attribute [nolint defsWithUnderscore] MeasRandAlg.ofRandAlg MeasRandAlg.dirac MeasRandAlg.map
attribute [nolint defsWithUnderscore] MeasRandAlg.bind MeasRandAlg.prodMap prodBoolPMF
attribute [nolint defsWithUnderscore] RandAlg.uniformBoolPi RandAlg.uniformSignVec roundBitProb
attribute [nolint defsWithUnderscore] roundVecOfBool RandAlg.indepRoundSignVec witnessMatrix

end Papers.arxiv_2206_04549
