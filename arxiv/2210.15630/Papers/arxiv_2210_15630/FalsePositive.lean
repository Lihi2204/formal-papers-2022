module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remy Scholler, Jean-Francois Couchot,
   Oumaima Alaoui-Ismaili, Denis Renaud, Eric Ballot, "In-stream Probabilistic Cardinality
   Estimation for Bloom Filters", arXiv:2210.15630, https://arxiv.org/abs/2210.15630. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2210_15630.BloomFilter
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# False Positive Probabilities, Exact Stirling Formula, and Optimal Parameters

This module formalizes the probabilistic false-positive analysis and parameter optimization from
Section 2.1 of Scholler, Couchot, Alaoui-Ismaili, Renaud, and Ballot, *In-stream Probabilistic
Cardinality Estimation for Bloom Filters* (`arXiv:2210.15630`, `main.tex:131-190`).

## Main definitions

- `Papers.arxiv_2210_15630.bitOneProb`: single-bit fill probability `1 - (1 - 1 / m) ^ (k * n)`
  (`main.tex:134`).
- `Papers.arxiv_2210_15630.approxFalsePositiveProbIndep`: independence-heuristic false-positive
  probability `(1 - (1 - 1 / m) ^ (k * n)) ^ k` (`main.tex:139`).
- `Papers.arxiv_2210_15630.approxFalsePositiveProb`: exponential approximation
  `t̃_n = (1 - exp(-(k * n) / m)) ^ k` (Equation `\eqref{FPProb}`, `main.tex:143`).
- `Papers.arxiv_2210_15630.exactFalsePositiveProb`: exact false-positive probability `t_n` in
  terms of Stirling numbers of the second kind (Equation `\eqref{ExactFPProb}`, `main.tex:153`).
- `Papers.arxiv_2210_15630.optimalHashCount` and `Papers.arxiv_2210_15630.optimalBitSize`:
  optimal hash count `k = (m / n) * ln 2` and bit-array size `m = -n * ln(t_n) / (ln 2)^2`
  (Equations `\eqref{koptim}` and `\eqref{mopt}`, `main.tex:181,186`).

## Main results

- `stirlingSecond_eq_alternating_sum`: explicit inclusion-exclusion formula for Stirling numbers
  of the second kind (`main.tex:166-173`).
- `conditionalFalsePositiveProb_eq`: given a Bloom filter with `B` active bits, the fraction of
  query hash tuples hitting all active bits equals `(B / m) ^ k` (`main.tex:177`).
- `exactFalsePositiveProb_eq_uniform_prob`: first-principles combinatorial derivation of Equation
  `\eqref{ExactFPProb}` under independent uniform hashes (`main.tex:153`).
- `approxFalsePositiveProb_lt_exactFalsePositiveProb`: proof via Jensen's inequality that the
  exact false-positive probability strictly exceeds `t̃_n` for all `m ≥ 1, k ≥ 1, n ≥ 1`
  (`main.tex:175`).
- `exactFalsePositiveProb_mono` and `approxFalsePositiveProb_strictMono`: monotonicity in `n`.
- `approxFalsePositiveProbReal_le_of_optimalHashCount`, `optimalFillRatio_eq_half`, and
  `optimalBitSize_iff_targetFalsePositiveProb`: global optimality of `k = (m / n) * ln 2` and
  exact sizing formula (`main.tex:179-189`).
-/

public section

namespace Papers.arxiv_2210_15630

/-! ### False Positive Probability Formulas (Section 2.1) -/

/-- Probability that a single bit of an `m`-bit Bloom filter is set to `1` after `n` insertions
with `k` independent uniform hash functions: `t = 1 - (1 - 1 / m) ^ (k * n)` (`main.tex:134`). -/
noncomputable def bitOneProb (m k n : ℕ) : ℝ :=
  1 - (1 - 1 / (m : ℝ)) ^ (k * n)

/-- Independence-heuristic false-positive probability `(1 - (1 - 1 / m) ^ (k * n)) ^ k`
(`main.tex:139`). -/
noncomputable def approxFalsePositiveProbIndep (m k n : ℕ) : ℝ :=
  (bitOneProb m k n) ^ k

/-- Exponential approximation of the false-positive probability
`t̃_n = (1 - exp(-(k * n) / m)) ^ k` (Equation `\eqref{FPProb}`, `main.tex:143`). -/
noncomputable def approxFalsePositiveProb (m k n : ℕ) : ℝ :=
  (1 - Real.exp (-(((k * n : ℕ) : ℝ) / (m : ℝ)))) ^ k

/-- Continuous real-parameter version of Equation `\eqref{FPProb}` as a function of real `k > 0`:
`t̃_n(k) = (1 - exp(-k * n / m)) ^ k` (`main.tex:143,179-189`). -/
noncomputable def approxFalsePositiveProbReal (m n k : ℝ) : ℝ :=
  (1 - Real.exp (-(k * n / m))) ^ k

/-- Exact false-positive probability of a Bloom filter of size `m` with `k` independent uniform
hash functions after `n` insertions, in terms of Stirling numbers of the second kind
(Equation `\eqref{ExactFPProb}`, `main.tex:153`):
`t_n = (1 / m ^ (k * (n + 1))) * ∑ i ∈ Icc 1 m, i ^ k * i! * choose m i * stirlingSecond (k * n) i`.
-/
noncomputable def exactFalsePositiveProb (m k n : ℕ) : ℝ :=
  (1 / (m : ℝ) ^ (k * (n + 1))) *
    ∑ i ∈ Finset.Icc 1 m,
      (i : ℝ) ^ k * (i.factorial : ℝ) * (m.choose i : ℝ) * (Nat.stirlingSecond (k * n) i : ℝ)

/-! ### Stirling Numbers of the Second Kind and Exact Combinatorial Derivation -/

private theorem factorial_mul_stirlingSecond_eq_alternating_sum (N i : ℕ) :
    ((i.factorial * Nat.stirlingSecond N i : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ (i - j) * (i.choose j : ℝ) * (j : ℝ) ^ N := by
  induction N generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.stirlingSecond_zero_succ, mul_zero, Nat.cast_zero]
      have hbin : ((1 : ℝ) + (-1 : ℝ)) ^ (i + 1) =
          ∑ j ∈ Finset.range (i + 2),
            (1 : ℝ) ^ j * (-1 : ℝ) ^ (i + 1 - j) * ((i + 1).choose j : ℝ) := by
        simpa [mul_assoc] using add_pow (1 : ℝ) (-1 : ℝ) (i + 1)
      have hzero : ((1 : ℝ) + (-1 : ℝ)) ^ (i + 1) = 0 := by
        norm_num
      rw [hzero] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [pow_zero]
  | succ N ih =>
    cases i with
    | zero =>
      simp
    | succ i =>
      have hrec :
          (((i + 1).factorial * Nat.stirlingSecond (N + 1) (i + 1) : ℕ) : ℝ) =
            ((i + 1 : ℕ) : ℝ) * (((i + 1).factorial * Nat.stirlingSecond N (i + 1) : ℕ) : ℝ) +
              ((i + 1 : ℕ) : ℝ) * ((i.factorial * Nat.stirlingSecond N i : ℕ) : ℝ) := by
        have hnat :
            (i + 1).factorial * Nat.stirlingSecond (N + 1) (i + 1) =
              (i + 1) * ((i + 1).factorial * Nat.stirlingSecond N (i + 1)) +
                (i + 1) * (i.factorial * Nat.stirlingSecond N i) := by
          rw [Nat.stirlingSecond_succ_succ, mul_add]
          congr 1
          · ring
          · rw [Nat.factorial_succ]
            ring
        exact_mod_cast hnat
      rw [hrec, ih (i + 1), ih i, Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_range_succ (f := fun j ↦
        (-1 : ℝ) ^ (i + 1 - j) * ((i + 1).choose j : ℝ) * (j : ℝ) ^ (N + 1))]
      rw [Finset.sum_range_succ (f := fun j ↦
        ((i + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (i + 1 - j) * ((i + 1).choose j : ℝ) * (j : ℝ) ^ N))]
      have hlast :
          ((i + 1 : ℕ) : ℝ) *
              ((-1 : ℝ) ^ (i + 1 - (i + 1)) * ((i + 1).choose (i + 1) : ℝ) *
                ((i + 1 : ℕ) : ℝ) ^ N) =
            (-1 : ℝ) ^ (i + 1 - (i + 1)) * ((i + 1).choose (i + 1) : ℝ) *
              ((i + 1 : ℕ) : ℝ) ^ (N + 1) := by
        simp [pow_succ]
        ring
      rw [add_right_comm, ← Finset.sum_add_distrib, hlast]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have habs : (i + 1) * i.choose j = (i + 1 - j) * (i + 1).choose j := by
        have hchoose := Nat.choose_mul_succ_eq i j
        linarith
      have habsR :
          ((i + 1 : ℕ) : ℝ) * (i.choose j : ℝ) =
            (((i + 1 : ℕ) : ℝ) - (j : ℝ)) * ((i + 1).choose j : ℝ) := by
        have hcast : (((i + 1) * i.choose j : ℕ) : ℝ) =
            (((i + 1 - j) * (i + 1).choose j : ℕ) : ℝ) := by exact_mod_cast habs
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hcast
        exact hcast
      have hsign : (-1 : ℝ) ^ (i + 1 - j) = -((-1 : ℝ) ^ (i - j)) := by
        have hexp : i + 1 - j = (i - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hsign, pow_succ]
      calc
        ((i + 1 : ℕ) : ℝ) * (-(-1 : ℝ) ^ (i - j) * ((i + 1).choose j : ℝ) * (j : ℝ) ^ N) +
            ((i + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (i - j) * (i.choose j : ℝ) * (j : ℝ) ^ N)
          = (-1 : ℝ) ^ (i - j) * (j : ℝ) ^ N *
              (((i + 1 : ℕ) : ℝ) * (i.choose j : ℝ) -
                ((i + 1 : ℕ) : ℝ) * ((i + 1).choose j : ℝ)) := by ring
        _ = (-1 : ℝ) ^ (i - j) * (j : ℝ) ^ N *
              ((((i + 1 : ℕ) : ℝ) - (j : ℝ)) * ((i + 1).choose j : ℝ) -
                ((i + 1 : ℕ) : ℝ) * ((i + 1).choose j : ℝ)) := by rw [habsR]
        _ = -(-1 : ℝ) ^ (i - j) * ((i + 1).choose j : ℝ) * ((j : ℝ) ^ N * (j : ℝ)) := by ring

/-- Explicit alternating-sum identity for Stirling numbers of the second kind
(Section 2.1, `main.tex:166-173`):
`{N \brace i} = (1 / i!) * ∑ j ∈ range (i + 1), (-1) ^ (i - j) * choose i j * j ^ N`. -/
theorem stirlingSecond_eq_alternating_sum (N i : ℕ) :
    (Nat.stirlingSecond N i : ℝ) =
      (1 / (i.factorial : ℝ)) *
        ∑ j ∈ Finset.range (i + 1),
          (-1 : ℝ) ^ (i - j) * (i.choose j : ℝ) * (j : ℝ) ^ N := by
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h := factorial_mul_stirlingSecond_eq_alternating_sum N i
  rw [Nat.cast_mul] at h
  rw [← h]
  field_simp [hfac]

/-- The number of surjective functions `Fin N → Fin i` equals `i! * stirlingSecond N i`. -/
theorem card_surjective_fin_eq (N i : ℕ) :
    (Finset.univ.filter (fun f : Fin N → Fin i ↦ Function.Surjective f)).card =
      i.factorial * Nat.stirlingSecond N i := by
  induction N generalizing i with
  | zero =>
    cases i with
    | zero =>
      have h : (Finset.univ.filter (fun f : Fin 0 → Fin 0 ↦ Function.Surjective f)) =
          Finset.univ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro y
        exact Fin.elim0 y
      rw [h]
      simp
    | succ i =>
      have h : (Finset.univ.filter (fun f : Fin 0 → Fin (i + 1) ↦ Function.Surjective f)) = ∅ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hf
        obtain ⟨x, _⟩ := hf 0
        exact Fin.elim0 x
      rw [h]
      simp [Nat.stirlingSecond_zero_succ]
  | succ N ih =>
    cases i with
    | zero =>
      have h : (Finset.univ.filter (fun f : Fin (N + 1) → Fin 0 ↦ Function.Surjective f)) = ∅ := by
        ext f
        exact Fin.elim0 (f 0)
      rw [h]
      simp [Nat.stirlingSecond_succ_zero]
    | succ i =>
      let split : (Fin (N + 1) → Fin (i + 1)) ≃ (Fin N → Fin (i + 1)) × Fin (i + 1) :=
        { toFun := fun f ↦ (fun a ↦ f a.castSucc, f (Fin.last N))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun f ↦ by
            funext a
            refine Fin.lastCases ?_ (fun b ↦ ?_) a
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          right_inv := fun p ↦ by
            refine Prod.ext (funext fun a ↦ ?_) ?_
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last] }
      let A : Finset ((Fin N → Fin (i + 1)) × Fin (i + 1)) :=
        (Finset.univ.filter fun g : Fin N → Fin (i + 1) ↦ Function.Surjective g) ×ˢ Finset.univ
      let B : Finset ((Fin N → Fin (i + 1)) × Fin (i + 1)) :=
        Finset.univ.biUnion fun y : Fin (i + 1) ↦
          (Finset.univ.filter fun h : Fin N → Fin i ↦ Function.Surjective h).image
            fun h ↦ (y.succAbove ∘ h, y)
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro p hpA hpB
        simp only [A, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hpA
        simp only [B, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
          true_and] at hpB
        obtain ⟨y, h, _, hp_eq⟩ := hpB
        obtain ⟨a, ha⟩ := hpA p.2
        have hp1 : p.1 = y.succAbove ∘ h := congrArg Prod.fst hp_eq.symm
        have hp2 : p.2 = y := congrArg Prod.snd hp_eq.symm
        rw [hp1, hp2] at ha
        exact Fin.succAbove_ne y (h a) ha
      have hcard_map :
          (Finset.univ.filter (fun f : Fin (N + 1) → Fin (i + 1) ↦ Function.Surjective f)).card =
            (A ∪ B).card := by
        refine Finset.card_bij (fun f _ ↦ split f) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          rw [Finset.mem_union]
          by_cases hg : Function.Surjective (fun a : Fin N ↦ f a.castSucc)
          · left
            simp [A, split, hg]
          · right
            simp only [B, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
              true_and]
            refine ⟨f (Fin.last N), ?_⟩
            have hmiss : ∀ a : Fin N, f a.castSucc ≠ f (Fin.last N) := by
              intro a ha
              apply hg
              intro z
              obtain ⟨b, hb⟩ := hf z
              refine Fin.lastCases ?_ (fun c ↦ ?_) b hb
              · intro hlast
                exact ⟨a, ha.trans hlast⟩
              · intro hc
                exact ⟨c, hc⟩
            have hpred : ∀ a : Fin N, ∃ c : Fin i, (f (Fin.last N)).succAbove c = f a.castSucc :=
              fun a ↦ Fin.exists_succAbove_eq (hmiss a)
            choose h hh using hpred
            refine ⟨h, ?_, ?_⟩
            · intro c
              obtain ⟨b, hb⟩ := hf ((f (Fin.last N)).succAbove c)
              refine Fin.lastCases ?_ (fun a ↦ ?_) b hb
              · intro hlast
                exact absurd hlast.symm (Fin.succAbove_ne _ c)
              · intro ha
                exact ⟨a, Fin.succAbove_right_injective ((hh a).trans ha)⟩
            · exact Prod.ext (funext fun a ↦ hh a) rfl
        · intro f₁ _ f₂ _ heq
          exact split.injective heq
        · intro p hp
          refine ⟨split.symm p, ?_, split.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finset.mem_union] at hp
          rcases hp with hpA | hpB
          · simp only [A, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
              and_true] at hpA
            intro z
            obtain ⟨a, ha⟩ := hpA z
            exact ⟨a.castSucc, by simp [split, Fin.snoc_castSucc, ha]⟩
          · simp only [B, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
              true_and] at hpB
            obtain ⟨y, h, hsurj, rfl⟩ := hpB
            intro z
            by_cases hzy : z = y
            · subst hzy
              exact ⟨Fin.last N, by simp [split, Fin.snoc_last]⟩
            · obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hzy
              obtain ⟨a, ha⟩ := hsurj c
              refine ⟨a.castSucc, ?_⟩
              simp [split, Fin.snoc_castSucc, ha, hc]
      have hcardA : A.card = (i + 1).factorial * Nat.stirlingSecond N (i + 1) * (i + 1) := by
        simp [A, ih (i + 1)]
      have hcardB : B.card = (i + 1) * (i.factorial * Nat.stirlingSecond N i) := by
        rw [Finset.card_biUnion]
        · have hterm : ∀ y : Fin (i + 1),
              ((Finset.univ.filter fun h : Fin N → Fin i ↦ Function.Surjective h).image
                fun h ↦ (y.succAbove ∘ h, y)).card = i.factorial * Nat.stirlingSecond N i := by
            intro y
            rw [Finset.card_image_of_injective]
            · exact ih i
            · intro h₁ h₂ heq
              have hcomp : y.succAbove ∘ h₁ = y.succAbove ∘ h₂ := congrArg Prod.fst heq
              funext a
              exact Fin.succAbove_right_injective (congrFun hcomp a)
          simp [hterm]
        · intro y₁ _ y₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          simp only [Finset.mem_image] at hp₁ hp₂
          obtain ⟨_, _, rfl⟩ := hp₁
          obtain ⟨_, _, heq⟩ := hp₂
          exact hne (congrArg Prod.snd heq).symm
      rw [hcard_map, Finset.card_union_of_disjoint hdisj, hcardA, hcardB,
        Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

/-- The number of functions `h : Fin N → Fin m` whose image has cardinality `i` equals
`m.choose i * i! * stirlingSecond N i`. -/
theorem card_image_eq_stirlingSecond (m N i : ℕ) :
    (Finset.univ.filter (fun h : Fin N → Fin m ↦ (Finset.univ.image h).card = i)).card =
      m.choose i * i.factorial * Nat.stirlingSecond N i := by
  let part : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard i
  have hfiber : ∀ S ∈ part,
      (Finset.univ.filter (fun h : Fin N → Fin m ↦ Finset.univ.image h = S)).card =
        i.factorial * Nat.stirlingSecond N i := by
    intro S hS
    have hScard : S.card = i := (Finset.mem_powersetCard.mp hS).2
    let e : S ≃ Fin i := Fintype.equivFinOfCardEq (by simp [hScard])
    rw [← card_surjective_fin_eq N i]
    refine Finset.card_bij
      (fun h hh ↦ fun a ↦ e ⟨h a, by
        have hEq : Finset.univ.image h = S := (Finset.mem_filter.mp hh).2
        rw [← hEq]
        exact Finset.mem_image_of_mem h (Finset.mem_univ a)⟩)
      ?_ ?_ ?_
    · intro h hh
      have hEq : Finset.univ.image h = S := (Finset.mem_filter.mp hh).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro y
      have hmem : (e.symm y).1 ∈ Finset.univ.image h := by
        rw [hEq]
        exact (e.symm y).2
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
      refine ⟨a, ?_⟩
      dsimp only
      have hsub : (⟨h a, by rw [← hEq]; exact Finset.mem_image_of_mem h (Finset.mem_univ a)⟩ :
          S) = e.symm y := Subtype.ext ha
      rw [hsub, Equiv.apply_symm_apply]
    · intro h₁ _ h₂ _ heq
      funext a
      have ha := e.injective (congrFun heq a)
      exact congrArg Subtype.val ha
    · intro g hg
      have hgsurj : Function.Surjective g := (Finset.mem_filter.mp hg).2
      refine ⟨fun a ↦ (e.symm (g a)).1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext b
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          exact (e.symm (g a)).2
        · intro hb
          obtain ⟨a, ha⟩ := hgsurj (e ⟨b, hb⟩)
          refine ⟨a, ?_⟩
          rw [ha, Equiv.symm_apply_apply]
      · funext a
        simp
  have hbiUnion :
      Finset.univ.filter (fun h : Fin N → Fin m ↦ (Finset.univ.image h).card = i) =
        part.biUnion fun S ↦
          Finset.univ.filter fun h : Fin N → Fin m ↦ Finset.univ.image h = S := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, part,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hc
      exact ⟨Finset.univ.image h, hc, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact hS
  rw [hbiUnion, Finset.card_biUnion]
  · calc
      ∑ S ∈ part, (Finset.univ.filter (fun h : Fin N → Fin m ↦ Finset.univ.image h = S)).card
        = ∑ _S ∈ part, i.factorial * Nat.stirlingSecond N i :=
          Finset.sum_congr rfl hfiber
      _ = part.card * (i.factorial * Nat.stirlingSecond N i) := by
          simp
      _ = m.choose i * i.factorial * Nat.stirlingSecond N i := by
          simp [part, Finset.card_powersetCard, mul_assoc]
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro h h₁ h₂
    have e₁ : Finset.univ.image h = S₁ := (Finset.mem_filter.mp h₁).2
    have e₂ : Finset.univ.image h = S₂ := (Finset.mem_filter.mp h₂).2
    exact hne (e₁.symm.trans e₂)

/-- **Conditional false-positive probability given `B` active bits** (Section 2.1, `main.tex:177`):
for any Bloom filter `bf` of size `m`, the fraction of `k`-tuples of query hash positions
`q : Fin k → Fin m` landing entirely inside `bf.activeBits` equals `(bf.bitCount / m) ^ k`. -/
theorem conditionalFalsePositiveProb_eq {E : Type*} {m k : ℕ} (bf : BloomFilter E m k) :
    ((Finset.univ.filter (fun q : Fin k → Fin m ↦ ∀ a, bf.bits (q a) = true)).card : ℝ) /
        (m : ℝ) ^ k =
      ((bf.bitCount : ℝ) / (m : ℝ)) ^ k := by
  have hcard :
      (Finset.univ.filter (fun q : Fin k → Fin m ↦ ∀ a, bf.bits (q a) = true)).card =
        bf.bitCount ^ k := by
    let e : {q : Fin k → Fin m // ∀ a, bf.bits (q a) = true} ≃ (Fin k → bf.activeBits) :=
      { toFun := fun q a ↦ ⟨q.1 a, BloomFilter.mem_activeBits.mpr (q.2 a)⟩
        invFun := fun f ↦ ⟨fun a ↦ (f a).1, fun a ↦ BloomFilter.mem_activeBits.mp (f a).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    calc
      (Finset.univ.filter (fun q : Fin k → Fin m ↦ ∀ a, bf.bits (q a) = true)).card
        = Fintype.card {q : Fin k → Fin m // ∀ a, bf.bits (q a) = true} := by
          rw [Fintype.card_subtype]
      _ = Fintype.card (Fin k → bf.activeBits) := Fintype.card_congr e
      _ = bf.activeBits.card ^ k := by
          simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      _ = bf.bitCount ^ k := by rw [bf.bitCount_eq_card_activeBits]
  rw [hcard, Nat.cast_pow, div_pow]

/-- Exact combinatorial identity expressing `exactFalsePositiveProb m k n` as the uniform average
of `(#(im h) / m) ^ k` over all hash placements `h : Fin (k * n) → Fin m`. -/
theorem exactFalsePositiveProb_eq_avg_pow {m k n : ℕ} (hm : 0 < m) (hk : 0 < k) :
    exactFalsePositiveProb m k n =
      (1 / (m : ℝ) ^ (k * n)) *
        ∑ h : Fin (k * n) → Fin m, (((Finset.univ.image h).card : ℝ) / (m : ℝ)) ^ k := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_nat :
      ∑ h : Fin (k * n) → Fin m, (Finset.univ.image h).card ^ k =
        ∑ i ∈ Finset.Icc 1 m,
          i ^ k * i.factorial * m.choose i * Nat.stirlingSecond (k * n) i := by
    have hrange :
        ∑ h : Fin (k * n) → Fin m, (Finset.univ.image h).card ^ k =
          ∑ i ∈ Finset.range (m + 1),
            i ^ k * (Finset.univ.filter fun h : Fin (k * n) → Fin m ↦
              (Finset.univ.image h).card = i).card := by
      have hmaps : ∀ h ∈ (Finset.univ : Finset (Fin (k * n) → Fin m)),
          (Finset.univ.image h).card ∈ Finset.range (m + 1) := by
        intro h _
        rw [Finset.mem_range, Nat.lt_succ_iff]
        calc
          (Finset.univ.image h).card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = m := Fintype.card_fin m
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        ∑ h ∈ Finset.univ.filter (fun h : Fin (k * n) → Fin m ↦ (Finset.univ.image h).card = i),
            (Finset.univ.image h).card ^ k
          = ∑ _h ∈ Finset.univ.filter (fun h : Fin (k * n) → Fin m ↦
              (Finset.univ.image h).card = i), i ^ k := by
            refine Finset.sum_congr rfl fun h hh ↦ ?_
            rw [(Finset.mem_filter.mp hh).2]
        _ = (Finset.univ.filter fun h : Fin (k * n) → Fin m ↦
              (Finset.univ.image h).card = i).card * i ^ k := by simp
        _ = i ^ k * (Finset.univ.filter fun h : Fin (k * n) → Fin m ↦
              (Finset.univ.image h).card = i).card := mul_comm _ _
    rw [hrange]
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), zero_pow hk.ne', zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [card_image_eq_stirlingSecond]
    ring
  have hsum_real :
      ∑ h : Fin (k * n) → Fin m, ((Finset.univ.image h).card : ℝ) ^ k =
        ∑ i ∈ Finset.Icc 1 m,
          (i : ℝ) ^ k * (i.factorial : ℝ) * (m.choose i : ℝ) *
            (Nat.stirlingSecond (k * n) i : ℝ) := by
    have hcast :
        ((∑ h : Fin (k * n) → Fin m, (Finset.univ.image h).card ^ k : ℕ) : ℝ) =
          ((∑ i ∈ Finset.Icc 1 m,
            i ^ k * i.factorial * m.choose i * Nat.stirlingSecond (k * n) i : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hcast
  unfold exactFalsePositiveProb
  rw [← hsum_real]
  simp_rw [div_pow, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hexp : (m : ℝ) ^ (k * (n + 1)) = (m : ℝ) ^ (k * n) * (m : ℝ) ^ k := by
    rw [mul_add, mul_one, pow_add]
  rw [hexp]
  ring

/-- **Combinatorial derivation of Equation `\eqref{ExactFPProb}`** (`main.tex:153`):
under independent uniform hash placements `h : Fin (k * n) → Fin m` for `n` inserted elements and
`q : Fin k → Fin m` for a fresh queried element, the exact fraction of pairs `(h, q)` causing a
false positive (`∀ a, q a ∈ im h`) equals `exactFalsePositiveProb m k n`. -/
theorem exactFalsePositiveProb_eq_uniform_prob {m k n : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ((Finset.univ.filter
        (fun p : (Fin (k * n) → Fin m) × (Fin k → Fin m) ↦
          ∀ a : Fin k, p.2 a ∈ Finset.univ.image p.1)).card : ℝ) /
        (m : ℝ) ^ (k * (n + 1)) =
      exactFalsePositiveProb m k n := by
  have hcount :
      (Finset.univ.filter
        (fun p : (Fin (k * n) → Fin m) × (Fin k → Fin m) ↦
          ∀ a : Fin k, p.2 a ∈ Finset.univ.image p.1)).card =
        ∑ h : Fin (k * n) → Fin m, (Finset.univ.image h).card ^ k := by
    have hpart :
        Finset.univ.filter
            (fun p : (Fin (k * n) → Fin m) × (Fin k → Fin m) ↦
              ∀ a : Fin k, p.2 a ∈ Finset.univ.image p.1) =
          (Finset.univ : Finset (Fin (k * n) → Fin m)).biUnion fun h ↦
            (Finset.univ.filter fun q : Fin k → Fin m ↦
              ∀ a : Fin k, q a ∈ Finset.univ.image h).image fun q ↦ (h, q) := by
      ext ⟨h, q⟩
      simp
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ heq ↦ congrArg Prod.snd heq)]
      let S := Finset.univ.image h
      let e : {q : Fin k → Fin m // ∀ a : Fin k, q a ∈ S} ≃ (Fin k → S) :=
        { toFun := fun q a ↦ ⟨q.1 a, q.2 a⟩
          invFun := fun f ↦ ⟨fun a ↦ (f a).1, fun a ↦ (f a).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      calc
        (Finset.univ.filter fun q : Fin k → Fin m ↦ ∀ a : Fin k, q a ∈ S).card
          = Fintype.card {q : Fin k → Fin m // ∀ a : Fin k, q a ∈ S} := by
            rw [Fintype.card_subtype]
        _ = Fintype.card (Fin k → S) := Fintype.card_congr e
        _ = S.card ^ k := by simp
    · intro h₁ _ h₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact hne (congrArg Prod.fst heq).symm
  rw [hcount, exactFalsePositiveProb_eq_avg_pow hm hk]
  have hexp : (m : ℝ) ^ (k * (n + 1)) = (m : ℝ) ^ (k * n) * (m : ℝ) ^ k := by
    rw [mul_add, mul_one, pow_add]
  simp_rw [div_pow, div_eq_mul_inv]
  rw [← Finset.sum_mul, hexp, Nat.cast_sum]
  simp_rw [Nat.cast_pow]
  ring

/-! ### Exact vs. Approximate False Positive Probabilities and Monotonicity -/

/-- Uniform average of the occupied-bit fraction `#(im h) / m` over all `h : Fin N → Fin m`
equals `1 - (1 - 1 / m) ^ N` (confirming `t = 1 - (1 - 1 / m) ^ (k * n)` at `main.tex:134`). -/
theorem avg_occupied_ratio_eq_bitOneProb {m k n : ℕ} (hm : 0 < m) :
    (1 / (m : ℝ) ^ (k * n)) *
        ∑ h : Fin (k * n) → Fin m, ((Finset.univ.image h).card : ℝ) / (m : ℝ) =
      bitOneProb m k n := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set N := k * n
  have hsum_nat :
      ∑ h : Fin N → Fin m, (Finset.univ.image h).card = m * (m ^ N - (m - 1) ^ N) := by
    have hswap :
        ∑ h : Fin N → Fin m, (Finset.univ.image h).card =
          ∑ b : Fin m,
            (Finset.univ.filter fun h : Fin N → Fin m ↦ b ∈ Finset.univ.image h).card := by
      calc
        ∑ h : Fin N → Fin m, (Finset.univ.image h).card
          = ∑ h : Fin N → Fin m, ∑ b : Fin m, if b ∈ Finset.univ.image h then 1 else 0 := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            simp [Finset.sum_boole]
        _ = ∑ b : Fin m, ∑ h : Fin N → Fin m, if b ∈ Finset.univ.image h then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ b : Fin m,
              (Finset.univ.filter fun h : Fin N → Fin m ↦ b ∈ Finset.univ.image h).card := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp [Finset.sum_boole]
    rw [hswap]
    have hbit : ∀ b : Fin m,
        (Finset.univ.filter fun h : Fin N → Fin m ↦ b ∈ Finset.univ.image h).card =
          m ^ N - (m - 1) ^ N := by
      intro b
      have hcompl :
          (Finset.univ.filter fun h : Fin N → Fin m ↦ b ∈ Finset.univ.image h).card +
            (Finset.univ.filter fun h : Fin N → Fin m ↦ b ∉ Finset.univ.image h).card = m ^ N := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin N → Fin m)))
          (p := fun h ↦ b ∈ Finset.univ.image h)
        simpa using h
      have hmiss :
          (Finset.univ.filter fun h : Fin N → Fin m ↦ b ∉ Finset.univ.image h).card =
            (m - 1) ^ N := by
        let e : {h : Fin N → Fin m // b ∉ Finset.univ.image h} ≃
            (Fin N → {x : Fin m // x ≠ b}) :=
          { toFun := fun h a ↦
              ⟨h.1 a, fun hEq ↦ h.2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hEq⟩)⟩
            invFun := fun g ↦ ⟨fun a ↦ (g a).1, by
              intro hmem
              obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
              exact (g a).2 ha⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        calc
          (Finset.univ.filter fun h : Fin N → Fin m ↦ b ∉ Finset.univ.image h).card
            = Fintype.card {h : Fin N → Fin m // b ∉ Finset.univ.image h} := by
              rw [Fintype.card_subtype]
          _ = Fintype.card (Fin N → {x : Fin m // x ≠ b}) := Fintype.card_congr e
          _ = (Fintype.card {x : Fin m // x ≠ b}) ^ N := by simp
          _ = (m - 1) ^ N := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      omega
    simp only [hbit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpow_le : (m - 1) ^ N ≤ m ^ N := Nat.pow_le_pow_left (Nat.sub_le m 1) N
  have hsum_real :
      ∑ h : Fin N → Fin m, ((Finset.univ.image h).card : ℝ) =
        (m : ℝ) * ((m : ℝ) ^ N - ((m : ℝ) - 1) ^ N) := by
    have hcast : ((∑ h : Fin N → Fin m, (Finset.univ.image h).card : ℕ) : ℝ) =
        ((m * (m ^ N - (m - 1) ^ N) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub hm, Nat.cast_one] at hcast
    exact hcast
  unfold bitOneProb
  rw [← Finset.sum_div, hsum_real]
  have hdiv : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
    field_simp [hm_ne]
  rw [← hdiv, div_pow]
  dsimp only [N]
  field_simp [hm_ne]

/-- **Jensen's inequality bound**: the exact false-positive probability is always at least the
independence-heuristic probability `(1 - (1 - 1 / m) ^ (k * n)) ^ k` (Christensen et al. 2010,
cited at `main.tex:150,175`). -/
theorem approxFalsePositiveProbIndep_le_exactFalsePositiveProb {m k n : ℕ}
    (hm : 0 < m) (hk : 0 < k) :
    approxFalsePositiveProbIndep m k n ≤ exactFalsePositiveProb m k n := by
  rw [exactFalsePositiveProb_eq_avg_pow hm hk]
  unfold approxFalsePositiveProbIndep
  rw [← avg_occupied_ratio_eq_bitOneProb (k := k) (n := n) hm]
  have hmN_pos : (0 : ℝ) < (m : ℝ) ^ (k * n) := by positivity
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ k) := convexOn_pow k
  have h := hconv.map_sum_le
    (t := (Finset.univ : Finset (Fin (k * n) → Fin m)))
    (w := fun _ ↦ (1 : ℝ) / (m : ℝ) ^ (k * n))
    (p := fun h ↦ ((Finset.univ.image h).card : ℝ) / (m : ℝ))
    (fun _ _ ↦ by positivity)
    (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      field_simp [hmN_pos.ne'])
    (fun _ _ ↦ Set.mem_Ici.mpr (by positivity))
  simpa only [smul_eq_mul, ← Finset.mul_sum] using h

/-- The exponential approximation `t̃_n` is always bounded above by the independence-heuristic
formula `t_n^{ind}`, strictly whenever `m ≥ 1, k ≥ 1, n ≥ 1`. -/
theorem approxFalsePositiveProb_lt_approxFalsePositiveProbIndep {m k n : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) :
    approxFalsePositiveProb m k n < approxFalsePositiveProbIndep m k n := by
  unfold approxFalsePositiveProb approxFalsePositiveProbIndep bitOneProb
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbase_nonneg : 0 ≤ 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]
      exact_mod_cast hm
    linarith
  have hlt_exp : 1 - 1 / (m : ℝ) < Real.exp (-(1 / (m : ℝ))) := by
    have hne : -(1 / (m : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      linarith
    have h := Real.add_one_lt_exp hne
    linarith
  have hkn_pos : 0 < k * n := Nat.mul_pos hk hn
  have hpow_lt : (1 - 1 / (m : ℝ)) ^ (k * n) < (Real.exp (-(1 / (m : ℝ)))) ^ (k * n) :=
    pow_lt_pow_left₀ hlt_exp hbase_nonneg hkn_pos.ne'
  have hexp_eq :
      (Real.exp (-(1 / (m : ℝ)))) ^ (k * n) =
        Real.exp (-(((k * n : ℕ) : ℝ) / (m : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp_eq] at hpow_lt
  have hbase2_nonneg : 0 ≤ 1 - Real.exp (-(((k * n : ℕ) : ℝ) / (m : ℝ))) := by
    have hle1 : Real.exp (-(((k * n : ℕ) : ℝ) / (m : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ ((k * n : ℕ) : ℝ) / (m : ℝ) := by positivity
      linarith
    linarith
  exact pow_lt_pow_left₀ (by linarith) hbase2_nonneg hk.ne'

/-- **Exact false-positive probability strictly exceeds `t̃_n`** (Section 2.1, `main.tex:175`):
for all `m ≥ 1`, `k ≥ 1`, and `n ≥ 1`, `t̃_n < t_n`. -/
theorem approxFalsePositiveProb_lt_exactFalsePositiveProb {m k n : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) :
    approxFalsePositiveProb m k n < exactFalsePositiveProb m k n :=
  (approxFalsePositiveProb_lt_approxFalsePositiveProbIndep hm hk hn).trans_le
    (approxFalsePositiveProbIndep_le_exactFalsePositiveProb hm hk)

/-- At `n = 0` (empty filter) with `k ≥ 1`, the exponential approximation is `0`. -/
@[simp]
theorem approxFalsePositiveProb_zero {m k : ℕ} (hk : 0 < k) :
    approxFalsePositiveProb m k 0 = 0 := by
  simp [approxFalsePositiveProb, zero_pow hk.ne']

/-- At `n = 0` (empty filter), the exact false-positive probability is `0`
(`t_0 = 0`, `main.tex:424`). -/
@[simp]
theorem exactFalsePositiveProb_zero (m k : ℕ) :
    exactFalsePositiveProb m k 0 = 0 := by
  unfold exactFalsePositiveProb
  have hsum : ∑ i ∈ Finset.Icc 1 m,
      (i : ℝ) ^ k * (i.factorial : ℝ) * (m.choose i : ℝ) *
        (Nat.stirlingSecond (k * 0) i : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    cases i with
    | zero => omega
    | succ j => simp [Nat.stirlingSecond_zero_succ]
  rw [hsum, mul_zero]

/-- For all `m ≥ 1`, `k ≥ 1`, and `n : ℕ`, `t̃_n ≤ t_n` (with equality at `n = 0`). -/
theorem approxFalsePositiveProb_le_exactFalsePositiveProb {m k n : ℕ}
    (hm : 0 < m) (hk : 0 < k) :
    approxFalsePositiveProb m k n ≤ exactFalsePositiveProb m k n := by
  cases n with
  | zero => simp [hk]
  | succ n => exact (approxFalsePositiveProb_lt_exactFalsePositiveProb hm hk (Nat.succ_pos n)).le

/-- `t̃_n` is always nonnegative. -/
theorem approxFalsePositiveProb_nonneg (m k n : ℕ) :
    0 ≤ approxFalsePositiveProb m k n := by
  unfold approxFalsePositiveProb
  have hle : Real.exp (-(((k * n : ℕ) : ℝ) / (m : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ ((k * n : ℕ) : ℝ) / (m : ℝ) := by positivity
    linarith
  exact pow_nonneg (by linarith) k

/-- For `m ≥ 1`, `k ≥ 1`, and `n ≥ 1`, `t̃_n > 0`. -/
theorem approxFalsePositiveProb_pos {m k n : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) :
    0 < approxFalsePositiveProb m k n := by
  unfold approxFalsePositiveProb
  have hlt : Real.exp (-(((k * n : ℕ) : ℝ) / (m : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < ((k * n : ℕ) : ℝ) / (m : ℝ) := by positivity
    linarith
  exact pow_pos (by linarith) k

/-- For `k ≥ 1`, `t̃_n < 1` for all `m, n`. -/
theorem approxFalsePositiveProb_lt_one {m k n : ℕ} (hk : 0 < k) :
    approxFalsePositiveProb m k n < 1 := by
  unfold approxFalsePositiveProb
  have hexp_pos : 0 < Real.exp (-(((k * n : ℕ) : ℝ) / (m : ℝ))) := Real.exp_pos _
  have hbase_nonneg : 0 ≤ 1 - Real.exp (-(((k * n : ℕ) : ℝ) / (m : ℝ))) := by
    have hle : Real.exp (-(((k * n : ℕ) : ℝ) / (m : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ ((k * n : ℕ) : ℝ) / (m : ℝ) := by positivity
      linarith
    linarith
  have hlt : 1 - Real.exp (-(((k * n : ℕ) : ℝ) / (m : ℝ))) < 1 := by linarith
  simpa using pow_lt_pow_left₀ hlt hbase_nonneg hk.ne'

/-- For fixed `m ≥ 1` and `k ≥ 1`, `n ↦ t̃_n` is strictly increasing (`main.tex:223,424`). -/
theorem approxFalsePositiveProb_strictMono {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    StrictMono (approxFalsePositiveProb m k) := by
  intro n₁ n₂ hlt
  unfold approxFalsePositiveProb
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_lt : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hlt
  have harg : -(((k * n₂ : ℕ) : ℝ) / (m : ℝ)) < -(((k * n₁ : ℕ) : ℝ) / (m : ℝ)) := by
    push_cast
    have hmul : (k : ℝ) * (n₁ : ℝ) < (k : ℝ) * (n₂ : ℝ) := mul_lt_mul_of_pos_left hn_lt hk_pos
    have hdiv := div_lt_div_of_pos_right hmul hm_pos
    linarith
  have hexp_lt :
      Real.exp (-(((k * n₂ : ℕ) : ℝ) / (m : ℝ))) <
        Real.exp (-(((k * n₁ : ℕ) : ℝ) / (m : ℝ))) :=
    Real.exp_lt_exp.mpr harg
  have hbase_nonneg : 0 ≤ 1 - Real.exp (-(((k * n₁ : ℕ) : ℝ) / (m : ℝ))) := by
    have hle : Real.exp (-(((k * n₁ : ℕ) : ℝ) / (m : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ ((k * n₁ : ℕ) : ℝ) / (m : ℝ) := by positivity
      linarith
    linarith
  exact pow_lt_pow_left₀ (by linarith) hbase_nonneg hk.ne'

/-- `t_n` is always nonnegative. -/
theorem exactFalsePositiveProb_nonneg (m k n : ℕ) :
    0 ≤ exactFalsePositiveProb m k n := by
  unfold exactFalsePositiveProb
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- For `m ≥ 2` and `k ≥ 1`, `t_n < 1` for every `n`. -/
theorem exactFalsePositiveProb_lt_one {m k n : ℕ} (hm : 2 ≤ m) (hk : 0 < k) :
    exactFalsePositiveProb m k n < 1 := by
  have hm_pos : 0 < m := by omega
  rw [exactFalsePositiveProb_eq_avg_pow hm_pos hk]
  have hmN_pos : (0 : ℝ) < (m : ℝ) ^ (k * n) := by positivity
  rw [one_div, inv_mul_lt_iff₀ hmN_pos, mul_one]
  have hsum_one :
      (m : ℝ) ^ (k * n) = ∑ _h : Fin (k * n) → Fin m, (1 : ℝ) := by
    simp
  rw [hsum_one]
  refine Finset.sum_lt_sum (fun h _ ↦ ?_) ?_
  · have hcard_le : ((Finset.univ.image h).card : ℝ) ≤ (m : ℝ) := by
      have hnat : (Finset.univ.image h).card ≤ m := by
        calc
          (Finset.univ.image h).card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = m := Fintype.card_fin m
      exact_mod_cast hnat
    have hdiv_le : ((Finset.univ.image h).card : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr hcard_le
    exact pow_le_one₀ (by positivity) hdiv_le
  · refine ⟨fun _ ↦ ⟨0, hm_pos⟩, Finset.mem_univ _, ?_⟩
    have hsub : Finset.univ.image (fun _ : Fin (k * n) ↦ (⟨0, hm_pos⟩ : Fin m)) ⊆
        {⟨0, hm_pos⟩} := by
      intro x hx
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
      simp
    have hcard_le1 :
        (Finset.univ.image (fun _ : Fin (k * n) ↦ (⟨0, hm_pos⟩ : Fin m))).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hlt_m :
        ((Finset.univ.image (fun _ : Fin (k * n) ↦ (⟨0, hm_pos⟩ : Fin m))).card : ℝ) < (m : ℝ) := by
      have hnat : (Finset.univ.image (fun _ : Fin (k * n) ↦ (⟨0, hm_pos⟩ : Fin m))).card < m := by
        omega
      exact_mod_cast hnat
    have hdiv_lt :
        ((Finset.univ.image (fun _ : Fin (k * n) ↦ (⟨0, hm_pos⟩ : Fin m))).card : ℝ) / (m : ℝ) <
          1 := (div_lt_one (by positivity)).mpr hlt_m
    simpa using pow_lt_pow_left₀ hdiv_lt (by positivity) hk.ne'

/-- For fixed `m ≥ 1` and `k ≥ 1`, the exact false-positive probability `n ↦ t_n` is monotone
nondecreasing (`main.tex:223,424`). -/
theorem exactFalsePositiveProb_mono {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Monotone (exactFalsePositiveProb m k) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [exactFalsePositiveProb_eq_avg_pow hm hk, exactFalsePositiveProb_eq_avg_pow hm hk]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let e : Fin (k * (n + 1)) ≃ Fin (k * n) ⊕ Fin k :=
    (finCongr (by ring : k * (n + 1) = k * n + k)).trans finSumFinEquiv.symm
  let split : (Fin (k * (n + 1)) → Fin m) ≃ (Fin (k * n) → Fin m) × (Fin k → Fin m) :=
    (Equiv.arrowCongr e (Equiv.refl (Fin m))).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hsum_split :
      ∑ h : Fin (k * (n + 1)) → Fin m, (((Finset.univ.image h).card : ℝ) / (m : ℝ)) ^ k =
        ∑ p : (Fin (k * n) → Fin m) × (Fin k → Fin m),
          (((Finset.univ.image (split.symm p)).card : ℝ) / (m : ℝ)) ^ k :=
    Fintype.sum_equiv split _ _ fun h ↦ by simp
  rw [hsum_split, Fintype.sum_prod_type]
  have hle_sum :
      ∑ h : Fin (k * n) → Fin m, ∑ _g : Fin k → Fin m,
          (((Finset.univ.image h).card : ℝ) / (m : ℝ)) ^ k ≤
        ∑ h : Fin (k * n) → Fin m, ∑ g : Fin k → Fin m,
          (((Finset.univ.image (split.symm (h, g))).card : ℝ) / (m : ℝ)) ^ k := by
    refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun g _ ↦ ?_
    have hsub : Finset.univ.image h ⊆ Finset.univ.image (split.symm (h, g)) := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨e.symm (Sum.inl a), Finset.mem_univ _, ?_⟩
      simp [split]
    have hcard_le : ((Finset.univ.image h).card : ℝ) ≤
        ((Finset.univ.image (split.symm (h, g))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hcard_le hm_pos.le) k
  have hconst :
      ∑ h : Fin (k * n) → Fin m, ∑ _g : Fin k → Fin m,
          (((Finset.univ.image h).card : ℝ) / (m : ℝ)) ^ k =
        (m : ℝ) ^ k *
          ∑ h : Fin (k * n) → Fin m, (((Finset.univ.image h).card : ℝ) / (m : ℝ)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  have hexp : (m : ℝ) ^ (k * (n + 1)) = (m : ℝ) ^ (k * n) * (m : ℝ) ^ k := by
    rw [mul_add, mul_one, pow_add]
  set S : ℝ :=
    ∑ h : Fin (k * n) → Fin m, (((Finset.univ.image h).card : ℝ) / (m : ℝ)) ^ k
  have hmul :
      (1 / (m : ℝ) ^ (k * (n + 1))) * ((m : ℝ) ^ k * S) ≤
        (1 / (m : ℝ) ^ (k * (n + 1))) *
          ∑ h : Fin (k * n) → Fin m, ∑ g : Fin k → Fin m,
            (((Finset.univ.image (split.symm (h, g))).card : ℝ) / (m : ℝ)) ^ k := by
    rw [← hconst]
    exact mul_le_mul_of_nonneg_left hle_sum (by positivity)
  have hlhs :
      (1 / (m : ℝ) ^ (k * n)) * S =
        (1 / (m : ℝ) ^ (k * (n + 1))) * ((m : ℝ) ^ k * S) := by
    rw [hexp]
    have hmk : (m : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hmk]
  rw [hlhs]
  exact hmul

/-! ### Optimal Number of Hash Functions `k` and Bit-Array Size `m` (Equations (3)–(4)) -/

/-- Optimal continuous number of hash functions `k = (m / n) * ln 2` minimizing `t̃_n(k)`
(Equation `\eqref{koptim}`, `main.tex:181`). -/
noncomputable def optimalHashCount (m n : ℝ) : ℝ :=
  (m / n) * Real.log 2

/-- Optimal continuous Bloom-filter bit size `m = -n * ln(t) / (ln 2)^2` achieving target
false-positive probability `t` at optimal hash count (Equation `\eqref{mopt}`, `main.tex:186`). -/
noncomputable def optimalBitSize (n t : ℝ) : ℝ :=
  -(n * Real.log t) / (Real.log 2) ^ 2

/-- At the optimal hash count `k = (m / n) * ln 2`, the expected fraction of `1`-bits
`1 - exp(-k n / m)` equals `1 / 2` (Section 2.1, `main.tex:179`). -/
theorem optimalFillRatio_eq_half {m n : ℝ} (hm : m ≠ 0) (hn : n ≠ 0) :
    1 - Real.exp (-(optimalHashCount m n * n / m)) = 1 / 2 := by
  unfold optimalHashCount
  have harg : (m / n * Real.log 2) * n / m = Real.log 2 := by
    field_simp [hm, hn]
  rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Closed-form value of `t̃_n` at the optimal hash count `k = (m / n) * ln 2`:
`t̃_n(k*) = exp(-(m / n) * (ln 2)^2)`. -/
theorem approxFalsePositiveProbReal_optimalHashCount {m n : ℝ} (hm : m ≠ 0) (hn : n ≠ 0) :
    approxFalsePositiveProbReal m n (optimalHashCount m n) =
      Real.exp (-(m / n) * (Real.log 2) ^ 2) := by
  unfold approxFalsePositiveProbReal
  rw [optimalFillRatio_eq_half hm hn]
  unfold optimalHashCount
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  congr 1
  rw [one_div, Real.log_inv]
  ring

private theorem neg_mul_log_sub_pos_on_Ioo_half {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    0 < (1 - x) * Real.log (1 - x) - x * Real.log x := by
  let h : ℝ → ℝ := fun t ↦ (1 - t) * Real.log (1 - t) - t * Real.log t
  have hcont : ContinuousOn h (Set.Icc 0 (1 / 2)) := by
    have h1 : Continuous fun t : ℝ ↦ (1 - t) * Real.log (1 - t) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (h1.sub Real.continuous_mul_log).continuousOn
  have hderiv1 : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt h (-(Real.log (1 - t) + 1) - (Real.log t + 1)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have ha : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hb : HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.log (1 - u))
        ((Real.log (1 - t) + 1) * (-1)) t :=
      (Real.hasDerivAt_mul_log h1t).comp t ha
    have hc : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log t + 1) t :=
      Real.hasDerivAt_mul_log ht0
    convert hb.fun_sub hc using 1
    ring
  have hderiv_eq : Set.EqOn (deriv h) (fun t ↦ -(Real.log (1 - t) + 1) - (Real.log t + 1))
      (Set.Ioo 0 (1 / 2)) :=
    fun t ht ↦ (hderiv1 t ht).deriv
  have hderiv2 : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), deriv^[2] h t < 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hev : deriv h =ᶠ[nhds t] fun u ↦ -(Real.log (1 - u) + 1) - (Real.log u + 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hderiv_eq
    have hd_rhs :
        HasDerivAt (fun u : ℝ ↦ -(Real.log (1 - u) + 1) - (Real.log u + 1))
          (1 / (1 - t) - 1 / t) t := by
      have ha : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log h1t).comp t ha
      have hc : HasDerivAt (fun u : ℝ ↦ -(Real.log (1 - u) + 1)) (-((1 - t)⁻¹ * (-1))) t :=
        (hb.add_const 1).fun_neg
      have hd : HasDerivAt (fun u : ℝ ↦ Real.log u + 1) t⁻¹ t :=
        (Real.hasDerivAt_log ht0).add_const 1
      convert hc.fun_sub hd using 1
      field_simp [ht0, h1t]
    have hd2 : deriv (deriv h) t = 1 / (1 - t) - 1 / t := by
      rw [hev.deriv_eq]
      exact hd_rhs.deriv
    change deriv (deriv h) t < 0
    rw [hd2, sub_neg]
    exact one_div_lt_one_div_of_lt ht.1 (by linarith [ht.2])
  have hconc : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) h :=
    strictConcaveOn_of_deriv2_neg (convex_Icc 0 (1 / 2)) hcont hderiv2
  have ha : 0 < 1 - 2 * x := by linarith
  have hb : 0 < 2 * x := by linarith
  have hab : (1 - 2 * x) + 2 * x = 1 := by ring
  have hcomb : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (1 / 2 : ℝ) = x := by
    simp only [smul_eq_mul]
    ring
  have hineq := hconc.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2))
    (by norm_num : (0 : ℝ) ≠ 1 / 2) ha hb hab
  rw [hcomb] at hineq
  have h0 : h 0 = 0 := by simp [h]
  have hhalf : h (1 / 2) = 0 := by
    simp only [h]
    norm_num
  rw [h0, hhalf, smul_zero, smul_zero, add_zero] at hineq
  exact hineq

private theorem log_mul_log_one_sub_lt_sq_log_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hne : x ≠ 1 / 2) : Real.log x * Real.log (1 - x) < (Real.log 2) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.log t * Real.log (1 - t)
  have hg_symm : ∀ t, g (1 - t) = g t := fun t ↦ by
    simp only [g, sub_sub_cancel]
    ring
  have hg_half : g (1 / 2) = (Real.log 2) ^ 2 := by
    simp only [g]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, one_div, Real.log_inv]
    ring
  have hmain : ∀ y, 0 < y → y < 1 / 2 → g y < g (1 / 2) := by
    intro y hy0 hy1
    have hcont : ContinuousOn g (Set.Icc y (1 / 2)) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      exact ((Real.continuousAt_log ht0).mul
        ((Real.continuousAt_log h1t).comp
          (continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
    have hpos : ∀ t ∈ interior (Set.Icc y (1 / 2)), 0 < deriv g t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans hy0 ht.1
      have h1t_pos : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have ha : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log h1t_pos.ne').comp t ha
      have hd : HasDerivAt g (t⁻¹ * Real.log (1 - t) + Real.log t * ((1 - t)⁻¹ * (-1))) t :=
        hd1.fun_mul hd2
      rw [hd.deriv]
      have hnum : 0 < (1 - t) * Real.log (1 - t) - t * Real.log t :=
        neg_mul_log_sub_pos_on_Ioo_half ht0 ht.2
      have hrewrite :
          t⁻¹ * Real.log (1 - t) + Real.log t * ((1 - t)⁻¹ * (-1)) =
            ((1 - t) * Real.log (1 - t) - t * Real.log t) / (t * (1 - t)) := by
        field_simp [ht0.ne', h1t_pos.ne']
        ring
      rw [hrewrite]
      exact div_pos hnum (mul_pos ht0 h1t_pos)
    have hmono : StrictMonoOn g (Set.Icc y (1 / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc y (1 / 2)) hcont hpos
    exact hmono ⟨le_rfl, hy1.le⟩ ⟨hy1.le, le_rfl⟩ hy1
  change g x < (Real.log 2) ^ 2
  rw [← hg_half]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmain x hx0 hlt
  · rw [← hg_symm x]
    exact hmain (1 - x) (by linarith) (by linarith)

/-- **Strict global optimality of `k = (m / n) * ln 2`** (Equation `\eqref{koptim}`,
`main.tex:179-183`): for fixed `m > 0`, `n > 0`, and any `k > 0` with `k ≠ optimalHashCount m n`,
`t̃_n(optimalHashCount m n) < t̃_n(k)`. -/
theorem approxFalsePositiveProbReal_lt_of_ne_optimalHashCount {m n k : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hne : k ≠ optimalHashCount m n) :
    approxFalsePositiveProbReal m n (optimalHashCount m n) <
      approxFalsePositiveProbReal m n k := by
  rw [approxFalsePositiveProbReal_optimalHashCount hm.ne' hn.ne']
  unfold approxFalsePositiveProbReal
  set x : ℝ := Real.exp (-(k * n / m))
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < k * n / m := by positivity
    linarith
  have hx_ne : x ≠ 1 / 2 := by
    intro heq
    apply hne
    unfold optimalHashCount
    have hlog : -(k * n / m) = -Real.log 2 := by
      have h := congrArg Real.log heq
      rw [Real.log_exp, one_div, Real.log_inv] at h
      exact h
    have hknm : k * n / m = Real.log 2 := by linarith
    field_simp [hm.ne', hn.ne'] at hknm ⊢
    linarith
  have hlogx : Real.log x = -(k * n / m) := Real.log_exp _
  have hk_eq : k = -(m / n) * Real.log x := by
    rw [hlogx]
    field_simp [hm.ne', hn.ne']
  rw [Real.rpow_def_of_pos (by linarith : 0 < 1 - x), Real.exp_lt_exp]
  rw [hk_eq]
  have hprod := log_mul_log_one_sub_lt_sq_log_two hx0 hx1 hx_ne
  have hmn_pos : 0 < m / n := div_pos hm hn
  have hmul : (m / n) * (Real.log x * Real.log (1 - x)) < (m / n) * (Real.log 2) ^ 2 :=
    mul_lt_mul_of_pos_left hprod hmn_pos
  linarith

/-- **Global optimality of `k = (m / n) * ln 2`** (Equation `\eqref{koptim}`, `main.tex:179-183`):
for all `m > 0`, `n > 0`, and `k > 0`, `t̃_n(optimalHashCount m n) ≤ t̃_n(k)`. -/
theorem approxFalsePositiveProbReal_le_of_optimalHashCount {m n k : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    approxFalsePositiveProbReal m n (optimalHashCount m n) ≤
      approxFalsePositiveProbReal m n k := by
  by_cases h : k = optimalHashCount m n
  · rw [h]
  · exact (approxFalsePositiveProbReal_lt_of_ne_optimalHashCount hm hn hk h).le

/-- **Optimal bit-array sizing formula** (Equation `\eqref{mopt}`, `main.tex:186`): for fixed
`n > 0`, `m > 0`, and target false-positive probability `t ∈ (0, 1)`, setting `k = (m / n) * ln 2`
achieves `t̃_n(k) = t` if and only if `m = -n * ln(t) / (ln 2)^2`. -/
theorem optimalBitSize_iff_targetFalsePositiveProb {m n t : ℝ}
    (hm : 0 < m) (hn : 0 < n) (ht0 : 0 < t) :
    approxFalsePositiveProbReal m n (optimalHashCount m n) = t ↔ m = optimalBitSize n t := by
  rw [approxFalsePositiveProbReal_optimalHashCount hm.ne' hn.ne']
  unfold optimalBitSize
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_sq_ne : (Real.log 2) ^ 2 ≠ 0 := pow_ne_zero 2 hlog2_pos.ne'
  constructor
  · intro heq
    have hlog := congrArg Real.log heq
    rw [Real.log_exp] at hlog
    field_simp [hn.ne', hlog2_sq_ne] at hlog ⊢
    linarith
  · intro hm_eq
    rw [hm_eq]
    have harg : -(-(n * Real.log t) / (Real.log 2) ^ 2 / n) * (Real.log 2) ^ 2 = Real.log t := by
      field_simp [hn.ne', hlog2_sq_ne]
    rw [harg, Real.exp_log ht0]

end Papers.arxiv_2210_15630
