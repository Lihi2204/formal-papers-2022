module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Interval valued
   $(\alpha,\beta)$-fuzzy hyperideals in Krasner $(m,n)$-hyperrings", arXiv:2208.14190 (v1),
   https://arxiv.org/abs/2208.14190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14190.AlphaBetaHyperideals
public import Papers.arxiv_2208_14190.KrasnerModels
public import Papers.arxiv_2208_14190.ThresholdHyperideals

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interval-Valued $(\in, \in \vee q)$-Fuzzy Hyperideals and Counterexamples

Formalization of the $(\in, \in \vee q)$-fuzzy hyperideal characterizations and counterexamples
from Section 4 of Anbarloei (`arXiv:2208.14190v1`, lines 433–588):
- **Definition 4.1**: `IsIntervalFuzzyHyperideal.toIsAlphaBeta_in_in`,
  `isIntervalFuzzyHyperideal_iff_isAlphaBeta_in_in_of_ne_bot`, and
  `not_isAlphaBeta_in_in_imp_isIntervalFuzzyHyperideal`.
- **Definition 4.3 & Theorem 4.5**: `IsInOrQFuzzyHyperideal`, `IsInOrQFuzzyHyperidealComparable`,
  `isInOrQFuzzyHyperideal_iff_isInOrQHalfBounded_of_comparable`,
  `not_isInOrQFuzzyHyperideal_iff_literal_rmax`, and
  `not_isInOrQFuzzyHyperideal_imp_isInOrQHalfBounded`.
- **Example 4.4**: `ex44FuzzySet` on `Ex44Elem` and its comparable/incomparable threshold lemmas.
- **Theorems 4.6–4.10**: `isHyperidealMN_iff_chi_in_or_q`, `not_chi_in_or_q_imp_isHyperidealMN`,
  `not_levelSubset_isHyperidealMN_of_in_or_q`, `levelSubset_isHyperidealMN_of_in_or_q`,
  `not_isThresholdFuzzyHyperideal_literal_rmax`, `not_upperHalf_levelSubset_iff_without_comparable`,
  `not_isThresholdFuzzyHyperideal_iff_without_comparable`, and `exists_inOrQ_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2208_14190

open Hyperstructure

private def mkI (a b : ℝ) (ha : 0 ≤ a := by norm_num) (hab : a ≤ b := by norm_num)
    (hb : b ≤ 1 := by norm_num) : IntervalNumber :=
  IntervalNumber.ofReal a b ha hab hb

private lemma half_le_bot_absurd {x : IntervalNumber} (hx : halfInterval ≤ x) (hbot : x = ⊥) :
    False :=
  not_le_of_gt bot_lt_halfInterval (hbot ▸ hx)

/-! ### Section 1: Interval-Valued vs. $(\in, \in)$-Fuzzy Hyperideals (Definition 4.1) -/

/-- Every interval-valued fuzzy hyperideal is an interval-valued `(∈, ∈)`-fuzzy hyperideal. -/
theorem IsIntervalFuzzyHyperideal.toIsAlphaBeta_in_in {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (h : IsIntervalFuzzyHyperideal (m := m) (n := n) A) :
    IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A := by
  rw [isIntervalFuzzyHyperideal_iff] at h
  exact isAlphaBeta_in_in_iff.mpr ⟨h.1, h.2.1, fun b _ ↦ h.2.2 b⟩

/-- Equivalence of `IsIntervalFuzzyHyperideal` and `(∈, ∈)`-fuzzy hyperideals when `A x ≠ ⊥`. -/
theorem isIntervalFuzzyHyperideal_iff_isAlphaBeta_in_in_of_ne_bot {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R} (hne : ∀ x : R, A x ≠ ⊥) :
    IsIntervalFuzzyHyperideal (m := m) (n := n) A ↔
      IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A := by
  refine ⟨IsIntervalFuzzyHyperideal.toIsAlphaBeta_in_in, fun h ↦ ?_⟩
  rcases isAlphaBeta_in_in_iff.mp h with ⟨h1, h2, h3⟩
  exact isIntervalFuzzyHyperideal_iff.mpr ⟨h1, h2, fun b ↦ h3 b (fun k ↦ hne (b k))⟩

private lemma discreteKrasner22_zero_val {R : Type*} [CommRing R] :
    (0 : DiscreteKrasnerMN R).val = (0 : R) := by
  have h := CanonicalMAryHypergroup.hadd_zero (m := 2) (0 : DiscreteKrasnerMN R)
  rw [DiscreteKrasnerMN.hadd_eq, Set.singleton_eq_singleton_iff] at h
  have hv := congrArg DiscreteKrasnerMN.val h
  simp only [singlePad_apply, ite_self, DiscreteKrasnerMN.add_val] at hv; exact add_eq_left.mp hv

private lemma discreteKrasner22_neg_val {R : Type*} [CommRing R] (x : DiscreteKrasnerMN R) :
    (-x).val = -(x.val) := by
  have h := CanonicalMAryHypergroup.zero_mem_hadd_neg (m := 2) x
  rw [DiscreteKrasnerMN.hadd_eq, Set.mem_singleton_iff] at h
  have hv := congrArg DiscreteKrasnerMN.val h
  simp only [pairPad_apply, Fin.isValue, ↓reduceIte, Fin.val_one, Fin.val_zero,
    one_ne_zero, DiscreteKrasnerMN.add_val, discreteKrasner22_zero_val] at hv
  exact eq_neg_of_add_eq_zero_right hv.symm

private def diagPairSet : Set (DiscreteKrasnerMN (ℤ × ℤ)) := {p | p.val.1 = p.val.2}
private def diagWitnessPair : Fin 2 → DiscreteKrasnerMN (ℤ × ℤ) :=
  fun i ↦ if i.1 = 0 then ⟨(1, 1)⟩ else ⟨(1, 0)⟩

private lemma diagWitnessPair_mul_notMem :
    KrasnerMNHyperring.hmul 2 diagWitnessPair ∉ diagPairSet := by
  rw [DiscreteKrasnerMN.hmul_eq]; intro hm; have hv : (1 : ℤ) * 1 = 1 * 0 := hm; omega

private lemma top_le_diagWitnessPair_sup :
    (⊤ : IntervalNumber) ≤
      Finset.univ.sup' (finMulNonempty (m := 2) (n := 2) (R := DiscreteKrasnerMN (ℤ × ℤ)))
        (fun j ↦ chiIntervalFuzzy diagPairSet (diagWitnessPair j)) :=
  (chiIntervalFuzzy_apply_of_mem (rfl : diagWitnessPair 0 ∈ diagPairSet)).symm.trans_le
    (Finset.le_sup' (fun j ↦ chiIntervalFuzzy diagPairSet (diagWitnessPair j)) (Finset.mem_univ 0))

private lemma diagPairSet_isAlphaBeta_in_in :
    IsAlphaBetaHyperideal (m := 2) (n := 2) .inRel .inRel (chiIntervalFuzzy diagPairSet) := by
  rw [isAlphaBeta_in_in_iff]; refine ⟨fun a y hy ↦ ?_, fun x ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases hall : ∀ i : Fin 2, a i ∈ diagPairSet
    · rw [DiscreteKrasnerMN.hadd_eq, Set.mem_singleton_iff] at hy
      have hm : y ∈ diagPairSet := by
        change y.val.1 = y.val.2; rw [hy, DiscreteKrasnerMN.add_val]
        exact congrArg₂ (· + ·) (hall 0) (hall 1)
      rw [chiIntervalFuzzy_apply_of_mem hm]; exact le_top
    · rcases not_forall.mp hall with ⟨i₀, hi₀⟩
      exact ((Finset.inf'_le (fun i ↦ chiIntervalFuzzy diagPairSet (a i))
        (Finset.mem_univ i₀)).trans_eq (chiIntervalFuzzy_apply_of_notMem hi₀)).trans bot_le
  · by_cases hx : x ∈ diagPairSet
    · rw [chiIntervalFuzzy_apply_of_mem (show -x ∈ diagPairSet by
        change (-x).val.1 = (-x).val.2; rw [discreteKrasner22_neg_val]; dsimp
        exact congrArg Neg.neg hx)]
      exact le_top
    · rw [chiIntervalFuzzy_apply_of_notMem hx]; exact bot_le
  · have hb' : ∀ i : Fin 2, (b i).val.1 = (b i).val.2 := fun i ↦
      by_contra fun hn ↦ hb i (chiIntervalFuzzy_apply_of_notMem hn)
    rw [chiIntervalFuzzy_apply_of_mem (show KrasnerMNHyperring.hmul 2 b ∈ diagPairSet by
      rw [DiscreteKrasnerMN.hmul_eq]; change (b 0 * b 1).val.1 = (b 0 * b 1).val.2
      rw [DiscreteKrasnerMN.mul_val]; exact congrArg₂ (· * ·) (hb' 0) (hb' 1))]
    exact le_top

/-- Counterexample showing `(∈, ∈)`-fuzzy hyperideals need not satisfy `IsIntervalFuzzyHyperideal`
when `A x = ⊥` is attained. -/
theorem not_isAlphaBeta_in_in_imp_isIntervalFuzzyHyperideal :
    ¬ (∀ (R : Type) (m n : ℕ) [KrasnerMNHyperring m n R] (A : IntervalFuzzySet R),
      IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A →
        IsIntervalFuzzyHyperideal (m := m) (n := n) A) := by
  intro hall; have h := hall (DiscreteKrasnerMN (ℤ × ℤ)) 2 2 _ diagPairSet_isAlphaBeta_in_in
  rw [isIntervalFuzzyHyperideal_iff] at h
  exact half_le_bot_absurd (le_top.trans (top_le_diagWitnessPair_sup.trans (h.2.2 _)))
    (chiIntervalFuzzy_apply_of_notMem diagWitnessPair_mul_notMem)

/-! ### Section 2: Interval-Valued $(\in, \in \vee q)$-Fuzzy Hyperideals (Definition 4.3) -/

/-- Interval-valued `(∈, ∈ ∨ q)`-fuzzy hyperideal (`IsAlphaBetaHyperideal .inRel .inOrQRel A`). -/
def IsInOrQFuzzyHyperideal {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) : Prop :=
  IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inOrQRel A

/-- Definitional unfolding of `IsInOrQFuzzyHyperideal`. -/
lemma isInOrQFuzzyHyperideal_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) :
    IsInOrQFuzzyHyperideal (m := m) (n := n) A =
      IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inOrQRel A := by rfl

/-- Characterization of `IsInOrQFuzzyHyperideal`. -/
@[grind =] lemma isInOrQFuzzyHyperideal_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} :
    IsInOrQFuzzyHyperideal (m := m) (n := n) A ↔
      IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inOrQRel A := Iff.rfl

/-- Every interval-valued fuzzy hyperideal is an `(∈, ∈ ∨ q)`-fuzzy hyperideal. -/
theorem IsIntervalFuzzyHyperideal.toIsInOrQFuzzyHyperideal {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (h : IsIntervalFuzzyHyperideal (m := m) (n := n) A) :
    IsInOrQFuzzyHyperideal (m := m) (n := n) A :=
  alphaBeta_in_in_imp_in_or_q h.toIsAlphaBeta_in_in

/-! ### Section 3: Half-Bounded Lattice Characterization & Threshold Analysis (Theorem 4.5) -/

/-- Comparable-threshold restriction of `IsInOrQFuzzyHyperideal` to thresholds comparable with
`halfInterval = [0.5, 0.5]`. -/
def IsInOrQFuzzyHyperidealComparable {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) : Prop :=
  (∀ (a : Fin m → R) (s : Fin m → IntervalNumber), (∀ i, s i ≠ ⊥) →
    (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s ≤ halfInterval ∨
      halfInterval ≤ Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s) →
    (∀ i, evalFuzzyRel .inRel (a i) (s i) A) → ∀ y ∈ CanonicalMAryHypergroup.hadd a,
      evalFuzzyRel .inOrQRel y
        (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s) A) ∧
  (∀ (x : R) (r : IntervalNumber), r ≠ ⊥ → (r ≤ halfInterval ∨ halfInterval ≤ r) →
    evalFuzzyRel .inRel x r A → evalFuzzyRel .inOrQRel (-x) r A) ∧
  (∀ (b : Fin n → R) (t : Fin n → IntervalNumber), (∀ j, t j ≠ ⊥) →
    (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t ≤ halfInterval ∨
      halfInterval ≤ Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t) →
    (∀ j, evalFuzzyRel .inRel (b j) (t j) A) →
    evalFuzzyRel .inOrQRel (KrasnerMNHyperring.hmul m b)
      (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t) A)

/-- Definitional unfolding of `IsInOrQFuzzyHyperidealComparable`. -/
lemma isInOrQFuzzyHyperidealComparable_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) :
    IsInOrQFuzzyHyperidealComparable (m := m) (n := n) A =
      ((∀ (a : Fin m → R) (s : Fin m → IntervalNumber), (∀ i, s i ≠ ⊥) →
        (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s ≤ halfInterval ∨
          halfInterval ≤ Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s) →
        (∀ i, evalFuzzyRel .inRel (a i) (s i) A) → ∀ y ∈ CanonicalMAryHypergroup.hadd a,
          evalFuzzyRel .inOrQRel y (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s)
            A) ∧
      (∀ (x : R) (r : IntervalNumber), r ≠ ⊥ → (r ≤ halfInterval ∨ halfInterval ≤ r) →
        evalFuzzyRel .inRel x r A → evalFuzzyRel .inOrQRel (-x) r A) ∧
      (∀ (b : Fin n → R) (t : Fin n → IntervalNumber), (∀ j, t j ≠ ⊥) →
        (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t ≤ halfInterval ∨
          halfInterval ≤ Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t) →
        (∀ j, evalFuzzyRel .inRel (b j) (t j) A) → evalFuzzyRel .inOrQRel
          (KrasnerMNHyperring.hmul m b)
          (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t) A)) := by rfl

/-- Characterization of `IsInOrQFuzzyHyperidealComparable`. -/
@[grind =] lemma isInOrQFuzzyHyperidealComparable_iff {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R} :
    IsInOrQFuzzyHyperidealComparable (m := m) (n := n) A ↔
      (∀ (a : Fin m → R) (s : Fin m → IntervalNumber), (∀ i, s i ≠ ⊥) →
        (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s ≤ halfInterval ∨
          halfInterval ≤ Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s) →
        (∀ i, evalFuzzyRel .inRel (a i) (s i) A) → ∀ y ∈ CanonicalMAryHypergroup.hadd a,
          evalFuzzyRel .inOrQRel y (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s)
            A) ∧
      (∀ (x : R) (r : IntervalNumber), r ≠ ⊥ → (r ≤ halfInterval ∨ halfInterval ≤ r) →
        evalFuzzyRel .inRel x r A → evalFuzzyRel .inOrQRel (-x) r A) ∧
      (∀ (b : Fin n → R) (t : Fin n → IntervalNumber), (∀ j, t j ≠ ⊥) →
        (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t ≤ halfInterval ∨
          halfInterval ≤ Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t) →
        (∀ j, evalFuzzyRel .inRel (b j) (t j) A) → evalFuzzyRel .inOrQRel
          (KrasnerMNHyperring.hmul m b)
          (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t) A) := Iff.rfl

/-- Every `(∈, ∈ ∨ q)`-fuzzy hyperideal satisfies `IsInOrQFuzzyHyperidealComparable`. -/
theorem IsInOrQFuzzyHyperideal.toIsInOrQFuzzyHyperidealComparable {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (h : IsInOrQFuzzyHyperideal (m := m) (n := n) A) :
    IsInOrQFuzzyHyperidealComparable (m := m) (n := n) A := by
  rw [isInOrQFuzzyHyperideal_iff, isAlphaBetaHyperideal_iff] at h
  exact ⟨fun a s hs _ ha y hy ↦ h.1 a s hs ha y hy,
   fun x r hr _ hx ↦ h.2.1 x r hr hx, fun b t ht _ hb ↦ h.2.2 b t ht hb⟩

private lemma inf_half_le_of_le_half_test {M Y : IntervalNumber}
    (htest : ∀ r : IntervalNumber, r ≠ ⊥ → r ≤ halfInterval → r ≤ M →
      r ≤ Y ∨ intervalAddGtOne Y r) : M ⊓ halfInterval ≤ Y := by
  by_contra hnot; let target := M ⊓ halfInterval
  have htarget_ne : target ≠ ⊥ := fun hb ↦ hnot ((show M ⊓ halfInterval = ⊥ from hb) ▸ bot_le)
  have hnot_coe : ¬ ((target.lower : ℝ) ≤ (Y.lower : ℝ) ∧ (target.upper : ℝ) ≤ (Y.upper : ℝ)) :=
    fun h ↦ hnot (IntervalNumber.le_iff_coe.mpr h)
  by_cases hup : (Y.upper : ℝ) < (target.upper : ℝ)
  · rcases htest target htarget_ne inf_le_right inf_le_left with hle | hq
    · exact not_lt_of_ge (IntervalNumber.le_iff_coe.mp hle).2 hup
    · have h1 := (IntervalNumber.le_iff_coe.mp (inf_le_right : target ≤ halfInterval)).2
      rw [halfInterval_upper_coe] at h1; rw [intervalAddGtOne_def] at hq; linarith [hq.2]
  · have hlow : (Y.lower : ℝ) < (target.lower : ℝ) :=
      by_contra fun hl ↦ hnot_coe ⟨not_lt.mp hl, not_lt.mp hup⟩
    let r := IntervalNumber.point target.lower
    have hr_le : r ≤ target := ⟨le_rfl, target.lower_le_upper⟩
    have hr_ne : r ≠ ⊥ := IntervalNumber.ne_bot_iff.mpr (lt_of_le_of_lt Y.lower.2.1 hlow)
    rcases htest r hr_ne (hr_le.trans inf_le_right) (hr_le.trans inf_le_left) with hle | hq
    · exact not_lt_of_ge (IntervalNumber.le_iff_coe.mp hle).1 hlow
    · have h1 := (IntervalNumber.le_iff_coe.mp (inf_le_right : target ≤ halfInterval)).1
      have hr_low : (r.lower : ℝ) = target.lower :=
        congrArg Subtype.val (IntervalNumber.point_lower _)
      rw [halfInterval_lower_coe] at h1; rw [intervalAddGtOne_def] at hq; linarith [hq.1]

private lemma inf_half_le_of_comparable_threshold {M Y s : IntervalNumber}
    (hcomp : s ≤ halfInterval ∨ halfInterval ≤ s)
    (hle : M ⊓ halfInterval ≤ Y) (hsM : s ≤ M) : s ≤ Y ∨ intervalAddGtOne Y s := by
  rcases hcomp with hs_le | hs_ge
  · exact Or.inl ((le_inf hsM hs_le).trans hle)
  · have hhalf_Y : halfInterval ≤ Y := (le_inf (hs_ge.trans hsM) le_rfl).trans hle
    by_cases heq : s = halfInterval
    · exact Or.inl (heq ▸ hhalf_Y)
    · right
      have hlt' := IntervalNumber.lt_iff_endpoints.mp (lt_of_le_of_ne hs_ge (Ne.symm heq))
      have hlow_half := (IntervalNumber.le_iff_coe.mp hs_ge).1
      have hup_gt : (1 / 2 : ℝ) < (s.upper : ℝ) := by
        rcases hlt'.2 with h1 | h2
        · exact lt_of_lt_of_le (halfInterval_lower_coe ▸ (h1 : (halfInterval.lower : ℝ) < _))
            s.lower_le_upper
        · exact halfInterval_upper_coe ▸ (h2 : (halfInterval.upper : ℝ) < _)
      have ⟨hY_low, hY_up⟩ := IntervalNumber.le_iff_coe.mp hhalf_Y
      rw [halfInterval_lower_coe] at hlow_half hY_low; rw [halfInterval_upper_coe] at hY_up
      rw [intervalAddGtOne_def]; exact ⟨by linarith, by linarith⟩

/-- Forward implication from `IsInOrQFuzzyHyperidealComparable` to `IsInOrQHalfBounded` when
`∀ x : R, A x ≠ ⊥`. -/
theorem IsInOrQFuzzyHyperidealComparable.toIsInOrQHalfBounded {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (h : IsInOrQFuzzyHyperidealComparable (m := m) (n := n) A) (hne : ∀ x : R, A x ≠ ⊥) :
    IsInOrQHalfBounded (m := m) (n := n) A := by
  rw [isInOrQHalfBounded_iff]; refine ⟨fun a y hy ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
  · refine inf_half_le_of_le_half_test fun r hr hr_half hr_le ↦ ?_
    have hc : Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun _ ↦ r) = r :=
      Finset.inf'_const _ _
    have hres := h.1 a (fun _ ↦ r) (fun _ ↦ hr) (by rw [hc]; exact Or.inl hr_half)
      (fun i ↦ (evalFuzzyRel_inRel _ _ _).mpr (memIntervalFuzzy_iff.mpr
        (hr_le.trans (Finset.inf'_le (fun j ↦ A (a j)) (Finset.mem_univ i))))) y hy
    rwa [hc, evalFuzzyRel_inOrQRel, memOrQ_iff, memIntervalFuzzy_iff, qCoincident_iff] at hres
  · refine inf_half_le_of_le_half_test fun r hr hr_half hr_le ↦ ?_
    have hres := h.2.1 b r hr (Or.inl hr_half)
      ((evalFuzzyRel_inRel _ _ _).mpr (memIntervalFuzzy_iff.mpr hr_le))
    simpa only [evalFuzzyRel_inOrQRel, memOrQ_iff, memIntervalFuzzy_iff, qCoincident_iff] using hres
  · refine Finset.sup'_induction
      (p := fun x : IntervalNumber ↦ x ⊓ halfInterval ≤ A (KrasnerMNHyperring.hmul m b))
      (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j))
      (fun _ ha _ hb ↦ by rw [inf_sup_right]; exact sup_le ha hb) (fun j _ ↦ ?_)
    refine inf_half_le_of_le_half_test fun r hr hr_half hr_le ↦ ?_; classical
    let t : Fin n → IntervalNumber := fun k ↦ if k = j then r else A (b k) ⊓ halfInterval
    have ht_ne : ∀ k, t k ≠ ⊥ := fun k ↦ if hkj : k = j then by simp [t, hkj, hr]
      else by simp [t, hkj, IntervalNumber.inf_ne_bot (hne _) halfInterval_ne_bot]
    have ht_le : ∀ k, t k ≤ A (b k) := fun k ↦ if hkj : k = j then by subst hkj; simp [t, hr_le]
      else by simp [t, hkj, inf_le_left]
    have ht_sup : Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t ≤ halfInterval :=
      Finset.sup'_le _ _ fun k _ ↦ by by_cases hkj : k = j <;> simp [t, hkj, hr_half]
    have hr_sup : r ≤ Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t :=
      (show t j = r by simp [t]) ▸ Finset.le_sup' t (Finset.mem_univ j)
    have hres := h.2.2 b t ht_ne (Or.inl ht_sup)
      (fun k ↦ (evalFuzzyRel_inRel _ _ _).mpr (memIntervalFuzzy_iff.mpr (ht_le k)))
    simp only [evalFuzzyRel_inOrQRel, memOrQ_iff, memIntervalFuzzy_iff, qCoincident_iff] at hres ⊢
    rcases hres with hmem | hq
    · exact Or.inl (hr_sup.trans hmem)
    · have ⟨hsup_low, hsup_up⟩ := IntervalNumber.le_iff_coe.mp ht_sup
      rw [halfInterval_lower_coe] at hsup_low; rw [halfInterval_upper_coe] at hsup_up
      rw [intervalAddGtOne_def] at hq; have ⟨hq1, hq2⟩ := hq
      exact Or.inl (hr_half.trans (IntervalNumber.le_iff_coe.mpr
        ⟨by rw [halfInterval_lower_coe]; linarith, by rw [halfInterval_upper_coe]; linarith⟩))

/-- Every `(∈, ∈ ∨ q)`-fuzzy hyperideal with `∀ x : R, A x ≠ ⊥` satisfies `IsInOrQHalfBounded`. -/
theorem IsInOrQFuzzyHyperideal.toIsInOrQHalfBounded_of_ne_bot {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (h : IsInOrQFuzzyHyperideal (m := m) (n := n) A) (hne : ∀ x : R, A x ≠ ⊥) :
    IsInOrQHalfBounded (m := m) (n := n) A :=
  h.toIsInOrQFuzzyHyperidealComparable.toIsInOrQHalfBounded hne

/-- Every `IsInOrQHalfBounded` fuzzy set is an `IsInOrQFuzzyHyperidealComparable`. -/
theorem IsInOrQHalfBounded.toIsInOrQFuzzyHyperidealComparable {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (h : IsInOrQHalfBounded (m := m) (n := n) A) :
    IsInOrQFuzzyHyperidealComparable (m := m) (n := n) A := by
  rw [isInOrQHalfBounded_iff] at h; rw [isInOrQFuzzyHyperidealComparable_iff]
  simp only [evalFuzzyRel_inRel, evalFuzzyRel_inOrQRel, memOrQ_iff, memIntervalFuzzy_iff,
    qCoincident_iff]
  exact ⟨fun a s _ hcomp ha y hy ↦ inf_half_le_of_comparable_threshold hcomp (h.1 a y hy)
     (Finset.le_inf' _ _ fun i hi ↦ (Finset.inf'_le s hi).trans (ha i)),
   fun x r _ hcomp hx ↦ inf_half_le_of_comparable_threshold hcomp (h.2.1 x) hx,
   fun b t _ hcomp hb ↦ inf_half_le_of_comparable_threshold hcomp (h.2.2 b)
     (Finset.sup'_le _ _ fun j hj ↦ (hb j).trans (Finset.le_sup' (fun k ↦ A (b k)) hj))⟩

/-- Equivalence of `IsInOrQFuzzyHyperidealComparable` and `IsInOrQHalfBounded` when `A x ≠ ⊥`. -/
theorem isInOrQFuzzyHyperideal_iff_isInOrQHalfBounded_of_comparable {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R} (hne : ∀ x : R, A x ≠ ⊥) :
    IsInOrQFuzzyHyperidealComparable (m := m) (n := n) A ↔
      IsInOrQHalfBounded (m := m) (n := n) A :=
  ⟨fun h ↦ h.toIsInOrQHalfBounded hne, IsInOrQHalfBounded.toIsInOrQFuzzyHyperidealComparable⟩

/-- Disproof of the literal `rmax` (`⊔`) version of `(iii2)` on `DiscreteKrasnerMN ℝ`. -/
theorem not_isInOrQFuzzyHyperideal_iff_literal_rmax :
    ¬ (∀ (R : Type) (m n : ℕ) [KrasnerMNHyperring m n R] (A : IntervalFuzzySet R),
      IsInOrQFuzzyHyperideal (m := m) (n := n) A →
        ∀ b : Fin n → R,
          Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ⊔
            halfInterval ≤ A (KrasnerMNHyperring.hmul m b)) := by
  intro hall; let I : Set (DiscreteKrasnerMN ℝ) := {0}
  have hA : IsInOrQFuzzyHyperideal (m := 2) (n := 2) (chiIntervalFuzzy I) :=
    alphaBeta_in_in_imp_in_or_q (chiIntervalFuzzy_isAlphaBeta_in_in isHyperidealMN_bot)
  let oneR : DiscreteKrasnerMN ℝ := ⟨(1 : ℝ)⟩
  have hprod_not : KrasnerMNHyperring.hmul 2 (fun _ : Fin 2 ↦ oneR) ∉ I := by
    rw [DiscreteKrasnerMN.hmul_eq, Set.mem_singleton_iff]; intro hmem
    have hval := congrArg DiscreteKrasnerMN.val hmem
    rw [DiscreteKrasnerMN.mul_val, discreteKrasner22_zero_val] at hval; norm_num [oneR] at hval
  exact half_le_bot_absurd (le_sup_right.trans (hall _ 2 2 _ hA (fun _ : Fin 2 ↦ oneR)))
    (chiIntervalFuzzy_apply_of_notMem hprod_not)

/-- Counterexample showing `IsInOrQFuzzyHyperideal` need not imply `IsInOrQHalfBounded` without
`∀ x : R, A x ≠ ⊥`. -/
theorem not_isInOrQFuzzyHyperideal_imp_isInOrQHalfBounded :
    ¬ (∀ (R : Type) (m n : ℕ) [KrasnerMNHyperring m n R] (A : IntervalFuzzySet R),
      IsInOrQFuzzyHyperideal (m := m) (n := n) A →
        IsInOrQHalfBounded (m := m) (n := n) A) := by
  intro hall; have hb := hall (DiscreteKrasnerMN (ℤ × ℤ)) 2 2 (chiIntervalFuzzy diagPairSet)
    (alphaBeta_in_in_imp_in_or_q diagPairSet_isAlphaBeta_in_in)
  rw [isInOrQHalfBounded_iff] at hb
  exact half_le_bot_absurd ((le_inf (le_top.trans top_le_diagWitnessPair_sup) le_rfl).trans
    (hb.2.2 _)) (chiIntervalFuzzy_apply_of_notMem diagWitnessPair_mul_notMem)

/-! ### Section 4: Concrete $4$-Element Krasner $(2, 4)$-Hyperring Counterexample (Example 4.4) -/

/-- Interval-valued fuzzy set on `Ex44Elem` sending `.e0, .e1 ↦ [0.8, 0.9]`, `.e2 ↦ [0.7, 0.8]`,
and `.e3 ↦ [0.6, 0.7]`. -/
noncomputable def ex44FuzzySet : IntervalFuzzySet Ex44Elem :=
  ⟨fun | .e0 => mkI (4 / 5) (9 / 10) | .e1 => mkI (4 / 5) (9 / 10)
       | .e2 => mkI (7 / 10) (4 / 5) | .e3 => mkI (3 / 5) (7 / 10)⟩

/-- Value of `ex44FuzzySet` at `.e0`. -/
@[simp] lemma ex44FuzzySet_e0 : ex44FuzzySet .e0 =
    IntervalNumber.ofReal (4 / 5) (9 / 10) (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- Value of `ex44FuzzySet` at `.e1`. -/
@[simp] lemma ex44FuzzySet_e1 : ex44FuzzySet .e1 =
    IntervalNumber.ofReal (4 / 5) (9 / 10) (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- Value of `ex44FuzzySet` at `.e2`. -/
@[simp] lemma ex44FuzzySet_e2 : ex44FuzzySet .e2 =
    IntervalNumber.ofReal (7 / 10) (4 / 5) (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- Value of `ex44FuzzySet` at `.e3`. -/
@[simp] lemma ex44FuzzySet_e3 : ex44FuzzySet .e3 =
    IntervalNumber.ofReal (3 / 5) (7 / 10) (by norm_num) (by norm_num) (by norm_num) := by rfl

private lemma half_le_ex44FuzzySet (x : Ex44Elem) : halfInterval ≤ ex44FuzzySet x := by
  rw [IntervalNumber.le_iff_coe]; cases x <;> refine ⟨?_, ?_⟩ <;> simp <;> norm_num

/-- `ex44FuzzySet` is not an interval-valued fuzzy hyperideal since `.e3 ∈ .e1 ⊕ .e2`. -/
theorem not_isIntervalFuzzyHyperideal_ex44FuzzySet :
    ¬ IsIntervalFuzzyHyperideal (m := 2) (n := 4) ex44FuzzySet := by
  intro h; rw [isIntervalFuzzyHyperideal_iff] at h
  let a : Fin 2 → Ex44Elem := fun i ↦ if i.1 = 0 then .e1 else .e2
  have hy : (.e3 : Ex44Elem) ∈ CanonicalMAryHypergroup.hadd a := by rw [Ex44Elem.hadd_eq]; rfl
  have hle : ex44FuzzySet .e2 ≤
      Finset.univ.inf' (finAddNonempty (m := 2) (n := 4) (R := Ex44Elem))
        (fun i ↦ ex44FuzzySet (a i)) := Finset.le_inf' _ _ fun i _ ↦ by
    fin_cases i
    · exact IntervalNumber.le_iff_coe.mpr ⟨by simp [a]; norm_num, by simp [a]; norm_num⟩
    · exact le_rfl
  have hlow := (IntervalNumber.le_iff_coe.mp (hle.trans (h.1 a .e3 hy))).1
  simp only [ex44FuzzySet_e2, ex44FuzzySet_e3,
    IntervalNumber.ofReal_lower_coe] at hlow; norm_num at hlow

/-- `ex44FuzzySet` satisfies all three half-bounded threshold inequalities of
`IsInOrQHalfBounded`. -/
theorem ex44FuzzySet_satisfies_half_thresholds :
    IsInOrQHalfBounded (m := 2) (n := 4) ex44FuzzySet := by
  rw [isInOrQHalfBounded_iff]
  exact ⟨fun _ y _ ↦ inf_le_right.trans (half_le_ex44FuzzySet y),
   fun b ↦ inf_le_right.trans (half_le_ex44FuzzySet (-b)),
   fun b ↦ inf_le_right.trans (half_le_ex44FuzzySet (KrasnerMNHyperring.hmul 2 b))⟩

/-- `ex44FuzzySet` satisfies `IsInOrQFuzzyHyperidealComparable`. -/
theorem ex44FuzzySet_isInOrQFuzzyHyperidealComparable :
    IsInOrQFuzzyHyperidealComparable (m := 2) (n := 4) ex44FuzzySet :=
  ex44FuzzySet_satisfies_half_thresholds.toIsInOrQFuzzyHyperidealComparable

/-- Disproof of `IsInOrQFuzzyHyperideal ex44FuzzySet` on incomparable levels `[0.8, 0.8]` and
`[0.2, 0.8]`. -/
theorem not_isInOrQFuzzyHyperideal_ex44FuzzySet_incomparable :
    ¬ IsInOrQFuzzyHyperideal (m := 2) (n := 4) ex44FuzzySet := by
  intro h; rw [isInOrQFuzzyHyperideal_iff, isAlphaBetaHyperideal_iff] at h
  let s₁ := mkI (4 / 5) (4 / 5); let s₂ := mkI (1 / 5) (4 / 5)
  let a : Fin 2 → Ex44Elem := fun i ↦ if i.1 = 0 then .e1 else .e2
  let s : Fin 2 → IntervalNumber := fun i ↦ if i.1 = 0 then s₁ else s₂
  have hs_ne : ∀ i : Fin 2, s i ≠ ⊥ := fun i ↦ by
    fin_cases i <;> (rw [IntervalNumber.ne_bot_iff]; simp [s, s₁, s₂, mkI])
  have ha : ∀ i : Fin 2, evalFuzzyRel .inRel (a i) (s i) ex44FuzzySet := fun i ↦ by
    fin_cases i <;> simp only [evalFuzzyRel_inRel, memIntervalFuzzy_iff, IntervalNumber.le_iff_coe]
    · exact ⟨by simp [a, s, s₁, mkI], by simp [a, s, s₁, mkI]; norm_num⟩
    · exact ⟨by simp [a, s, s₂, mkI]; norm_num, by simp [a, s, s₂, mkI]⟩
  have hy : (.e3 : Ex44Elem) ∈ CanonicalMAryHypergroup.hadd a := by rw [Ex44Elem.hadd_eq]; rfl
  have hinf_eq : Finset.univ.inf' (finAddNonempty (m := 2) (n := 4) (R := Ex44Elem)) s = s₂ :=
    le_antisymm (Finset.inf'_le s (Finset.mem_univ 1)) (Finset.le_inf' _ _ fun i _ ↦ by
      fin_cases i
      · exact IntervalNumber.le_iff_coe.mpr
          ⟨by simp [s, s₁, s₂, mkI]; norm_num, by simp [s, s₁, s₂, mkI]⟩
      · exact le_rfl)
  have hres := h.1 a s hs_ne ha .e3 hy
  simp only [evalFuzzyRel_inOrQRel, memOrQ_iff, memIntervalFuzzy_iff, qCoincident_iff,
    intervalAddGtOne_def, hinf_eq] at hres
  rcases hres with hmem | hq
  · have hup := (IntervalNumber.le_iff_coe.mp hmem).2
    simp only [s₂, mkI, ex44FuzzySet_e3, IntervalNumber.ofReal_upper_coe] at hup; norm_num at hup
  · have hlow := hq.1
    simp only [s₂, mkI, ex44FuzzySet_e3, IntervalNumber.ofReal_lower_coe] at hlow; norm_num at hlow

/-! ### Section 5: Characteristic Functions, Level Subsets, and Threshold Counterexamples -/

/-- If `I` is a hyperideal of `R`, then `chiIntervalFuzzy I` satisfies `IsInOrQFuzzyHyperideal`. -/
theorem IsHyperidealMN.chiIntervalFuzzy_isInOrQFuzzyHyperideal {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {I : Set R} (hI : IsHyperidealMN (m := m) (n := n) I) :
    IsInOrQFuzzyHyperideal (m := m) (n := n) (chiIntervalFuzzy I) :=
  alphaBeta_in_in_imp_in_or_q (chiIntervalFuzzy_isAlphaBeta_in_in hI)

private lemma mem_of_half_le_chiIntervalFuzzy {R : Type*} {I : Set R} {y : R}
    (h : halfInterval ≤ chiIntervalFuzzy I y) : y ∈ I :=
  by_contra fun hnot ↦ half_le_bot_absurd h (chiIntervalFuzzy_apply_of_notMem hnot)

/-- `I` is a hyperideal of `R` iff `I` is nonempty and `chiIntervalFuzzy I` satisfies
`IsInOrQHalfBounded`. -/
theorem isHyperidealMN_iff_chi_in_or_q {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {I : Set R} :
    IsHyperidealMN (m := m) (n := n) I ↔
      I.Nonempty ∧ IsInOrQHalfBounded (m := m) (n := n) (chiIntervalFuzzy I) := by
  constructor
  · intro hI; have hI' := isHyperidealMN_iff.mp hI; rw [isInOrQHalfBounded_iff]
    refine ⟨hI'.1, fun a y hy ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
    · by_cases hall : ∀ i, a i ∈ I
      · rw [chiIntervalFuzzy_apply_of_mem (hI'.2.1 a hall hy)]; exact le_top
      · rcases not_forall.mp hall with ⟨i₀, hi₀⟩
        exact inf_le_left.trans ((Finset.inf'_le (fun i ↦ chiIntervalFuzzy I (a i))
          (Finset.mem_univ i₀)).trans_eq (chiIntervalFuzzy_apply_of_notMem hi₀) |>.trans bot_le)
    · by_cases hb : b ∈ I
      · rw [chiIntervalFuzzy_apply_of_mem (hI'.2.2.1 b hb)]; exact le_top
      · rw [chiIntervalFuzzy_apply_of_notMem hb, bot_inf_eq]; exact bot_le
    · by_cases hex : ∃ i, b i ∈ I
      · rcases hex with ⟨i, hi⟩; rw [chiIntervalFuzzy_apply_of_mem (hI'.2.2.2 i b hi)]; exact le_top
      · push Not at hex; exact (inf_le_left.trans (Finset.sup'_le _ _ fun j _ ↦
          le_of_eq (chiIntervalFuzzy_apply_of_notMem (hex j)))).trans bot_le
  · rintro ⟨hne, hchi⟩; rw [isHyperidealMN_iff]; rw [isInOrQHalfBounded_iff] at hchi
    refine ⟨hne, fun v hv y hy ↦ mem_of_half_le_chiIntervalFuzzy ?_,
      fun b hb ↦ mem_of_half_le_chiIntervalFuzzy ?_,
        fun i v hv ↦ mem_of_half_le_chiIntervalFuzzy ?_⟩
    · have hinf := Finset.le_inf' (finAddNonempty (m := m) (n := n) (R := R))
        (fun j ↦ chiIntervalFuzzy I (v j)) fun j _ ↦ by rw [chiIntervalFuzzy_apply_of_mem (hv j)]
      exact (top_inf_eq _).symm.trans_le ((inf_le_inf_right _ hinf).trans (hchi.1 v y hy))
    · have hb' := hchi.2.1 b; rwa [chiIntervalFuzzy_apply_of_mem hb, top_inf_eq] at hb'
    · have hsup := (chiIntervalFuzzy_apply_of_mem hv).symm.trans_le
        (Finset.le_sup' (fun j ↦ chiIntervalFuzzy I (v j)) (Finset.mem_univ i))
      exact (top_inf_eq _).symm.trans_le ((inf_le_inf_right _ hsup).trans (hchi.2.2 v))

/-- Without nonemptiness and `IsInOrQHalfBounded`, `IsInOrQFuzzyHyperideal (chiIntervalFuzzy I)`
alone does not imply `IsHyperidealMN I`. -/
theorem not_chi_in_or_q_imp_isHyperidealMN :
    ¬ (∀ (R : Type) (m n : ℕ) [KrasnerMNHyperring m n R] (I : Set R),
      IsInOrQFuzzyHyperideal (m := m) (n := n) (chiIntervalFuzzy I) →
        IsHyperidealMN (m := m) (n := n) I) := by
  intro hall; have hI := hall (DiscreteKrasnerMN (ℤ × ℤ)) 2 2 diagPairSet
    (alphaBeta_in_in_imp_in_or_q diagPairSet_isAlphaBeta_in_in)
  rw [isHyperidealMN_def] at hI
  exact diagWitnessPair_mul_notMem (hI.2 0 diagWitnessPair (rfl : diagWitnessPair 0 ∈ diagPairSet))

/-- Without `∀ x : R, A x ≠ ⊥`, a nonempty level subset `levelSubset A s` for `⊥ < s ≤ halfInterval`
of an `(∈, ∈ ∨ q)`-fuzzy hyperideal need not be a hyperideal. -/
theorem not_levelSubset_isHyperidealMN_of_in_or_q :
    ¬ (∀ (R : Type) (m n : ℕ) [KrasnerMNHyperring m n R] (A : IntervalFuzzySet R),
      IsInOrQFuzzyHyperideal (m := m) (n := n) A →
        ∀ s : IntervalNumber, ⊥ < s → s ≤ halfInterval → (levelSubset A s).Nonempty →
          IsHyperidealMN (m := m) (n := n) (levelSubset A s)) := by
  intro hall
  have hmem0 : halfInterval ≤ chiIntervalFuzzy diagPairSet (diagWitnessPair 0) := by
    rw [chiIntervalFuzzy_apply_of_mem (rfl : diagWitnessPair 0 ∈ diagPairSet)]; exact le_top
  have hI := hall (DiscreteKrasnerMN (ℤ × ℤ)) 2 2 (chiIntervalFuzzy diagPairSet)
    (alphaBeta_in_in_imp_in_or_q diagPairSet_isAlphaBeta_in_in) halfInterval bot_lt_halfInterval
    le_rfl ⟨diagWitnessPair 0, mem_levelSubset_iff.mpr hmem0⟩
  rw [isHyperidealMN_def] at hI
  exact half_le_bot_absurd (mem_levelSubset_iff.mp
    (hI.2 0 diagWitnessPair (mem_levelSubset_iff.mpr hmem0)))
    (chiIntervalFuzzy_apply_of_notMem diagWitnessPair_mul_notMem)

/-- If `A` is an `(∈, ∈ ∨ q)`-fuzzy hyperideal with `∀ x : R, A x ≠ ⊥`, every nonempty level subset
`levelSubset A s` for `⊥ < s ≤ halfInterval` is a hyperideal of `R`. -/
theorem levelSubset_isHyperidealMN_of_in_or_q {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} (hA : IsInOrQFuzzyHyperideal (m := m) (n := n) A)
    (hne_bot : ∀ x : R, A x ≠ ⊥) {s : IntervalNumber} (hs0 : ⊥ < s) (hsHalf : s ≤ halfInterval)
    (hne : (levelSubset A s).Nonempty) :
    IsHyperidealMN (m := m) (n := n) (levelSubset A s) :=
  levelSubset_isHyperidealMN_of_inOrQHalfBounded
    (hA.toIsInOrQFuzzyHyperidealComparable.toIsInOrQHalfBounded hne_bot) hs0 hsHalf hne

/-- Disproof of the literal `rmax` (`⊔`) version of Definition 4.9(3) at `(⊥, halfInterval)`. -/
theorem not_isThresholdFuzzyHyperideal_literal_rmax :
    ¬ (∀ (R : Type) (m n : ℕ) [KrasnerMNHyperring m n R] (A : IntervalFuzzySet R),
      IsInOrQFuzzyHyperideal (m := m) (n := n) A →
        ∀ b : Fin n → R,
          Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ⊔
            halfInterval ≤ A (KrasnerMNHyperring.hmul m b) ⊔ ⊥) :=
  fun hall ↦ not_isInOrQFuzzyHyperideal_iff_literal_rmax fun R m n _ A hA b ↦ by
    simpa only [sup_bot_eq] using hall R m n A hA b

private noncomputable def upperHalfCounterA : IntervalFuzzySet Ex44Elem :=
  ⟨fun | .e0 => mkI (2 / 5) (7 / 10) | .e1 => mkI (1 / 2) (7 / 10)
       | .e2 => mkI (2 / 5) (2 / 5)  | .e3 => mkI (2 / 5) (2 / 5)⟩
private def isUpperB : Ex44Elem → Bool | .e2 | .e3 => true | .e0 | .e1 => false

private lemma upperHalfCounterA_le_topVal (x : Ex44Elem) :
    upperHalfCounterA x ≤ mkI (1 / 2) (7 / 10) := IntervalNumber.le_iff_coe.mpr
  (by cases x <;> refine ⟨?_, ?_⟩ <;> simp [upperHalfCounterA, mkI] <;> norm_num)

private lemma topVal_le_sup_half_of_not_isUpperB {y : Ex44Elem} (hy : isUpperB y = false) :
    mkI (1 / 2) (7 / 10) ≤ upperHalfCounterA y ⊔ halfInterval := by
  cases y <;> simp [isUpperB] at hy
  · exact IntervalNumber.le_iff_coe.mpr
      ⟨by simpa only [mkI, IntervalNumber.ofReal_lower_coe, halfInterval_lower_coe] using
          (IntervalNumber.le_iff_coe.mp (le_sup_right : halfInterval ≤ _)).1,
       by simpa only [upperHalfCounterA, mkI, FuzzySet.LFuzzySet.mk_apply,
          IntervalNumber.ofReal_upper_coe] using
          (IntervalNumber.le_iff_coe.mp (le_sup_left : upperHalfCounterA .e0 ≤ _)).2⟩
  · exact le_sup_left

private lemma upperHalfCounterA_le_half_of_isUpperB {x : Ex44Elem} (hx : isUpperB x = true) :
    upperHalfCounterA x ≤ halfInterval := IntervalNumber.le_iff_coe.mpr
  (by cases x <;> simp [isUpperB] at hx <;>
    exact ⟨by simp [upperHalfCounterA, mkI]; norm_num, by simp [upperHalfCounterA, mkI]; norm_num⟩)

private lemma ex44Mul_eq_e0_of_not_isUpperB (b : Fin 4 → Ex44Elem) {k : Fin 4}
    (hk : isUpperB (b k) = false) : Ex44Elem.ex44Mul b = .e0 := by
  have hB : ∀ x, Ex44Elem.isB x = isUpperB x := fun x ↦ by cases x <;> rfl
  change (if Ex44Elem.isB (b 0) && Ex44Elem.isB (b 1) && Ex44Elem.isB (b 2) &&
    Ex44Elem.isB (b 3) then Ex44Elem.e2 else .e0) = .e0
  simp only [hB]; fin_cases k <;> simp_all

private lemma upperHalfCounterA_clauses :
    (∀ (a : Fin 2 → Ex44Elem) (y : Ex44Elem), y ∈ CanonicalMAryHypergroup.hadd a →
      Finset.univ.inf' (finAddNonempty (m := 2) (n := 4) (R := Ex44Elem))
        (fun i ↦ upperHalfCounterA (a i)) ≤ upperHalfCounterA y ⊔ halfInterval) ∧
    (∀ b : Ex44Elem, upperHalfCounterA b ≤ upperHalfCounterA (-b) ⊔ halfInterval) ∧
    (∀ b : Fin 4 → Ex44Elem,
      Finset.univ.sup' (finMulNonempty (m := 2) (n := 4) (R := Ex44Elem))
        (fun j ↦ upperHalfCounterA (b j)) ≤
        upperHalfCounterA (KrasnerMNHyperring.hmul 2 b) ⊔ halfInterval) := by
  refine ⟨fun a y hy ↦ ?_, fun b ↦ by rw [Ex44Elem.neg_eq]; exact le_sup_left, fun b ↦ ?_⟩
  · cases hyB : isUpperB y
    · exact ((Finset.inf'_le (fun i ↦ upperHalfCounterA (a i)) (Finset.mem_univ 0)).trans
        (upperHalfCounterA_le_topVal (a 0))).trans (topVal_le_sup_half_of_not_isUpperB hyB)
    · have haB : isUpperB (a 0) = true ∨ isUpperB (a 1) = true := by_contra fun hnot ↦ by
        rw [not_or] at hnot
        have hmem : ∀ x, isUpperB x ≠ true → x ∈ ({.e0, .e1} : Set Ex44Elem) :=
          fun x hx ↦ by cases x <;> simp_all [isUpperB]
        have hym := (isHyperidealMN_iff.mp Ex44Elem.isHyperidealMN_ex44_pair).2.1 a
          (fun i ↦ by fin_cases i <;> exact hmem _ (by first | exact hnot.1 | exact hnot.2)) hy
        cases y <;> simp_all [isUpperB]
      rcases haB with h0 | h1 <;>
        exact ((Finset.inf'_le (fun j ↦ upperHalfCounterA (a j)) (Finset.mem_univ _)).trans
          (upperHalfCounterA_le_half_of_isUpperB (by assumption))).trans le_sup_right
  · rw [Ex44Elem.hmul_eq]; by_cases hall : ∀ k : Fin 4, isUpperB (b k) = true
    · exact Finset.sup'_le _ _ fun j _ ↦
        (upperHalfCounterA_le_half_of_isUpperB (hall j)).trans le_sup_right
    · rcases not_forall.mp hall with ⟨k, hk⟩
      rw [ex44Mul_eq_e0_of_not_isUpperB b (Bool.eq_false_iff.mpr hk)]
      exact (Finset.sup'_le _ _ fun j _ ↦ upperHalfCounterA_le_topVal (b j)).trans
        (topVal_le_sup_half_of_not_isUpperB rfl)

/-- Without comparability with `halfInterval`, the unguarded equivalence of Theorem 4.8 fails on
`Ex44Elem`. -/
theorem not_upperHalf_levelSubset_iff_without_comparable :
    ¬ (∀ (R : Type) (m n : ℕ) [KrasnerMNHyperring m n R] (A : IntervalFuzzySet R),
      (∀ s : IntervalNumber, halfInterval < s → (levelSubset A s).Nonempty →
          IsHyperidealMN (m := m) (n := n) (levelSubset A s)) ↔
        (∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
          Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ≤
            A y ⊔ halfInterval) ∧
        (∀ b : R, A b ≤ A (-b) ⊔ halfInterval) ∧
        (∀ b : Fin n → R,
          Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ≤
            A (KrasnerMNHyperring.hmul m b) ⊔ halfInterval)) := by
  intro hall; let s := mkI (1 / 2) (3 / 5)
  have hs_gt : halfInterval < s := IntervalNumber.lt_iff_endpoints.mpr
    ⟨IntervalNumber.le_iff_coe.mpr ⟨by simp [s, mkI], by simp [s, mkI]; norm_num⟩,
     Or.inr (by change (halfInterval.upper : ℝ) < (s.upper : ℝ); simp [s, mkI]; norm_num)⟩
  have hne : (levelSubset upperHalfCounterA s).Nonempty := ⟨.e1, mem_levelSubset_iff.mpr
    (IntervalNumber.le_iff_coe.mpr ⟨by simp [s, upperHalfCounterA, mkI],
      by simp [s, upperHalfCounterA, mkI]; norm_num⟩)⟩
  have hlow := (IntervalNumber.le_iff_coe.mp (mem_levelSubset_iff.mp (zero_mem_of_isHyperidealMN
    (((hall Ex44Elem 2 4 upperHalfCounterA).mpr upperHalfCounterA_clauses) s hs_gt hne)))).1
  simp only [s, upperHalfCounterA, mkI, FuzzySet.LFuzzySet.mk_apply,
    IntervalNumber.ofReal_lower_coe] at hlow; norm_num at hlow

/-- Without comparability with `s₁`, the unguarded equivalence of Theorem 4.10 fails at
`(halfInterval, ⊤)`. -/
theorem not_isThresholdFuzzyHyperideal_iff_without_comparable :
    ¬ (∀ (R : Type) (m n : ℕ) [KrasnerMNHyperring m n R]
      (s₁ s₂ : IntervalNumber), s₁ < s₂ → ∀ (A : IntervalFuzzySet R),
      IsThresholdFuzzyHyperideal (m := m) (n := n) s₁ s₂ A ↔
        ∀ s : IntervalNumber, s₁ < s → s ≤ s₂ → (levelSubset A s).Nonempty →
          IsHyperidealMN (m := m) (n := n) (levelSubset A s)) := by
  intro hall; refine not_upperHalf_levelSubset_iff_without_comparable fun R m n _ A ↦ ?_
  simpa only [le_top, forall_true_left, isThresholdFuzzyHyperideal_iff_clauses, inf_top_eq] using
    (hall R m n halfInterval ⊤ halfInterval_lt_top A).symm

private noncomputable def witnessHi : IntervalNumber := mkI (4 / 5) (9 / 10)
private noncomputable def witnessLo : IntervalNumber := mkI (2 / 5) (1 / 2)
private noncomputable def ex44IdealFuzzyWitness : IntervalFuzzySet Ex44Elem :=
  ⟨fun | .e0 | .e1 => witnessHi | .e2 | .e3 => witnessLo⟩

/-- Unconditional non-vacuity witness: `Ex44Elem` is a nontrivial Krasner `(2, 4)`-hyperring
admitting a non-vanishing, proper interval-valued `(∈, ∈ ∨ q)`-fuzzy hyperideal satisfying
`IsInOrQHalfBounded`. -/
theorem exists_inOrQ_nonvacuity_witness :
    ∃ (R : Type) (_ : Nontrivial R) (_ : KrasnerMNHyperring 2 4 R) (A : IntervalFuzzySet R),
      (∀ x : R, A x ≠ ⊥) ∧ IsInOrQFuzzyHyperideal (m := 2) (n := 4) A ∧
      IsInOrQHalfBounded (m := 2) (n := 4) A ∧ IsProperIntervalFuzzySet A := by
  have hbot : ∀ x : Ex44Elem, ex44IdealFuzzyWitness x ≠ ⊥ := fun x ↦ IntervalNumber.ne_bot_iff.mpr
    (by cases x <;> simp only [ex44IdealFuzzyWitness, witnessHi, witnessLo, mkI,
      FuzzySet.LFuzzySet.mk_apply, IntervalNumber.ofReal_upper_coe] <;> norm_num)
  have hle : witnessLo ≤ witnessHi := IntervalNumber.le_iff_coe.mpr
    ⟨by simp only [witnessLo, witnessHi, mkI, IntervalNumber.ofReal_lower_coe]; norm_num,
     by simp only [witnessLo, witnessHi, mkI, IntervalNumber.ofReal_upper_coe]; norm_num⟩
  have hInt : IsIntervalFuzzyHyperideal (m := 2) (n := 4) ex44IdealFuzzyWitness := by
    rw [isIntervalFuzzyHyperideal_iff_levelSubset]; intro s _ ⟨w, hw⟩
    rw [mem_levelSubset_iff] at hw
    by_cases hs : s ≤ witnessLo
    · rw [show levelSubset ex44IdealFuzzyWitness s = Set.univ from Set.eq_univ_iff_forall.mpr
        fun x ↦ mem_levelSubset_iff.mpr (by cases x <;> first | exact hs | exact hs.trans hle)]
      exact isHyperidealMN_top
    · have hs1 : s ≤ witnessHi := by cases w <;> first | exact hw | exact absurd hw hs
      rw [show levelSubset ex44IdealFuzzyWitness s = {.e0, .e1} from by
        ext x; cases x <;> simp [mem_levelSubset_iff, ex44IdealFuzzyWitness, hs, hs1]]
      exact Ex44Elem.isHyperidealMN_ex44_pair
  exact ⟨Ex44Elem, ⟨.e0, .e1, by decide⟩, inferInstance, ex44IdealFuzzyWitness, hbot,
    hInt.toIsInOrQFuzzyHyperideal,
    hInt.toIsInOrQFuzzyHyperideal.toIsInOrQHalfBounded_of_ne_bot hbot,
    isProperIntervalFuzzySet_iff.mpr ⟨.e0, .e2, fun heq ↦ by
      simpa [ex44IdealFuzzyWitness, witnessHi, witnessLo, mkI] using
        congrArg (fun z : IntervalNumber ↦ (z.lower : ℝ)) heq⟩⟩

end Papers.arxiv_2208_14190

end
