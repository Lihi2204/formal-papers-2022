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

public import Papers.arxiv_2208_14190.IntervalLattice
public import Papers.arxiv_2208_14190.KrasnerHyperring

/-!
# Threshold and Level-Subset Characterizations of Interval-Valued Fuzzy Hyperideals

This module formalizes the lattice-threshold and level-subset characterizations from Section 4 of
Anbarloei's study of interval-valued $(\alpha, \beta)$-fuzzy hyperideals in Krasner
$(m, n)$-hyperrings (`arXiv:2208.14190v1`, lines 433–588):

1. **Interval-valued fuzzy hyperideals**: `IsIntervalFuzzyHyperideal` and
   `isIntervalFuzzyHyperideal_iff_levelSubset`.
2. **Half-bounded lattice characterization**: `IsInOrQHalfBounded` (using `⊓ [0.5, 0.5]`) and
   `levelSubset_isHyperidealMN_of_inOrQHalfBounded` on `⊥ < s ≤ halfInterval`.
3. **Upper-half level-subset characterization**: `upperHalf_levelSubset_iff` on
   `halfInterval < s` under comparability with `halfInterval`.
4. **Threshold fuzzy hyperideals**: `IsThresholdFuzzyHyperideal` (with repaired `⊓ s₂`),
   specializations at `(⊥, ⊤)` and `(⊥, halfInterval)`, and `isThresholdFuzzyHyperideal_iff`.

## Source correspondence (`main.tex`, `arXiv:2208.14190v1`)
- Section 4 (Definition 4.1 & Theorem 4.2, lines 433–445):
  `IsIntervalFuzzyHyperideal`, `isIntervalFuzzyHyperideal_iff_levelSubset`.
- Section 4 (Theorems 4.5, 4.7, 4.8, `\label{11}`–`\label{13}`, lines 479–571):
  `IsInOrQHalfBounded`, `levelSubset_isHyperidealMN_of_inOrQHalfBounded`,
  `upperHalf_levelSubset_iff`.
- Section 4 (Definition 4.9 & Theorem 4.10, lines 572–588):
  `IsThresholdFuzzyHyperideal`, `isThresholdFuzzyHyperideal_bot_top_iff`,
  `isThresholdFuzzyHyperideal_bot_half_iff`, `isThresholdFuzzyHyperideal_iff`.

## Formalization notes
See `Papers/arxiv_2208_14190/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2208_14190

open Hyperstructure

/-! ### Section 1: Interval-Valued, Half-Bounded, and Threshold Fuzzy Hyperideals -/

/-- An interval-valued fuzzy set `A` of a Krasner `(m, n)`-hyperring `R` is an $n$-ary
interval-valued fuzzy hyperideal if:
1. `inf'_i A (a i) ≤ A y` for every `y ∈ hadd a`,
2. `A b ≤ A (-b)` for every `b : R`,
3. `sup'_j A (b j) ≤ A (hmul m b)` for every `b : Fin n → R`. -/
def IsIntervalFuzzyHyperideal {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) : Prop :=
  (∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
    Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ≤ A y) ∧
  (∀ b : R, A b ≤ A (-b)) ∧
  (∀ b : Fin n → R,
    Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ≤
      A (KrasnerMNHyperring.hmul m b))

/-- Definitional unfolding of `IsIntervalFuzzyHyperideal`. -/
lemma isIntervalFuzzyHyperideal_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) :
    IsIntervalFuzzyHyperideal (m := m) (n := n) A =
      ((∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
        Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ≤ A y) ∧
      (∀ b : R, A b ≤ A (-b)) ∧
      (∀ b : Fin n → R,
        Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ≤
          A (KrasnerMNHyperring.hmul m b))) := by rfl

/-- Characterization of `IsIntervalFuzzyHyperideal`. -/
@[grind =] lemma isIntervalFuzzyHyperideal_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} :
    IsIntervalFuzzyHyperideal (m := m) (n := n) A ↔
      (∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
        Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ≤ A y) ∧
      (∀ b : R, A b ≤ A (-b)) ∧
      (∀ b : Fin n → R,
        Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ≤
          A (KrasnerMNHyperring.hmul m b)) := Iff.rfl

/-- Half-bounded lattice characterization using `⊓ halfInterval` (`rmin` with `[0.5, 0.5]`) across
all three hyperideal clauses. -/
def IsInOrQHalfBounded {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) : Prop :=
  (∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
    Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ⊓
      halfInterval ≤ A y) ∧
  (∀ b : R, A b ⊓ halfInterval ≤ A (-b)) ∧
  (∀ b : Fin n → R,
    Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ⊓
      halfInterval ≤ A (KrasnerMNHyperring.hmul m b))

/-- Definitional unfolding of `IsInOrQHalfBounded`. -/
lemma isInOrQHalfBounded_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) :
    IsInOrQHalfBounded (m := m) (n := n) A =
      ((∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
        Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ⊓
          halfInterval ≤ A y) ∧
      (∀ b : R, A b ⊓ halfInterval ≤ A (-b)) ∧
      (∀ b : Fin n → R,
        Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ⊓
          halfInterval ≤ A (KrasnerMNHyperring.hmul m b))) := by rfl

/-- Characterization of `IsInOrQHalfBounded`. -/
@[grind =] lemma isInOrQHalfBounded_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} :
    IsInOrQHalfBounded (m := m) (n := n) A ↔
      (∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
        Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ⊓
          halfInterval ≤ A y) ∧
      (∀ b : R, A b ⊓ halfInterval ≤ A (-b)) ∧
      (∀ b : Fin n → R,
        Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ⊓
          halfInterval ≤ A (KrasnerMNHyperring.hmul m b)) := Iff.rfl

/-- An interval-valued fuzzy set `A` of a Krasner `(m, n)`-hyperring `R` is an $n$-ary
interval-valued fuzzy hyperideal with thresholds `(s₁, s₂)` if:
1. `(inf'_i A (a i)) ⊓ s₂ ≤ A y ⊔ s₁` for every `y ∈ hadd a`,
2. `A b ⊓ s₂ ≤ A (-b) ⊔ s₁` for every `b : R`,
3. `(sup'_j A (b j)) ⊓ s₂ ≤ A (hmul m b) ⊔ s₁` for every `b : Fin n → R`. -/
def IsThresholdFuzzyHyperideal {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (s₁ s₂ : IntervalNumber) (A : IntervalFuzzySet R) : Prop :=
  (∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
    Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ⊓ s₂ ≤
      A y ⊔ s₁) ∧
  (∀ b : R, A b ⊓ s₂ ≤ A (-b) ⊔ s₁) ∧
  (∀ b : Fin n → R,
    Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ⊓ s₂ ≤
      A (KrasnerMNHyperring.hmul m b) ⊔ s₁)

/-- Definitional unfolding of `IsThresholdFuzzyHyperideal`. -/
lemma isThresholdFuzzyHyperideal_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (s₁ s₂ : IntervalNumber) (A : IntervalFuzzySet R) :
    IsThresholdFuzzyHyperideal (m := m) (n := n) s₁ s₂ A =
      ((∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
        Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ⊓ s₂ ≤
          A y ⊔ s₁) ∧
      (∀ b : R, A b ⊓ s₂ ≤ A (-b) ⊔ s₁) ∧
      (∀ b : Fin n → R,
        Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ⊓ s₂ ≤
          A (KrasnerMNHyperring.hmul m b) ⊔ s₁)) := by rfl

/-- Characterization of `IsThresholdFuzzyHyperideal` in terms of its three lattice inequalities. -/
@[grind =] lemma isThresholdFuzzyHyperideal_iff_clauses {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {s₁ s₂ : IntervalNumber} {A : IntervalFuzzySet R} :
    IsThresholdFuzzyHyperideal (m := m) (n := n) s₁ s₂ A ↔
      (∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
        Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ⊓ s₂ ≤
          A y ⊔ s₁) ∧
      (∀ b : R, A b ⊓ s₂ ≤ A (-b) ⊔ s₁) ∧
      (∀ b : Fin n → R,
        Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ⊓ s₂ ≤
          A (KrasnerMNHyperring.hmul m b) ⊔ s₁) := Iff.rfl

/-- Threshold fuzzy hyperideals with thresholds `(⊥, ⊤)` coincide with ordinary interval-valued
fuzzy hyperideals. -/
theorem isThresholdFuzzyHyperideal_bot_top_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} :
    IsThresholdFuzzyHyperideal (m := m) (n := n) ⊥ ⊤ A ↔
      IsIntervalFuzzyHyperideal (m := m) (n := n) A := by
  simp only [isThresholdFuzzyHyperideal_iff_clauses, isIntervalFuzzyHyperideal_iff, inf_top_eq,
    sup_bot_eq]

/-- Threshold fuzzy hyperideals with thresholds `(⊥, halfInterval)` coincide with
`IsInOrQHalfBounded`. -/
theorem isThresholdFuzzyHyperideal_bot_half_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} :
    IsThresholdFuzzyHyperideal (m := m) (n := n) ⊥ halfInterval A ↔
      IsInOrQHalfBounded (m := m) (n := n) A := by
  simp only [isThresholdFuzzyHyperideal_iff_clauses, isInOrQHalfBounded_iff, sup_bot_eq]

/-! ### Section 2: Level-Subset Characterizations -/

private lemma inf_le_sup_of_threshold {x y s₁ s₂ : IntervalNumber}
    (h_imp : ∀ s : IntervalNumber, s₁ < s → s ≤ s₂ → s ≤ x → s ≤ y)
    (hx : ¬ (x ⊓ s₂ ≤ s₁) → s₁ ≤ x) (hs12 : s₁ < s₂) :
    x ⊓ s₂ ≤ y ⊔ s₁ := by
  by_cases hs : x ⊓ s₂ ≤ s₁
  · exact hs.trans le_sup_right
  · exact (h_imp (x ⊓ s₂) (lt_of_le_not_ge (le_inf (hx hs) (le_of_lt hs12)) hs)
      inf_le_right inf_le_left).trans le_sup_left

/-- When every value `A x` is comparable with `s₁` (`s₁ < s₂`), `A` is a threshold fuzzy
hyperideal with thresholds `(s₁, s₂)` if and only if every nonempty level subset `levelSubset A s`
for `s₁ < s ≤ s₂` is a hyperideal of `R`. -/
theorem isThresholdFuzzyHyperideal_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {s₁ s₂ : IntervalNumber} (hs12 : s₁ < s₂) {A : IntervalFuzzySet R}
    (hcomp : ∀ x : R, A x ≤ s₁ ∨ s₁ ≤ A x) :
    IsThresholdFuzzyHyperideal (m := m) (n := n) s₁ s₂ A ↔
      ∀ s : IntervalNumber, s₁ < s → s ≤ s₂ → (levelSubset A s).Nonempty →
        IsHyperidealMN (m := m) (n := n) (levelSubset A s) := by
  constructor
  · intro hA s hs1 hs2 hne
    rw [isThresholdFuzzyHyperideal_iff_clauses] at hA
    rw [isHyperidealMN_iff]
    refine ⟨hne, fun v hv y hy ↦ ?_, fun b hb ↦ ?_, fun i v hv ↦ ?_⟩
    · have hinf : s ≤ Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R))
          (fun j ↦ A (v j)) := Finset.le_inf' _ _ fun j _ ↦ mem_levelSubset_iff.mp (hv j)
      have hle : s ≤ A y ⊔ s₁ := (le_inf hinf hs2).trans (hA.1 v y hy)
      rcases hcomp y with hy1 | hy2
      · exact absurd (hle.trans (sup_le hy1 le_rfl)) (not_le_of_gt hs1)
      · rw [sup_eq_left.mpr hy2] at hle
        exact mem_levelSubset_iff.mpr hle
    · have hle : s ≤ A (-b) ⊔ s₁ := (le_inf (mem_levelSubset_iff.mp hb) hs2).trans (hA.2.1 b)
      rcases hcomp (-b) with hb1 | hb2
      · exact absurd (hle.trans (sup_le hb1 le_rfl)) (not_le_of_gt hs1)
      · rw [sup_eq_left.mpr hb2] at hle
        exact mem_levelSubset_iff.mpr hle
    · have hsup : s ≤ Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R))
          (fun j ↦ A (v j)) :=
        (mem_levelSubset_iff.mp hv).trans (Finset.le_sup' (fun j ↦ A (v j)) (Finset.mem_univ i))
      have hle : s ≤ A (KrasnerMNHyperring.hmul m v) ⊔ s₁ := (le_inf hsup hs2).trans (hA.2.2 v)
      rcases hcomp (KrasnerMNHyperring.hmul m v) with hm1 | hm2
      · exact absurd (hle.trans (sup_le hm1 le_rfl)) (not_le_of_gt hs1)
      · rw [sup_eq_left.mpr hm2] at hle
        exact mem_levelSubset_iff.mpr hle
  · intro h
    rw [isThresholdFuzzyHyperideal_iff_clauses]
    refine ⟨fun a y hy ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
    · refine inf_le_sup_of_threshold (fun s hs1 hs2 hsx ↦ ?_)
        (fun hs ↦ Finset.le_inf' _ _ fun i _ ↦ (hcomp (a i)).resolve_left fun hai ↦
          hs (inf_le_left.trans ((Finset.inf'_le (fun j ↦ A (a j))
            (Finset.mem_univ i)).trans hai))) hs12
      obtain ⟨i₀, hi₀⟩ := finAddNonempty (m := m) (n := n) (R := R)
      have hne : (levelSubset A s).Nonempty :=
        ⟨a i₀, mem_levelSubset_iff.mpr (hsx.trans (Finset.inf'_le (fun i ↦ A (a i)) hi₀))⟩
      exact mem_levelSubset_iff.mp ((isHyperidealMN_iff.mp (h s hs1 hs2 hne)).2.1 a
        (fun i ↦ mem_levelSubset_iff.mpr (hsx.trans (Finset.inf'_le (fun j ↦ A (a j))
          (Finset.mem_univ i)))) hy)
    · refine inf_le_sup_of_threshold (fun s hs1 hs2 hsx ↦ ?_)
        (fun hs ↦ (hcomp b).resolve_left fun hb ↦ hs (inf_le_left.trans hb)) hs12
      exact mem_levelSubset_iff.mp ((isHyperidealMN_iff.mp
        (h s hs1 hs2 ⟨b, mem_levelSubset_iff.mpr hsx⟩)).2.2.1 b (mem_levelSubset_iff.mpr hsx))
    · refine Finset.sup'_induction
        (p := fun x : IntervalNumber ↦ x ⊓ s₂ ≤ A (KrasnerMNHyperring.hmul m b) ⊔ s₁)
        (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j))
        (fun _ ha _ hb ↦ by rw [inf_sup_right]; exact sup_le ha hb)
        (fun j _ ↦ inf_le_sup_of_threshold (fun s hs1 hs2 hsx ↦ ?_)
          (fun hs ↦ (hcomp (b j)).resolve_left fun hb ↦ hs (inf_le_left.trans hb)) hs12)
      exact mem_levelSubset_iff.mp ((isHyperidealMN_iff.mp
        (h s hs1 hs2 ⟨b j, mem_levelSubset_iff.mpr hsx⟩)).2.2.2 j b
        (mem_levelSubset_iff.mpr hsx))

/-- An interval-valued fuzzy set `A` is an $n$-ary interval-valued fuzzy hyperideal if and only if
every nonempty level subset `levelSubset A s` for `⊥ < s` is a hyperideal of `R`. -/
theorem isIntervalFuzzyHyperideal_iff_levelSubset {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R} :
    IsIntervalFuzzyHyperideal (m := m) (n := n) A ↔
      ∀ s : IntervalNumber, ⊥ < s → (levelSubset A s).Nonempty →
        IsHyperidealMN (m := m) (n := n) (levelSubset A s) := by
  have hiff := isThresholdFuzzyHyperideal_iff (m := m) (n := n) (bot_lt_top (α := IntervalNumber))
    (A := A) (fun _ ↦ Or.inr bot_le)
  rw [isThresholdFuzzyHyperideal_bot_top_iff] at hiff
  simpa only [le_top, forall_true_left] using hiff

/-- If `A` satisfies `IsInOrQHalfBounded`, then every nonempty level subset `levelSubset A s` for
`⊥ < s ≤ halfInterval` is a hyperideal of `R`. -/
theorem levelSubset_isHyperidealMN_of_inOrQHalfBounded {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (hA : IsInOrQHalfBounded (m := m) (n := n) A) {s : IntervalNumber}
    (hs0 : ⊥ < s) (hsHalf : s ≤ halfInterval) (hne : (levelSubset A s).Nonempty) :
    IsHyperidealMN (m := m) (n := n) (levelSubset A s) :=
  ((isThresholdFuzzyHyperideal_iff (m := m) (n := n) bot_lt_halfInterval
    (fun _ ↦ Or.inr bot_le)).mp (isThresholdFuzzyHyperideal_bot_half_iff.mpr hA)) s hs0 hsHalf hne

/-- When every value `A x` is comparable with `[0.5, 0.5]`, every nonempty level subset
`levelSubset A s` for `halfInterval < s` is a hyperideal if and only if `A` satisfies the three
upper-half inequalities with `⊔ halfInterval`. -/
theorem upperHalf_levelSubset_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} (hcomp : ∀ x : R, A x ≤ halfInterval ∨ halfInterval ≤ A x) :
    (∀ s : IntervalNumber, halfInterval < s → (levelSubset A s).Nonempty →
        IsHyperidealMN (m := m) (n := n) (levelSubset A s)) ↔
      (∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
        Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ≤
          A y ⊔ halfInterval) ∧
      (∀ b : R, A b ≤ A (-b) ⊔ halfInterval) ∧
      (∀ b : Fin n → R,
        Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ≤
          A (KrasnerMNHyperring.hmul m b) ⊔ halfInterval) := by
  have hiff := isThresholdFuzzyHyperideal_iff (m := m) (n := n) halfInterval_lt_top hcomp
  simp only [le_top, forall_true_left, isThresholdFuzzyHyperideal_iff_clauses, inf_top_eq] at hiff
  exact hiff.symm

end Papers.arxiv_2208_14190

end
