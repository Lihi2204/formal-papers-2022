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
public import Papers.arxiv_2208_14190.KrasnerModels

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interval-Valued $(\alpha, \beta)$-Fuzzy Hyperideals in Krasner $(m, n)$-Hyperrings

Formalization of Section 3 of Anbarloei's study of interval-valued $(\alpha, \beta)$-fuzzy
hyperideals in a Krasner $(m, n)$-hyperring $\mathcal{R}$ (`arXiv:2208.14190v1`, lines 371–426)
on top of `Hyperstructure.KrasnerMNHyperring`, `IntervalNumber`, and `IntervalFuzzySet`:

1. **Interval-valued $(\alpha, \beta)$-fuzzy hyperideals (Definition 3.1)**:
   `IsAlphaBetaHyperideal`, `IsAlphaBetaHyperidealSingle`, `IsAlphaBetaHyperideal.toSingle`, and
   `isAlphaBeta_in_in_iff`.
2. **Basic properties and characteristic functions (Remark, Theorems 3.2–3.4)**:
   `empty_memAndQ_of_le_half`, `alphaBeta_in_in_imp_in_or_q`, `alphaBeta_in_or_q_imp_in_in_or_q`,
   and `chiIntervalFuzzy_isAlphaBeta_in_in`.
3. **Decomposition into non-equivalent $(\in, \in)$-fuzzy hyperideals (Theorem 3.5)**:
   `exists_union_not_equivalent_of_three_le_image` (omitting the redundant proper-hyperideal
   hypothesis on `R`, since `|Im A| ≥ 3` already ensures properness of `A`, `A₁`, and `A₂`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2208_14190

open Hyperstructure

/-! ### Section 1: Interval-Valued $(\alpha, \beta)$-Fuzzy Hyperideals (Definition 3.1) -/

/-- Definition 3.1: an interval-valued fuzzy set `A` on a Krasner `(m, n)`-hyperring
`R` is an $n$-ary interval-valued `(α, β)`-fuzzy hyperideal if for all non-bottom interval
thresholds `s i`, `r`, `t j` and elements `a i`, `x`, `b j`:
1. `(∀ i, F(a i; s i) α A) → ∀ y ∈ hadd a, F(y; inf'_i s i) β A`,
2. `F(x; r) α A → F(-x; r) β A`,
3. `(∀ j, F(b j; t j) α A) → F(hmul m b; sup'_j t j) β A`. -/
def IsAlphaBetaHyperideal {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (α β : FuzzyRelationKind) (A : IntervalFuzzySet R) : Prop :=
  (∀ (a : Fin m → R) (s : Fin m → IntervalNumber),
    (∀ i, s i ≠ ⊥) → (∀ i, evalFuzzyRel α (a i) (s i) A) →
    ∀ y ∈ CanonicalMAryHypergroup.hadd a,
      evalFuzzyRel β y (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s) A) ∧
  (∀ (x : R) (r : IntervalNumber),
    r ≠ ⊥ → evalFuzzyRel α x r A → evalFuzzyRel β (-x) r A) ∧
  (∀ (b : Fin n → R) (t : Fin n → IntervalNumber),
    (∀ j, t j ≠ ⊥) → (∀ j, evalFuzzyRel α (b j) (t j) A) →
    evalFuzzyRel β (KrasnerMNHyperring.hmul m b)
      (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t) A)

/-- Definitional unfolding of `IsAlphaBetaHyperideal`. -/
lemma isAlphaBetaHyperideal_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (α β : FuzzyRelationKind) (A : IntervalFuzzySet R) :
    IsAlphaBetaHyperideal (m := m) (n := n) α β A =
      ((∀ (a : Fin m → R) (s : Fin m → IntervalNumber), (∀ i, s i ≠ ⊥) →
        (∀ i, evalFuzzyRel α (a i) (s i) A) → ∀ y ∈ CanonicalMAryHypergroup.hadd a,
          evalFuzzyRel β y (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s) A) ∧
      (∀ (x : R) (r : IntervalNumber), r ≠ ⊥ → evalFuzzyRel α x r A → evalFuzzyRel β (-x) r A) ∧
      (∀ (b : Fin n → R) (t : Fin n → IntervalNumber), (∀ j, t j ≠ ⊥) →
        (∀ j, evalFuzzyRel α (b j) (t j) A) → evalFuzzyRel β (KrasnerMNHyperring.hmul m b)
          (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t) A)) := by rfl

/-- Characterization of `IsAlphaBetaHyperideal`. -/
@[grind =] lemma isAlphaBetaHyperideal_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {α β : FuzzyRelationKind} {A : IntervalFuzzySet R} :
    IsAlphaBetaHyperideal (m := m) (n := n) α β A ↔
      (∀ (a : Fin m → R) (s : Fin m → IntervalNumber), (∀ i, s i ≠ ⊥) →
        (∀ i, evalFuzzyRel α (a i) (s i) A) → ∀ y ∈ CanonicalMAryHypergroup.hadd a,
          evalFuzzyRel β y (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) s) A) ∧
      (∀ (x : R) (r : IntervalNumber), r ≠ ⊥ → evalFuzzyRel α x r A → evalFuzzyRel β (-x) r A) ∧
      (∀ (b : Fin n → R) (t : Fin n → IntervalNumber), (∀ j, t j ≠ ⊥) →
        (∀ j, evalFuzzyRel α (b j) (t j) A) → evalFuzzyRel β (KrasnerMNHyperring.hmul m b)
          (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) t) A) := Iff.rfl

/-- Single-threshold variant of `IsAlphaBetaHyperideal` using uniform `s ≠ ⊥` in (1) and
`t ≠ ⊥` in (3). -/
def IsAlphaBetaHyperidealSingle {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (α β : FuzzyRelationKind) (A : IntervalFuzzySet R) : Prop :=
  (∀ (a : Fin m → R) (s : IntervalNumber), s ≠ ⊥ → (∀ i, evalFuzzyRel α (a i) s A) →
    ∀ y ∈ CanonicalMAryHypergroup.hadd a, evalFuzzyRel β y s A) ∧
  (∀ (x : R) (r : IntervalNumber), r ≠ ⊥ → evalFuzzyRel α x r A → evalFuzzyRel β (-x) r A) ∧
  (∀ (b : Fin n → R) (t : IntervalNumber), t ≠ ⊥ → (∀ j, evalFuzzyRel α (b j) t A) →
    evalFuzzyRel β (KrasnerMNHyperring.hmul m b) t A)

/-- Definitional unfolding of `IsAlphaBetaHyperidealSingle`. -/
lemma isAlphaBetaHyperidealSingle_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (α β : FuzzyRelationKind) (A : IntervalFuzzySet R) :
    IsAlphaBetaHyperidealSingle (m := m) (n := n) α β A =
      ((∀ (a : Fin m → R) (s : IntervalNumber), s ≠ ⊥ → (∀ i, evalFuzzyRel α (a i) s A) →
        ∀ y ∈ CanonicalMAryHypergroup.hadd a, evalFuzzyRel β y s A) ∧
      (∀ (x : R) (r : IntervalNumber), r ≠ ⊥ → evalFuzzyRel α x r A → evalFuzzyRel β (-x) r A) ∧
      (∀ (b : Fin n → R) (t : IntervalNumber), t ≠ ⊥ → (∀ j, evalFuzzyRel α (b j) t A) →
        evalFuzzyRel β (KrasnerMNHyperring.hmul m b) t A)) := by rfl

/-- Characterization of `IsAlphaBetaHyperidealSingle`. -/
@[grind =] lemma isAlphaBetaHyperidealSingle_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {α β : FuzzyRelationKind} {A : IntervalFuzzySet R} :
    IsAlphaBetaHyperidealSingle (m := m) (n := n) α β A ↔
      (∀ (a : Fin m → R) (s : IntervalNumber), s ≠ ⊥ → (∀ i, evalFuzzyRel α (a i) s A) →
        ∀ y ∈ CanonicalMAryHypergroup.hadd a, evalFuzzyRel β y s A) ∧
      (∀ (x : R) (r : IntervalNumber), r ≠ ⊥ → evalFuzzyRel α x r A → evalFuzzyRel β (-x) r A) ∧
      (∀ (b : Fin n → R) (t : IntervalNumber), t ≠ ⊥ → (∀ j, evalFuzzyRel α (b j) t A) →
        evalFuzzyRel β (KrasnerMNHyperring.hmul m b) t A) := Iff.rfl

/-- Every interval-valued `(α, β)`-fuzzy hyperideal satisfies the single-threshold form. -/
theorem IsAlphaBetaHyperideal.toSingle {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {α β : FuzzyRelationKind} {A : IntervalFuzzySet R}
    (h : IsAlphaBetaHyperideal (m := m) (n := n) α β A) :
    IsAlphaBetaHyperidealSingle (m := m) (n := n) α β A := by
  rw [isAlphaBetaHyperideal_iff] at h; rw [isAlphaBetaHyperidealSingle_iff]
  refine ⟨fun a s hs ha y hy ↦ ?_, h.2.1, fun b t ht hb ↦ ?_⟩
  · have h1 := h.1 a (fun _ ↦ s) (fun _ ↦ hs) ha y hy; rwa [Finset.inf'_const] at h1
  · have h3 := h.2.2 b (fun _ ↦ t) (fun _ ↦ ht) hb; rwa [Finset.sup'_const] at h3

/-- Direct lattice characterization of `(∈, ∈)`-fuzzy hyperideals without auxiliary threshold
variables. -/
theorem isAlphaBeta_in_in_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} :
    IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A ↔
      (∀ (a : Fin m → R) (y : R), y ∈ CanonicalMAryHypergroup.hadd a →
        Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)) ≤
          A y) ∧
      (∀ x : R, A x ≤ A (-x)) ∧
      (∀ b : Fin n → R, (∀ k, A (b k) ≠ ⊥) →
        Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)) ≤
          A (KrasnerMNHyperring.hmul m b)) := by
  rw [isAlphaBetaHyperideal_iff]; simp only [evalFuzzyRel_inRel, memIntervalFuzzy_iff]
  constructor
  · intro h
    refine ⟨fun a y hy ↦ ?_, fun x ↦ ?_, fun b hb ↦ h.2.2 b (fun j ↦ A (b j)) hb (fun _ ↦ le_rfl)⟩
    · by_cases hbot : ∀ i, A (a i) ≠ ⊥
      · exact h.1 a (fun i ↦ A (a i)) hbot (fun _ ↦ le_rfl) y hy
      · push Not at hbot; rcases hbot with ⟨i₀, hi₀⟩
        exact ((Finset.inf'_le (fun i ↦ A (a i)) (Finset.mem_univ i₀)).trans_eq hi₀).trans bot_le
    · by_cases hbot : A x = ⊥
      · rw [hbot]; exact bot_le
      · exact h.2.1 x (A x) hbot le_rfl
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a s _ hs y hy ↦ ?_, fun x r _ hr ↦ hr.trans (h2 x), fun b t ht hb ↦ ?_⟩
    · exact (Finset.le_inf' _ _ fun i hi ↦ (Finset.inf'_le s hi).trans (hs i)).trans (h1 a y hy)
    · have hne : ∀ k, A (b k) ≠ ⊥ := fun k hbot ↦ ht k (le_bot_iff.mp (hbot ▸ hb k))
      exact (Finset.sup'_le _ _ fun j hj ↦
        (hb j).trans (Finset.le_sup' (fun k ↦ A (b k)) hj)).trans (h3 b hne)

/-! ### Section 2: Remark and Theorems 3.2, 3.3, and 3.4 -/

/-- Remark (lines 389–391): if `A x ≤ [0.5, 0.5]` for all `x : R`, then no fuzzy interval value
`F(x; s)` with `s ≠ ⊥` stands in the `(∈ ∧ q)`-relation to `A`. -/
theorem empty_memAndQ_of_le_half {R : Type*} {A : IntervalFuzzySet R}
    (hA : ∀ x : R, A x ≤ halfInterval) (x : R) (s : IntervalNumber) (hs : s ≠ ⊥) :
    ¬ memAndQ x s A := by
  have hs_pos : (0 : ℝ) < (s.upper : ℝ) := IntervalNumber.ne_bot_iff.mp hs
  rw [memAndQ_iff, memIntervalFuzzy_iff, qCoincident_iff, intervalAddGtOne_def,
    IntervalNumber.le_iff_coe]
  rintro ⟨⟨_, hsu⟩, ⟨_, hgt⟩⟩
  have hAx : ((A x).upper : ℝ) ≤ 1 / 2 :=
    (IntervalNumber.le_iff_coe.mp (hA x)).2.trans_eq halfInterval_upper_coe
  linarith

/-- Theorem 3.2: every interval-valued `(∈, ∈)`-fuzzy hyperideal of a Krasner
`(m, n)`-hyperring is an interval-valued `(∈, ∈ ∨ q)`-fuzzy hyperideal. -/
theorem alphaBeta_in_in_imp_in_or_q {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} (h : IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A) :
    IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inOrQRel A := by
  rw [isAlphaBetaHyperideal_iff] at h ⊢
  simp only [evalFuzzyRel_inRel, evalFuzzyRel_inOrQRel, memOrQ_iff] at h ⊢
  exact ⟨fun a s hs ha y hy ↦ Or.inl (h.1 a s hs ha y hy),
    fun x r hr hx ↦ Or.inl (h.2.1 x r hr hx), fun b t ht hb ↦ Or.inl (h.2.2 b t ht hb)⟩

/-- Theorem 3.3: every interval-valued `(∈ ∨ q, ∈ ∨ q)`-fuzzy hyperideal of a
Krasner `(m, n)`-hyperring is an interval-valued `(∈, ∈ ∨ q)`-fuzzy hyperideal. -/
theorem alphaBeta_in_or_q_imp_in_in_or_q {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R}
    (h : IsAlphaBetaHyperideal (m := m) (n := n) .inOrQRel .inOrQRel A) :
    IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inOrQRel A := by
  rw [isAlphaBetaHyperideal_iff] at h ⊢
  simp only [evalFuzzyRel_inRel, evalFuzzyRel_inOrQRel, memOrQ_iff] at h ⊢
  exact ⟨fun a s hs ha y hy ↦ h.1 a s hs (fun i ↦ Or.inl (ha i)) y hy,
    fun x r hr hx ↦ h.2.1 x r hr (Or.inl hx), fun b t ht hb ↦ h.2.2 b t ht (fun j ↦ Or.inl (hb j))⟩

/-- Theorem 3.4: if `I` is a hyperideal of a Krasner `(m, n)`-hyperring `R`, then
its characteristic interval-valued fuzzy set `χ_I` is an interval-valued `(∈, ∈)`-fuzzy
hyperideal of `R`. -/
theorem chiIntervalFuzzy_isAlphaBeta_in_in {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {I : Set R} (hI : IsHyperidealMN (m := m) (n := n) I) :
    IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel (chiIntervalFuzzy I) := by
  have hI' := isHyperidealMN_iff.mp hI
  rw [isAlphaBetaHyperideal_iff]
  simp only [evalFuzzyRel_inRel, memIntervalFuzzy_iff]
  refine ⟨fun a s hs ha y hy ↦ ?_, fun x r hr hx ↦ ?_, fun b t ht hb ↦ ?_⟩
  · rw [chiIntervalFuzzy_apply_of_mem (hI'.2.1 a (fun i ↦ mem_of_le_chiIntervalFuzzy (hs i) (ha i))
      hy)]; exact le_top
  · rw [chiIntervalFuzzy_apply_of_mem (hI'.2.2.1 x (mem_of_le_chiIntervalFuzzy hr hx))]
    exact le_top
  · obtain ⟨j₀, _⟩ := finMulNonempty (m := m) (n := n) (R := R)
    rw [chiIntervalFuzzy_apply_of_mem (hI'.2.2.2 j₀ b (mem_of_le_chiIntervalFuzzy (ht j₀) (hb j₀)))]
    exact le_top

/-! ### Section 3: Decomposition into Non-Equivalent Fuzzy Hyperideals (Theorem 3.5) -/

section Theorem35

open FuzzySet.IntervalTruth FuzzySet.LFuzzySet

private def lowerCutLeft {R : Type*} (A : IntervalFuzzySet R) (v : IntervalNumber) :
    IntervalFuzzySet R := ⟨fun x ↦ A x ⊓ v⟩

private noncomputable def upperCutRight {R : Type*} (A : IntervalFuzzySet R)
    (v : IntervalNumber) : IntervalFuzzySet R :=
  ⟨fun x ↦ by classical exact if A x ≤ v then ⊥ else A x⟩

private lemma lowerCutLeft_sup_upperCutRight {R : Type*} (A : IntervalFuzzySet R)
    (v : IntervalNumber) : A = lowerCutLeft A v ⊔ upperCutRight A v := by
  apply FuzzySet.LFuzzySet.ext; funext x; simp only [sup_apply, lowerCutLeft, upperCutRight]
  classical
  split_ifs with h
  · rw [inf_eq_left.mpr h, sup_bot_eq]
  · exact le_antisymm le_sup_right (sup_le inf_le_left le_rfl)

private lemma lowerCutLeft_isAlphaBeta_in_in {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} (hA : IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A)
    (v : IntervalNumber) :
    IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel (lowerCutLeft A v) := by
  rcases isAlphaBeta_in_in_iff.mp hA with ⟨h1, h2, h3⟩
  rw [isAlphaBeta_in_in_iff]
  refine ⟨fun a y hy ↦ ?_, fun x ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [lowerCutLeft, mk_apply]
    obtain ⟨i₀, hi₀⟩ := finAddNonempty (m := m) (n := n) (R := R)
    exact (le_inf
      (Finset.le_inf' _ _ fun i hi ↦
        (Finset.inf'_le (fun j ↦ A (a j) ⊓ v) hi).trans inf_le_left)
      ((Finset.inf'_le (fun i ↦ A (a i) ⊓ v) hi₀).trans inf_le_right)).trans
      (inf_le_inf_right v (h1 a y hy))
  · simp only [lowerCutLeft, mk_apply]; exact inf_le_inf_right v (h2 x)
  · simp only [lowerCutLeft, mk_apply] at hb ⊢
    have hbA : ∀ k, A (b k) ≠ ⊥ := fun k hbot ↦ hb k (le_bot_iff.mp (hbot ▸ inf_le_left))
    refine Finset.sup'_le _ _ fun j hj ↦ le_inf ?_ inf_le_right
    exact (inf_le_left.trans (Finset.le_sup' (fun k ↦ A (b k)) hj)).trans (h3 b hbA)

private lemma upperCutRight_isAlphaBeta_in_in_of_proj {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (hA : IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A)
    (v : IntervalNumber) (t : unitInterval) (p : IntervalNumber → unitInterval)
    (hv_iff : ∀ z : IntervalNumber, z ≤ v ↔ p z ≤ t)
    (hp_mono : ∀ {x y : IntervalNumber}, x ≤ y → p x ≤ p y)
    (hp_inf : ∀ {S : Finset (Fin m)} (hS : S.Nonempty) (s : Fin m → IntervalNumber),
      p (S.inf' hS s) = S.inf' hS (fun i ↦ p (s i))) :
    IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel (upperCutRight A v) := by
  rcases isAlphaBeta_in_in_iff.mp hA with ⟨h1, h2, h3⟩
  rw [isAlphaBeta_in_in_iff]
  refine ⟨fun a y hy ↦ ?_, fun x ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [upperCutRight, mk_apply]; classical
    by_cases hall : ∀ i, ¬ (A (a i) ≤ v)
    · have hinf_gt : t < p (Finset.univ.inf'
          (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i))) := by
        rw [hp_inf, Finset.lt_inf'_iff]
        exact fun i _ ↦ lt_of_not_ge fun hle ↦ hall i ((hv_iff _).mpr hle)
      have hy_not : ¬ (A y ≤ v) := fun hy_le ↦
        not_lt_of_ge ((hv_iff _).mp hy_le) (hinf_gt.trans_le (hp_mono (h1 a y hy)))
      rw [show (fun i ↦ if A (a i) ≤ v then (⊥ : IntervalNumber) else A (a i)) =
          fun i ↦ A (a i) from funext fun i ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hall i),
        ite_eq_right_iff.mpr fun h ↦ absurd h hy_not]
      exact h1 a y hy
    · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
      exact ((Finset.inf'_le (fun i ↦ if A (a i) ≤ v then (⊥ : IntervalNumber) else A (a i))
        (Finset.mem_univ i₀)).trans_eq (ite_eq_left_iff.mpr fun h ↦ absurd hi₀ h)).trans bot_le
  · simp only [upperCutRight, mk_apply]; classical
    by_cases hx : A x ≤ v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]; exact bot_le
    · have hnx : ¬ (A (-x) ≤ v) := fun h ↦
        hx ((hv_iff _).mpr ((hp_mono (h2 x)).trans ((hv_iff _).mp h)))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hnx]
      exact h2 x
  · simp only [upperCutRight, mk_apply] at hb ⊢; classical
    have hnot : ∀ k, ¬ (A (b k) ≤ v) := fun k hle ↦ by
      have hk := hb k; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h] at hk; exact hk rfl
    have hbA : ∀ k, A (b k) ≠ ⊥ := fun k hbot ↦ hnot k (hbot ▸ bot_le)
    obtain ⟨j₀, hj₀⟩ := finMulNonempty (m := m) (n := n) (R := R)
    have hgt0 : t < p (A (b j₀)) := lt_of_not_ge fun hle ↦ hnot j₀ ((hv_iff _).mpr hle)
    have hmul_not : ¬ (A (KrasnerMNHyperring.hmul m b) ≤ v) := fun hle ↦
      not_lt_of_ge ((hv_iff _).mp hle) (hgt0.trans_le ((hp_mono
        (Finset.le_sup' (fun j ↦ A (b j)) hj₀)).trans (hp_mono (h3 b hbA))))
    rw [show (fun j ↦ if A (b j) ≤ v then (⊥ : IntervalNumber) else A (b j)) =
        fun j ↦ A (b j) from funext fun j ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnot j),
      ite_eq_right_iff.mpr fun h ↦ absurd h hmul_not]
    exact h3 b hbA

private def DecompWitness {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) : Prop :=
  ∃ A₁ A₂ : IntervalFuzzySet R, A = A₁ ⊔ A₂ ∧
    IsProperIntervalFuzzySet A₁ ∧ IsProperIntervalFuzzySet A₂ ∧
    IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A₁ ∧
    IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A₂ ∧
    ¬ AreEquivalentIntervalFuzzySets A₁ A₂

private lemma decomp_of_cut {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} (hA : IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A)
    (v s : IntervalNumber)
    (hA₂ : IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel (upperCutRight A v))
    {x₁ x₂ x₃ : R} (hx₂ : A x₂ ≤ v) (hx₃ : ¬ (A x₃ ≤ v))
    (hs₂ : s ≤ lowerCutLeft A v x₂) (hs₁ : ¬ (s ≤ lowerCutLeft A v x₁)) :
    DecompWitness (m := m) (n := n) A := by
  have hx₂_bot : upperCutRight A v x₂ = ⊥ := by
    simp only [upperCutRight, mk_apply]
    classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx₂ h
  have hx₃_eq : upperCutRight A v x₃ = A x₃ := by
    simp only [upperCutRight, mk_apply]
    classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx₃
  have hx₃_ne : A x₃ ≠ ⊥ := fun hbot ↦ hx₃ (hbot ▸ bot_le)
  refine ⟨lowerCutLeft A v, upperCutRight A v, lowerCutLeft_sup_upperCutRight A v,
    isProperIntervalFuzzySet_iff.mpr ⟨x₁, x₂, fun heq ↦ hs₁ (heq ▸ hs₂)⟩,
    isProperIntervalFuzzySet_iff.mpr ⟨x₂, x₃, by rw [hx₂_bot, hx₃_eq]; exact hx₃_ne.symm⟩,
    lowerCutLeft_isAlphaBeta_in_in hA v, hA₂, fun heq ↦ ?_⟩
  rw [areEquivalentIntervalFuzzySets_iff] at heq
  rcases (heq ▸ ⟨s, rfl⟩ : levelSubset (lowerCutLeft A v) s ∈
      Set.range (levelSubset (upperCutRight A v))) with ⟨r, hr⟩
  have hr_bot : r = ⊥ :=
    le_bot_iff.mp (by rw [← hx₂_bot, ← mem_levelSubset_iff, hr]; exact mem_levelSubset_iff.mpr hs₂)
  subst hr_bot
  exact hs₁ (mem_levelSubset_iff.mp (by rw [← hr, mem_levelSubset_iff]; exact bot_le))

private lemma decomp_of_lower_cut {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} (hA : IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A)
    (t : unitInterval) (s : IntervalNumber) {x₁ x₂ x₃ : R}
    (hx₂ : (A x₂).lower ≤ t) (hx₃ : t < (A x₃).lower)
    (hs₂ : s ≤ lowerCutLeft A ⟨t, 1, Subtype.mk_le_mk.mpr t.2.2⟩ x₂)
    (hs₁ : ¬ (s ≤ lowerCutLeft A ⟨t, 1, Subtype.mk_le_mk.mpr t.2.2⟩ x₁)) :
    DecompWitness (m := m) (n := n) A :=
  decomp_of_cut hA ⟨t, 1, Subtype.mk_le_mk.mpr t.2.2⟩ s
    (upperCutRight_isAlphaBeta_in_in_of_proj hA ⟨t, 1, Subtype.mk_le_mk.mpr t.2.2⟩ t lower
      (fun z ↦ by
        rw [FuzzySet.IntervalTruth.le_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Subtype.mk_le_mk.mpr z.upper.2.2⟩⟩)
      (fun h ↦ (FuzzySet.IntervalTruth.le_iff.mp h).1)
      (fun hS s' ↦ IntervalNumber.inf'_lower_eq hS s'))
    (FuzzySet.IntervalTruth.le_iff.mpr ⟨hx₂, Subtype.mk_le_mk.mpr (A x₂).upper.2.2⟩)
    (fun h ↦ not_lt_of_ge (FuzzySet.IntervalTruth.le_iff.mp h).1 hx₃) hs₂ hs₁

private lemma decomp_of_upper_cut {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} (hA : IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A)
    (t : unitInterval) (s : IntervalNumber) {x₁ x₂ x₃ : R}
    (hx₂ : (A x₂).upper ≤ t) (hx₃ : t < (A x₃).upper)
    (hs₂ : s ≤ lowerCutLeft A (IntervalNumber.point t) x₂)
    (hs₁ : ¬ (s ≤ lowerCutLeft A (IntervalNumber.point t) x₁)) :
    DecompWitness (m := m) (n := n) A :=
  decomp_of_cut hA (IntervalNumber.point t) s
    (upperCutRight_isAlphaBeta_in_in_of_proj hA (IntervalNumber.point t) t upper
      (fun z ↦ by
        rw [FuzzySet.IntervalTruth.le_iff, IntervalNumber.point_lower, IntervalNumber.point_upper]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨z.lower_le_upper.trans h, h⟩⟩)
      (fun h ↦ (FuzzySet.IntervalTruth.le_iff.mp h).2)
      (fun hS s' ↦ IntervalNumber.inf'_upper_eq hS s'))
    (FuzzySet.IntervalTruth.le_iff.mpr ⟨(A x₂).lower_le_upper.trans hx₂, hx₂⟩)
    (fun h ↦ not_lt_of_ge (FuzzySet.IntervalTruth.le_iff.mp h).2 hx₃) hs₂ hs₁

private lemma exists_strict_chain_of_three_ne {R α : Type*} [LinearOrder α]
    (f : R → α) {x y z : R} (hxy : f x ≠ f y) (hyz : f y ≠ f z) (hxz : f x ≠ f z) :
    ∃ u₁ u₂ u₃ : R, f u₁ < f u₂ ∧ f u₂ < f u₃ := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3
  · exact ⟨x, y, z, h1, h2⟩
  · exact absurd (h1.trans h2) (not_lt_of_gt h3)
  · exact ⟨x, z, y, h3, h2⟩
  · exact ⟨z, x, y, h3, h1⟩
  · exact ⟨y, x, z, h1, h3⟩
  · exact ⟨y, z, x, h2, h3⟩
  · exact absurd (h1.trans h3) (not_lt_of_gt h2)
  · exact ⟨z, y, x, h2, h1⟩

private lemma decomp_of_eq_lower {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} (hA : IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A)
    {p₁ p₂ p₃ : R} (hp₁₂ : A p₁ ≠ A p₂) (hp₂₃ : A p₂ ≠ A p₃) (hp₁₃ : A p₁ ≠ A p₃)
    (hlow : (A p₁).lower = (A p₂).lower)
    (hnup : ¬ ((A p₁).upper ≠ (A p₂).upper ∧
      (A p₂).upper ≠ (A p₃).upper ∧ (A p₁).upper ≠ (A p₃).upper)) :
    DecompWitness (m := m) (n := n) A := by
  suffices h : ∀ {q₁ q₂ q₃ : R}, A q₂ ≠ A q₃ → A q₁ ≠ A q₃ →
      (A q₁).lower = (A q₂).lower → (A q₁).upper < (A q₂).upper →
      ¬ ((A q₁).upper ≠ (A q₂).upper ∧
        (A q₂).upper ≠ (A q₃).upper ∧ (A q₁).upper ≠ (A q₃).upper) →
      DecompWitness (m := m) (n := n) A by
    rcases lt_or_gt_of_ne (fun heq ↦ hp₁₂ (FuzzySet.IntervalTruth.ext hlow heq)) with hlt | hgt
    · exact h hp₂₃ hp₁₃ hlow hlt hnup
    · exact h hp₁₃ hp₂₃ hlow.symm hgt fun ⟨h21, h13, h23⟩ ↦ hnup ⟨h21.symm, h23, h13⟩
  intro q₁ q₂ q₃ hq₂₃ hq₁₃ hql hqu hqn
  have hq₃l : (A q₃).lower ≠ (A q₁).lower := fun heq ↦ hqn ⟨ne_of_lt hqu,
    fun h23 ↦ hq₂₃ (FuzzySet.IntervalTruth.ext (hql.symm.trans heq.symm) h23),
    fun h13 ↦ hq₁₃ (FuzzySet.IntervalTruth.ext heq.symm h13)⟩
  rcases lt_or_gt_of_ne hq₃l with hlt | hgt
  · exact decomp_of_upper_cut hA (A q₁).upper (IntervalNumber.point (A q₁).lower) le_rfl hqu
      (FuzzySet.IntervalTruth.le_iff.mpr ⟨le_inf le_rfl (A q₁).lower_le_upper,
        le_inf (A q₁).lower_le_upper (A q₁).lower_le_upper⟩)
      fun h0 ↦ not_lt_of_ge ((FuzzySet.IntervalTruth.le_iff.mp h0).1.trans inf_le_left) hlt
  · exact decomp_of_lower_cut hA (A q₁).lower
      ⟨0, (A q₂).upper, Subtype.mk_le_mk.mpr (A q₂).upper.2.1⟩ hql.ge hgt
      (FuzzySet.IntervalTruth.le_iff.mpr
        ⟨Subtype.mk_le_mk.mpr (A q₂ ⊓ IntervalNumber.point (A q₁).lower).lower.2.1,
          le_inf le_rfl (Subtype.mk_le_mk.mpr (A q₂).upper.2.2)⟩)
      fun h0 ↦ not_lt_of_ge ((FuzzySet.IntervalTruth.le_iff.mp h0).2.trans inf_le_left) hqu

/-- Theorem 3.5: if `A` is an interval-valued `(∈, ∈)`-fuzzy hyperideal of a Krasner
`(m, n)`-hyperring `R` whose range contains at least three distinct values, then `A = A₁ ⊔ A₂` for
two proper, non-equivalent interval-valued `(∈, ∈)`-fuzzy hyperideals `A₁` and `A₂` of `R`.
Note: the source's hypothesis that `R` contains proper hyperideals is redundant given
`|Im A| ≥ 3` and is omitted. -/
theorem exists_union_not_equivalent_of_three_le_image {m n : ℕ} {R : Type*}
    [Hyperstructure.KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R}
    (hA : IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A)
    (hcard : ∃ x y z : R, A x ≠ A y ∧ A y ≠ A z ∧ A x ≠ A z) :
    ∃ A₁ A₂ : IntervalFuzzySet R,
      A = A₁ ⊔ A₂ ∧
      IsProperIntervalFuzzySet A₁ ∧
      IsProperIntervalFuzzySet A₂ ∧
      IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A₁ ∧
      IsAlphaBetaHyperideal (m := m) (n := n) .inRel .inRel A₂ ∧
      ¬ AreEquivalentIntervalFuzzySets A₁ A₂ := by
  rcases hcard with ⟨x, y, z, hxy, hyz, hxz⟩
  by_cases hlow :
      (A x).lower ≠ (A y).lower ∧ (A y).lower ≠ (A z).lower ∧ (A x).lower ≠ (A z).lower
  · rcases exists_strict_chain_of_three_ne (fun w ↦ (A w).lower) hlow.1 hlow.2.1 hlow.2.2 with
      ⟨u₁, u₂, u₃, h12, h23⟩
    exact decomp_of_lower_cut hA (A u₂).lower (IntervalNumber.point (A u₂).lower) le_rfl h23
      (FuzzySet.IntervalTruth.le_iff.mpr ⟨le_inf le_rfl le_rfl,
        le_inf (A u₂).lower_le_upper (Subtype.mk_le_mk.mpr (A u₂).lower.2.2)⟩)
      fun h0 ↦ not_lt_of_ge ((FuzzySet.IntervalTruth.le_iff.mp h0).1.trans inf_le_left) h12
  · by_cases hup :
        (A x).upper ≠ (A y).upper ∧ (A y).upper ≠ (A z).upper ∧ (A x).upper ≠ (A z).upper
    · rcases exists_strict_chain_of_three_ne (fun w ↦ (A w).upper) hup.1 hup.2.1 hup.2.2 with
        ⟨u₁, u₂, u₃, h12, h23⟩
      exact decomp_of_upper_cut hA (A u₂).upper
        ⟨0, (A u₂).upper, Subtype.mk_le_mk.mpr (A u₂).upper.2.1⟩ le_rfl h23
        (FuzzySet.IntervalTruth.le_iff.mpr
          ⟨Subtype.mk_le_mk.mpr (A u₂ ⊓ IntervalNumber.point (A u₂).upper).lower.2.1,
            le_inf le_rfl le_rfl⟩)
        fun h0 ↦ not_lt_of_ge ((FuzzySet.IntervalTruth.le_iff.mp h0).2.trans inf_le_left) h12
    · by_cases hxy_l : (A x).lower = (A y).lower
      · exact decomp_of_eq_lower hA hxy hyz hxz hxy_l hup
      · by_cases hyz_l : (A y).lower = (A z).lower
        · exact decomp_of_eq_lower hA hyz hxz.symm hxy.symm hyz_l
            fun ⟨h23, h31, h21⟩ ↦ hup ⟨h21.symm, h23, h31.symm⟩
        · exact decomp_of_eq_lower hA hxz hyz.symm hxy
            (by_contra fun hne_l ↦ hlow ⟨hxy_l, hyz_l, hne_l⟩)
            fun ⟨h13, h32, h12⟩ ↦ hup ⟨h12, h32.symm, h13⟩

end Theorem35

private noncomputable def evenZWitness : IntervalFuzzySet (DiscreteKrasnerMN ℤ) :=
  ⟨fun x ↦ by
    classical
    exact if x.val = 0 then ⊤ else if Even x.val then halfInterval else ⊥⟩

private lemma evenZWitness_eq_top {x : DiscreteKrasnerMN ℤ} (hx : x.val = 0) :
    evenZWitness x = ⊤ := by
  simp only [evenZWitness, FuzzySet.LFuzzySet.mk_apply]
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma evenZWitness_eq_half {x : DiscreteKrasnerMN ℤ} (hx : x.val ≠ 0) (he : Even x.val) :
    evenZWitness x = halfInterval := by
  simp only [evenZWitness, FuzzySet.LFuzzySet.mk_apply]
  classical
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_left_iff.mpr fun h ↦ absurd he h]

private lemma evenZWitness_eq_bot {x : DiscreteKrasnerMN ℤ} (he : ¬ Even x.val) :
    evenZWitness x = ⊥ := by
  have hx : x.val ≠ 0 := fun h ↦ he (h ▸ Even.zero)
  simp only [evenZWitness, FuzzySet.LFuzzySet.mk_apply]
  classical
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h he]

private lemma halfInterval_le_evenZWitness_of_even {x : DiscreteKrasnerMN ℤ} (he : Even x.val) :
    halfInterval ≤ evenZWitness x := by
  by_cases hx : x.val = 0
  · rw [evenZWitness_eq_top hx]; exact le_top
  · rw [evenZWitness_eq_half hx he]

/-- Unconditional non-vacuity witness for `exists_union_not_equivalent_of_three_le_image`:
there exist a nontrivial Krasner `(2, 2)`-hyperring `R` and an interval-valued `(∈, ∈)`-fuzzy
hyperideal `A` on `R` whose image contains at least three distinct interval values. -/
theorem exists_three_le_image_alphaBeta_witness :
    ∃ (R : Type) (_ : Nontrivial R) (_ : KrasnerMNHyperring 2 2 R) (A : IntervalFuzzySet R),
      IsAlphaBetaHyperideal (m := 2) (n := 2) .inRel .inRel A ∧
      ∃ x y z : R, A x ≠ A y ∧ A y ≠ A z ∧ A x ≠ A z := by
  refine ⟨DiscreteKrasnerMN ℤ, inferInstance, inferInstance, evenZWitness, ?_, ?_⟩
  · rw [isAlphaBeta_in_in_iff]
    refine ⟨fun a y hy ↦ ?_, fun x ↦ ?_, fun b hb ↦ ?_⟩
    · rw [DiscreteKrasnerMN.hadd_eq, Set.mem_singleton_iff] at hy
      subst hy
      by_cases he0 : Even (a 0).val
      · by_cases he1 : Even (a 1).val
        · have headd : Even (a 0 + a 1).val := by
            rw [DiscreteKrasnerMN.add_val]; exact he0.add he1
          by_cases hz0 : (a 0).val = 0
          · by_cases hz1 : (a 1).val = 0
            · rw [evenZWitness_eq_top (by rw [DiscreteKrasnerMN.add_val, hz0, hz1, add_zero])]
              exact le_top
            · exact ((Finset.inf'_le (fun i ↦ evenZWitness (a i))
                (Finset.mem_univ 1)).trans_eq (evenZWitness_eq_half hz1 he1)).trans
                (halfInterval_le_evenZWitness_of_even headd)
          · exact ((Finset.inf'_le (fun i ↦ evenZWitness (a i))
              (Finset.mem_univ 0)).trans_eq (evenZWitness_eq_half hz0 he0)).trans
              (halfInterval_le_evenZWitness_of_even headd)
        · exact ((Finset.inf'_le (fun i ↦ evenZWitness (a i))
            (Finset.mem_univ 1)).trans_eq (evenZWitness_eq_bot he1)).trans bot_le
      · exact ((Finset.inf'_le (fun i ↦ evenZWitness (a i))
          (Finset.mem_univ 0)).trans_eq (evenZWitness_eq_bot he0)).trans bot_le
    · have hz0 : (0 : DiscreteKrasnerMN ℤ).val = 0 := by
        have h := CanonicalMAryHypergroup.hadd_zero (m := 2) (0 : DiscreteKrasnerMN ℤ)
        rw [DiscreteKrasnerMN.hadd_eq, Set.singleton_eq_singleton_iff] at h
        have hv := congrArg DiscreteKrasnerMN.val h
        simp only [singlePad_apply, ite_self, DiscreteKrasnerMN.add_val] at hv
        linarith
      have hneg_val : (-x).val = -x.val := by
        have h := CanonicalMAryHypergroup.zero_mem_hadd_neg (m := 2) x
        rw [DiscreteKrasnerMN.hadd_eq, Set.mem_singleton_iff] at h
        have hv := congrArg DiscreteKrasnerMN.val h
        simp only [pairPad_apply, Fin.isValue, ↓reduceIte, Fin.val_one, Fin.val_zero,
          one_ne_zero, DiscreteKrasnerMN.add_val, hz0] at hv
        exact eq_neg_of_add_eq_zero_right hv.symm
      by_cases he : Even x.val
      · by_cases hz : x.val = 0
        · rw [evenZWitness_eq_top (x := -x) (by rw [hneg_val, hz, neg_zero])]
          exact le_top
        · have hneg : Even (-x).val := by rw [hneg_val]; exact he.neg
          rw [evenZWitness_eq_half hz he]
          exact halfInterval_le_evenZWitness_of_even hneg
      · rw [evenZWitness_eq_bot he]; exact bot_le
    · rw [DiscreteKrasnerMN.hmul_eq]
      have heven : ∀ k : Fin 2, Even (b k).val := fun k ↦ by
        by_contra hne; exact hb k (evenZWitness_eq_bot hne)
      have hemul : Even (b 0 * b 1).val := by
        rw [DiscreteKrasnerMN.mul_val]; exact (heven 0).mul_right _
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      by_cases hzj : (b j).val = 0
      · have hzmul : (b 0 * b 1).val = 0 := by
          rw [DiscreteKrasnerMN.mul_val, mul_eq_zero]
          rcases j with ⟨_ | _ | _, hj⟩
          · exact Or.inl hzj
          · exact Or.inr hzj
          · omega
        rw [evenZWitness_eq_top (x := b 0 * b 1) hzmul]; exact le_top
      · rw [evenZWitness_eq_half hzj (heven j)]
        exact halfInterval_le_evenZWitness_of_even hemul
  · refine ⟨⟨0⟩, ⟨2⟩, ⟨1⟩, ?_, ?_, ?_⟩
    · rw [evenZWitness_eq_top (x := ⟨0⟩) rfl, evenZWitness_eq_half (by decide) (by decide)]
      exact ne_of_gt halfInterval_lt_top
    · rw [evenZWitness_eq_half (by decide) (by decide), evenZWitness_eq_bot (by decide)]
      exact ne_of_gt bot_lt_halfInterval
    · rw [evenZWitness_eq_top (x := ⟨0⟩) rfl, evenZWitness_eq_bot (by decide)]
      exact ne_of_gt (bot_lt_halfInterval.trans halfInterval_lt_top)

end Papers.arxiv_2208_14190

end
