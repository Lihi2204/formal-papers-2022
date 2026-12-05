module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Hyman, Nicolaus Tideman, "A New
   Perspective on Impartial and Unbiased Apportionment", arXiv:2201.11787 (v1),
   https://arxiv.org/abs/2201.11787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11787.SlideRule
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Families of States and Impartial Apportionment

Formalizes Sections 4–5
and Table 1 of Ross Hyman and Nicolaus Tideman,
*A New Perspective on Impartial and Unbiased Apportionment* (`arXiv:2201.11787v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `Papers.arxiv_2201_11787.familyOf`: The $f$-family $\{c \in S \mid \lfloor q_c \rfloor_+ = f\}$.
* `Papers.arxiv_2201_11787.familyCount`, `Papers.arxiv_2201_11787.familyQuota`,
  `Papers.arxiv_2201_11787.familySeats`: Family size $N_f$, family quota $Q_f$, and family
  seat total $S_f$.
* `Papers.arxiv_2201_11787.lowerSeatCount`, `Papers.arxiv_2201_11787.upperSeatCount`:
  Lower and upper seat counts $M_f = (f+1)N_f - S_f$ and $M_{f+1} = S_f - f N_f$.
* `Papers.arxiv_2201_11787.IsFamilyApportionment`,
  `Papers.arxiv_2201_11787.rankAboveInFamily`, `Papers.arxiv_2201_11787.familyMethod`,
  `Papers.arxiv_2201_11787.familyApportionment_unique_on_family`: Within-family monotone
  apportionment construction and uniqueness of state assignments and threshold marks.
* `Papers.arxiv_2201_11787.webster_minimizes_abs_diff`,
  `Papers.arxiv_2201_11787.huntingtonHill_minimizes_log_diff`: Closeness optimality of Webster
  and Huntington–Hill rounding.
* `Papers.arxiv_2201_11787.IsImpartialFamilyMethod`,
  `Papers.arxiv_2201_11787.websterFamilyMethod_isImpartial`,
  `Papers.arxiv_2201_11787.huntingtonHillFamilyMethod_isImpartial`: Impartiality of family
  methods depending only on family quota $Q_f$.
* `Papers.arxiv_2201_11787.familyMethod_singleton_eq_slideRule`: Coincidence with state
  rounding on singleton families.
* `Papers.arxiv_2201_11787.table1_2020_census_differences`: Verification of Table 1 on the four
  differing 2020 census families.

## Source correspondence
* `main.tex`, Section 4,
  Section 5, and Table 1.
  Note: Table 1 prints state quotas rounded to 3 decimal places, whose printed sums in Families 1,
  7, and 9 (`11.882`, `22.845`, `27.732`) differ by `0.001` from the unrounded-sum table totals
  (`11.883`, `22.846`, `27.733`), yielding identical Webster roundings (`12`, `23`, `28`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2201_11787

open Finset

/-! ### Section 4: Families of States -/

/-- The $f$-family of states in `S` whose divisor-method quota `quota (v c) D` has integer part
`f = ⌊v_c / D⌋_+`. -/
noncomputable def familyOf {ι : Type*} (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    Finset ι :=
  @Finset.filter ι (fun c ↦ ⌊quota (v c) D⌋₊ = f) (Classical.decPred _) S

lemma familyOf_def {ι : Type*} (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    familyOf S v D f =
      @Finset.filter ι (fun c ↦ ⌊quota (v c) D⌋₊ = f) (Classical.decPred _) S := by
  rfl

@[simp]
lemma mem_familyOf {ι : Type*} {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ} {c : ι} :
    c ∈ familyOf S v D f ↔ c ∈ S ∧ ⌊quota (v c) D⌋₊ = f := by
  rw [familyOf_def]
  exact @Finset.mem_filter ι _ (Classical.decPred _) S c

lemma familyOf_subset {ι : Type*} (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    familyOf S v D f ⊆ S := by
  intro c hc
  exact (mem_familyOf.mp hc).1

lemma familyOf_disjoint {ι : Type*} (S : Finset ι) (v : ι → ℝ) (D : ℝ) {f₁ f₂ : ℕ}
    (hne : f₁ ≠ f₂) : Disjoint (familyOf S v D f₁) (familyOf S v D f₂) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  exact hne ((mem_familyOf.mp hc₁).2.symm.trans (mem_familyOf.mp hc₂).2)

/-- Every state in the $f$-family has quota in $[f, f + 1)$ when $D > 0$ and $v_c \ge 0$. -/
lemma quota_mem_Ico_of_mem_familyOf {ι : Type*} {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ} {c : ι}
    (hD : 0 < D) (hv : ∀ x ∈ S, 0 ≤ v x) (hc : c ∈ familyOf S v D f) :
    (f : ℝ) ≤ quota (v c) D ∧ quota (v c) D < (f : ℝ) + 1 := by
  have hc' := mem_familyOf.mp hc
  have hq : 0 ≤ quota (v c) D := quota_nonneg (hv c hc'.1) hD.le
  rw [← Nat.floor_eq_iff hq]
  exact hc'.2

/-- If every state in `S` has quota in $[f, f + 1)$, then `familyOf S v D f = S`. -/
lemma familyOf_eq_self {ι : Type*} {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ}
    (hf : ∀ c ∈ S, (f : ℝ) ≤ quota (v c) D ∧ quota (v c) D < (f : ℝ) + 1) :
    familyOf S v D f = S := by
  ext c
  rw [mem_familyOf]
  refine ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, ?_⟩⟩
  have h := hf c hc
  rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg f) h.1)]
  exact h

/-- Summing any `g` over all families in a covering set `t : Finset ℕ` recovers the sum over `S`. -/
lemma sum_familyOf_eq_sum {ι M : Type*} [AddCommMonoid M]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (g : ι → M) {t : Finset ℕ}
    (ht : ∀ c ∈ S, ⌊quota (v c) D⌋₊ ∈ t) :
    ∑ f ∈ t, ∑ c ∈ familyOf S v D f, g c = ∑ c ∈ S, g c := by
  classical
  have hbi : t.biUnion (fun f ↦ familyOf S v D f) = S := by
    ext c
    simp only [Finset.mem_biUnion, mem_familyOf]
    refine ⟨?_, fun hc ↦ ⟨⌊quota (v c) D⌋₊, ht c hc, hc, rfl⟩⟩
    rintro ⟨_, _, hc, _⟩
    exact hc
  nth_rw 2 [← hbi]
  rw [Finset.sum_biUnion fun f₁ _ f₂ _ hne ↦ familyOf_disjoint S v D hne]

/-- Partitioning `S` into families indexed by `Finset.range N` when all floor quotas are `< N`. -/
lemma sum_familyOf_range_eq_sum {ι M : Type*} [AddCommMonoid M]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (g : ι → M) {N : ℕ}
    (hN : ∀ c ∈ S, ⌊quota (v c) D⌋₊ < N) :
    ∑ f ∈ Finset.range N, ∑ c ∈ familyOf S v D f, g c = ∑ c ∈ S, g c :=
  sum_familyOf_eq_sum S v D g fun c hc ↦ Finset.mem_range.mpr (hN c hc)

/-- Number of states $N_f$ in the $f$-family. -/
noncomputable def familyCount {ι : Type*} (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) : ℕ :=
  (familyOf S v D f).card

lemma familyCount_def {ι : Type*} (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    familyCount S v D f = (familyOf S v D f).card := by
  rfl

lemma familyCount_pos_iff_nonempty {ι : Type*} (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    0 < familyCount S v D f ↔ (familyOf S v D f).Nonempty := by
  rw [familyCount_def, Finset.card_pos]

lemma familyCount_eq_zero_iff {ι : Type*} (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    familyCount S v D f = 0 ↔ familyOf S v D f = ∅ := by
  rw [familyCount_def, Finset.card_eq_zero]

/-- Total divisor-method quota $Q_f = \sum_{c \in F_f} q_c$ of the $f$-family. -/
noncomputable def familyQuota {ι : Type*} (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) : ℝ :=
  ∑ c ∈ familyOf S v D f, quota (v c) D

lemma familyQuota_def {ι : Type*} (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    familyQuota S v D f = ∑ c ∈ familyOf S v D f, quota (v c) D := by
  rfl

lemma familyQuota_nonneg {ι : Type*} {S : Finset ι} {v : ι → ℝ} {D : ℝ} (f : ℕ)
    (hD : 0 ≤ D) (hv : ∀ c ∈ S, 0 ≤ v c) : 0 ≤ familyQuota S v D f := by
  rw [familyQuota_def]
  exact Finset.sum_nonneg fun c hc ↦ quota_nonneg (hv c (familyOf_subset S v D f hc)) hD

lemma familyQuota_pos {ι : Type*} {S : Finset ι} {v : ι → ℝ} {D : ℝ} (f : ℕ)
    (hD : 0 < D) (hv : ∀ c ∈ S, 0 < v c) (hne : (familyOf S v D f).Nonempty) :
    0 < familyQuota S v D f := by
  rw [familyQuota_def]
  exact Finset.sum_pos (fun c hc ↦ quota_pos (hv c (familyOf_subset S v D f hc)) hD) hne

/-- For any nonempty $f$-family with $D > 0$ and nonnegative populations, the family quota $Q_f$
satisfies $f N_f \le Q_f < (f + 1) N_f$. -/
theorem familyQuota_bounds {ι : Type*} {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ}
    (hD : 0 < D) (hv : ∀ c ∈ S, 0 ≤ v c) (hne : (familyOf S v D f).Nonempty) :
    (f : ℝ) * familyCount S v D f ≤ familyQuota S v D f ∧
      familyQuota S v D f < (f + 1 : ℝ) * familyCount S v D f := by
  rw [familyQuota_def, familyCount_def]
  refine ⟨?_, ?_⟩
  · have hsum : ∑ _ ∈ familyOf S v D f, (f : ℝ) ≤ ∑ c ∈ familyOf S v D f, quota (v c) D :=
      Finset.sum_le_sum fun c hc ↦ (quota_mem_Ico_of_mem_familyOf hD hv hc).1
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum
    exact hsum
  · have hsum :
        ∑ c ∈ familyOf S v D f, quota (v c) D < ∑ _ ∈ familyOf S v D f, ((f : ℝ) + 1) :=
      Finset.sum_lt_sum_of_nonempty hne fun c hc ↦ (quota_mem_Ico_of_mem_familyOf hD hv hc).2
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum
    exact hsum

/-- Number of seats $S_f$ apportioned to the $f$-family using rounding rule `roundRule` on $Q_f$
(returning $0$ when the family is empty). -/
noncomputable def familySeats {ι : Type*} (roundRule : ℝ → ℕ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) : ℕ :=
  if (familyOf S v D f).Nonempty then roundRule (familyQuota S v D f) else 0

lemma familySeats_def {ι : Type*} (roundRule : ℝ → ℕ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    familySeats roundRule S v D f =
      if (familyOf S v D f).Nonempty then roundRule (familyQuota S v D f) else 0 := by
  rfl

lemma familySeats_eq_of_nonempty {ι : Type*} (roundRule : ℝ → ℕ)
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ}
    (hne : (familyOf S v D f).Nonempty) :
    familySeats roundRule S v D f = roundRule (familyQuota S v D f) := by
  rw [familySeats_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hne h

lemma familySeats_eq_zero_of_not_nonempty {ι : Type*} (roundRule : ℝ → ℕ)
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ}
    (hne : ¬ (familyOf S v D f).Nonempty) :
    familySeats roundRule S v D f = 0 := by
  rw [familySeats_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

lemma familySeats_eq_zero_of_empty {ι : Type*} (roundRule : ℝ → ℕ)
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ}
    (hempty : familyOf S v D f = ∅) :
    familySeats roundRule S v D f = 0 :=
  familySeats_eq_zero_of_not_nonempty roundRule (by rw [hempty]; exact Finset.not_nonempty_empty)

/-- Number $M_f = (f + 1) N_f - S_f$ of states in the $f$-family assigned $f$ seats. -/
noncomputable def lowerSeatCount {ι : Type*} (roundRule : ℝ → ℕ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) : ℕ :=
  (f + 1) * familyCount S v D f - familySeats roundRule S v D f

lemma lowerSeatCount_def {ι : Type*} (roundRule : ℝ → ℕ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    lowerSeatCount roundRule S v D f =
      (f + 1) * familyCount S v D f - familySeats roundRule S v D f := by
  rfl

/-- Number $M_{f+1} = S_f - f N_f$ of states in the $f$-family assigned $f + 1$ seats. -/
noncomputable def upperSeatCount {ι : Type*} (roundRule : ℝ → ℕ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) : ℕ :=
  familySeats roundRule S v D f - f * familyCount S v D f

lemma upperSeatCount_def {ι : Type*} (roundRule : ℝ → ℕ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    upperSeatCount roundRule S v D f =
      familySeats roundRule S v D f - f * familyCount S v D f := by
  rfl

/-- Partition identity $M_f + M_{f+1} = N_f$ for the $f$-family. -/
lemma lowerSeatCount_add_upperSeatCount {ι : Type*} (roundRule : ℝ → ℕ)
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ}
    (hlo : f * familyCount S v D f ≤ familySeats roundRule S v D f)
    (hhi : familySeats roundRule S v D f ≤ (f + 1) * familyCount S v D f) :
    lowerSeatCount roundRule S v D f + upperSeatCount roundRule S v D f =
      familyCount S v D f := by
  rw [lowerSeatCount_def, upperSeatCount_def]
  have hexp : (f + 1) * familyCount S v D f = f * familyCount S v D f + familyCount S v D f := by
    ring
  omega

/-- Seat-sum identity $f M_f + (f + 1) M_{f+1} = S_f$ for the $f$-family. -/
lemma familySeats_eq_weighted_sum {ι : Type*} (roundRule : ℝ → ℕ)
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ}
    (hlo : f * familyCount S v D f ≤ familySeats roundRule S v D f)
    (hhi : familySeats roundRule S v D f ≤ (f + 1) * familyCount S v D f) :
    f * lowerSeatCount roundRule S v D f + (f + 1) * upperSeatCount roundRule S v D f =
      familySeats roundRule S v D f := by
  rw [lowerSeatCount_def, upperSeatCount_def]
  set N := familyCount S v D f
  set S_f := familySeats roundRule S v D f
  have h1 : f * ((f + 1) * N - S_f) + f * S_f = f * ((f + 1) * N) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hhi]
  have h2 : (f + 1) * (S_f - f * N) + (f + 1) * (f * N) = (f + 1) * S_f := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hlo]
  have h3 : f * ((f + 1) * N) = (f + 1) * (f * N) := by ring
  have h4 : (f + 1) * S_f = f * S_f + S_f := by ring
  omega

/-- A seat assignment `s : ι → ℕ` is a valid family apportionment for `roundRule` if each state
receives $f$ or $f + 1$ seats (where $f = \lfloor q_c \rfloor_+$), each family's seats sum to
$S_f$, and larger-population states in the same family never receive fewer seats. -/
def IsFamilyApportionment {ι : Type*} (roundRule : ℝ → ℕ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (s : ι → ℕ) : Prop :=
  (∀ c ∈ S, s c = ⌊quota (v c) D⌋₊ ∨ s c = ⌊quota (v c) D⌋₊ + 1) ∧
  (∀ f : ℕ, ∑ c ∈ familyOf S v D f, s c = familySeats roundRule S v D f) ∧
  (∀ c ∈ S, ∀ d ∈ S, ⌊quota (v c) D⌋₊ = ⌊quota (v d) D⌋₊ → v d < v c → s d ≤ s c)

lemma isFamilyApportionment_def {ι : Type*} (roundRule : ℝ → ℕ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (s : ι → ℕ) :
    IsFamilyApportionment roundRule S v D s ↔
      (∀ c ∈ S, s c = ⌊quota (v c) D⌋₊ ∨ s c = ⌊quota (v c) D⌋₊ + 1) ∧
      (∀ f : ℕ, ∑ c ∈ familyOf S v D f, s c = familySeats roundRule S v D f) ∧
      (∀ c ∈ S, ∀ d ∈ S, ⌊quota (v c) D⌋₊ = ⌊quota (v d) D⌋₊ → v d < v c → s d ≤ s c) :=
  Iff.rfl

/-- Number of states `d` in the same family as `c` that strictly outrank `c` in the
lexicographical order `(v d, d)`. -/
noncomputable def rankAboveInFamily {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) : ℕ :=
  (@Finset.filter ι (fun d ↦ v c < v d ∨ (v c = v d ∧ c < d))
    (Classical.decPred _) (familyOf S v D ⌊quota (v c) D⌋₊)).card

lemma rankAboveInFamily_def {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) :
    rankAboveInFamily S v D c =
      (@Finset.filter ι (fun d ↦ v c < v d ∨ (v c = v d ∧ c < d))
        (Classical.decPred _) (familyOf S v D ⌊quota (v c) D⌋₊)).card := by
  rfl

/-- Within a family, `rankAboveInFamily` is strictly anti-monotone with respect to the
lexicographical order on `(v c, c)`. -/
lemma rankAboveInFamily_lt_of_lt {ι : Type*} [LinearOrder ι]
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ} {c d : ι}
    (hc : c ∈ familyOf S v D f) (hd : d ∈ familyOf S v D f)
    (hcd : v c < v d ∨ (v c = v d ∧ c < d)) :
    rankAboveInFamily S v D d < rankAboveInFamily S v D c := by
  rw [rankAboveInFamily_def, rankAboveInFamily_def]
  have hfc : ⌊quota (v c) D⌋₊ = f := (mem_familyOf.mp hc).2
  have hfd : ⌊quota (v d) D⌋₊ = f := (mem_familyOf.mp hd).2
  rw [hfc, hfd]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨d, ?_, ?_⟩
    · rw [@Finset.mem_filter ι _ (Classical.decPred _)]
      exact ⟨hd, hcd⟩
    · rw [@Finset.mem_filter ι _ (Classical.decPred _)]
      rintro ⟨_, hlt | ⟨_, hlt⟩⟩ <;> exact lt_irrefl _ hlt
  · intro e he
    rw [@Finset.mem_filter ι _ (Classical.decPred _)] at he ⊢
    refine ⟨he.1, ?_⟩
    rcases hcd with hcd | ⟨hveq, hcd⟩ <;> rcases he.2 with hde | ⟨hveq', hde⟩
    · exact Or.inl (lt_trans hcd hde)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨hveq.trans hveq', lt_trans hcd hde⟩

/-- Every state in the $f$-family has `rankAboveInFamily` strictly less than $N_f$. -/
lemma rankAboveInFamily_lt_familyCount {ι : Type*} [LinearOrder ι]
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ} {c : ι}
    (hc : c ∈ familyOf S v D f) :
    rankAboveInFamily S v D c < familyCount S v D f := by
  rw [rankAboveInFamily_def, familyCount_def, (mem_familyOf.mp hc).2]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨c, hc, ?_⟩
    rw [@Finset.mem_filter ι _ (Classical.decPred _)]
    rintro ⟨_, hlt | ⟨_, hlt⟩⟩ <;> exact lt_irrefl _ hlt
  · intro d hd
    exact (@Finset.mem_filter ι _ (Classical.decPred _) _ d).mp hd |>.1

/-- `rankAboveInFamily` is injective on `familyOf S v D f`. -/
lemma rankAboveInFamily_injOn {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    Set.InjOn (rankAboveInFamily S v D) (familyOf S v D f) := by
  intro c hc d hd heq
  rcases lt_trichotomy (v c) (v d) with hlt | hveq | hgt
  · exact absurd heq (Nat.ne_of_gt (rankAboveInFamily_lt_of_lt hc hd (Or.inl hlt)))
  · rcases lt_trichotomy c d with hclt | hceq | hcgt
    · exact absurd heq (Nat.ne_of_gt (rankAboveInFamily_lt_of_lt hc hd (Or.inr ⟨hveq, hclt⟩)))
    · exact hceq
    · exact absurd heq (Nat.ne_of_lt (rankAboveInFamily_lt_of_lt hd hc (Or.inr ⟨hveq.symm, hcgt⟩)))
  · exact absurd heq (Nat.ne_of_lt (rankAboveInFamily_lt_of_lt hd hc (Or.inl hgt)))

/-- The image of `familyOf S v D f` under `rankAboveInFamily` equals
`Finset.range (familyCount S v D f)`. -/
lemma image_rankAboveInFamily {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    (familyOf S v D f).image (rankAboveInFamily S v D) = Finset.range (familyCount S v D f) := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨c, hc, rfl⟩
    exact Finset.mem_range.mpr (rankAboveInFamily_lt_familyCount hc)
  · rw [Finset.card_range, Finset.card_image_of_injOn (rankAboveInFamily_injOn S v D f)]
    rfl

/-- `rankAboveInFamily` gives a bijection from `familyOf S v D f` onto `Finset.range N_f`. -/
lemma rankAboveInFamily_bijOn {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ) :
    Set.BijOn (rankAboveInFamily S v D) (familyOf S v D f)
      (Finset.range (familyCount S v D f)) := by
  refine ⟨?_, rankAboveInFamily_injOn S v D f, ?_⟩
  · intro c hc
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (rankAboveInFamily_lt_familyCount hc))
  · intro k hk
    have hk' : k ∈ (familyOf S v D f).image (rankAboveInFamily S v D) := by
      rw [image_rankAboveInFamily]; exact Finset.mem_coe.mp hk
    rcases Finset.mem_image.mp hk' with ⟨c, hc, rfl⟩
    exact ⟨c, Finset.mem_coe.mpr hc, rfl⟩

/-- Canonical monotone within-family apportionment induced by a family rounding rule `roundRule`:
in each $f$-family, the $M_{f+1} = S_f - f N_f$ highest-ranked states receive $f + 1$ seats and
the remaining $M_f$ states receive $f$ seats. -/
noncomputable def familyMethod {ι : Type*} [LinearOrder ι] (roundRule : ℝ → ℕ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) : ℕ :=
  if rankAboveInFamily S v D c < upperSeatCount roundRule S v D ⌊quota (v c) D⌋₊ then
    ⌊quota (v c) D⌋₊ + 1
  else
    ⌊quota (v c) D⌋₊

lemma familyMethod_def {ι : Type*} [LinearOrder ι] (roundRule : ℝ → ℕ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) :
    familyMethod roundRule S v D c =
      if rankAboveInFamily S v D c < upperSeatCount roundRule S v D ⌊quota (v c) D⌋₊ then
        ⌊quota (v c) D⌋₊ + 1
      else
        ⌊quota (v c) D⌋₊ := by
  rfl

private lemma sum_range_ite_lt (N M f : ℕ) (hM : M ≤ N) :
    (∑ k ∈ Finset.range N, if k < M then f + 1 else f) = M * (f + 1) + (N - M) * f := by
  have hsplit : Finset.range N = Finset.range M ∪ Finset.Ico M N := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range M) (Finset.Ico M N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range] at hk1
    simp only [Finset.mem_Ico] at hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hs1 : (∑ k ∈ Finset.range M, if k < M then f + 1 else f) = M * (f + 1) := by
    calc
      ∑ k ∈ Finset.range M, (if k < M then f + 1 else f)
        = ∑ _ ∈ Finset.range M, (f + 1) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h
      _ = M * (f + 1) := by simp [smul_eq_mul]
  have hs2 : (∑ k ∈ Finset.Ico M N, if k < M then f + 1 else f) = (N - M) * f := by
    calc
      ∑ k ∈ Finset.Ico M N, (if k < M then f + 1 else f)
        = ∑ _ ∈ Finset.Ico M N, f := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Finset.mem_Ico.mp hk).1)
      _ = (N - M) * f := by simp [Nat.card_Ico, smul_eq_mul]
  rw [hs1, hs2]

/-- Whenever every nonempty family satisfies $f N_f \le S_f \le (f + 1) N_f$, `familyMethod`
yields a valid `IsFamilyApportionment`. -/
theorem familyMethod_isFamilyApportionment {ι : Type*} [LinearOrder ι]
    (roundRule : ℝ → ℕ) (S : Finset ι) (v : ι → ℝ) (D : ℝ)
    (hbounds : ∀ f : ℕ, (familyOf S v D f).Nonempty →
      f * familyCount S v D f ≤ familySeats roundRule S v D f ∧
        familySeats roundRule S v D f ≤ (f + 1) * familyCount S v D f) :
    IsFamilyApportionment roundRule S v D (familyMethod roundRule S v D) := by
  rw [isFamilyApportionment_def]
  refine ⟨?_, ?_, ?_⟩
  · intro c _
    rw [familyMethod_def]
    split_ifs <;> simp
  · intro f
    by_cases hne : (familyOf S v D f).Nonempty
    · obtain ⟨hlo, hhi⟩ := hbounds f hne
      set N := familyCount S v D f
      set M₁ := upperSeatCount roundRule S v D f
      have hM₁ : M₁ ≤ N := by
        have hM₁_def : M₁ = familySeats roundRule S v D f - f * N := upperSeatCount_def _ _ _ _ _
        have hexp : (f + 1) * N = f * N + N := by ring
        change f * N ≤ familySeats roundRule S v D f at hlo
        change familySeats roundRule S v D f ≤ (f + 1) * N at hhi
        omega
      have hcongr :
          ∑ c ∈ familyOf S v D f, familyMethod roundRule S v D c =
            ∑ c ∈ familyOf S v D f,
              (if rankAboveInFamily S v D c < M₁ then f + 1 else f) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [familyMethod_def, (mem_familyOf.mp hc).2]
      rw [hcongr, ← Finset.sum_image (f := fun k ↦ if k < M₁ then f + 1 else f)
        (fun x hx y hy heq ↦ rankAboveInFamily_injOn S v D f hx hy heq)]
      rw [image_rankAboveInFamily, sum_range_ite_lt N M₁ f hM₁]
      have hsub : N - M₁ = lowerSeatCount roundRule S v D f := by
        have hadd := lowerSeatCount_add_upperSeatCount roundRule hlo hhi
        change lowerSeatCount roundRule S v D f + M₁ = N at hadd
        omega
      rw [hsub]
      have hw := familySeats_eq_weighted_sum roundRule hlo hhi
      linarith
    · have hempty : familyOf S v D f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, Finset.sum_empty, familySeats_eq_zero_of_empty roundRule hempty]
  · intro c hc d hd hfeq hlt
    have hcf : c ∈ familyOf S v D ⌊quota (v c) D⌋₊ := mem_familyOf.mpr ⟨hc, rfl⟩
    have hdf : d ∈ familyOf S v D ⌊quota (v c) D⌋₊ := mem_familyOf.mpr ⟨hd, hfeq.symm⟩
    have hrank : rankAboveInFamily S v D c < rankAboveInFamily S v D d :=
      rankAboveInFamily_lt_of_lt hdf hcf (Or.inl hlt)
    rw [familyMethod_def, familyMethod_def, ← hfeq]
    split_ifs <;> omega

/-- Every slide-rule rounding function `slideRuleSeats r` satisfies the family-seat bounds
$f N_f \le S_f \le (f + 1) N_f$ whenever $D > 0$ and all populations are nonnegative. -/
theorem slideRule_familySeats_bounds {ι : Type*} (r : ℕ → ℝ)
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} (hD : 0 < D) (hv : ∀ c ∈ S, 0 ≤ v c) (f : ℕ) :
    f * familyCount S v D f ≤ familySeats (slideRuleSeats r) S v D f ∧
      familySeats (slideRuleSeats r) S v D f ≤ (f + 1) * familyCount S v D f := by
  by_cases hne : (familyOf S v D f).Nonempty
  · rw [familySeats_eq_of_nonempty _ hne]
    obtain ⟨hqlo, hqhi⟩ := familyQuota_bounds hD hv hne
    set N := familyCount S v D f
    set Q := familyQuota S v D f
    have hQ_nonneg : 0 ≤ Q := familyQuota_nonneg f hD.le hv
    have hfl_ge : f * N ≤ ⌊Q⌋₊ := by
      apply Nat.le_floor
      exact_mod_cast hqlo
    have hfl_lt : ⌊Q⌋₊ < (f + 1) * N := by
      rw [Nat.floor_lt hQ_nonneg]
      exact_mod_cast hqhi
    rw [slideRuleSeats_def]
    split_ifs <;> omega
  · have hempty : familyOf S v D f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hN : familyCount S v D f = 0 := (familyCount_eq_zero_iff S v D f).mpr hempty
    rw [familySeats_eq_zero_of_empty _ hempty, hN]
    simp

/-- Webster family-seat bounds $f N_f \le S_f \le (f + 1) N_f$ for $D > 0$ and $v_c \ge 0$. -/
theorem webster_familySeats_bounds {ι : Type*}
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} (hD : 0 < D) (hv : ∀ c ∈ S, 0 ≤ v c) (f : ℕ) :
    f * familyCount S v D f ≤ familySeats (slideRuleSeats websterRule) S v D f ∧
      familySeats (slideRuleSeats websterRule) S v D f ≤ (f + 1) * familyCount S v D f :=
  slideRule_familySeats_bounds websterRule hD hv f

/-- Huntington–Hill family-seat bounds $f N_f \le S_f \le (f + 1) N_f$ for $D > 0$ and
$v_c > 0$. -/
theorem huntingtonHill_familySeats_bounds {ι : Type*}
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} (hD : 0 < D) (hv : ∀ c ∈ S, 0 < v c) (f : ℕ) :
    f * familyCount S v D f ≤ familySeats (slideRuleSeats huntingtonHillRule) S v D f ∧
      familySeats (slideRuleSeats huntingtonHillRule) S v D f ≤ (f + 1) * familyCount S v D f :=
  slideRule_familySeats_bounds huntingtonHillRule hD (fun c hc ↦ (hv c hc).le) f

/-- Dean family-seat bounds $f N_f \le S_f \le (f + 1) N_f$ for $D > 0$ and $v_c \ge 0$. -/
theorem dean_familySeats_bounds {ι : Type*}
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} (hD : 0 < D) (hv : ∀ c ∈ S, 0 ≤ v c) (f : ℕ) :
    f * familyCount S v D f ≤ familySeats (slideRuleSeats deanRule) S v D f ∧
      familySeats (slideRuleSeats deanRule) S v D f ≤ (f + 1) * familyCount S v D f :=
  slideRule_familySeats_bounds deanRule hD hv f

/-- Jefferson family-seat bounds $f N_f \le S_f \le (f + 1) N_f$ for $D > 0$ and $v_c \ge 0$. -/
theorem jefferson_familySeats_bounds {ι : Type*}
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} (hD : 0 < D) (hv : ∀ c ∈ S, 0 ≤ v c) (f : ℕ) :
    f * familyCount S v D f ≤ familySeats (slideRuleSeats jeffersonRule) S v D f ∧
      familySeats (slideRuleSeats jeffersonRule) S v D f ≤ (f + 1) * familyCount S v D f :=
  slideRule_familySeats_bounds jeffersonRule hD hv f

private lemma card_filter_eq_of_isFamilyApportionment {ι : Type*} {roundRule : ℝ → ℕ}
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ} {s : ι → ℕ}
    (hs : IsFamilyApportionment roundRule S v D s)
    (hlo : f * familyCount S v D f ≤ familySeats roundRule S v D f)
    (hhi : familySeats roundRule S v D f ≤ (f + 1) * familyCount S v D f) :
    (Finset.filter (fun c ↦ s c = f) (familyOf S v D f)).card =
        lowerSeatCount roundRule S v D f ∧
      (Finset.filter (fun c ↦ s c = f + 1) (familyOf S v D f)).card =
        upperSeatCount roundRule S v D f := by
  classical
  rcases hs with ⟨hmem, hsum, _⟩
  set F := familyOf S v D f
  set F₀ := Finset.filter (fun c ↦ s c = f) F
  set F₁ := Finset.filter (fun c ↦ s c = f + 1) F
  have hpart : F₀ ∪ F₁ = F := by
    ext c
    simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    · have hcS := familyOf_subset S v D f hc
      have hfc := (mem_familyOf.mp hc).2
      rcases hmem c hcS with h0 | h1
      · left; exact ⟨hc, h0.trans hfc⟩
      · right; exact ⟨hc, h1.trans (congrArg (· + 1) hfc)⟩
  have hdisj : Disjoint F₀ F₁ := by
    rw [Finset.disjoint_left]
    intro c hc₀ hc₁
    have h0 := (Finset.mem_filter.mp hc₀).2
    have h1 := (Finset.mem_filter.mp hc₁).2
    omega
  have hcard : F₀.card + F₁.card = familyCount S v D f := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, familyCount_def]
  have hsum_split : ∑ c ∈ F, s c = F₀.card * f + F₁.card * (f + 1) := by
    rw [← hpart, Finset.sum_union hdisj]
    have hs0 : ∑ c ∈ F₀, s c = F₀.card * f := by
      calc
        ∑ c ∈ F₀, s c = ∑ _ ∈ F₀, f :=
          Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
        _ = F₀.card * f := by simp [smul_eq_mul]
    have hs1 : ∑ c ∈ F₁, s c = F₁.card * (f + 1) := by
      calc
        ∑ c ∈ F₁, s c = ∑ _ ∈ F₁, (f + 1) :=
          Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
        _ = F₁.card * (f + 1) := by simp [smul_eq_mul]
    rw [hs0, hs1]
  have htot := hsum f
  change ∑ c ∈ F, s c = familySeats roundRule S v D f at htot
  have hF₁ : F₁.card = upperSeatCount roundRule S v D f := by
    rw [upperSeatCount_def]
    have hexp : F₀.card * f + F₁.card * (f + 1) = (F₀.card + F₁.card) * f + F₁.card := by ring
    rw [hsum_split, hexp, hcard] at htot
    rw [mul_comm (familyCount S v D f) f] at htot
    omega
  have hF₀ : F₀.card = lowerSeatCount roundRule S v D f := by
    rw [lowerSeatCount_def]
    have hadd := lowerSeatCount_add_upperSeatCount roundRule hlo hhi
    rw [lowerSeatCount_def] at hadd
    omega
  exact ⟨hF₀, hF₁⟩

private lemma exists_min_on_finset {ι : Type*} (F : Finset ι) (hne : F.Nonempty) (g : ι → ℝ) :
    ∃ m ∈ F, ∀ x ∈ F, g m ≤ g x := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih ht
      by_cases hle : g a ≤ g m
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact le_rfl
        · exact le_trans hle (hmin x hxt)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact le_of_not_ge hle
        · exact hmin x hxt
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst hte
      refine ⟨a, Finset.mem_singleton_self a, fun x hx ↦ ?_⟩
      rw [Finset.mem_singleton.mp hx]

/-- **Within-family uniqueness and rounding-mark existence (Section 4, Eqs. 1–2)**:
If populations within the $f$-family are pairwise distinct, $D > 0$, $v_c \ge 0$, and
$f N_f \le S_f \le (f + 1) N_f$, then any two valid family apportionments agree on the
$f$-family, exactly $M_f$ states receive $f$ seats and $M_{f+1}$ states receive $f + 1$ seats, and
there exists a rounding mark $r \in [f, f + 1]$ separating the lower and upper groups. -/
theorem familyApportionment_unique_on_family {ι : Type*} {roundRule : ℝ → ℕ}
    {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ} {s₁ s₂ : ι → ℕ}
    (hD : 0 < D) (hv : ∀ c ∈ S, 0 ≤ v c)
    (hs₁ : IsFamilyApportionment roundRule S v D s₁)
    (hs₂ : IsFamilyApportionment roundRule S v D s₂)
    (hdist : ∀ c ∈ familyOf S v D f, ∀ d ∈ familyOf S v D f, c ≠ d → v c ≠ v d)
    (hlo : f * familyCount S v D f ≤ familySeats roundRule S v D f)
    (hhi : familySeats roundRule S v D f ≤ (f + 1) * familyCount S v D f) :
    (∀ c ∈ familyOf S v D f, s₁ c = s₂ c) ∧
      (Finset.filter (fun c ↦ s₁ c = f) (familyOf S v D f)).card =
        lowerSeatCount roundRule S v D f ∧
      (Finset.filter (fun c ↦ s₁ c = f + 1) (familyOf S v D f)).card =
        upperSeatCount roundRule S v D f ∧
      ∃ r ∈ Set.Icc (f : ℝ) (f + 1),
        ∀ c ∈ familyOf S v D f,
          (s₁ c = f ↔ quota (v c) D < r) ∧ (s₁ c = f + 1 ↔ r ≤ quota (v c) D) := by
  set F := familyOf S v D f
  obtain ⟨hc₁0, hc₁1⟩ := card_filter_eq_of_isFamilyApportionment hs₁ hlo hhi
  obtain ⟨_, hc₂1⟩ := card_filter_eq_of_isFamilyApportionment hs₂ hlo hhi
  have hmem₁ := hs₁.1
  have hmono₁ := hs₁.2.2
  have hmono₂ := hs₂.2.2
  have hval : ∀ s : ι → ℕ, IsFamilyApportionment roundRule S v D s →
      ∀ c ∈ F, s c = f ∨ s c = f + 1 := by
    intro s hs c hc
    have hcS := familyOf_subset S v D f hc
    have hfc := (mem_familyOf.mp hc).2
    rcases hs.1 c hcS with h0 | h1
    · exact Or.inl (h0.trans hfc)
    · exact Or.inr (h1.trans (congrArg (· + 1) hfc))
  have heq : ∀ c ∈ F, s₁ c = s₂ c := by
    set F₁₁ := Finset.filter (fun c ↦ s₁ c = f + 1) F
    set F₁₂ := Finset.filter (fun c ↦ s₂ c = f + 1) F
    have hcard_eq : F₁₁.card = F₁₂.card := hc₁1.trans hc₂1.symm
    have hset_eq : F₁₁ = F₁₂ := by
      by_contra hne
      have hnot1 : ¬ F₁₁ ⊆ F₁₂ := fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
      have hnot2 : ¬ F₁₂ ⊆ F₁₁ := fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)).symm
      rw [Finset.not_subset] at hnot1 hnot2
      rcases hnot1 with ⟨c, hc1, hc2⟩
      rcases hnot2 with ⟨d, hd2, hd1⟩
      have hcF : c ∈ F := (Finset.mem_filter.mp hc1).1
      have hdF : d ∈ F := (Finset.mem_filter.mp hd2).1
      have hsc1 : s₁ c = f + 1 := (Finset.mem_filter.mp hc1).2
      have hsd2 : s₂ d = f + 1 := (Finset.mem_filter.mp hd2).2
      have hsc2 : s₂ c = f := by
        rcases hval s₂ hs₂ c hcF with h | h
        · exact h
        · exact absurd (Finset.mem_filter.mpr ⟨hcF, h⟩) hc2
      have hsd1 : s₁ d = f := by
        rcases hval s₁ hs₁ d hdF with h | h
        · exact h
        · exact absurd (Finset.mem_filter.mpr ⟨hdF, h⟩) hd1
      have hne_cd : c ≠ d := fun heq_cd ↦ by subst heq_cd; omega
      have hv_ne : v c ≠ v d := hdist c hcF d hdF hne_cd
      have hcS := familyOf_subset S v D f hcF
      have hdS := familyOf_subset S v D f hdF
      have hfeq : ⌊quota (v c) D⌋₊ = ⌊quota (v d) D⌋₊ :=
        (mem_familyOf.mp hcF).2.trans (mem_familyOf.mp hdF).2.symm
      rcases lt_or_gt_of_ne hv_ne with hlt | hgt
      · have hle := hmono₁ d hdS c hcS hfeq.symm hlt
        omega
      · have hle := hmono₂ c hcS d hdS hfeq hgt
        omega
    intro c hcF
    have hiff : s₁ c = f + 1 ↔ s₂ c = f + 1 := by
      have hm : c ∈ F₁₁ ↔ c ∈ F₁₂ := by rw [hset_eq]
      simpa [F₁₁, F₁₂, Finset.mem_filter, hcF] using hm
    rcases hval s₁ hs₁ c hcF with h1 | h1 <;> rcases hval s₂ hs₂ c hcF with h2 | h2
    · exact h1.trans h2.symm
    · exfalso; have := hiff.mpr h2; omega
    · exfalso; have := hiff.mp h1; omega
    · exact h1.trans h2.symm
  refine ⟨heq, hc₁0, hc₁1, ?_⟩
  set F₁ := Finset.filter (fun c ↦ s₁ c = f + 1) F
  by_cases hF₁ : F₁.Nonempty
  · obtain ⟨c₀, hc₀, hmin⟩ := exists_min_on_finset F₁ hF₁ (fun c ↦ quota (v c) D)
    have hc₀F : c₀ ∈ F := (Finset.mem_filter.mp hc₀).1
    have hq₀ := quota_mem_Ico_of_mem_familyOf hD hv hc₀F
    refine ⟨quota (v c₀) D, ⟨hq₀.1, hq₀.2.le⟩, fun c hcF ↦ ?_⟩
    have hsc := hval s₁ hs₁ c hcF
    have hlt_of_f : s₁ c = f → quota (v c) D < quota (v c₀) D := by
      intro hsf
      have hne : c ≠ c₀ := fun heq_c ↦ by
        subst heq_c
        have := (Finset.mem_filter.mp hc₀).2
        omega
      have hv_ne : v c ≠ v c₀ := hdist c hcF c₀ hc₀F hne
      have hnot_gt : ¬ v c₀ < v c := by
        intro hgt
        have hle := hmono₁ c (familyOf_subset S v D f hcF) c₀ (familyOf_subset S v D f hc₀F)
          ((mem_familyOf.mp hcF).2.trans (mem_familyOf.mp hc₀F).2.symm) hgt
        have := (Finset.mem_filter.mp hc₀).2
        omega
      have hv_lt : v c < v c₀ := lt_of_le_of_ne (le_of_not_gt hnot_gt) hv_ne
      rw [quota_def, quota_def]
      exact div_lt_div_of_pos_right hv_lt hD
    have hle_of_f1 : s₁ c = f + 1 → quota (v c₀) D ≤ quota (v c) D := fun hsf1 ↦
      hmin c (Finset.mem_filter.mpr ⟨hcF, hsf1⟩)
    refine ⟨⟨hlt_of_f, fun hlt ↦ ?_⟩, ⟨hle_of_f1, fun hle ↦ ?_⟩⟩
    · rcases hsc with h | h
      · exact h
      · exfalso; linarith [hle_of_f1 h]
    · rcases hsc with h | h
      · exfalso; linarith [hlt_of_f h]
      · exact h
  · have hF₁e : F₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF₁
    refine ⟨(f : ℝ) + 1, ⟨by linarith, le_rfl⟩, fun c hcF ↦ ?_⟩
    have hq := quota_mem_Ico_of_mem_familyOf hD hv hcF
    have hsc_ne : s₁ c ≠ f + 1 := fun h1 ↦ by
      have hm : c ∈ F₁ := Finset.mem_filter.mpr ⟨hcF, h1⟩
      rw [hF₁e] at hm
      exact Finset.notMem_empty c hm
    have hsc_eq : s₁ c = f := by
      rcases hval s₁ hs₁ c hcF with h | h
      · exact h
      · exact absurd h hsc_ne
    refine ⟨⟨fun _ ↦ hq.2, fun _ ↦ hsc_eq⟩, ⟨fun h1 ↦ absurd h1 hsc_ne, fun hle ↦ ?_⟩⟩
    exfalso
    linarith [hq.2]

/-! ### Section 5: Impartial Apportionment and Optimality -/

/-- **Webster closeness optimality (Section 5)**: For $Q \ge 0$, `slideRuleSeats websterRule Q`
minimizes $|S - Q|$ over all integers $S \in \mathbb{Z}$. -/
theorem webster_minimizes_abs_diff {Q : ℝ} (hQ : 0 ≤ Q) (S : ℤ) :
    |(slideRuleSeats websterRule Q : ℝ) - Q| ≤ |(S : ℝ) - Q| := by
  set n := ⌊Q⌋₊ with hn_def
  have hn1 : (n : ℝ) ≤ Q := Nat.floor_le hQ
  have hn2 : Q < (n : ℝ) + 1 := Nat.lt_floor_add_one Q
  rw [slideRuleSeats_def, ← hn_def, websterRule_def]
  rcases le_or_gt S (n : ℤ) with hS | hS
  · have hSR : (S : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS
    have hrhs : |(S : ℝ) - Q| = Q - (S : ℝ) := by
      rw [abs_of_nonpos (by linarith [sub_eq_add_neg (S : ℝ) Q]), neg_sub]
    rw [hrhs]
    split_ifs with hlt
    · have hlhs : |(n : ℝ) - Q| = Q - (n : ℝ) := by
        rw [abs_of_nonpos (by linarith [sub_eq_add_neg (n : ℝ) Q]), neg_sub]
      rw [hlhs]
      linarith [sub_eq_add_neg Q (n : ℝ), sub_eq_add_neg Q (S : ℝ)]
    · have hge : (n : ℝ) + 1 / 2 ≤ Q := not_lt.mp hlt
      have hlhs : |((n + 1 : ℕ) : ℝ) - Q| = (n : ℝ) + 1 - Q := by
        push_cast
        exact abs_of_nonneg (by linarith [sub_eq_add_neg ((n : ℝ) + 1) Q])
      rw [hlhs]
      linarith [sub_eq_add_neg ((n : ℝ) + 1) Q, sub_eq_add_neg Q (S : ℝ)]
  · have hSn : (n : ℤ) + 1 ≤ S := hS
    have hSR : (n : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast hSn
    have hrhs : |(S : ℝ) - Q| = (S : ℝ) - Q :=
      abs_of_nonneg (by linarith [sub_eq_add_neg (S : ℝ) Q])
    rw [hrhs]
    split_ifs with hlt
    · have hlhs : |(n : ℝ) - Q| = Q - (n : ℝ) := by
        rw [abs_of_nonpos (by linarith [sub_eq_add_neg (n : ℝ) Q]), neg_sub]
      rw [hlhs]
      linarith [sub_eq_add_neg Q (n : ℝ), sub_eq_add_neg (S : ℝ) Q]
    · have hlhs : |((n + 1 : ℕ) : ℝ) - Q| = (n : ℝ) + 1 - Q := by
        push_cast
        exact abs_of_nonneg (by linarith [sub_eq_add_neg ((n : ℝ) + 1) Q])
      rw [hlhs]
      linarith [sub_eq_add_neg ((n : ℝ) + 1) Q, sub_eq_add_neg (S : ℝ) Q]

/-- **Huntington–Hill closeness optimality (Section 5)**: For $Q > 0$,
`slideRuleSeats huntingtonHillRule Q > 0` and it minimizes $|\log S - \log Q|$ over all positive
integers $S \in \mathbb{N}_{>0}$. -/
theorem huntingtonHill_minimizes_log_diff {Q : ℝ} (hQ : 0 < Q) {S : ℕ} (hS : 0 < S) :
    0 < slideRuleSeats huntingtonHillRule Q ∧
      |Real.log (slideRuleSeats huntingtonHillRule Q) - Real.log Q| ≤
        |Real.log S - Real.log Q| := by
  set n := ⌊Q⌋₊ with hn_def
  have hn1 : (n : ℝ) ≤ Q := Nat.floor_le hQ.le
  have hn2 : Q < (n : ℝ) + 1 := Nat.lt_floor_add_one Q
  have hSR_pos : (0 : ℝ) < S := by exact_mod_cast hS
  by_cases hn0 : n = 0
  · have hval : slideRuleSeats huntingtonHillRule Q = 1 := by
      rw [slideRuleSeats_def, ← hn_def, hn0, huntingtonHillRule_def]
      simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hQ.le)
    rw [hval]
    refine ⟨Nat.one_pos, ?_⟩
    have hQlt1 : Q < 1 := by
      have : (n : ℝ) + 1 = 1 := by rw [hn0]; simp
      linarith
    have hlogQ : Real.log Q < 0 := Real.log_neg hQ hQlt1
    have hlogS : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast hS)
    simp only [Nat.cast_one, Real.log_one, zero_sub, abs_neg]
    rw [abs_of_neg hlogQ, abs_of_nonneg (by linarith [sub_eq_add_neg (Real.log S) (Real.log Q)])]
    linarith [sub_eq_add_neg (Real.log S) (Real.log Q)]
  · have hn_pos_nat : 0 < n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos_seats : 0 < slideRuleSeats huntingtonHillRule Q := by
      rw [slideRuleSeats_def, ← hn_def]
      split_ifs <;> omega
    refine ⟨hpos_seats, ?_⟩
    have hh_pos : 0 < huntingtonHillRule n := by
      rw [huntingtonHillRule_def]
      exact Real.sqrt_pos.mpr (mul_pos hn_pos hn1_pos)
    have hlog_hh :
        Real.log (huntingtonHillRule n) = (Real.log n + Real.log ((n : ℝ) + 1)) / 2 := by
      rw [huntingtonHillRule_def, Real.log_sqrt (mul_pos hn_pos hn1_pos).le,
        Real.log_mul hn_pos.ne' hn1_pos.ne']
    have hlog_n_le_Q : Real.log n ≤ Real.log Q := Real.log_le_log hn_pos hn1
    have hlog_Q_lt_n1 : Real.log Q < Real.log ((n : ℝ) + 1) :=
      Real.log_lt_log hQ hn2
    rw [slideRuleSeats_def, ← hn_def]
    rcases le_or_gt S n with hSn | hSn
    · have hlogS_le : Real.log S ≤ Real.log n :=
        Real.log_le_log hSR_pos (by exact_mod_cast hSn)
      have hrhs : |Real.log S - Real.log Q| = Real.log Q - Real.log S := by
        rw [abs_of_nonpos (by linarith [sub_eq_add_neg (Real.log S) (Real.log Q)]), neg_sub]
      rw [hrhs]
      split_ifs with hlt
      · have hlhs : |Real.log n - Real.log Q| = Real.log Q - Real.log n := by
          rw [abs_of_nonpos (by linarith [sub_eq_add_neg (Real.log n) (Real.log Q)]), neg_sub]
        rw [hlhs]
        linarith [sub_eq_add_neg (Real.log Q) (Real.log n),
          sub_eq_add_neg (Real.log Q) (Real.log S)]
      · have hge : huntingtonHillRule n ≤ Q := not_lt.mp hlt
        have hlog_ge : (Real.log n + Real.log ((n : ℝ) + 1)) / 2 ≤ Real.log Q := by
          rw [← hlog_hh]
          exact Real.log_le_log hh_pos hge
        have hlhs : |Real.log ((n + 1 : ℕ) : ℝ) - Real.log Q| =
            Real.log ((n : ℝ) + 1) - Real.log Q := by
          push_cast
          exact abs_of_nonneg
            (by linarith [sub_eq_add_neg (Real.log ((n : ℝ) + 1)) (Real.log Q)])
        rw [hlhs]
        linarith [sub_eq_add_neg (Real.log ((n : ℝ) + 1)) (Real.log Q),
          sub_eq_add_neg (Real.log Q) (Real.log S)]
    · have hn1S : n + 1 ≤ S := hSn
      have hlogS_ge : Real.log ((n : ℝ) + 1) ≤ Real.log S :=
        Real.log_le_log hn1_pos (by exact_mod_cast hn1S)
      have hrhs : |Real.log S - Real.log Q| = Real.log S - Real.log Q :=
        abs_of_nonneg (by linarith [sub_eq_add_neg (Real.log S) (Real.log Q)])
      rw [hrhs]
      split_ifs with hlt
      · have hlog_lt : Real.log Q < (Real.log n + Real.log ((n : ℝ) + 1)) / 2 := by
          rw [← hlog_hh]
          exact Real.log_lt_log hQ hlt
        have hlhs : |Real.log n - Real.log Q| = Real.log Q - Real.log n := by
          rw [abs_of_nonpos (by linarith [sub_eq_add_neg (Real.log n) (Real.log Q)]), neg_sub]
        rw [hlhs]
        linarith [sub_eq_add_neg (Real.log Q) (Real.log n),
          sub_eq_add_neg (Real.log S) (Real.log Q)]
      · have hlhs : |Real.log ((n + 1 : ℕ) : ℝ) - Real.log Q| =
            Real.log ((n : ℝ) + 1) - Real.log Q := by
          push_cast
          exact abs_of_nonneg
            (by linarith [sub_eq_add_neg (Real.log ((n : ℝ) + 1)) (Real.log Q)])
        rw [hlhs]
        linarith [sub_eq_add_neg (Real.log ((n : ℝ) + 1)) (Real.log Q),
          sub_eq_add_neg (Real.log S) (Real.log Q)]

/-- An apportionment method is **impartial** if any two families with equal total population
receive the same total number of seats. -/
def IsImpartialFamilyMethod {ι : Type*}
    (seats : Finset ι → (ι → ℝ) → ℝ → ι → ℕ) : Prop :=
  ∀ (S₁ S₂ : Finset ι) (v₁ v₂ : ι → ℝ) (D : ℝ) (f₁ f₂ : ℕ),
    0 < D → (∀ c ∈ S₁, 0 < v₁ c) → (∀ c ∈ S₂, 0 < v₂ c) →
    ∑ c ∈ familyOf S₁ v₁ D f₁, v₁ c = ∑ c ∈ familyOf S₂ v₂ D f₂, v₂ c →
    ∑ c ∈ familyOf S₁ v₁ D f₁, seats S₁ v₁ D c =
      ∑ c ∈ familyOf S₂ v₂ D f₂, seats S₂ v₂ D c

lemma isImpartialFamilyMethod_def {ι : Type*}
    (seats : Finset ι → (ι → ℝ) → ℝ → ι → ℕ) :
    IsImpartialFamilyMethod seats ↔
      ∀ (S₁ S₂ : Finset ι) (v₁ v₂ : ι → ℝ) (D : ℝ) (f₁ f₂ : ℕ),
        0 < D → (∀ c ∈ S₁, 0 < v₁ c) → (∀ c ∈ S₂, 0 < v₂ c) →
        ∑ c ∈ familyOf S₁ v₁ D f₁, v₁ c = ∑ c ∈ familyOf S₂ v₂ D f₂, v₂ c →
        ∑ c ∈ familyOf S₁ v₁ D f₁, seats S₁ v₁ D c =
          ∑ c ∈ familyOf S₂ v₂ D f₂, seats S₂ v₂ D c :=
  Iff.rfl

/-- Webster's method applied to families of states. -/
noncomputable def websterFamilyMethod {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) : ℕ :=
  familyMethod (slideRuleSeats websterRule) S v D c

lemma websterFamilyMethod_def {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) :
    websterFamilyMethod S v D c = familyMethod (slideRuleSeats websterRule) S v D c := by
  rfl

/-- Huntington–Hill's method applied to families of states. -/
noncomputable def huntingtonHillFamilyMethod {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) : ℕ :=
  familyMethod (slideRuleSeats huntingtonHillRule) S v D c

lemma huntingtonHillFamilyMethod_def {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) :
    huntingtonHillFamilyMethod S v D c =
      familyMethod (slideRuleSeats huntingtonHillRule) S v D c := by
  rfl

/-- Webster's family method yields a valid `IsFamilyApportionment` for $D > 0$ and $v_c \ge 0$. -/
theorem websterFamilyMethod_isFamilyApportionment {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (hD : 0 < D) (hv : ∀ c ∈ S, 0 ≤ v c) :
    IsFamilyApportionment (slideRuleSeats websterRule) S v D (websterFamilyMethod S v D) :=
  familyMethod_isFamilyApportionment (slideRuleSeats websterRule) S v D
    fun f _ ↦ webster_familySeats_bounds hD hv f

/-- Huntington–Hill's family method yields a valid `IsFamilyApportionment` for $D > 0$ and
$v_c > 0$. -/
theorem huntingtonHillFamilyMethod_isFamilyApportionment {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (hD : 0 < D) (hv : ∀ c ∈ S, 0 < v c) :
    IsFamilyApportionment (slideRuleSeats huntingtonHillRule) S v D
      (huntingtonHillFamilyMethod S v D) :=
  familyMethod_isFamilyApportionment (slideRuleSeats huntingtonHillRule) S v D
    fun f _ ↦ huntingtonHill_familySeats_bounds hD hv f

/-- **Impartiality of family methods (Section 5)**: Any `familyMethod roundRule` whose rounding
rule depends only on the family quota $Q_f$ and satisfies the family-seat bounds is impartial. -/
theorem familyMethod_isImpartial {ι : Type*} [LinearOrder ι] (roundRule : ℝ → ℕ)
    (hbounds : ∀ (S : Finset ι) (v : ι → ℝ) (D : ℝ) (f : ℕ),
      0 < D → (∀ c ∈ S, 0 < v c) → (familyOf S v D f).Nonempty →
      f * familyCount S v D f ≤ familySeats roundRule S v D f ∧
        familySeats roundRule S v D f ≤ (f + 1) * familyCount S v D f) :
    IsImpartialFamilyMethod (familyMethod (ι := ι) roundRule) := by
  rw [isImpartialFamilyMethod_def]
  intro S₁ S₂ v₁ v₂ D f₁ f₂ hD hv₁ hv₂ hpop
  have hne_iff :
      (familyOf S₁ v₁ D f₁).Nonempty ↔ (familyOf S₂ v₂ D f₂).Nonempty := by
    constructor
    · intro hne₁
      by_contra hne₂
      have hsum₁ : 0 < ∑ c ∈ familyOf S₁ v₁ D f₁, v₁ c :=
        Finset.sum_pos (fun c hc ↦ hv₁ c (familyOf_subset S₁ v₁ D f₁ hc)) hne₁
      have hempty₂ : familyOf S₂ v₂ D f₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne₂
      rw [hpop, hempty₂, Finset.sum_empty] at hsum₁
      exact lt_irrefl 0 hsum₁
    · intro hne₂
      by_contra hne₁
      have hsum₂ : 0 < ∑ c ∈ familyOf S₂ v₂ D f₂, v₂ c :=
        Finset.sum_pos (fun c hc ↦ hv₂ c (familyOf_subset S₂ v₂ D f₂ hc)) hne₂
      have hempty₁ : familyOf S₁ v₁ D f₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne₁
      rw [← hpop, hempty₁, Finset.sum_empty] at hsum₂
      exact lt_irrefl 0 hsum₂
  by_cases hne₁ : (familyOf S₁ v₁ D f₁).Nonempty
  · have hne₂ : (familyOf S₂ v₂ D f₂).Nonempty := hne_iff.mp hne₁
    have hq_eq : familyQuota S₁ v₁ D f₁ = familyQuota S₂ v₂ D f₂ := by
      rw [familyQuota_def, familyQuota_def]
      simp only [quota_def, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hpop]
    have hs_eq :
        familySeats roundRule S₁ v₁ D f₁ = familySeats roundRule S₂ v₂ D f₂ := by
      rw [familySeats_eq_of_nonempty roundRule hne₁,
        familySeats_eq_of_nonempty roundRule hne₂, hq_eq]
    have ha₁ := (familyMethod_isFamilyApportionment roundRule S₁ v₁ D
      fun f hne ↦ hbounds S₁ v₁ D f hD hv₁ hne).2.1 f₁
    have ha₂ := (familyMethod_isFamilyApportionment roundRule S₂ v₂ D
      fun f hne ↦ hbounds S₂ v₂ D f hD hv₂ hne).2.1 f₂
    rw [ha₁, ha₂, hs_eq]
  · have hne₂ : ¬ (familyOf S₂ v₂ D f₂).Nonempty := fun h ↦ hne₁ (hne_iff.mpr h)
    have he₁ : familyOf S₁ v₁ D f₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne₁
    have he₂ : familyOf S₂ v₂ D f₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne₂
    rw [he₁, he₂, Finset.sum_empty, Finset.sum_empty]

/-- Every slide-rule family method `familyMethod (slideRuleSeats r)` is impartial. -/
theorem slideRuleFamilyMethod_isImpartial {ι : Type*} [LinearOrder ι] (r : ℕ → ℝ) :
    IsImpartialFamilyMethod (familyMethod (ι := ι) (slideRuleSeats r)) :=
  familyMethod_isImpartial (slideRuleSeats r)
    fun _ _ _ f hD hv _ ↦ slideRule_familySeats_bounds r hD (fun c hc ↦ (hv c hc).le) f

/-- **Webster for families is impartial (Section 5)**. -/
theorem websterFamilyMethod_isImpartial {ι : Type*} [LinearOrder ι] :
    IsImpartialFamilyMethod (websterFamilyMethod (ι := ι)) := by
  have heq : websterFamilyMethod (ι := ι) = familyMethod (slideRuleSeats websterRule) := by
    funext S v D c
    exact websterFamilyMethod_def S v D c
  rw [heq]
  exact slideRuleFamilyMethod_isImpartial (ι := ι) websterRule

/-- **Huntington–Hill for families is impartial (Section 5)**. -/
theorem huntingtonHillFamilyMethod_isImpartial {ι : Type*} [LinearOrder ι] :
    IsImpartialFamilyMethod (huntingtonHillFamilyMethod (ι := ι)) := by
  have heq :
      huntingtonHillFamilyMethod (ι := ι) = familyMethod (slideRuleSeats huntingtonHillRule) := by
    funext S v D c
    exact huntingtonHillFamilyMethod_def S v D c
  rw [heq]
  exact slideRuleFamilyMethod_isImpartial (ι := ι) huntingtonHillRule

/-- **Singleton coincidence (Section 5)**: When `c` is the sole state in its family,
`familyMethod (slideRuleSeats r)` agrees with `slideRuleSeats r (quota (v c) D)`. -/
theorem familyMethod_singleton_eq_slideRule {ι : Type*} [LinearOrder ι]
    (r : ℕ → ℝ) {S : Finset ι} {v : ι → ℝ} {D : ℝ} {f : ℕ} {c : ι}
    (hsingleton : familyOf S v D f = {c}) :
    familyMethod (slideRuleSeats r) S v D c = slideRuleSeats r (quota (v c) D) := by
  have hc : c ∈ familyOf S v D f := by rw [hsingleton]; exact Finset.mem_singleton_self c
  have hf : ⌊quota (v c) D⌋₊ = f := (mem_familyOf.mp hc).2
  have hN : familyCount S v D f = 1 := by
    rw [familyCount_def, hsingleton, Finset.card_singleton]
  have hQ : familyQuota S v D f = quota (v c) D := by
    rw [familyQuota_def, hsingleton, Finset.sum_singleton]
  have hne : (familyOf S v D f).Nonempty := ⟨c, hc⟩
  have hS : familySeats (slideRuleSeats r) S v D f = slideRuleSeats r (quota (v c) D) := by
    rw [familySeats_eq_of_nonempty _ hne, hQ]
  have hrank : rankAboveInFamily S v D c = 0 := by
    rw [rankAboveInFamily_def, hf, hsingleton]
    have hfilt :
        @Finset.filter ι (fun d ↦ v c < v d ∨ (v c = v d ∧ c < d))
          (Classical.decPred _) {c} = ∅ := by
      ext d
      rw [@Finset.mem_filter ι _ (Classical.decPred _), Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, hlt | ⟨_, hlt⟩⟩ <;> exact absurd hlt (lt_irrefl _)
      · intro h; exact absurd h (Finset.notMem_empty d)
    rw [hfilt, Finset.card_empty]
  have hupper :
      upperSeatCount (slideRuleSeats r) S v D f = slideRuleSeats r (quota (v c) D) - f := by
    rw [upperSeatCount_def, hS, hN, mul_one]
  rw [familyMethod_def, hf, hrank, hupper]
  rw [slideRuleSeats_def, hf]
  split_ifs <;> omega

/-! ### Table 1: 2020 Census Differences between Webster for Families and Webster for States -/

private lemma slideRuleSeats_webster_eq_of_Ico {Q : ℝ} {k : ℕ}
    (hQ : 0 ≤ Q) (h1 : (k : ℝ) - 1 / 2 ≤ Q) (h2 : Q < (k : ℝ) + 1 / 2) :
    slideRuleSeats websterRule Q = k := by
  rw [slideRuleSeats_webster_eq_floor hQ, Nat.floor_eq_iff (by linarith)]
  exact ⟨by linarith, by linarith⟩

private lemma rankAboveInFamily_fin_strictMono {n : ℕ} {v : Fin n → ℝ} {D : ℝ} {f : ℕ}
    (hfam : familyOf Finset.univ v D f = Finset.univ) (hv : StrictMono v) (i : Fin n) :
    rankAboveInFamily Finset.univ v D i = n - 1 - i.val := by
  have hi : i ∈ familyOf Finset.univ v D f := by rw [hfam]; exact Finset.mem_univ i
  have hfi : ⌊quota (v i) D⌋₊ = f := (mem_familyOf.mp hi).2
  rw [rankAboveInFamily_def, hfi, hfam]
  set s := @Finset.filter (Fin n) (fun d ↦ v i < v d ∨ (v i = v d ∧ i < d))
    (Classical.decPred _) Finset.univ
  have hs_mem : ∀ d : Fin n, d ∈ s ↔ i < d := by
    intro d
    rw [@Finset.mem_filter (Fin n) _ (Classical.decPred _) Finset.univ d]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro (hlt | ⟨_, hlt⟩)
      · exact hv.lt_iff_lt.mp hlt
      · exact hlt
    · intro hlt
      exact Or.inl (hv hlt)
  rw [← Finset.card_range (n - 1 - i.val)]
  refine Finset.card_bij (fun d _ ↦ d.val - (i.val + 1)) ?_ ?_ ?_
  · intro d hd
    have hlt : i < d := (hs_mem d).mp hd
    exact Finset.mem_range.mpr (by omega)
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 : i < d₁ := (hs_mem d₁).mp hd₁
    have h2 : i < d₂ := (hs_mem d₂).mp hd₂
    exact Fin.ext (by omega)
  · intro k hk
    have hk' : k < n - 1 - i.val := Finset.mem_range.mp hk
    refine ⟨⟨i.val + 1 + k, by omega⟩, (hs_mem _).mpr ?_, by simp⟩
    exact Fin.mk_lt_mk.mpr (by omega)

private lemma websterFamilyMethod_fin_of_strictMono {n : ℕ} {v : Fin n → ℝ}
    (f S_f : ℕ) (hfam : ∀ i : Fin n, (f : ℝ) ≤ v i ∧ v i < (f : ℝ) + 1)
    (hv : StrictMono v)
    (hS : slideRuleSeats websterRule (∑ i : Fin n, v i) = S_f) (i : Fin n) :
    websterFamilyMethod Finset.univ v 1 i =
      if n - 1 - i.val < S_f - f * n then f + 1 else f := by
  have hself : familyOf Finset.univ v 1 f = Finset.univ := by
    refine familyOf_eq_self fun j _ ↦ ?_
    simpa [quota_def] using hfam j
  have hmem : i ∈ familyOf Finset.univ v 1 f := by rw [hself]; exact Finset.mem_univ i
  have hfi : ⌊quota (v i) 1⌋₊ = f := (mem_familyOf.mp hmem).2
  have hrank : rankAboveInFamily Finset.univ v 1 i = n - 1 - i.val :=
    rankAboveInFamily_fin_strictMono hself hv i
  have hN : familyCount Finset.univ v 1 f = n := by
    rw [familyCount_def, hself, Finset.card_univ, Fintype.card_fin]
  have hQ : familyQuota Finset.univ v 1 f = ∑ j : Fin n, v j := by
    rw [familyQuota_def, hself]
    simp [quota_def]
  have hne : (familyOf Finset.univ v 1 f).Nonempty := ⟨i, hmem⟩
  have hseats : familySeats (slideRuleSeats websterRule) Finset.univ v 1 f = S_f := by
    rw [familySeats_eq_of_nonempty _ hne, hQ, hS]
  rw [websterFamilyMethod_def, familyMethod_def, hfi, hrank, upperSeatCount_def, hseats, hN]

private lemma strictMono_of_fin_succ {n : ℕ} {v : Fin (n + 1) → ℝ}
    (h : ∀ i : Fin n, v i.castSucc < v i.succ) : StrictMono v := by
  have hind : ∀ (d : ℕ) (x y : Fin (n + 1)), y.val - x.val = d + 1 → v x < v y := by
    intro d
    induction d with
    | zero =>
      intro x y hd
      have hidx : x.val < n := by omega
      have hx : x = (⟨x.val, hidx⟩ : Fin n).castSucc := Fin.ext rfl
      have hy : y = (⟨x.val, hidx⟩ : Fin n).succ := Fin.ext (by simp; omega)
      rw [hx, hy]
      exact h ⟨x.val, hidx⟩
    | succ d ih =>
      intro x y hd
      have hidx : x.val < n := by omega
      let m : Fin (n + 1) := (⟨x.val, hidx⟩ : Fin n).succ
      have hx : x = (⟨x.val, hidx⟩ : Fin n).castSucc := Fin.ext rfl
      have hm1 : v x < v m := by
        rw [hx]
        exact h ⟨x.val, hidx⟩
      have hm2 : v m < v y := ih m y (by simp [m]; omega)
      exact lt_trans hm1 hm2
  intro a b hab
  have hlt : a.val < b.val := hab
  exact hind (b.val - a.val - 1) a b (by omega)

/-- **Table 1 (2020 Census differences)**: On the four differing families (`1`-family on `Fin 8`,
and `6`-, `7`-, `9`-families on `Fin 3` with exact displayed quotas at `D = 1`), Webster for
Families vs. Webster for States yield family totals `(12, 11)`, `(19, 20)`, `(23, 24)`, `(28, 27)`
and individual differences for Rhode Island (`2 vs 1`), Alabama (`6 vs 7`), Minnesota (`7 vs 8`),
and Arizona (`10 vs 9`). -/
theorem table1_2020_census_differences :
    let v1 : Fin 8 → ℝ := fun i ↦ match i with
      | ⟨0, _⟩ => 1.024 | ⟨1, _⟩ => 1.166 | ⟨2, _⟩ => 1.302 | ⟨3, _⟩ => 1.426
      | ⟨4, _⟩ => 1.443 | ⟨5, _⟩ => 1.791 | ⟨6, _⟩ => 1.812 | ⟨7, _⟩ => 1.918
    let v6 : Fin 3 → ℝ := fun i ↦ match i with
      | ⟨0, _⟩ => 6.124 | ⟨1, _⟩ => 6.608 | ⟨2, _⟩ => 6.733
    let v7 : Fin 3 → ℝ := fun i ↦ match i with
      | ⟨0, _⟩ => 7.501 | ⟨1, _⟩ => 7.596 | ⟨2, _⟩ => 7.748
    let v9 : Fin 3 → ℝ := fun i ↦ match i with
      | ⟨0, _⟩ => 9.087 | ⟨1, _⟩ => 9.240 | ⟨2, _⟩ => 9.405
    (∑ i : Fin 8, websterFamilyMethod Finset.univ v1 1 i = 12 ∧
      ∑ i : Fin 8, slideRuleSeats websterRule (quota (v1 i) 1) = 11 ∧
      websterFamilyMethod Finset.univ v1 1 4 = 2 ∧
      slideRuleSeats websterRule (quota (v1 4) 1) = 1) ∧
    (∑ i : Fin 3, websterFamilyMethod Finset.univ v6 1 i = 19 ∧
      ∑ i : Fin 3, slideRuleSeats websterRule (quota (v6 i) 1) = 20 ∧
      websterFamilyMethod Finset.univ v6 1 1 = 6 ∧
      slideRuleSeats websterRule (quota (v6 1) 1) = 7) ∧
    (∑ i : Fin 3, websterFamilyMethod Finset.univ v7 1 i = 23 ∧
      ∑ i : Fin 3, slideRuleSeats websterRule (quota (v7 i) 1) = 24 ∧
      websterFamilyMethod Finset.univ v7 1 0 = 7 ∧
      slideRuleSeats websterRule (quota (v7 0) 1) = 8) ∧
    (∑ i : Fin 3, websterFamilyMethod Finset.univ v9 1 i = 28 ∧
      ∑ i : Fin 3, slideRuleSeats websterRule (quota (v9 i) 1) = 27 ∧
      websterFamilyMethod Finset.univ v9 1 2 = 10 ∧
      slideRuleSeats websterRule (quota (v9 2) 1) = 9) := by
  dsimp only
  set v1 : Fin 8 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => 1.024 | ⟨1, _⟩ => 1.166 | ⟨2, _⟩ => 1.302 | ⟨3, _⟩ => 1.426
    | ⟨4, _⟩ => 1.443 | ⟨5, _⟩ => 1.791 | ⟨6, _⟩ => 1.812 | ⟨7, _⟩ => 1.918
  set v6 : Fin 3 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => 6.124 | ⟨1, _⟩ => 6.608 | ⟨2, _⟩ => 6.733
  set v7 : Fin 3 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => 7.501 | ⟨1, _⟩ => 7.596 | ⟨2, _⟩ => 7.748
  set v9 : Fin 3 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => 9.087 | ⟨1, _⟩ => 9.240 | ⟨2, _⟩ => 9.405
  have hv1_fam : ∀ i : Fin 8, ((1 : ℕ) : ℝ) ≤ v1 i ∧ v1 i < ((1 : ℕ) : ℝ) + 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | (norm_num [v1]; done) | omega
  have hv1_mono : StrictMono v1 := by
    refine strictMono_of_fin_succ fun ⟨i, hi⟩ ↦ ?_
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;>
      first | (norm_num [v1]; done) | omega
  have hQ1 : ∑ i : Fin 8, v1 i = 11.882 := by
    simp only [Fin.sum_univ_eight, v1]
    norm_num
  have hS1 : slideRuleSeats websterRule (∑ i : Fin 8, v1 i) = 12 := by
    rw [hQ1]
    exact slideRuleSeats_webster_eq_of_Ico (by norm_num) (by norm_num) (by norm_num)
  have hfam1 := websterFamilyMethod_fin_of_strictMono 1 12 hv1_fam hv1_mono hS1
  have hv6_fam : ∀ i : Fin 3, ((6 : ℕ) : ℝ) ≤ v6 i ∧ v6 i < ((6 : ℕ) : ℝ) + 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | _ | _ | i <;> first | (norm_num [v6]; done) | omega
  have hv6_mono : StrictMono v6 := by
    refine strictMono_of_fin_succ fun ⟨i, hi⟩ ↦ ?_
    rcases i with _ | _ | i <;> first | (norm_num [v6]; done) | omega
  have hQ6 : ∑ i : Fin 3, v6 i = 19.465 := by
    simp only [Fin.sum_univ_three, v6]
    norm_num
  have hS6 : slideRuleSeats websterRule (∑ i : Fin 3, v6 i) = 19 := by
    rw [hQ6]
    exact slideRuleSeats_webster_eq_of_Ico (by norm_num) (by norm_num) (by norm_num)
  have hfam6 := websterFamilyMethod_fin_of_strictMono 6 19 hv6_fam hv6_mono hS6
  have hv7_fam : ∀ i : Fin 3, ((7 : ℕ) : ℝ) ≤ v7 i ∧ v7 i < ((7 : ℕ) : ℝ) + 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | _ | _ | i <;> first | (norm_num [v7]; done) | omega
  have hv7_mono : StrictMono v7 := by
    refine strictMono_of_fin_succ fun ⟨i, hi⟩ ↦ ?_
    rcases i with _ | _ | i <;> first | (norm_num [v7]; done) | omega
  have hQ7 : ∑ i : Fin 3, v7 i = 22.845 := by
    simp only [Fin.sum_univ_three, v7]
    norm_num
  have hS7 : slideRuleSeats websterRule (∑ i : Fin 3, v7 i) = 23 := by
    rw [hQ7]
    exact slideRuleSeats_webster_eq_of_Ico (by norm_num) (by norm_num) (by norm_num)
  have hfam7 := websterFamilyMethod_fin_of_strictMono 7 23 hv7_fam hv7_mono hS7
  have hv9_fam : ∀ i : Fin 3, ((9 : ℕ) : ℝ) ≤ v9 i ∧ v9 i < ((9 : ℕ) : ℝ) + 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | _ | _ | i <;> first | (norm_num [v9]; done) | omega
  have hv9_mono : StrictMono v9 := by
    refine strictMono_of_fin_succ fun ⟨i, hi⟩ ↦ ?_
    rcases i with _ | _ | i <;> first | (norm_num [v9]; done) | omega
  have hQ9 : ∑ i : Fin 3, v9 i = 27.732 := by
    simp only [Fin.sum_univ_three, v9]
    norm_num
  have hS9 : slideRuleSeats websterRule (∑ i : Fin 3, v9 i) = 28 := by
    rw [hQ9]
    exact slideRuleSeats_webster_eq_of_Ico (by norm_num) (by norm_num) (by norm_num)
  have hfam9 := websterFamilyMethod_fin_of_strictMono 9 28 hv9_fam hv9_mono hS9
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [Fin.sum_univ_eight, hfam1]
    norm_num
  · simp only [Fin.sum_univ_eight, quota_def, div_one]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 1) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 1) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 1) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 1) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 1) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 2) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 2) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 2) (by norm_num) (by norm_num) (by norm_num)]
  · rw [hfam1 4]; norm_num
  · simp only [quota_def, div_one]
    exact slideRuleSeats_webster_eq_of_Ico (k := 1) (by norm_num) (by norm_num) (by norm_num)
  · simp only [Fin.sum_univ_three, hfam6]
    norm_num
  · simp only [Fin.sum_univ_three, quota_def, div_one]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 6) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 7) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 7) (by norm_num) (by norm_num) (by norm_num)]
  · rw [hfam6 1]; norm_num
  · simp only [quota_def, div_one]
    exact slideRuleSeats_webster_eq_of_Ico (k := 7) (by norm_num) (by norm_num) (by norm_num)
  · simp only [Fin.sum_univ_three, hfam7]
    norm_num
  · simp only [Fin.sum_univ_three, quota_def, div_one]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 8) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 8) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 8) (by norm_num) (by norm_num) (by norm_num)]
  · rw [hfam7 0]; norm_num
  · simp only [quota_def, div_one]
    exact slideRuleSeats_webster_eq_of_Ico (k := 8) (by norm_num) (by norm_num) (by norm_num)
  · simp only [Fin.sum_univ_three, hfam9]
    norm_num
  · simp only [Fin.sum_univ_three, quota_def, div_one]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 9) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 9) (by norm_num) (by norm_num) (by norm_num)]
    rw [slideRuleSeats_webster_eq_of_Ico (k := 9) (by norm_num) (by norm_num) (by norm_num)]
  · rw [hfam9 2]; norm_num
  · simp only [quota_def, div_one]
    exact slideRuleSeats_webster_eq_of_Ico (k := 9) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2201_11787
