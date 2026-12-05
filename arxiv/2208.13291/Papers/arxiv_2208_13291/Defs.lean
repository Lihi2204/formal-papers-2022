module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "Larger Greedy Sums for
   Reverse Partially Greedy Bases", arXiv:2208.13291v3, https://arxiv.org/abs/2208.13291v3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GreedyBasis.ReverseGreedy

/-!
# Definitions for Enlarged Reverse Partially Greedy Bases

Formalizes the core definitions and notation from Hung Viet Chu, *Larger greedy sums for reverse
partially greedy bases* (`arXiv:2208.13291v3`, Sections 1–3) on canonical
`GreedyBasis.BiorthogonalBasis` carriers (`0`-indexed `ℕ` over `𝕜 ∈ {ℝ, ℂ}` without assuming
totality):
1. Finite natural intervals `IsNatInterval`, interval span `natIntervalSpan` (`s(A)`), and
   endpoint orderings `FinsetLeMax` (`A ≤ max I`) and `MinLeFinset` (`min I ≤ A`).
2. Reverse and forward interval approximation errors `revIntervalError` (`ˇσ^A_m(x)`) and
   `fwdIntervalError` (`ˆσ^A_m(x)`).
3. Enlarged reverse partially greedy bases of type II `IsEnlargedRPGIIWith` (`(λ, RPGII)`),
   vector surrounding `Surrounds`, reverse partial symmetry for largest coefficients `IsRPSLCWith`
   (`(λ, RPSLC)`), and enlarged reverse conservative bases of type II
   `IsEnlargedReverseConservativeWith`.
4. One-coordinate addition and swap conditions `SatisfiesOneAddCondition` and
   `SatisfiesOneSwapCondition`.

## Main declarations

- `Papers.arxiv_2208_13291.IsNatInterval`, `Papers.arxiv_2208_13291.natIntervalSpan`,
  `Papers.arxiv_2208_13291.FinsetLeMax`, `Papers.arxiv_2208_13291.MinLeFinset`
- `Papers.arxiv_2208_13291.revIntervalError`, `Papers.arxiv_2208_13291.fwdIntervalError`
- `Papers.arxiv_2208_13291.IsEnlargedRPGIIWith`, `Papers.arxiv_2208_13291.IsEnlargedRPGII`,
  `Papers.arxiv_2208_13291.enlargedRPGIIConst`
- `Papers.arxiv_2208_13291.Surrounds`, `Papers.arxiv_2208_13291.IsRPSLCWith`,
  `Papers.arxiv_2208_13291.IsRPSLC`, `Papers.arxiv_2208_13291.rpslcConst`
- `Papers.arxiv_2208_13291.IsEnlargedReverseConservativeWith`,
  `Papers.arxiv_2208_13291.IsEnlargedReverseConservative`,
  `Papers.arxiv_2208_13291.enlargedReverseConservativeConst`
- `Papers.arxiv_2208_13291.SatisfiesOneAddCondition`,
  `Papers.arxiv_2208_13291.SatisfiesOneSwapCondition`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.13291v3`):
Section 1 (interval errors `\widecheck{\sigma}^A_m`, `\widehat{\sigma}^A_m`, and
`(\lambda, RPGII)` in Definition 1.3), and Section 3 (span `s(A)`, surrounding in Definition 3.1,
Definition 3.2, `(\lambda, reverse conservative of type II)` in Definition 3.7, and conditions
(3.2) and (3.3) in Theorem 3.11).
-/

public section

open Filter Finset Function Set GreedyBasis
open scoped Topology

namespace Papers.arxiv_2208_13291

/-! ### Section 1: Finite natural intervals, span, and endpoint orderings -/

section Intervals

/-- A finite subset `I ⊂ ℕ` is a contiguous natural interval if `a ≤ n ≤ b` with `a, b ∈ I`
implies `n ∈ I`. -/
def IsNatInterval (I : Finset ℕ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ n : ℕ, a ≤ n → n ≤ b → n ∈ I

theorem isNatInterval_def (I : Finset ℕ) :
    IsNatInterval I ↔ ∀ a ∈ I, ∀ b ∈ I, ∀ n : ℕ, a ≤ n → n ≤ b → n ∈ I := Iff.rfl

@[simp, grind =] theorem isNatInterval_iff (I : Finset ℕ) :
    IsNatInterval I ↔ ∀ a ∈ I, ∀ b ∈ I, ∀ n : ℕ, a ≤ n → n ≤ b → n ∈ I := Iff.rfl

theorem isNatInterval_empty : IsNatInterval ∅ := fun _ ha ↦ by simp at ha

theorem isNatInterval_singleton (k : ℕ) : IsNatInterval {k} := fun a ha b hb n han hnb ↦ by
  rw [Finset.mem_singleton] at ha hb ⊢; omega

theorem isNatInterval_range (k : ℕ) : IsNatInterval (Finset.range k) :=
  fun _ _ _ hb _ _ hnb ↦ Finset.mem_range.mpr (lt_of_le_of_lt hnb (Finset.mem_range.mp hb))

theorem isNatInterval_Icc (a b : ℕ) : IsNatInterval (Finset.Icc a b) :=
  fun _ hx _ hy _ hxn hny ↦ Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hx).1.trans hxn, hny.trans (Finset.mem_Icc.mp hy).2⟩

theorem IsNatInterval.eq_Icc_min'_max' {I : Finset ℕ} (hI : IsNatInterval I) (hne : I.Nonempty) :
    I = Finset.Icc (I.min' hne) (I.max' hne) := by
  ext n; simp only [Finset.mem_Icc]
  exact ⟨fun hn ↦ ⟨Finset.min'_le I n hn, Finset.le_max' I n hn⟩,
    fun ⟨h1, h2⟩ ↦ hI (I.min' hne) (Finset.min'_mem I hne) (I.max' hne) (Finset.max'_mem I hne)
      n h1 h2⟩

/-- The interval span `s(A)` of a finite set `A ⊂ ℕ`: `0` if `A = ∅`, else `max A - min A + 1`. -/
def natIntervalSpan (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then A.max' h - A.min' h + 1 else 0

theorem natIntervalSpan_def (A : Finset ℕ) :
    natIntervalSpan A = if h : A.Nonempty then A.max' h - A.min' h + 1 else 0 := (rfl)

@[simp, grind =] theorem natIntervalSpan_empty : natIntervalSpan ∅ = 0 := by
  simp [natIntervalSpan_def]

theorem natIntervalSpan_of_nonempty {A : Finset ℕ} (hA : A.Nonempty) :
    natIntervalSpan A = A.max' hA - A.min' hA + 1 := by simp [natIntervalSpan_def, hA]

@[simp, grind =] theorem natIntervalSpan_singleton (k : ℕ) : natIntervalSpan {k} = 1 := by
  rw [natIntervalSpan_of_nonempty (Finset.singleton_nonempty k)]; simp

theorem card_le_natIntervalSpan (A : Finset ℕ) : A.card ≤ natIntervalSpan A := by
  by_cases hA : A.Nonempty
  · rw [natIntervalSpan_of_nonempty hA]
    have hsub : A ⊆ Finset.Icc (A.min' hA) (A.max' hA) := fun n hn ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le A n hn, Finset.le_max' A n hn⟩
    have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc (A.min' hA) (A.max' hA))
    have hle : A.min' hA ≤ A.max' hA := Finset.min'_le _ _ (Finset.max'_mem A hA)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp

theorem one_le_natIntervalSpan_of_nonempty {A : Finset ℕ} (hA : A.Nonempty) :
    1 ≤ natIntervalSpan A :=
  (Nat.succ_le_of_lt (Finset.card_pos.mpr hA)).trans (card_le_natIntervalSpan A)

theorem natIntervalSpan_eq_card_of_isNatInterval {I : Finset ℕ} (hI : IsNatInterval I) :
    natIntervalSpan I = I.card := by
  by_cases hne : I.Nonempty
  · rw [natIntervalSpan_of_nonempty hne]
    conv_rhs => rw [hI.eq_Icc_min'_max' hne, Nat.card_Icc]
    have hle : I.min' hne ≤ I.max' hne := Finset.min'_le _ _ (Finset.max'_mem I hne)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Endpoint inequality `A ≤ max I` for finite subsets `A, I ⊂ ℕ`. -/
def FinsetLeMax (A I : Finset ℕ) : Prop :=
  ∀ hI : I.Nonempty, ∀ a ∈ A, a ≤ I.max' hI

theorem finsetLeMax_def (A I : Finset ℕ) :
    FinsetLeMax A I ↔ ∀ hI : I.Nonempty, ∀ a ∈ A, a ≤ I.max' hI := Iff.rfl

@[simp, grind =] theorem finsetLeMax_iff (A I : Finset ℕ) :
    FinsetLeMax A I ↔ ∀ hI : I.Nonempty, ∀ a ∈ A, a ≤ I.max' hI := Iff.rfl

theorem finsetLeMax_empty_left (I : Finset ℕ) : FinsetLeMax ∅ I :=
  fun _ _ ha ↦ by simp at ha

theorem finsetLeMax_of_finsetLt {A I : Finset ℕ} (h : FinsetLt A I) : FinsetLeMax A I :=
  fun hI a ha ↦ ((finsetLt_iff A I).mp h a ha (I.max' hI) (Finset.max'_mem I hI)).le

/-- Endpoint inequality `min I ≤ A` for finite subsets `I, A ⊂ ℕ`. -/
def MinLeFinset (I A : Finset ℕ) : Prop :=
  ∀ hI : I.Nonempty, ∀ a ∈ A, I.min' hI ≤ a

theorem minLeFinset_def (I A : Finset ℕ) :
    MinLeFinset I A ↔ ∀ hI : I.Nonempty, ∀ a ∈ A, I.min' hI ≤ a := Iff.rfl

@[simp, grind =] theorem minLeFinset_iff (I A : Finset ℕ) :
    MinLeFinset I A ↔ ∀ hI : I.Nonempty, ∀ a ∈ A, I.min' hI ≤ a := Iff.rfl

theorem minLeFinset_empty_right (I : Finset ℕ) : MinLeFinset I ∅ :=
  fun _ _ ha ↦ by simp at ha

theorem minLeFinset_of_finsetLt {I A : Finset ℕ} (h : FinsetLt I A) : MinLeFinset I A :=
  fun hI a ha ↦ ((finsetLt_iff I A).mp h (I.min' hI) (Finset.min'_mem I hI) a ha).le

end Intervals

/-! ### Section 2: Reverse and forward interval approximation errors -/

section IntervalErrors

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : BiorthogonalBasis 𝕜 X)

/-- Reverse interval approximation error `ˇσ^A_m(x)` from Section 1 of `arXiv:2208.13291v3`:
`inf {‖x - P_I x‖ : (I = ∅ ∨ (IsNatInterval I ∧ A ≤ max I)) ∧ |I| ≤ m}`. -/
noncomputable def revIntervalError (A : Finset ℕ) (m : ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ I : Finset ℕ,
    (I = ∅ ∨ (IsNatInterval I ∧ FinsetLeMax A I)) ∧ I.card ≤ m ∧ r = ‖x - b.proj I x‖}

theorem revIntervalError_def (A : Finset ℕ) (m : ℕ) (x : X) :
    revIntervalError b A m x = sInf {r : ℝ | ∃ I : Finset ℕ,
      (I = ∅ ∨ (IsNatInterval I ∧ FinsetLeMax A I)) ∧ I.card ≤ m ∧ r = ‖x - b.proj I x‖} :=
  (rfl)

theorem revIntervalError_bddBelow (A : Finset ℕ) (m : ℕ) (x : X) :
    BddBelow {r : ℝ | ∃ I : Finset ℕ,
      (I = ∅ ∨ (IsNatInterval I ∧ FinsetLeMax A I)) ∧ I.card ≤ m ∧ r = ‖x - b.proj I x‖} :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩

theorem revIntervalError_nonempty (A : Finset ℕ) (m : ℕ) (x : X) :
    {r : ℝ | ∃ I : Finset ℕ,
      (I = ∅ ∨ (IsNatInterval I ∧ FinsetLeMax A I)) ∧ I.card ≤ m ∧ r = ‖x - b.proj I x‖}.Nonempty :=
  ⟨‖x‖, ∅, Or.inl rfl, by simp, by simp⟩

theorem revIntervalError_nonneg (A : Finset ℕ) (m : ℕ) (x : X) :
    0 ≤ revIntervalError b A m x :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

theorem revIntervalError_le_of_admissible {A I : Finset ℕ} {m : ℕ} (x : X)
    (hadm : I = ∅ ∨ (IsNatInterval I ∧ FinsetLeMax A I)) (hcard : I.card ≤ m) :
    revIntervalError b A m x ≤ ‖x - b.proj I x‖ :=
  csInf_le (revIntervalError_bddBelow b A m x) ⟨I, hadm, hcard, rfl⟩

theorem revIntervalError_le_norm (A : Finset ℕ) (m : ℕ) (x : X) :
    revIntervalError b A m x ≤ ‖x‖ := by
  simpa only [b.proj_empty, sub_zero] using
    revIntervalError_le_of_admissible b x (Or.inl rfl) (Nat.zero_le m)

theorem le_revIntervalError_of_forall {A : Finset ℕ} {m : ℕ} {x : X} {c : ℝ}
    (hc : ∀ I : Finset ℕ, (I = ∅ ∨ (IsNatInterval I ∧ FinsetLeMax A I)) →
      I.card ≤ m → c ≤ ‖x - b.proj I x‖) :
    c ≤ revIntervalError b A m x :=
  le_csInf (revIntervalError_nonempty b A m x) fun _ ⟨I, hadm, hcard, hr⟩ ↦ hr ▸ hc I hadm hcard

/-- Forward interval approximation error `ˆσ^A_m(x)` from Section 1 of `arXiv:2208.13291v3`:
`inf {‖x - P_I x‖ : (I = ∅ ∨ (IsNatInterval I ∧ min I ≤ A)) ∧ |I| ≤ m}`. -/
noncomputable def fwdIntervalError (A : Finset ℕ) (m : ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ I : Finset ℕ,
    (I = ∅ ∨ (IsNatInterval I ∧ MinLeFinset I A)) ∧ I.card ≤ m ∧ r = ‖x - b.proj I x‖}

theorem fwdIntervalError_def (A : Finset ℕ) (m : ℕ) (x : X) :
    fwdIntervalError b A m x = sInf {r : ℝ | ∃ I : Finset ℕ,
      (I = ∅ ∨ (IsNatInterval I ∧ MinLeFinset I A)) ∧ I.card ≤ m ∧ r = ‖x - b.proj I x‖} :=
  (rfl)

theorem fwdIntervalError_bddBelow (A : Finset ℕ) (m : ℕ) (x : X) :
    BddBelow {r : ℝ | ∃ I : Finset ℕ,
      (I = ∅ ∨ (IsNatInterval I ∧ MinLeFinset I A)) ∧ I.card ≤ m ∧ r = ‖x - b.proj I x‖} :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩

theorem fwdIntervalError_nonempty (A : Finset ℕ) (m : ℕ) (x : X) :
    {r : ℝ | ∃ I : Finset ℕ,
      (I = ∅ ∨ (IsNatInterval I ∧ MinLeFinset I A)) ∧ I.card ≤ m ∧ r = ‖x - b.proj I x‖}.Nonempty :=
  ⟨‖x‖, ∅, Or.inl rfl, by simp, by simp⟩

theorem fwdIntervalError_nonneg (A : Finset ℕ) (m : ℕ) (x : X) :
    0 ≤ fwdIntervalError b A m x :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

theorem fwdIntervalError_le_of_admissible {A I : Finset ℕ} {m : ℕ} (x : X)
    (hadm : I = ∅ ∨ (IsNatInterval I ∧ MinLeFinset I A)) (hcard : I.card ≤ m) :
    fwdIntervalError b A m x ≤ ‖x - b.proj I x‖ :=
  csInf_le (fwdIntervalError_bddBelow b A m x) ⟨I, hadm, hcard, rfl⟩

theorem fwdIntervalError_le_norm (A : Finset ℕ) (m : ℕ) (x : X) :
    fwdIntervalError b A m x ≤ ‖x‖ := by
  simpa only [b.proj_empty, sub_zero] using
    fwdIntervalError_le_of_admissible b x (Or.inl rfl) (Nat.zero_le m)

theorem le_fwdIntervalError_of_forall {A : Finset ℕ} {m : ℕ} {x : X} {c : ℝ}
    (hc : ∀ I : Finset ℕ, (I = ∅ ∨ (IsNatInterval I ∧ MinLeFinset I A)) →
      I.card ≤ m → c ≤ ‖x - b.proj I x‖) :
    c ≤ fwdIntervalError b A m x :=
  le_csInf (fwdIntervalError_nonempty b A m x) fun _ ⟨I, hadm, hcard, hr⟩ ↦ hr ▸ hc I hadm hcard

end IntervalErrors

/-! ### Section 3: Enlarged RPG of type II, RPSLC, and enlarged reverse conservativeness -/

section EnlargedDefinitions

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : BiorthogonalBasis 𝕜 X)

/-- `b` is `C`-`(λ, RPGII)` (enlarged reverse partially greedy of type II with constant `C ≥ 1`):
`‖x - P_Λ x‖ ≤ C * ˇσ^Λ_m(x)` for all `x ∈ X`, `m ∈ ℕ`, and `Λ ∈ G(x, ⌈λ m⌉₊)`. -/
def IsEnlargedRPGIIWith (lam C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
    Λ.card = Nat.ceil (lam * m) → b.IsGreedySet x Λ →
      ‖x - b.proj Λ x‖ ≤ C * revIntervalError b Λ m x

theorem isEnlargedRPGIIWith_def (lam C : ℝ) :
    IsEnlargedRPGIIWith b lam C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
        Λ.card = Nat.ceil (lam * m) → b.IsGreedySet x Λ →
          ‖x - b.proj Λ x‖ ≤ C * revIntervalError b Λ m x := Iff.rfl

@[simp, grind =] theorem isEnlargedRPGIIWith_iff (lam C : ℝ) :
    IsEnlargedRPGIIWith b lam C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
        Λ.card = Nat.ceil (lam * m) → b.IsGreedySet x Λ →
          ‖x - b.proj Λ x‖ ≤ C * revIntervalError b Λ m x := Iff.rfl

/-- `b` is `(λ, RPGII)`. -/
def IsEnlargedRPGII (lam : ℝ) : Prop := ∃ C : ℝ, IsEnlargedRPGIIWith b lam C
theorem isEnlargedRPGII_def (lam : ℝ) :
    IsEnlargedRPGII b lam ↔ ∃ C : ℝ, IsEnlargedRPGIIWith b lam C := Iff.rfl
@[simp, grind =] theorem isEnlargedRPGII_iff (lam : ℝ) :
    IsEnlargedRPGII b lam ↔ ∃ C : ℝ, IsEnlargedRPGIIWith b lam C := Iff.rfl

/-- The optimal `(λ, RPGII)` constant `C_{λ, rp} = inf {C | IsEnlargedRPGIIWith b lam C}`. -/
noncomputable def enlargedRPGIIConst (lam : ℝ) : ℝ := sInf {C | IsEnlargedRPGIIWith b lam C}
theorem enlargedRPGIIConst_def (lam : ℝ) :
    enlargedRPGIIConst b lam = sInf {C | IsEnlargedRPGIIWith b lam C} := (rfl)

/-- A vector `x ∈ X` surrounds a finite set `A ⊂ ℕ` if `A = ∅` or
`supp(x) ∩ [min A, max A] = ∅`. -/
def Surrounds (x : X) (A : Finset ℕ) : Prop :=
  ∀ hA : A.Nonempty, ∀ n : ℕ, A.min' hA ≤ n → n ≤ A.max' hA → b.coord n x = 0

theorem surrounds_def (x : X) (A : Finset ℕ) :
    Surrounds b x A ↔
      ∀ hA : A.Nonempty, ∀ n : ℕ, A.min' hA ≤ n → n ≤ A.max' hA → b.coord n x = 0 := Iff.rfl

@[simp, grind =] theorem surrounds_iff (x : X) (A : Finset ℕ) :
    Surrounds b x A ↔
      ∀ hA : A.Nonempty, ∀ n : ℕ, A.min' hA ≤ n → n ≤ A.max' hA → b.coord n x = 0 := Iff.rfl

@[grind =] theorem surrounds_empty (x : X) : Surrounds b x ∅ :=
  fun hA ↦ by simp at hA

theorem Surrounds.disjoint_support {b : BiorthogonalBasis 𝕜 X} {x : X} {A : Finset ℕ}
    (h : Surrounds b x A) : Disjoint (A : Set ℕ) (b.support x) := by
  rw [b.disjoint_coe_support_iff]
  intro n hn
  have hA : A.Nonempty := ⟨n, hn⟩
  exact h hA n (Finset.min'_le A n hn) (Finset.le_max' A n hn)

/-- `b` is `C`-`(λ, RPSLC)` (reverse partial symmetry for largest coefficients,
Definition 3.2 of `arXiv:2208.13291v3`). -/
def IsRPSLCWith (lam C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (ε δ : ℕ → 𝕜) (A B : Finset ℕ),
    b.coordSupNorm x ≤ 1 → IsUnitSign ε → IsUnitSign δ →
    (lam - 1) * (natIntervalSpan A : ℝ) + (A.card : ℝ) ≤ (B.card : ℝ) →
    Disjoint (B : Set ℕ) (b.support x) → FinsetLt B A → Surrounds b x A →
    ‖x + b.indicatorSum ε A‖ ≤ C * ‖x + b.indicatorSum δ B‖

theorem isRPSLCWith_def (lam C : ℝ) :
    IsRPSLCWith b lam C ↔
      1 ≤ C ∧ ∀ (x : X) (ε δ : ℕ → 𝕜) (A B : Finset ℕ),
        b.coordSupNorm x ≤ 1 → IsUnitSign ε → IsUnitSign δ →
        (lam - 1) * (natIntervalSpan A : ℝ) + (A.card : ℝ) ≤ (B.card : ℝ) →
        Disjoint (B : Set ℕ) (b.support x) → FinsetLt B A → Surrounds b x A →
        ‖x + b.indicatorSum ε A‖ ≤ C * ‖x + b.indicatorSum δ B‖ := Iff.rfl

@[simp, grind =] theorem isRPSLCWith_iff (lam C : ℝ) :
    IsRPSLCWith b lam C ↔
      1 ≤ C ∧ ∀ (x : X) (ε δ : ℕ → 𝕜) (A B : Finset ℕ),
        b.coordSupNorm x ≤ 1 → IsUnitSign ε → IsUnitSign δ →
        (lam - 1) * (natIntervalSpan A : ℝ) + (A.card : ℝ) ≤ (B.card : ℝ) →
        Disjoint (B : Set ℕ) (b.support x) → FinsetLt B A → Surrounds b x A →
        ‖x + b.indicatorSum ε A‖ ≤ C * ‖x + b.indicatorSum δ B‖ := Iff.rfl

/-- `b` is `(λ, RPSLC)`. -/
def IsRPSLC (lam : ℝ) : Prop := ∃ C : ℝ, IsRPSLCWith b lam C
theorem isRPSLC_def (lam : ℝ) : IsRPSLC b lam ↔ ∃ C : ℝ, IsRPSLCWith b lam C := Iff.rfl
@[simp, grind =] theorem isRPSLC_iff (lam : ℝ) :
    IsRPSLC b lam ↔ ∃ C : ℝ, IsRPSLCWith b lam C := Iff.rfl

/-- The optimal `(λ, RPSLC)` constant `Δ_{λ, rpl} = inf {C | IsRPSLCWith b lam C}`. -/
noncomputable def rpslcConst (lam : ℝ) : ℝ := sInf {C | IsRPSLCWith b lam C}
theorem rpslcConst_def (lam : ℝ) : rpslcConst b lam = sInf {C | IsRPSLCWith b lam C} := (rfl)

/-- `b` is `C`-`(λ, reverse conservative of type II)` (Definition 3.7 of `arXiv:2208.13291v3`). -/
def IsEnlargedReverseConservativeWith (lam C : ℝ) : Prop :=
  0 < C ∧ ∀ (A B : Finset ℕ),
    (lam - 1) * (natIntervalSpan A : ℝ) + (A.card : ℝ) ≤ (B.card : ℝ) →
    FinsetLt B A → ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖

theorem isEnlargedReverseConservativeWith_def (lam C : ℝ) :
    IsEnlargedReverseConservativeWith b lam C ↔
      0 < C ∧ ∀ (A B : Finset ℕ),
        (lam - 1) * (natIntervalSpan A : ℝ) + (A.card : ℝ) ≤ (B.card : ℝ) →
        FinsetLt B A → ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖ := Iff.rfl

@[simp, grind =] theorem isEnlargedReverseConservativeWith_iff (lam C : ℝ) :
    IsEnlargedReverseConservativeWith b lam C ↔
      0 < C ∧ ∀ (A B : Finset ℕ),
        (lam - 1) * (natIntervalSpan A : ℝ) + (A.card : ℝ) ≤ (B.card : ℝ) →
        FinsetLt B A → ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖ := Iff.rfl

/-- `b` is `(λ, reverse conservative of type II)`. -/
def IsEnlargedReverseConservative (lam : ℝ) : Prop :=
  ∃ C : ℝ, IsEnlargedReverseConservativeWith b lam C
theorem isEnlargedReverseConservative_def (lam : ℝ) :
    IsEnlargedReverseConservative b lam ↔ ∃ C : ℝ, IsEnlargedReverseConservativeWith b lam C :=
  Iff.rfl
@[simp, grind =] theorem isEnlargedReverseConservative_iff (lam : ℝ) :
    IsEnlargedReverseConservative b lam ↔ ∃ C : ℝ, IsEnlargedReverseConservativeWith b lam C :=
  Iff.rfl

/-- The optimal `(λ, reverse conservative of type II)` constant `Δ_{λ, rc}`. -/
noncomputable def enlargedReverseConservativeConst (lam : ℝ) : ℝ :=
  sInf {C | IsEnlargedReverseConservativeWith b lam C}
theorem enlargedReverseConservativeConst_def (lam : ℝ) :
    enlargedReverseConservativeConst b lam =
      sInf {C | IsEnlargedReverseConservativeWith b lam C} := (rfl)

/-- Condition (3.2) from Theorem 3.11 of `arXiv:2208.13291v3`: adding a fresh basis
vector `e_k` (`k ∉ supp(x)`) to `x` with `‖x‖_∞ ≤ 1` does not decrease the norm. -/
def SatisfiesOneAddCondition : Prop :=
  ∀ (x : X) (k : ℕ), b.coordSupNorm x ≤ 1 → k ∉ b.support x → ‖x‖ ≤ ‖x + b k‖

theorem satisfiesOneAddCondition_def :
    SatisfiesOneAddCondition b ↔
      ∀ (x : X) (k : ℕ), b.coordSupNorm x ≤ 1 → k ∉ b.support x → ‖x‖ ≤ ‖x + b k‖ := Iff.rfl

@[simp, grind =] theorem satisfiesOneAddCondition_iff :
    SatisfiesOneAddCondition b ↔
      ∀ (x : X) (k : ℕ), b.coordSupNorm x ≤ 1 → k ∉ b.support x → ‖x‖ ≤ ‖x + b k‖ := Iff.rfl

/-- Condition (3.3) from Theorem 3.11 of `arXiv:2208.13291v3`: for `‖x‖_∞ ≤ 1`,
`|s| = |t| = 1`, and `j < k` outside `supp(x)`, `‖x + t e_k‖ ≤ ‖x + s e_j‖`. -/
def SatisfiesOneSwapCondition : Prop :=
  ∀ (x : X) (s t : 𝕜) (j k : ℕ),
    b.coordSupNorm x ≤ 1 → ‖s‖ = 1 → ‖t‖ = 1 → j < k →
    j ∉ b.support x → k ∉ b.support x → ‖x + t • b k‖ ≤ ‖x + s • b j‖

theorem satisfiesOneSwapCondition_def :
    SatisfiesOneSwapCondition b ↔
      ∀ (x : X) (s t : 𝕜) (j k : ℕ),
        b.coordSupNorm x ≤ 1 → ‖s‖ = 1 → ‖t‖ = 1 → j < k →
        j ∉ b.support x → k ∉ b.support x → ‖x + t • b k‖ ≤ ‖x + s • b j‖ := Iff.rfl

@[simp, grind =] theorem satisfiesOneSwapCondition_iff :
    SatisfiesOneSwapCondition b ↔
      ∀ (x : X) (s t : 𝕜) (j k : ℕ),
        b.coordSupNorm x ≤ 1 → ‖s‖ = 1 → ‖t‖ = 1 → j < k →
        j ∉ b.support x → k ∉ b.support x → ‖x + t • b k‖ ≤ ‖x + s • b j‖ := Iff.rfl

end EnlargedDefinitions

end Papers.arxiv_2208_13291
