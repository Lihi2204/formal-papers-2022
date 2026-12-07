module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "On Weighted Greedy-type
   Bases", arXiv:2205.06839 (v3), https://arxiv.org/abs/2205.06839. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GreedyBasis.AlmostGreedy
public import Papers.arxiv_2205_06839.Basic

/-!
# Classical Unweighted Greedy-Type Basis Predicates

Definitions of unweighted approximation errors (`sigmaError`, `projSigmaError`) and classical
unweighted basis properties (`IsQuasiGreedy`, `IsGreedy`, `IsAlmostGreedy`, `IsPartiallyGreedy`,
`IsUnconditional`, `IsLatticeUnconditionalWith`, `IsDemocratic`, `IsSuperDemocratic`,
`IsConservative`, `IsSuperConservative`) together with `toMarkushevich` equivalence bridges in
Lean with standard axioms.

## Main declarations

- Approximation errors & quasi-greediness: `sigmaError`, `projSigmaError`,
  `IsSuppressionQuasiGreedyWith`, `IsQuasiGreedy`, `quasiGreedyConst`,
  `isSuppressionQuasiGreedyWith_quasiGreedyConst`.
- Classical greedy-type properties: `IsGreedyWith`, `IsGreedy`, `IsAlmostGreedyWith`,
  `IsAlmostGreedy`, `IsPartiallyGreedyWith`, `IsPartiallyGreedy`,
  `isPartiallyGreedy_iff_strongPartiallyGreedy`.
- Unconditionality, democracy & conservativeness: `IsSuppressionUnconditionalWith`,
  `IsUnconditional`, `suppressionUnconditionalConst`,
  `isSuppressionUnconditionalWith_iff_finset`,
  `isSuppressionUnconditionalWith_suppressionUnconditionalConst`,
  `IsLatticeUnconditionalWith`, `exists_isLatticeUnconditionalWith_of_isUnconditional`,
  `IsDemocraticWith`, `IsDemocratic`, `IsSuperDemocraticWith`, `IsSuperDemocratic`,
  `IsConservativeWith`, `IsConservative`, `IsSuperConservativeWith`, `IsSuperConservative`.

## Source correspondence

Corresponds to `main.tex` (Sections 1, 2, 5):
- `\label{e1}` (lines 110–120): `quasiGreedyConst`, `IsSuppressionQuasiGreedyWith`,
  `IsGreedyWith`, `IsAlmostGreedyWith`.
- Def 2.1, Remark 2.7 (lines 201–207, 287–289): `IsSuppressionUnconditionalWith`,
  `IsLatticeUnconditionalWith`, `IsDemocraticWith`, `IsSuperDemocraticWith`.
- Section 5 (lines 566–632): `IsPartiallyGreedyWith`, `IsConservativeWith`,
  `IsSuperConservativeWith`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Papers.arxiv_2205_06839

/-! ### Classical unweighted basis properties and `toMarkushevich` bridges -/

section UnweightedProperties

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Best `m`-term approximation error `σ_m(x)`. -/
def sigmaError (b : SchauderBasis 𝕜 X) (m : ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ (A : Finset ℕ) (c : ℕ → 𝕜), A.card = m ∧ r = ‖x - ∑ n ∈ A, c n • b n‖}

theorem sigmaError_def (b : SchauderBasis 𝕜 X) (m : ℕ) (x : X) :
    sigmaError b m x =
      sInf {r : ℝ | ∃ (A : Finset ℕ) (c : ℕ → 𝕜), A.card = m ∧ r = ‖x - ∑ n ∈ A, c n • b n‖} := by
  rfl

/-- Best `m`-term projection approximation error `σ̃_m(x)`. -/
def projSigmaError (b : SchauderBasis 𝕜 X) (m : ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ r = ‖x - finsetProj b A x‖}

theorem projSigmaError_def (b : SchauderBasis 𝕜 X) (m : ℕ) (x : X) :
    projSigmaError b m x =
      sInf {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ r = ‖x - finsetProj b A x‖} := by
  rfl

@[simp, grind =]
theorem sigmaError_toMarkushevich (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (m : ℕ) (x : X) :
    (toMarkushevich b hb).sigmaError m x = sigmaError b m x := by
  simp [GreedyBasis.MarkushevichBasis.sigmaError_def, sigmaError_def]

@[simp, grind =]
theorem projSigmaError_toMarkushevich (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (m : ℕ) (x : X) :
    (toMarkushevich b hb).projSigmaError m x = projSigmaError b m x := by
  simp [GreedyBasis.MarkushevichBasis.projSigmaError_def, projSigmaError_def]

/-- A Schauder basis is `C`-suppression quasi-greedy (`1 ≤ C`) if `‖x - P_A(x)‖ ≤ C * ‖x‖`
for every `x` and every greedy set `A` of `x`. -/
def IsSuppressionQuasiGreedyWith (b : SchauderBasis 𝕜 X) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A → ‖x - finsetProj b A x‖ ≤ C * ‖x‖

theorem isSuppressionQuasiGreedyWith_def (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsSuppressionQuasiGreedyWith b C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * ‖x‖ := Iff.rfl

@[simp, grind =]
theorem isSuppressionQuasiGreedyWith_iff (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsSuppressionQuasiGreedyWith b C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * ‖x‖ := Iff.rfl

/-- A Schauder basis is quasi-greedy if it is `C`-suppression quasi-greedy for some `C`. -/
def IsQuasiGreedy (b : SchauderBasis 𝕜 X) : Prop :=
  ∃ C : ℝ, IsSuppressionQuasiGreedyWith b C

@[simp, grind =]
theorem isQuasiGreedy_iff (b : SchauderBasis 𝕜 X) :
    IsQuasiGreedy b ↔ ∃ C : ℝ, IsSuppressionQuasiGreedyWith b C := Iff.rfl

/-- Least suppression quasi-greedy constant `C_ℓ`. -/
def quasiGreedyConst (b : SchauderBasis 𝕜 X) : ℝ :=
  sInf {C : ℝ | IsSuppressionQuasiGreedyWith b C}

theorem quasiGreedyConst_def (b : SchauderBasis 𝕜 X) :
    quasiGreedyConst b = sInf {C : ℝ | IsSuppressionQuasiGreedyWith b C} := (rfl)

theorem isSuppressionQuasiGreedyWith_quasiGreedyConst {b : SchauderBasis 𝕜 X}
    (h : IsQuasiGreedy b) : IsSuppressionQuasiGreedyWith b (quasiGreedyConst b) := by
  refine ⟨le_csInf h fun _ hC ↦ hC.1, fun x m A hA ↦ ?_⟩
  by_cases hx : ‖x‖ = 0
  · obtain ⟨C₀, hC₀⟩ := h
    have h0 := hC₀.2 x m A hA
    rw [hx, mul_zero] at h0 ⊢
    exact h0
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    rw [← div_le_iff₀ hxpos]
    exact le_csInf h fun C hC ↦ (div_le_iff₀ hxpos).mpr (hC.2 x m A hA)

theorem isQuasiGreedyWith_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (C : ℝ) :
    (toMarkushevich b hb).IsQuasiGreedyWith C ↔ IsSuppressionQuasiGreedyWith b C := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  refine ⟨fun h ↦ ⟨h.one_le hX, fun x m A hA ↦ ?_⟩, fun h ↦ ?_⟩
  · have hA' := (isGreedySet_iff b x m A).mp hA
    have hAg : (toMarkushevich b hb).IsGreedySet x A :=
      ((toMarkushevich b hb).isGreedySet_iff x A).mpr
        (by simpa [toMarkushevich_coord] using hA'.2)
    simpa only [finsetProj_toMarkushevich] using h.norm_sub_proj_le hX x hAg
  · refine ((toMarkushevich b hb).isQuasiGreedyWith_iff C).mpr
      ⟨zero_lt_one.trans_le h.1, fun m x ↦ ?_⟩
    obtain ⟨A₀, hA₀c, hA₀g⟩ := (toMarkushevich b hb).exists_isGreedySet_card hX m x
    rw [GreedyBasis.MarkushevichBasis.gammaError_def]
    exact csSup_le ⟨‖x - (toMarkushevich b hb).proj A₀ x‖, A₀, hA₀c, hA₀g, rfl⟩
      fun _ ⟨A, hAc, hAg, hr⟩ ↦ by
        rw [hr, finsetProj_toMarkushevich]
        have hAg' := ((toMarkushevich b hb).isGreedySet_iff x A).mp hAg
        rw [toMarkushevich_coord] at hAg'
        exact h.2 x m A ((isGreedySet_iff b x m A).mpr ⟨hAc, hAg'⟩)

theorem isQuasiGreedy_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).IsQuasiGreedy ↔ IsQuasiGreedy b := by
  simp only [GreedyBasis.MarkushevichBasis.isQuasiGreedy_iff, isQuasiGreedy_iff,
    isQuasiGreedyWith_toMarkushevich_iff]

/-- A Schauder basis is `C`-greedy (`1 ≤ C`) if `‖x - P_A(x)‖ ≤ C * σ_m(x)` for all greedy
sets `A` of order `m` of `x`. -/
def IsGreedyWith (b : SchauderBasis 𝕜 X) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
    ‖x - finsetProj b A x‖ ≤ C * sigmaError b m x

theorem isGreedyWith_def (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsGreedyWith b C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * sigmaError b m x := Iff.rfl

@[simp, grind =]
theorem isGreedyWith_iff (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsGreedyWith b C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * sigmaError b m x := Iff.rfl

/-- A Schauder basis is greedy if it is `C`-greedy for some `C`. -/
def IsGreedy (b : SchauderBasis 𝕜 X) : Prop := ∃ C : ℝ, IsGreedyWith b C

@[simp, grind =]
theorem isGreedy_iff (b : SchauderBasis 𝕜 X) : IsGreedy b ↔ ∃ C : ℝ, IsGreedyWith b C := Iff.rfl

private lemma gammaError_toMarkushevich_le (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (m : ℕ) (x : X) {rhs : ℝ}
    (hbound : ∀ A : Finset ℕ, IsGreedySet b x m A → ‖x - finsetProj b A x‖ ≤ rhs) :
    (toMarkushevich b hb).gammaError m x ≤ rhs := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  obtain ⟨A₀, hA₀c, hA₀g⟩ := (toMarkushevich b hb).exists_isGreedySet_card hX m x
  rw [GreedyBasis.MarkushevichBasis.gammaError_def]
  exact csSup_le ⟨_, A₀, hA₀c, hA₀g, rfl⟩ fun _ ⟨A, hAc, hAg, hr⟩ ↦ by
    rw [hr, finsetProj_toMarkushevich]
    have hAg' := ((toMarkushevich b hb).isGreedySet_iff x A).mp hAg
    rw [toMarkushevich_coord] at hAg'
    exact hbound A ((isGreedySet_iff b x m A).mpr ⟨hAc, hAg'⟩)

theorem isGreedyWith_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (C : ℝ) :
    (toMarkushevich b hb).IsGreedyWith C ↔ IsGreedyWith b C := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  refine ⟨fun h ↦ ⟨(h.isQuasiGreedyWith hX).one_le hX, fun x m A hA ↦ ?_⟩, fun h ↦ ?_⟩
  · have hA' := (isGreedySet_iff b x m A).mp hA
    have hAg : (toMarkushevich b hb).IsGreedySet x A :=
      ((toMarkushevich b hb).isGreedySet_iff x A).mpr (by simpa [toMarkushevich_coord] using hA'.2)
    have hle := (((toMarkushevich b hb).isGreedyWith_iff C).mp h).2 m x
    rw [GreedyBasis.MarkushevichBasis.gammaError_def, sigmaError_toMarkushevich] at hle
    rw [← finsetProj_toMarkushevich b hb A x]
    exact (le_csSup ((toMarkushevich b hb).bddAbove_gammaError_set hX m x)
      ⟨A, hA'.1, hAg, rfl⟩).trans hle
  · refine ((toMarkushevich b hb).isGreedyWith_iff C).mpr ⟨zero_lt_one.trans_le h.1, fun m x ↦ ?_⟩
    rw [sigmaError_toMarkushevich]
    exact gammaError_toMarkushevich_le b hb m x (h.2 x m)

theorem isGreedy_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).IsGreedy ↔ IsGreedy b := by
  simp only [GreedyBasis.MarkushevichBasis.isGreedy_iff, isGreedy_iff,
    isGreedyWith_toMarkushevich_iff]

/-- A Schauder basis is `C`-almost greedy (`1 ≤ C`) if `‖x - P_A(x)‖ ≤ C * σ̃_m(x)` for all
greedy sets `A` of order `m` of `x`. -/
def IsAlmostGreedyWith (b : SchauderBasis 𝕜 X) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
    ‖x - finsetProj b A x‖ ≤ C * projSigmaError b m x

theorem isAlmostGreedyWith_def (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsAlmostGreedyWith b C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * projSigmaError b m x := Iff.rfl

@[simp, grind =]
theorem isAlmostGreedyWith_iff (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsAlmostGreedyWith b C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * projSigmaError b m x := Iff.rfl

/-- A Schauder basis is almost greedy if it is `C`-almost greedy for some `C`. -/
def IsAlmostGreedy (b : SchauderBasis 𝕜 X) : Prop := ∃ C : ℝ, IsAlmostGreedyWith b C

@[simp, grind =]
theorem isAlmostGreedy_iff (b : SchauderBasis 𝕜 X) :
    IsAlmostGreedy b ↔ ∃ C : ℝ, IsAlmostGreedyWith b C := Iff.rfl

theorem isAlmostGreedyWith_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (C : ℝ) :
    (toMarkushevich b hb).IsAlmostGreedyWith C ↔ IsAlmostGreedyWith b C := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  refine ⟨fun h ↦ ⟨h.one_le, fun x m A hA ↦ ?_⟩, fun h ↦ ?_⟩
  · have hA' := (isGreedySet_iff b x m A).mp hA
    have hAg : (toMarkushevich b hb).IsGreedySet x A :=
      ((toMarkushevich b hb).isGreedySet_iff x A).mpr (by simpa [toMarkushevich_coord] using hA'.2)
    have hle := (((toMarkushevich b hb).isAlmostGreedyWith_iff C).mp h).2 m x
    rw [GreedyBasis.MarkushevichBasis.gammaError_def, projSigmaError_toMarkushevich] at hle
    rw [← finsetProj_toMarkushevich b hb A x]
    exact (le_csSup ((toMarkushevich b hb).bddAbove_gammaError_set hX m x)
      ⟨A, hA'.1, hAg, rfl⟩).trans hle
  · refine ((toMarkushevich b hb).isAlmostGreedyWith_iff C).mpr
      ⟨zero_lt_one.trans_le h.1, fun m x ↦ ?_⟩
    rw [projSigmaError_toMarkushevich]
    exact gammaError_toMarkushevich_le b hb m x (h.2 x m)

theorem isAlmostGreedy_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).IsAlmostGreedy ↔ IsAlmostGreedy b := by
  simp only [GreedyBasis.MarkushevichBasis.isAlmostGreedy_iff, isAlmostGreedy_iff,
    isAlmostGreedyWith_toMarkushevich_iff]

/-- A Schauder basis is `C`-partially greedy (`1 ≤ C`) if `‖x - P_A(x)‖ ≤ C * ‖x - S_m(x)‖`
for every `x` and greedy set `A` of order `m` of `x`. -/
def IsPartiallyGreedyWith (b : SchauderBasis 𝕜 X) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
    ‖x - finsetProj b A x‖ ≤ C * ‖x - b.proj m x‖

theorem isPartiallyGreedyWith_def (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsPartiallyGreedyWith b C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * ‖x - b.proj m x‖ := Iff.rfl

@[simp, grind =]
theorem isPartiallyGreedyWith_iff (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsPartiallyGreedyWith b C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * ‖x - b.proj m x‖ := Iff.rfl

/-- A Schauder basis is partially greedy if it is `C`-partially greedy for some `C`. -/
def IsPartiallyGreedy (b : SchauderBasis 𝕜 X) : Prop := ∃ C : ℝ, IsPartiallyGreedyWith b C

@[simp, grind =]
theorem isPartiallyGreedy_iff (b : SchauderBasis 𝕜 X) :
    IsPartiallyGreedy b ↔ ∃ C : ℝ, IsPartiallyGreedyWith b C := Iff.rfl

theorem isPartiallyGreedyWith_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (C : ℝ) :
    (toMarkushevich b hb).IsPartiallyGreedyWith C ↔ IsPartiallyGreedyWith b C := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  refine ⟨fun h ↦ ⟨?_, fun x m A hA ↦ ?_⟩, fun h ↦ ?_⟩
  · have hle := (((toMarkushevich b hb).isPartiallyGreedyWith_iff C).mp h).2 0 (b 0)
    have h0g : (toMarkushevich b hb).IsGreedySet (b 0) ∅ :=
      (toMarkushevich b hb).isGreedySet_empty (b 0)
    have hgam : ‖b 0‖ ≤ (toMarkushevich b hb).gammaError 0 (b 0) := by
      rw [GreedyBasis.MarkushevichBasis.gammaError_def]
      exact le_csSup ((toMarkushevich b hb).bddAbove_gammaError_set hX 0 (b 0))
        ⟨∅, Finset.card_empty, h0g, by simp⟩
    have hbet : (toMarkushevich b hb).betaError 0 (b 0) = ‖b 0‖ := by
      simp [GreedyBasis.MarkushevichBasis.betaError_def]
    have hpos : 0 < ‖b 0‖ := b.norm_pos 0
    nlinarith
  · have hA' := (isGreedySet_iff b x m A).mp hA
    have hAg : (toMarkushevich b hb).IsGreedySet x A :=
      ((toMarkushevich b hb).isGreedySet_iff x A).mpr (by simpa [toMarkushevich_coord] using hA'.2)
    have hle := (((toMarkushevich b hb).isPartiallyGreedyWith_iff C).mp h).2 m x
    rw [GreedyBasis.MarkushevichBasis.gammaError_def,
      GreedyBasis.MarkushevichBasis.betaError_def, partialSum_toMarkushevich] at hle
    rw [← finsetProj_toMarkushevich b hb A x]
    exact (le_csSup ((toMarkushevich b hb).bddAbove_gammaError_set hX m x)
      ⟨A, hA'.1, hAg, rfl⟩).trans hle
  · refine ((toMarkushevich b hb).isPartiallyGreedyWith_iff C).mpr
      ⟨zero_lt_one.trans_le h.1, fun m x ↦ ?_⟩
    rw [GreedyBasis.MarkushevichBasis.betaError_def, partialSum_toMarkushevich]
    exact gammaError_toMarkushevich_le b hb m x (h.2 x m)

theorem isPartiallyGreedy_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).IsPartiallyGreedy ↔ IsPartiallyGreedy b := by
  simp only [GreedyBasis.MarkushevichBasis.isPartiallyGreedy_iff, isPartiallyGreedy_iff,
    isPartiallyGreedyWith_toMarkushevich_iff]

/-- Equivalence of partial greediness with `inf_{k ≤ m} ‖x - b.proj k x‖` for a semi-normalized
Schauder basis of a Banach space. -/
theorem isPartiallyGreedy_iff_strongPartiallyGreedy (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    IsPartiallyGreedy b ↔
      ∃ C ≥ (1 : ℝ), ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * (toMarkushevich b hb).partialSigmaError m x := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hS : (toMarkushevich b hb).IsSchauder :=
    (toMarkushevich b hb).isSchauder_iff.mpr ⟨_, isSchauderWith_toMarkushevich b hb⟩
  rw [← isPartiallyGreedy_toMarkushevich_iff b hb,
    ← hS.isStrongPartiallyGreedy_iff_isPartiallyGreedy,
    (toMarkushevich b hb).isStrongPartiallyGreedy_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, hC.one_le, fun x m A hA ↦ ?_⟩
    have hA' := (isGreedySet_iff b x m A).mp hA
    have hAg : (toMarkushevich b hb).IsGreedySet x A :=
      ((toMarkushevich b hb).isGreedySet_iff x A).mpr (by simpa [toMarkushevich_coord] using hA'.2)
    have hle := (((toMarkushevich b hb).isStrongPartiallyGreedyWith_iff C).mp hC).2 m x
    rw [GreedyBasis.MarkushevichBasis.gammaError_def] at hle
    rw [← finsetProj_toMarkushevich b hb A x]
    exact (le_csSup ((toMarkushevich b hb).bddAbove_gammaError_set hX m x)
      ⟨A, hA'.1, hAg, rfl⟩).trans hle
  · rintro ⟨C, hC1, hC⟩
    refine ⟨C, ((toMarkushevich b hb).isStrongPartiallyGreedyWith_iff C).mpr
      ⟨zero_lt_one.trans_le hC1, fun m x ↦ ?_⟩⟩
    exact gammaError_toMarkushevich_le b hb m x (hC x m)

/-- A Schauder basis is `C`-suppression unconditional (`1 ≤ C`) if for every `A : Set ℕ` and
`x : X`, the restricted series `∑ n ∈ A, b.coord n x • b n` converges unconditionally to some
`y` with `‖y‖ ≤ C * ‖x‖`. -/
def IsSuppressionUnconditionalWith (b : SchauderBasis 𝕜 X) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (A : Set ℕ) (x : X), ∃ y : X,
    HasSum (fun n : ℕ ↦ @ite X (n ∈ A) (Classical.propDecidable _) (b.coord n x • b n) 0) y ∧
      ‖y‖ ≤ C * ‖x‖

theorem isSuppressionUnconditionalWith_def (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsSuppressionUnconditionalWith b C ↔
      1 ≤ C ∧ ∀ (A : Set ℕ) (x : X), ∃ y : X,
        HasSum (fun n : ℕ ↦ @ite X (n ∈ A) (Classical.propDecidable _) (b.coord n x • b n) 0) y ∧
          ‖y‖ ≤ C * ‖x‖ :=
  Iff.rfl

@[simp, grind =]
theorem isSuppressionUnconditionalWith_iff (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsSuppressionUnconditionalWith b C ↔
      1 ≤ C ∧ ∀ (A : Set ℕ) (x : X), ∃ y : X,
        HasSum (fun n : ℕ ↦ @ite X (n ∈ A) (Classical.propDecidable _) (b.coord n x • b n) 0) y ∧
          ‖y‖ ≤ C * ‖x‖ :=
  Iff.rfl

/-- A Schauder basis is unconditional if it is `C`-suppression unconditional for some `C`. -/
def IsUnconditional (b : SchauderBasis 𝕜 X) : Prop :=
  ∃ C : ℝ, IsSuppressionUnconditionalWith b C

@[simp, grind =]
theorem isUnconditional_iff (b : SchauderBasis 𝕜 X) :
    IsUnconditional b ↔ ∃ C : ℝ, IsSuppressionUnconditionalWith b C := Iff.rfl

/-- Least suppression unconditionality constant `K_s`. -/
def suppressionUnconditionalConst (b : SchauderBasis 𝕜 X) : ℝ :=
  sInf {C : ℝ | IsSuppressionUnconditionalWith b C}

theorem suppressionUnconditionalConst_def (b : SchauderBasis 𝕜 X) :
    suppressionUnconditionalConst b = sInf {C : ℝ | IsSuppressionUnconditionalWith b C} := (rfl)

/-- Exact constant-preserving equivalence between `IsSuppressionUnconditionalWith b C` (over all
`A : Set ℕ`) and uniform boundedness of finite projections `‖finsetProj b F x‖ ≤ C * ‖x‖`
in a Banach space. -/
theorem isSuppressionUnconditionalWith_iff_finset (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (C : ℝ) :
    IsSuppressionUnconditionalWith b C ↔
      1 ≤ C ∧ ∀ (F : Finset ℕ) (x : X), ‖finsetProj b F x‖ ≤ C * ‖x‖ := by
  constructor
  · rintro ⟨hC1, hC⟩
    refine ⟨hC1, fun F x ↦ ?_⟩
    obtain ⟨y, hy_sum, hy_norm⟩ := hC (F : Set ℕ) x
    have hfin' : HasSum
        (fun n : ℕ ↦ @ite X (n ∈ (F : Set ℕ)) (Classical.propDecidable _) (b.coord n x • b n) 0)
        (finsetProj b F x) := by
      rw [finsetProj_apply]
      have heq : ∑ n ∈ F, @ite X (n ∈ (F : Set ℕ)) (Classical.propDecidable _)
          (b.coord n x • b n) 0 = ∑ n ∈ F, b.coord n x • b n :=
        Finset.sum_congr rfl fun n hn ↦ by simp [hn]
      rw [← heq]
      exact hasSum_sum_of_ne_finset_zero
        (f := fun n : ℕ ↦
          @ite X (n ∈ (F : Set ℕ)) (Classical.propDecidable _) (b.coord n x • b n) 0)
        fun n hn ↦ by simp [hn]
    rw [hy_sum.unique hfin'] at hy_norm
    exact hy_norm
  · rintro ⟨hC1, hC⟩
    refine ⟨hC1, fun A x ↦ ?_⟩
    classical
    have hvan : ∀ ε > 0, ∃ s : Finset ℕ, ∀ t : Finset ℕ, Disjoint t s →
        ‖∑ n ∈ t, if n ∈ A then b.coord n x • b n else 0‖ < ε := by
      intro ε hε
      have hCpos : 0 < C := zero_lt_one.trans_le hC1
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (b.tendsto_proj x) (ε / C) (div_pos hε hCpos)
      refine ⟨Finset.range N, fun t ht ↦ ?_⟩
      let tA : Finset ℕ := t.filter (fun n ↦ n ∈ A)
      have hdisj : Disjoint tA (Finset.range N) := ht.mono_left (Finset.filter_subset _ _)
      have hN_le : ∀ n ∈ tA, N ≤ n := fun n hn ↦ by
        by_contra hlt
        exact Finset.disjoint_left.mp hdisj hn (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
      have hproj_tA : finsetProj b tA (x - b.proj N x) =
          ∑ n ∈ t, if n ∈ A then b.coord n x • b n else 0 := by
        rw [finsetProj_apply, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hcoord : b.coord n (b.proj N x) = 0 := by
          rw [SchauderBasis.proj_apply, map_sum]
          exact Finset.sum_eq_zero fun i hi ↦ by
            rw [map_smul, show b.coord n (b i) = 0 by
              simp [b.ortho, (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) (hN_le n hn)).ne'],
              smul_zero]
        rw [map_sub, hcoord, sub_zero]
      rw [← hproj_tA]
      calc ‖finsetProj b tA (x - b.proj N x)‖ ≤ C * ‖x - b.proj N x‖ := hC tA _
        _ = C * dist (b.proj N x) x := by rw [dist_comm, dist_eq_norm]
        _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN N le_rfl) hCpos
        _ = ε := mul_div_cancel₀ ε hCpos.ne'
    have hsum : Summable (fun n : ℕ ↦ if n ∈ A then b.coord n x • b n else 0) :=
      summable_iff_vanishing_norm.mpr hvan
    refine ⟨∑' n : ℕ, (if n ∈ A then b.coord n x • b n else 0), hsum.hasSum, ?_⟩
    refine le_of_tendsto hsum.hasSum.norm (eventually_atTop.mpr ⟨∅, fun F _ ↦ ?_⟩)
    let FA : Finset ℕ := F.filter (fun n ↦ n ∈ A)
    have hsumF : ∑ n ∈ F, (if n ∈ A then b.coord n x • b n else 0) = finsetProj b FA x := by
      rw [← Finset.sum_filter, finsetProj_apply]
    rw [hsumF]
    exact hC FA x

theorem isSuppressionUnconditionalWith_suppressionUnconditionalConst {b : SchauderBasis 𝕜 X}
    [CompleteSpace X] (h : IsUnconditional b) :
    IsSuppressionUnconditionalWith b (suppressionUnconditionalConst b) := by
  rw [isSuppressionUnconditionalWith_iff_finset]
  refine ⟨le_csInf h fun _ hC ↦ hC.1, fun F x ↦ ?_⟩
  by_cases hx : ‖x‖ = 0
  · obtain ⟨C₀, hC₀⟩ := h
    have h0 := ((isSuppressionUnconditionalWith_iff_finset b C₀).mp hC₀).2 F x
    rw [hx, mul_zero] at h0 ⊢
    exact h0
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    rw [← div_le_iff₀ hxpos]
    exact le_csInf h fun C hC ↦
      (div_le_iff₀ hxpos).mpr (((isSuppressionUnconditionalWith_iff_finset b C).mp hC).2 F x)

theorem isUnconditionalWith_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (C : ℝ) :
    (toMarkushevich b hb).IsUnconditionalWith C ↔ IsSuppressionUnconditionalWith b C := by
  rw [isSuppressionUnconditionalWith_iff_finset, (toMarkushevich b hb).isUnconditionalWith_iff C]
  refine ⟨fun ⟨hC0, hC⟩ ↦ ⟨?_, fun F x ↦ by simpa [finsetProj_toMarkushevich] using hC F x⟩,
    fun ⟨hC1, hC⟩ ↦ ⟨zero_lt_one.trans_le hC1, fun F x ↦ by
      simpa [finsetProj_toMarkushevich] using hC F x⟩⟩
  have h1 := ((toMarkushevich b hb).isUnconditionalWith_iff C).mpr ⟨hC0, hC⟩
  exact h1.isSchauderWith.one_le

theorem isUnconditional_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).IsUnconditional ↔ IsUnconditional b := by
  simp only [GreedyBasis.MarkushevichBasis.isUnconditional_iff, isUnconditional_iff,
    isUnconditionalWith_toMarkushevich_iff]

/-- `K_u`-lattice unconditionality (`1 ≤ K_u`):
`‖∑ n < N, a n • b n‖ ≤ K_u * ‖∑ n < N, d n • b n‖` whenever `‖a n‖ ≤ ‖d n‖` for `n < N`. -/
def IsLatticeUnconditionalWith (b : SchauderBasis 𝕜 X) (K_u : ℝ) : Prop :=
  1 ≤ K_u ∧ ∀ (N : ℕ) (a d : ℕ → 𝕜), (∀ n < N, ‖a n‖ ≤ ‖d n‖) →
    ‖∑ n ∈ Finset.range N, a n • b n‖ ≤ K_u * ‖∑ n ∈ Finset.range N, d n • b n‖

theorem isLatticeUnconditionalWith_def (b : SchauderBasis 𝕜 X) (K_u : ℝ) :
    IsLatticeUnconditionalWith b K_u ↔
      1 ≤ K_u ∧ ∀ (N : ℕ) (a d : ℕ → 𝕜), (∀ n < N, ‖a n‖ ≤ ‖d n‖) →
        ‖∑ n ∈ Finset.range N, a n • b n‖ ≤ K_u * ‖∑ n ∈ Finset.range N, d n • b n‖ :=
  Iff.rfl

@[simp, grind =]
theorem isLatticeUnconditionalWith_iff (b : SchauderBasis 𝕜 X) (K_u : ℝ) :
    IsLatticeUnconditionalWith b K_u ↔
      1 ≤ K_u ∧ ∀ (N : ℕ) (a d : ℕ → 𝕜), (∀ n < N, ‖a n‖ ≤ ‖d n‖) →
        ‖∑ n ∈ Finset.range N, a n • b n‖ ≤ K_u * ‖∑ n ∈ Finset.range N, d n • b n‖ :=
  Iff.rfl

/-- Every unconditional semi-normalized Schauder basis of a Banach space admits a lattice
unconditionality constant `K_u ≥ 1`. -/
theorem exists_isLatticeUnconditionalWith_of_isUnconditional {b : SchauderBasis 𝕜 X}
    [CompleteSpace X] (hb : b.IsSeminormalized) (hu : IsUnconditional b) :
    ∃ K_u : ℝ, IsLatticeUnconditionalWith b K_u := by
  obtain ⟨K_s, hKs⟩ := hu
  have hKs' : (toMarkushevich b hb).IsUnconditionalWith K_s :=
    (isUnconditionalWith_toMarkushevich_iff b hb K_s).mpr hKs
  have hKu :=
    ((toMarkushevich b hb).isLatticeUnconditionalWith_iff (4 * K_s)).mp
      hKs'.isLatticeUnconditionalWith_four_mul
  refine ⟨4 * K_s, one_le_mul_of_one_le_of_one_le (by norm_num) hKs.1, fun N a d hle ↦ ?_⟩
  simpa only [coe_toMarkushevich] using hKu.2 N a d hle

/-- `b` is `C`-democratic (`1 ≤ C`): `‖1_A‖ ≤ C * ‖1_B‖` whenever `A.card ≤ B.card`. -/
def IsDemocraticWith (b : SchauderBasis 𝕜 X) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ A B : Finset ℕ, A.card ≤ B.card → ‖indicatorVec b A‖ ≤ C * ‖indicatorVec b B‖

@[simp, grind =]
theorem isDemocraticWith_iff (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsDemocraticWith b C ↔
      1 ≤ C ∧ ∀ A B : Finset ℕ, A.card ≤ B.card → ‖indicatorVec b A‖ ≤ C * ‖indicatorVec b B‖ :=
  Iff.rfl

/-- `b` is democratic if it is `C`-democratic for some `C`. -/
def IsDemocratic (b : SchauderBasis 𝕜 X) : Prop := ∃ C : ℝ, IsDemocraticWith b C

@[simp, grind =]
theorem isDemocratic_iff (b : SchauderBasis 𝕜 X) : IsDemocratic b ↔ ∃ C : ℝ, IsDemocraticWith b C :=
  Iff.rfl

/-- `b` is `C`-super-democratic (`1 ≤ C`): `‖1_{ε A}‖ ≤ C * ‖1_{δ B}‖` whenever `A.card ≤ B.card`
and `ε, δ` are sign sequences. -/
def IsSuperDemocraticWith (b : SchauderBasis 𝕜 X) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card ≤ B.card →
    IsSignSeq ε → IsSignSeq δ → ‖signedIndicatorVec b ε A‖ ≤ C * ‖signedIndicatorVec b δ B‖

@[simp, grind =]
theorem isSuperDemocraticWith_iff (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsSuperDemocraticWith b C ↔
      1 ≤ C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card ≤ B.card →
        IsSignSeq ε → IsSignSeq δ → ‖signedIndicatorVec b ε A‖ ≤ C * ‖signedIndicatorVec b δ B‖ :=
  Iff.rfl

/-- `b` is super-democratic if it is `C`-super-democratic for some `C`. -/
def IsSuperDemocratic (b : SchauderBasis 𝕜 X) : Prop := ∃ C : ℝ, IsSuperDemocraticWith b C

@[simp, grind =]
theorem isSuperDemocratic_iff (b : SchauderBasis 𝕜 X) :
    IsSuperDemocratic b ↔ ∃ C : ℝ, IsSuperDemocraticWith b C := Iff.rfl

/-- `b` is `C`-conservative (`1 ≤ C`): `‖1_A‖ ≤ C * ‖1_B‖` whenever `A.card ≤ B.card` and
`A < B`. -/
def IsConservativeWith (b : SchauderBasis 𝕜 X) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ A B : Finset ℕ, A.card ≤ B.card → GreedyBasis.FinsetLt A B →
    ‖indicatorVec b A‖ ≤ C * ‖indicatorVec b B‖

@[simp, grind =]
theorem isConservativeWith_iff (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsConservativeWith b C ↔
      1 ≤ C ∧ ∀ A B : Finset ℕ, A.card ≤ B.card → GreedyBasis.FinsetLt A B →
        ‖indicatorVec b A‖ ≤ C * ‖indicatorVec b B‖ := Iff.rfl

/-- `b` is conservative if it is `C`-conservative for some `C`. -/
def IsConservative (b : SchauderBasis 𝕜 X) : Prop := ∃ C : ℝ, IsConservativeWith b C

@[simp, grind =]
theorem isConservative_iff (b : SchauderBasis 𝕜 X) :
    IsConservative b ↔ ∃ C : ℝ, IsConservativeWith b C := Iff.rfl

/-- `b` is `C`-super-conservative (`1 ≤ C`): `‖1_{ε A}‖ ≤ C * ‖1_{δ B}‖` whenever
`A.card ≤ B.card`, `A < B`, and `ε, δ` are sign sequences. -/
def IsSuperConservativeWith (b : SchauderBasis 𝕜 X) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card ≤ B.card → GreedyBasis.FinsetLt A B →
    IsSignSeq ε → IsSignSeq δ → ‖signedIndicatorVec b ε A‖ ≤ C * ‖signedIndicatorVec b δ B‖

@[simp, grind =]
theorem isSuperConservativeWith_iff (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsSuperConservativeWith b C ↔
      1 ≤ C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card ≤ B.card → GreedyBasis.FinsetLt A B →
        IsSignSeq ε → IsSignSeq δ → ‖signedIndicatorVec b ε A‖ ≤ C * ‖signedIndicatorVec b δ B‖ :=
  Iff.rfl

/-- `b` is super-conservative if it is `C`-super-conservative for some `C`. -/
def IsSuperConservative (b : SchauderBasis 𝕜 X) : Prop := ∃ C : ℝ, IsSuperConservativeWith b C

@[simp, grind =]
theorem isSuperConservative_iff (b : SchauderBasis 𝕜 X) :
    IsSuperConservative b ↔ ∃ C : ℝ, IsSuperConservativeWith b C := Iff.rfl

theorem isDemocraticWith_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (C : ℝ) :
    (toMarkushevich b hb).IsDemocraticWith C ↔ IsDemocraticWith b C := by
  rw [(toMarkushevich b hb).isDemocraticWith_iff C, isDemocraticWith_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨?_, fun A B hAB ↦ ?_⟩, fun ⟨hC1, h⟩ ↦ ⟨zero_lt_one.trans_le hC1, ?_⟩⟩
  · have h1 := h {0} {0} le_rfl
    rw [GreedyBasis.MarkushevichBasis.unsignedIndicatorSum_def, Finset.sum_singleton,
      coe_toMarkushevich] at h1
    have hpos : 0 < ‖b 0‖ := b.norm_pos 0
    nlinarith
  · simpa [unsignedIndicatorSum_toMarkushevich] using h A B hAB
  · intro A B hAB
    simpa [unsignedIndicatorSum_toMarkushevich] using h A B hAB

theorem isDemocratic_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).IsDemocratic ↔ IsDemocratic b := by
  simp only [GreedyBasis.MarkushevichBasis.isDemocratic_iff, isDemocratic_iff,
    isDemocraticWith_toMarkushevich_iff]

theorem isSuperDemocraticWith_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (C : ℝ) :
    (toMarkushevich b hb).IsSuperDemocraticWith C ↔ IsSuperDemocraticWith b C := by
  classical
  rw [(toMarkushevich b hb).isSuperDemocraticWith_iff C, isSuperDemocraticWith_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨?_, fun A B ε δ hAB hε hδ ↦ ?_⟩,
    fun ⟨hC1, h⟩ ↦ ⟨zero_lt_one.trans_le hC1, fun A B ε δ hAB hε hδ ↦ ?_⟩⟩
  · have h1 := h {0} {0} (fun _ ↦ 1) (fun _ ↦ 1) le_rfl
      (GreedyBasis.isUnitSign_const_one.isUnitSignOn _)
      (GreedyBasis.isUnitSign_const_one.isUnitSignOn _)
    rw [GreedyBasis.MarkushevichBasis.indicatorSum_const_one,
      GreedyBasis.MarkushevichBasis.unsignedIndicatorSum_def, Finset.sum_singleton,
      coe_toMarkushevich] at h1
    have hpos : 0 < ‖b 0‖ := b.norm_pos 0
    nlinarith
  · have hε_on : GreedyBasis.IsUnitSignOn ε A :=
      (GreedyBasis.isUnitSignOn_iff ε A).mpr fun n _ ↦ (isSignSeq_iff ε).mp hε n
    have hδ_on : GreedyBasis.IsUnitSignOn δ B :=
      (GreedyBasis.isUnitSignOn_iff δ B).mpr fun n _ ↦ (isSignSeq_iff δ).mp hδ n
    simpa [indicatorSum_toMarkushevich] using h A B ε δ hAB hε_on hδ_on
  · have hε_on := (GreedyBasis.isUnitSignOn_iff ε A).mp hε
    have hδ_on := (GreedyBasis.isUnitSignOn_iff δ B).mp hδ
    let ε' : ℕ → 𝕜 := fun n ↦ if n ∈ A then ε n else 1
    let δ' : ℕ → 𝕜 := fun n ↦ if n ∈ B then δ n else 1
    have hε' : IsSignSeq ε' := (isSignSeq_iff ε').mpr fun n ↦ by
      dsimp only [ε']; split_ifs with hn; · exact hε_on n hn
      · exact norm_one
    have hδ' : IsSignSeq δ' := (isSignSeq_iff δ').mpr fun n ↦ by
      dsimp only [δ']; split_ifs with hn; · exact hδ_on n hn
      · exact norm_one
    have hsA : (toMarkushevich b hb).indicatorSum ε A = signedIndicatorVec b ε' A := by
      rw [indicatorSum_toMarkushevich, signedIndicatorVec_def, signedIndicatorVec_def]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [ε', hn]
    have hsB : (toMarkushevich b hb).indicatorSum δ B = signedIndicatorVec b δ' B := by
      rw [indicatorSum_toMarkushevich, signedIndicatorVec_def, signedIndicatorVec_def]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [δ', hn]
    rw [hsA, hsB]
    exact h A B ε' δ' hAB hε' hδ'

theorem isSuperDemocratic_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).IsSuperDemocratic ↔ IsSuperDemocratic b := by
  simp only [GreedyBasis.MarkushevichBasis.isSuperDemocratic_iff, isSuperDemocratic_iff,
    isSuperDemocraticWith_toMarkushevich_iff]

theorem isConservativeWith_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (C : ℝ) :
    (toMarkushevich b hb).IsConservativeWith C ↔ IsConservativeWith b C := by
  rw [(toMarkushevich b hb).isConservativeWith_iff C, isConservativeWith_iff]
  refine ⟨fun ⟨hC0, h⟩ ↦ ⟨?_, fun A B hAB hlt ↦ ?_⟩, fun ⟨hC1, h⟩ ↦ ⟨zero_lt_one.trans_le hC1, ?_⟩⟩
  · by_contra hlt1
    have hClt : C < 1 := lt_of_not_ge hlt1
    have hb_step : ∀ n : ℕ, ‖b n‖ ≤ C * ‖b (n + 1)‖ := fun n ↦ by
      have hstep := h {n} {n + 1} le_rfl (by simp [GreedyBasis.finsetLt_iff])
      simpa [GreedyBasis.MarkushevichBasis.unsignedIndicatorSum_def, coe_toMarkushevich] using hstep
    have hpow : ∀ k : ℕ, ‖b 0‖ ≤ C ^ k * ‖b k‖ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc ‖b 0‖ ≤ C ^ k * ‖b k‖ := ih
          _ ≤ C ^ k * (C * ‖b (k + 1)‖) := mul_le_mul_of_nonneg_left (hb_step k) (by positivity)
          _ = C ^ (k + 1) * ‖b (k + 1)‖ := by ring
    obtain ⟨⟨δ, hδ, hlow⟩, ⟨M, hupp⟩⟩ := (GeneralSchauderBasis.isSeminormalized_iff).mp hb
    have htend : Tendsto (fun k : ℕ ↦ C ^ k * M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hC0.le hClt).mul_const M
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (‖b 0‖) (b.norm_pos 0)
    have hN0 := hN N le_rfl
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hC0.le N)
      (hδ.trans_le ((hlow N).trans (hupp N))).le)] at hN0
    have hle : ‖b 0‖ ≤ C ^ N * M :=
      (hpow N).trans (mul_le_mul_of_nonneg_left (hupp N) (pow_nonneg hC0.le N))
    linarith
  · simpa [unsignedIndicatorSum_toMarkushevich] using h A B hAB hlt
  · intro A B hAB hlt
    simpa [unsignedIndicatorSum_toMarkushevich] using h A B hAB hlt

theorem isConservative_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).IsConservative ↔ IsConservative b := by
  simp only [GreedyBasis.MarkushevichBasis.isConservative_iff, isConservative_iff,
    isConservativeWith_toMarkushevich_iff]

theorem isSuperConservativeWith_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (C : ℝ) :
    (toMarkushevich b hb).IsSuperConservativeWith C ↔ IsSuperConservativeWith b C := by
  classical
  have hcons := (isConservativeWith_toMarkushevich_iff b hb C).mp
  rw [(toMarkushevich b hb).isSuperConservativeWith_iff C, isSuperConservativeWith_iff]
  refine ⟨fun ⟨hC0, h⟩ ↦ ⟨?_, fun A B ε δ hAB hlt hε hδ ↦ ?_⟩,
    fun ⟨hC1, h⟩ ↦ ⟨zero_lt_one.trans_le hC1, fun A B ε δ hAB hlt hε hδ ↦ ?_⟩⟩
  · refine (hcons (((toMarkushevich b hb).isConservativeWith_iff C).mpr
      ⟨hC0, fun A B hAB hlt ↦ ?_⟩)).1
    simpa only [GreedyBasis.MarkushevichBasis.indicatorSum_const_one] using
      h A B (fun _ ↦ 1) (fun _ ↦ 1) hAB hlt
        (GreedyBasis.isUnitSign_const_one.isUnitSignOn A)
        (GreedyBasis.isUnitSign_const_one.isUnitSignOn B)
  · have hε_on : GreedyBasis.IsUnitSignOn ε A :=
      (GreedyBasis.isUnitSignOn_iff ε A).mpr fun n _ ↦ (isSignSeq_iff ε).mp hε n
    have hδ_on : GreedyBasis.IsUnitSignOn δ B :=
      (GreedyBasis.isUnitSignOn_iff δ B).mpr fun n _ ↦ (isSignSeq_iff δ).mp hδ n
    simpa [indicatorSum_toMarkushevich] using h A B ε δ hAB hlt hε_on hδ_on
  · have hε_on := (GreedyBasis.isUnitSignOn_iff ε A).mp hε
    have hδ_on := (GreedyBasis.isUnitSignOn_iff δ B).mp hδ
    let ε' : ℕ → 𝕜 := fun n ↦ if n ∈ A then ε n else 1
    let δ' : ℕ → 𝕜 := fun n ↦ if n ∈ B then δ n else 1
    have hε' : IsSignSeq ε' := (isSignSeq_iff ε').mpr fun n ↦ by
      dsimp only [ε']; split_ifs with hn; · exact hε_on n hn
      · exact norm_one
    have hδ' : IsSignSeq δ' := (isSignSeq_iff δ').mpr fun n ↦ by
      dsimp only [δ']; split_ifs with hn; · exact hδ_on n hn
      · exact norm_one
    have hsA : (toMarkushevich b hb).indicatorSum ε A = signedIndicatorVec b ε' A := by
      rw [indicatorSum_toMarkushevich, signedIndicatorVec_def, signedIndicatorVec_def]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [ε', hn]
    have hsB : (toMarkushevich b hb).indicatorSum δ B = signedIndicatorVec b δ' B := by
      rw [indicatorSum_toMarkushevich, signedIndicatorVec_def, signedIndicatorVec_def]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [δ', hn]
    rw [hsA, hsB]
    exact h A B ε' δ' hAB hlt hε' hδ'

theorem isSuperConservative_toMarkushevich_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).IsSuperConservative ↔ IsSuperConservative b := by
  simp only [GreedyBasis.MarkushevichBasis.isSuperConservative_iff, isSuperConservative_iff,
    isSuperConservativeWith_toMarkushevich_iff]

end UnweightedProperties

end Papers.arxiv_2205_06839
