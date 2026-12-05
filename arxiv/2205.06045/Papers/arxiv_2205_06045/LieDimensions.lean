module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. R. Filimoshina, D. S. Shirokov, "On
   generalization of Lipschitz groups and spin groups", arXiv:2205.06045,
   https://arxiv.org/abs/2205.06045, DOI: https://doi.org/10.1002/mma.8530. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2205_06045.Subspaces

import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension

/-!
# Dimensions of Clifford Subspaces and Generalized Spin Lie Algebras

This module establishes the exact natural-number rank formulas and closed-form real trigonometric
dimension formulas for the Clifford algebra, its even and fixed-grade subspaces, its four
quaternion-type subspaces `quatSubspace Q k` (`k : ZMod 4`), and all Lie algebra subspaces of the
generalized Lipschitz, parity, norm, quaternion, and spin groups.

## Main declarations

* `Papers.arxiv_2205_06045.finrank_cliffordAlgebra`, `finrank_gradeSubmodule`,
  `finrank_evenOdd_zero`, `finrank_evenOdd_zero_sup_top_of_odd`: dimensions of `C`, `C^k`,
  `C^{(0)}`, and `C^{(0)n}`.
* `Papers.arxiv_2205_06045.finrank_gradeSubmodule_two` and `finrank_gradePair_zero_two`:
  dimensions `n(n - 1)/2` and `1 + n(n - 1)/2` of `C^2` and `C^{02}`.
* `Papers.arxiv_2205_06045.finrank_quatSubspace_eq_sum_choose`: exact mod-`4` binomial-sum
  dimension formula for `quatSubspace Q k`.
* `Papers.arxiv_2205_06045.finrank_quatSubspace_zero_real`, `finrank_quatSubspace_one_real`,
  `finrank_quatSubspace_two_real`, `finrank_quatSubspace_three_real`: trigonometric dimension
  formulas for `C^{\overline{0}}`, `C^{\overline{1}}`, `C^{\overline{2}}`, and `C^{\overline{3}}`.
* `Papers.arxiv_2205_06045.finrank_quatSubspace_two_sup_three_real`,
  `finrank_quatSubspace_one_sup_two_real`, `finrank_gradeZero_sup_quatTwoThree_real`,
  `finrank_gradeZero_sup_quatOneTwo_real`, `finrank_gradeZero_sup_quatTwo_real`,
  `finrank_gradeZero_sup_quatTwo_sup_top_real`,
  `finrank_gradeZero_sup_quatTwoThree_sup_top_real`,
  `finrank_gradeZero_sup_quatOneTwo_sup_top_real`: closed-form dimensions for all remaining
  Lie algebra subspaces `C^{\overline{23}}`, `C^{\overline{12}}`, `C^{0\overline{23}}`,
  `C^{0\overline{12}}`, `C^{0\overline{2}}`, `C^{0\overline{2}n}`, `C^{0\overline{23}n}`, and
  `C^{0\overline{12}n}`.

## Source correspondence

Corresponds to Section 9 (`L1395–1518`), Equations `(\ref{gl})`, `(\ref{dimgl})`, `(\ref{s})`,
and all 14 rows of Table 1 (`\label{table1}`, `L1419–1442`) in
`wileyNJD-Doc.tex` (`arXiv:2205.06045`).

## Formalization Notes

In Table 1 row 12 (`L1438`), the printed dimension column for `\mathfrak{s}^{\mathcal{Q}} =
\mathcal{C}^{\overline{2}}` duplicates row 13 (`2^{n-1} - 2^{n/2-1}(\sin(\pi n/4) +
\cos(\pi n/4))`), whereas the proof in Section 9 (`L1514`) states the true dimension
`\dim \mathcal{C}^{\overline{2}} = 2^{n-2} - 2^{n/2-1}\cos(\pi n/4)`, proved here as
`finrank_quatSubspace_two_real`.
-/

public section

namespace Papers.arxiv_2205_06045

open CliffordAlgebra Module

/-! ### Mod-4 binomial-sum recurrence and real trigonometric identities -/

section TrigSums

private def modFourChooseSum (r : ZMod 4) (n : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ZMod 4) = r), n.choose j

private lemma modFourChooseSum_succ (r : ZMod 4) (n : ℕ) :
    modFourChooseSum r (n + 1) = modFourChooseSum r n + modFourChooseSum (r - 1) n := by
  simp only [modFourChooseSum, Finset.sum_filter]
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right]
  have hsplit (j : ℕ) :
      (if ((j + 1 : ℕ) : ZMod 4) = r then n.choose j + n.choose (j + 1) else 0) =
        (if (j : ZMod 4) = r - 1 then n.choose j else 0) +
          (if ((j + 1 : ℕ) : ZMod 4) = r then n.choose (j + 1) else 0) := by
    have hcond : (((j + 1 : ℕ) : ZMod 4) = r) ↔ ((j : ZMod 4) = r - 1) :=
      ⟨fun h ↦ by rw [← h, Nat.cast_add, Nat.cast_one, add_sub_cancel_right],
        fun h ↦ by rw [Nat.cast_add, Nat.cast_one, h, sub_add_cancel]⟩
    split_ifs <;> simp_all
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsecond :
      (∑ x ∈ Finset.range (n + 1), if ((x + 1 : ℕ) : ZMod 4) = r then n.choose (x + 1) else 0) +
          (if ((0 : ℕ) : ZMod 4) = r then 1 else 0) =
        ∑ j ∈ Finset.range (n + 1), if (j : ZMod 4) = r then n.choose j else 0 := by
    have h0 : (if ((0 : ℕ) : ZMod 4) = r then 1 else 0) =
        (if ((0 : ℕ) : ZMod 4) = r then n.choose 0 else 0) := by simp
    rw [h0, ← Finset.sum_range_succ' (fun j ↦ if (j : ZMod 4) = r then n.choose j else 0) (n + 1),
      Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), ite_self, add_zero]
  omega

private lemma modFourChooseSum_one :
    modFourChooseSum 0 1 = 1 ∧ modFourChooseSum 1 1 = 1 ∧
      modFourChooseSum 2 1 = 0 ∧ modFourChooseSum 3 1 = 0 := by
  decide

private lemma rpow_two_sub_two_succ (n : ℕ) :
    (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) - 2) = 2 * (2 : ℝ) ^ ((n : ℝ) - 2) := by
  have hexp : (((n + 1 : ℕ) : ℝ) - 2) = 1 + ((n : ℝ) - 2) := by
    push_cast
    ring
  rw [hexp, Real.rpow_add two_pos, Real.rpow_one]

private lemma rpow_two_sub_one_eq (n : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) - 1) = 2 * (2 : ℝ) ^ ((n : ℝ) - 2) := by
  have hexp : ((n : ℝ) - 1) = 1 + ((n : ℝ) - 2) := by ring
  rw [hexp, Real.rpow_add two_pos, Real.rpow_one]

private lemma rpow_two_half_succ (n : ℕ) :
    (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) =
      (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * Real.sqrt 2 := by
  have hexp : (((n + 1 : ℕ) : ℝ) / 2 - 1) = ((n : ℝ) / 2 - 1) + (1 / 2 : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]

private lemma cos_pi_mul_succ_div_four (n : ℕ) :
    Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) / 4) =
      (Real.cos (Real.pi * n / 4) - Real.sin (Real.pi * n / 4)) * (Real.sqrt 2 / 2) := by
  have hang : Real.pi * ((n + 1 : ℕ) : ℝ) / 4 = Real.pi * n / 4 + Real.pi / 4 := by
    push_cast
    ring
  rw [hang, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

private lemma sin_pi_mul_succ_div_four (n : ℕ) :
    Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) / 4) =
      (Real.sin (Real.pi * n / 4) + Real.cos (Real.pi * n / 4)) * (Real.sqrt 2 / 2) := by
  have hang : Real.pi * ((n + 1 : ℕ) : ℝ) / 4 = Real.pi * n / 4 + Real.pi / 4 := by
    push_cast
    ring
  rw [hang, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

private lemma modFourChooseSum_real_eq_of_pos {n : ℕ} (hn : 0 < n) :
    (modFourChooseSum 0 n : ℝ) =
        (2 : ℝ) ^ ((n : ℝ) - 2) + (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * Real.cos (Real.pi * n / 4) ∧
      (modFourChooseSum 1 n : ℝ) =
        (2 : ℝ) ^ ((n : ℝ) - 2) + (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * Real.sin (Real.pi * n / 4) ∧
      (modFourChooseSum 2 n : ℝ) =
        (2 : ℝ) ^ ((n : ℝ) - 2) - (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * Real.cos (Real.pi * n / 4) ∧
      (modFourChooseSum 3 n : ℝ) =
        (2 : ℝ) ^ ((n : ℝ) - 2) - (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * Real.sin (Real.pi * n / 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero =>
    rcases modFourChooseSum_one with ⟨h0, h1, h2, h3⟩
    have ha : (2 : ℝ) ^ (((1 : ℕ) : ℝ) - 2) = 1 / 2 := by
      norm_num [Real.rpow_neg_one]
    have hb : (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2 - 1) = (Real.sqrt 2)⁻¹ := by
      have hexp : (((1 : ℕ) : ℝ) / 2 - 1) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    have hmul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 / 2) = 1 / 2 := by
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
      field_simp [hne]
    have hcos : Real.cos (Real.pi * (1 : ℕ) / 4) = Real.sqrt 2 / 2 := by simp
    have hsin : Real.sin (Real.pi * (1 : ℕ) / 4) = Real.sqrt 2 / 2 := by simp
    rw [h0, h1, h2, h3, ha, hb, hcos, hsin, hmul]
    norm_num
  | succ m ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3⟩
    have hs0 : (modFourChooseSum 0 (m + 2) : ℝ) =
        (modFourChooseSum 0 (m + 1) : ℝ) + (modFourChooseSum 3 (m + 1) : ℝ) := by
      have hsub : (0 : ZMod 4) - 1 = 3 := by decide
      simpa [hsub] using congrArg (Nat.cast (R := ℝ)) (modFourChooseSum_succ 0 (m + 1))
    have hs1 : (modFourChooseSum 1 (m + 2) : ℝ) =
        (modFourChooseSum 1 (m + 1) : ℝ) + (modFourChooseSum 0 (m + 1) : ℝ) := by
      have hsub : (1 : ZMod 4) - 1 = 0 := by decide
      simpa [hsub] using congrArg (Nat.cast (R := ℝ)) (modFourChooseSum_succ 1 (m + 1))
    have hs2 : (modFourChooseSum 2 (m + 2) : ℝ) =
        (modFourChooseSum 2 (m + 1) : ℝ) + (modFourChooseSum 1 (m + 1) : ℝ) := by
      have hsub : (2 : ZMod 4) - 1 = 1 := by decide
      simpa [hsub] using congrArg (Nat.cast (R := ℝ)) (modFourChooseSum_succ 2 (m + 1))
    have hs3 : (modFourChooseSum 3 (m + 2) : ℝ) =
        (modFourChooseSum 3 (m + 1) : ℝ) + (modFourChooseSum 2 (m + 1) : ℝ) := by
      have hsub : (3 : ZMod 4) - 1 = 2 := by decide
      simpa [hsub] using congrArg (Nat.cast (R := ℝ)) (modFourChooseSum_succ 3 (m + 1))
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2), div_self two_ne_zero]
    rw [hs0, hs1, hs2, hs3, ih0, ih1, ih2, ih3,
      rpow_two_sub_two_succ (m + 1), rpow_two_half_succ (m + 1),
      cos_pi_mul_succ_div_four (m + 1), sin_pi_mul_succ_div_four (m + 1)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination
        -(2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2 - 1) *
          (Real.cos (Real.pi * (m + 1 : ℕ) / 4) - Real.sin (Real.pi * (m + 1 : ℕ) / 4)) * hsq
    · linear_combination
        -(2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2 - 1) *
          (Real.sin (Real.pi * (m + 1 : ℕ) / 4) + Real.cos (Real.pi * (m + 1 : ℕ) / 4)) * hsq
    · linear_combination
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2 - 1) *
          (Real.cos (Real.pi * (m + 1 : ℕ) / 4) - Real.sin (Real.pi * (m + 1 : ℕ) / 4)) * hsq
    · linear_combination
        (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2 - 1) *
          (Real.sin (Real.pi * (m + 1 : ℕ) / 4) + Real.cos (Real.pi * (m + 1 : ℕ) / 4)) * hsq

end TrigSums

/-! ### Dimensions of the full and even Clifford algebras -/

section BasicCliffordDimensions

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (Q : QuadraticForm K V)

/-- The Clifford algebra `CliffordAlgebra Q` over an `n`-dimensional vector space has
dimension `2 ^ n`. -/
theorem finrank_cliffordAlgebra :
    finrank K (CliffordAlgebra Q) = 2 ^ finrank K V :=
  CliffordAlgebra.finrank_eq_two_pow Q

/-- For `0 < finrank K V`, each parity subspace `evenOdd Q p` (`p : ZMod 2`) has dimension
`2 ^ (finrank K V - 1)`. -/
theorem finrank_evenOdd_eq (p : ZMod 2) (hn : 0 < finrank K V) :
    finrank K (evenOdd Q p) = 2 ^ (finrank K V - 1) := by
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos hn
  exact CliffordAlgebra.finrank_evenOdd Q p

/-- For `0 < finrank K V`, the even Clifford subspace `evenOdd Q 0` has dimension
`2 ^ (finrank K V - 1)`. -/
theorem finrank_evenOdd_zero (hn : 0 < finrank K V) :
    finrank K (evenOdd Q 0) = 2 ^ (finrank K V - 1) :=
  finrank_evenOdd_eq Q 0 hn

end BasicCliffordDimensions

/-! ### Top-grade absorption identities -/

section TopGradeAbsorption

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]
  (Q : QuadraticForm K V)

/-- When `finrank K V` is even, adjoining the top-grade subspace to `evenOdd Q 0` leaves
`evenOdd Q 0` unchanged. -/
theorem evenOdd_zero_sup_top_of_even [FiniteDimensional K V] (heven : Even (finrank K V)) :
    evenOdd Q 0 ⊔ gradeSubmodule Q (finrank K V) = evenOdd Q 0 := by
  refine sup_eq_left.mpr ?_
  rw [gradeSubmodule_eq_span_basis Q (Module.finBasis K V) (finrank K V), Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  have hmod : ((s.1.card : ℕ) : ZMod 2) = 0 := by
    rw [s.2]
    exact (ZMod.natCast_eq_zero_iff_even (n := finrank K V)).mpr heven
  exact hmod ▸ gradeSubmodule_le_evenOdd Q s.1.card (basis_mem_gradeSubmodule Q _ s.1)

/-- When `(finrank K V : ZMod 4) = 2`, adjoining the top-grade subspace to
`gradeSubmodule Q 0 ⊔ quatSubspace Q 2` leaves it unchanged. -/
theorem gradeZero_sup_quatTwo_sup_top_of_mod_four_eq_two [FiniteDimensional K V]
    (hmod : (finrank K V : ZMod 4) = 2) :
    gradeSubmodule Q 0 ⊔ quatSubspace Q 2 ⊔ gradeSubmodule Q (finrank K V) =
      gradeSubmodule Q 0 ⊔ quatSubspace Q 2 := by
  refine sup_eq_left.mpr (le_sup_of_le_right ?_)
  rw [gradeSubmodule_eq_span_basis Q (Module.finBasis K V) (finrank K V), Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  have hs : ((s.1.card : ℕ) : ZMod 4) = 2 := by rw [s.2, hmod]
  exact hs ▸ gradeSubmodule_le_quatSubspace Q s.1.card (basis_mem_gradeSubmodule Q _ s.1)

/-- When `(finrank K V : ZMod 4) = 2` or `3`, adjoining the top-grade subspace to
`gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3)` leaves it unchanged. -/
theorem gradeZero_sup_quatTwoThree_sup_top_of_mod_four [FiniteDimensional K V]
    (hmod : (finrank K V : ZMod 4) = 2 ∨ (finrank K V : ZMod 4) = 3) :
    gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) ⊔
        gradeSubmodule Q (finrank K V) =
      gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) := by
  refine sup_eq_left.mpr (le_sup_of_le_right ?_)
  rw [gradeSubmodule_eq_span_basis Q (Module.finBasis K V) (finrank K V), Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  rcases hmod with h2 | h3
  · have hs : ((s.1.card : ℕ) : ZMod 4) = 2 := by rw [s.2, h2]
    exact Submodule.mem_sup_left
      (hs ▸ gradeSubmodule_le_quatSubspace Q s.1.card (basis_mem_gradeSubmodule Q _ s.1))
  · have hs : ((s.1.card : ℕ) : ZMod 4) = 3 := by rw [s.2, h3]
    exact Submodule.mem_sup_right
      (hs ▸ gradeSubmodule_le_quatSubspace Q s.1.card (basis_mem_gradeSubmodule Q _ s.1))

/-- When `(finrank K V : ZMod 4) = 1` or `2`, adjoining the top-grade subspace to
`gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2)` leaves it unchanged. -/
theorem gradeZero_sup_quatOneTwo_sup_top_of_mod_four [FiniteDimensional K V]
    (hmod : (finrank K V : ZMod 4) = 1 ∨ (finrank K V : ZMod 4) = 2) :
    gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) ⊔
        gradeSubmodule Q (finrank K V) =
      gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) := by
  refine sup_eq_left.mpr (le_sup_of_le_right ?_)
  rw [gradeSubmodule_eq_span_basis Q (Module.finBasis K V) (finrank K V), Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  rcases hmod with h1 | h2
  · have hs : ((s.1.card : ℕ) : ZMod 4) = 1 := by rw [s.2, h1]
    exact Submodule.mem_sup_left
      (hs ▸ gradeSubmodule_le_quatSubspace Q s.1.card (basis_mem_gradeSubmodule Q _ s.1))
  · have hs : ((s.1.card : ℕ) : ZMod 4) = 2 := by rw [s.2, h2]
    exact Submodule.mem_sup_right
      (hs ▸ gradeSubmodule_le_quatSubspace Q s.1.card (basis_mem_gradeSubmodule Q _ s.1))

end TopGradeAbsorption

/-! ### Dimensions of fixed-grade, quaternion-type, and Lie algebra subspaces -/

section BasisSpanHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]
  (Q : QuadraticForm K V)

private noncomputable def basisSpan {I : Type*} [LinearOrder I] (b : Basis I K V)
    (S : Finset (Finset I)) : Submodule K (CliffordAlgebra Q) :=
  Submodule.span K ((basis Q b) '' (S : Set (Finset I)))

private noncomputable def natPredSpan {I : Type*} [Fintype I] [LinearOrder I] (b : Basis I K V)
    (P : ℕ → Prop) [DecidablePred P] : Submodule K (CliffordAlgebra Q) :=
  basisSpan Q b (Finset.univ.filter fun s : Finset I ↦ P s.card)

private lemma basisSpan_sup {I : Type*} [LinearOrder I] (b : Basis I K V)
    (S₁ S₂ : Finset (Finset I)) :
    basisSpan Q b S₁ ⊔ basisSpan Q b S₂ = basisSpan Q b (S₁ ∪ S₂) := by
  rw [basisSpan, basisSpan, basisSpan, Finset.coe_union, Set.image_union, Submodule.span_union]

private lemma natPredSpan_sup {I : Type*} [Fintype I] [LinearOrder I] (b : Basis I K V)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    natPredSpan Q b P₁ ⊔ natPredSpan Q b P₂ = natPredSpan Q b (fun j ↦ P₁ j ∨ P₂ j) := by
  rw [natPredSpan, natPredSpan, basisSpan_sup, ← Finset.filter_or]
  rfl

private lemma finrank_basisSpan {I : Type*} [LinearOrder I] (b : Basis I K V)
    (S : Finset (Finset I)) :
    finrank K (basisSpan Q b S) = S.card := by
  have hrange : (basis Q b) '' (S : Set (Finset I)) =
      Set.range (fun s : S ↦ basis Q b s.1) := by
    ext x
    simp
  have hli : LinearIndependent K (fun s : S ↦ basis Q b s.1) :=
    (basis Q b).linearIndependent.comp Subtype.val Subtype.val_injective
  rw [basisSpan, hrange, finrank_eq_card_basis (Basis.span hli), Fintype.card_coe]

private lemma finrank_sup_of_natPredSpan {I : Type*} [Fintype I] [LinearOrder I]
    (b : Basis I K V) {W₁ W₂ : Submodule K (CliffordAlgebra Q)}
    {P₁ P₂ : ℕ → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (h₁ : W₁ = natPredSpan Q b P₁) (h₂ : W₂ = natPredSpan Q b P₂)
    (hdisj : ∀ j, P₁ j → P₂ j → False) :
    finrank K ↥(W₁ ⊔ W₂) = finrank K W₁ + finrank K W₂ := by
  have hS : Disjoint
      (Finset.univ.filter fun s : Finset I ↦ P₁ s.card)
      (Finset.univ.filter fun s : Finset I ↦ P₂ s.card) := by
    rw [Finset.disjoint_filter]
    exact fun s _ hp1 hp2 ↦ hdisj s.card hp1 hp2
  rw [h₁, h₂, natPredSpan, natPredSpan, basisSpan_sup, finrank_basisSpan, finrank_basisSpan,
    finrank_basisSpan, Finset.card_union_of_disjoint hS]

private lemma gradeSubmodule_eq_natPredSpan {I : Type*} [Fintype I] [LinearOrder I]
    (b : Basis I K V) (k : ℕ) :
    gradeSubmodule Q k = natPredSpan Q b (· = k) := by
  rw [gradeSubmodule_eq_span_basis Q b k, natPredSpan, basisSpan]
  congr 1
  ext x
  simp [Set.powersetCard]

private lemma evenOdd_eq_natPredSpan {I : Type*} [Fintype I] [LinearOrder I]
    (b : Basis I K V) (p : ZMod 2) :
    evenOdd Q p = natPredSpan Q b (fun j ↦ (j : ZMod 2) = p) := by
  rw [evenOdd_eq_iSup_gradeSubmodule Q p]
  refine le_antisymm (iSup_le fun k ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [gradeSubmodule_eq_natPredSpan Q b k.1]
    refine Submodule.span_mono (Set.image_mono fun s hs ↦ ?_)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [hs, k.2]
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Submodule.mem_iSup_of_mem ⟨s.card, hs⟩ (basis_mem_gradeSubmodule Q b s)

private lemma quatSubspace_eq_natPredSpan {I : Type*} [Fintype I] [LinearOrder I]
    (b : Basis I K V) (k : ZMod 4) :
    quatSubspace Q k = natPredSpan Q b (fun j ↦ (j : ZMod 4) = k) := by
  rw [quatSubspace_eq_iSup_gradeSubmodule Q k]
  refine le_antisymm (iSup_le fun j ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [gradeSubmodule_eq_natPredSpan Q b j.1]
    refine Submodule.span_mono (Set.image_mono fun s hs ↦ ?_)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [hs, j.2]
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Submodule.mem_iSup_of_mem ⟨s.card, hs⟩ (basis_mem_gradeSubmodule Q b s)

end BasisSpanHelpers

section GradeAndLieDimensions

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]
  [FiniteDimensional K V] (Q : QuadraticForm K V)

/-- The `k`-th fixed-grade subspace `gradeSubmodule Q k` has dimension `(finrank K V).choose k`. -/
theorem finrank_gradeSubmodule (k : ℕ) :
    finrank K (gradeSubmodule Q k) = (finrank K V).choose k :=
  CliffordAlgebra.finrank_gradeSubmodule_eq_choose Q k

/-- The scalar grade-`0` subspace `gradeSubmodule Q 0` has dimension `1`. -/
theorem finrank_gradeSubmodule_zero :
    finrank K (gradeSubmodule Q 0) = 1 := by
  rw [finrank_gradeSubmodule, Nat.choose_zero_right]

/-- The top-grade subspace `gradeSubmodule Q (finrank K V)` has dimension `1`. -/
theorem finrank_gradeSubmodule_top :
    finrank K (gradeSubmodule Q (finrank K V)) = 1 := by
  rw [finrank_gradeSubmodule, Nat.choose_self]

/-- The bivector subspace `gradeSubmodule Q 2` (the spin Lie algebra) has dimension
`n * (n - 1) / 2` for `n = finrank K V`. -/
theorem finrank_gradeSubmodule_two :
    finrank K (gradeSubmodule Q 2) = finrank K V * (finrank K V - 1) / 2 := by
  rw [finrank_gradeSubmodule, Nat.choose_two_right]

/-- The direct sum `gradeSubmodule Q 0 ⊔ gradeSubmodule Q 2` of scalars and bivectors (the
Lipschitz Lie algebra) has dimension `1 + n * (n - 1) / 2` for `n = finrank K V`. -/
theorem finrank_gradeSubmodule_zero_sup_two :
    finrank K ↥(gradeSubmodule Q 0 ⊔ gradeSubmodule Q 2) =
      1 + finrank K V * (finrank K V - 1) / 2 := by
  let b := Module.finBasis K V
  rw [finrank_sup_of_natPredSpan Q b (gradeSubmodule_eq_natPredSpan Q b 0)
      (gradeSubmodule_eq_natPredSpan Q b 2) (by omega),
    finrank_gradeSubmodule_zero, finrank_gradeSubmodule_two]

/-- The grade pair `gradePair Q 0 2` (`C^0 ⊕ C^2`, the Lipschitz Lie algebra) has dimension
`1 + n * (n - 1) / 2` for `n = finrank K V`. -/
theorem finrank_gradePair_zero_two :
    finrank K (gradePair Q 0 2) = 1 + finrank K V * (finrank K V - 1) / 2 := by
  rw [gradePair_def, finrank_gradeSubmodule_zero_sup_two]

/-- When `0 < finrank K V` and `finrank K V` is even, `evenOdd Q 0 ⊔ gradeSubmodule Q (finrank K V)`
has dimension `2 ^ (finrank K V - 1)`. -/
theorem finrank_evenOdd_zero_sup_top_of_even (hn : 0 < finrank K V) (heven : Even (finrank K V)) :
    finrank K ↥(evenOdd Q 0 ⊔ gradeSubmodule Q (finrank K V)) = 2 ^ (finrank K V - 1) := by
  rw [evenOdd_zero_sup_top_of_even Q heven, finrank_evenOdd_zero Q hn]

/-- When `finrank K V` is odd, `evenOdd Q 0 ⊔ gradeSubmodule Q (finrank K V)` has dimension
`1 + 2 ^ (finrank K V - 1)`. -/
theorem finrank_evenOdd_zero_sup_top_of_odd (hodd : Odd (finrank K V)) :
    finrank K ↥(evenOdd Q 0 ⊔ gradeSubmodule Q (finrank K V)) = 1 + 2 ^ (finrank K V - 1) := by
  let b := Module.finBasis K V
  have hn : 0 < finrank K V := Odd.pos hodd
  have hmod : ((finrank K V : ℕ) : ZMod 2) = 1 := by
    obtain ⟨m, hm⟩ := hodd
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one]
  rw [finrank_sup_of_natPredSpan Q b (evenOdd_eq_natPredSpan Q b 0)
      (gradeSubmodule_eq_natPredSpan Q b (finrank K V))
      (fun _ hj0 hjn ↦ one_ne_zero (hmod ▸ hjn ▸ hj0)),
    finrank_evenOdd_zero Q hn, finrank_gradeSubmodule_top, add_comm]

/-- For each `k : ZMod 4`, the dimension of `quatSubspace Q k` equals the sum of binomial
coefficients `(finrank K V).choose j` over `0 ≤ j ≤ finrank K V` with `(j : ZMod 4) = k`. -/
theorem finrank_quatSubspace_eq_sum_choose (k : ZMod 4) :
    finrank K (quatSubspace Q k) =
      ∑ j ∈ (Finset.range (finrank K V + 1)).filter (fun j : ℕ ↦ (j : ZMod 4) = k),
        (finrank K V).choose j := by
  let n := finrank K V
  let b := Module.finBasis K V
  rw [quatSubspace_eq_natPredSpan Q b k, natPredSpan, finrank_basisSpan]
  have hbi : (Finset.univ.filter fun s : Finset (Fin n) ↦ (s.card : ZMod 4) = k) =
      ((Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ZMod 4) = k)).biUnion
        (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    refine ⟨fun hs ↦ ⟨s.card, ⟨Nat.lt_succ_of_le (by simpa using s.card_le_univ), hs⟩,
      Finset.subset_univ s, rfl⟩, ?_⟩
    rintro ⟨j, ⟨_, hj⟩, _, rfl⟩
    exact hj
  have hdisj : (((Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ZMod 4) = k) : Finset ℕ) :
      Set ℕ).PairwiseDisjoint (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun s hsi hsj ↦
      hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)
  rw [hbi, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma finrank_quatSubspace_eq_modFourChooseSum (k : ZMod 4) :
    finrank K (quatSubspace Q k) = modFourChooseSum k (finrank K V) :=
  finrank_quatSubspace_eq_sum_choose Q k

/-- Distinct quaternion-type subspaces `quatSubspace Q j` and `quatSubspace Q k` (`j ≠ k`) have
supremum of dimension equal to the sum of their dimensions. -/
theorem finrank_quatSubspace_sup_of_ne {j k : ZMod 4} (hjk : j ≠ k) :
    finrank K ↥(quatSubspace Q j ⊔ quatSubspace Q k) =
      finrank K (quatSubspace Q j) + finrank K (quatSubspace Q k) := by
  let b := Module.finBasis K V
  exact finrank_sup_of_natPredSpan Q b (quatSubspace_eq_natPredSpan Q b j)
    (quatSubspace_eq_natPredSpan Q b k) (fun _ hj hk ↦ hjk (hj.symm.trans hk))

/-- Closed-form real dimension of `quatSubspace Q 0` for `0 < finrank K V`. -/
theorem finrank_quatSubspace_zero_real (hn : 0 < finrank K V) :
    (finrank K (quatSubspace Q 0) : ℝ) =
      (2 : ℝ) ^ ((finrank K V : ℝ) - 2) +
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) * Real.cos (Real.pi * finrank K V / 4) := by
  rw [finrank_quatSubspace_eq_modFourChooseSum]
  exact (modFourChooseSum_real_eq_of_pos hn).1

/-- Closed-form real dimension of `quatSubspace Q 1` for `0 < finrank K V`. -/
theorem finrank_quatSubspace_one_real (hn : 0 < finrank K V) :
    (finrank K (quatSubspace Q 1) : ℝ) =
      (2 : ℝ) ^ ((finrank K V : ℝ) - 2) +
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) * Real.sin (Real.pi * finrank K V / 4) := by
  rw [finrank_quatSubspace_eq_modFourChooseSum]
  exact (modFourChooseSum_real_eq_of_pos hn).2.1

/-- Closed-form real dimension of `quatSubspace Q 2` (the generalized spin Lie algebra `𝔰^Q`)
for `0 < finrank K V`. -/
theorem finrank_quatSubspace_two_real (hn : 0 < finrank K V) :
    (finrank K (quatSubspace Q 2) : ℝ) =
      (2 : ℝ) ^ ((finrank K V : ℝ) - 2) -
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) * Real.cos (Real.pi * finrank K V / 4) := by
  rw [finrank_quatSubspace_eq_modFourChooseSum]
  exact (modFourChooseSum_real_eq_of_pos hn).2.2.1

/-- Closed-form real dimension of `quatSubspace Q 3` for `0 < finrank K V`. -/
theorem finrank_quatSubspace_three_real (hn : 0 < finrank K V) :
    (finrank K (quatSubspace Q 3) : ℝ) =
      (2 : ℝ) ^ ((finrank K V : ℝ) - 2) -
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) * Real.sin (Real.pi * finrank K V / 4) := by
  rw [finrank_quatSubspace_eq_modFourChooseSum]
  exact (modFourChooseSum_real_eq_of_pos hn).2.2.2

/-- Closed-form real dimension of `quatSubspace Q 2 ⊔ quatSubspace Q 3` (the skew-reverse
subspace `𝔰^A = C^{\overline{23}}`) for `0 < finrank K V`. -/
theorem finrank_quatSubspace_two_sup_three_real (hn : 0 < finrank K V) :
    (finrank K ↥(quatSubspace Q 2 ⊔ quatSubspace Q 3) : ℝ) =
      (2 : ℝ) ^ ((finrank K V : ℝ) - 1) -
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) *
          (Real.sin (Real.pi * finrank K V / 4) + Real.cos (Real.pi * finrank K V / 4)) := by
  rw [finrank_quatSubspace_sup_of_ne Q (by decide : (2 : ZMod 4) ≠ 3), Nat.cast_add,
    finrank_quatSubspace_two_real Q hn, finrank_quatSubspace_three_real Q hn,
    rpow_two_sub_one_eq]
  ring

/-- Closed-form real dimension of `quatSubspace Q 1 ⊔ quatSubspace Q 2` (the skew-conjugate
subspace `𝔰^B = C^{\overline{12}}`) for `0 < finrank K V`. -/
theorem finrank_quatSubspace_one_sup_two_real (hn : 0 < finrank K V) :
    (finrank K ↥(quatSubspace Q 1 ⊔ quatSubspace Q 2) : ℝ) =
      (2 : ℝ) ^ ((finrank K V : ℝ) - 1) +
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) *
          (Real.sin (Real.pi * finrank K V / 4) - Real.cos (Real.pi * finrank K V / 4)) := by
  rw [finrank_quatSubspace_sup_of_ne Q (by decide : (1 : ZMod 4) ≠ 2), Nat.cast_add,
    finrank_quatSubspace_one_real Q hn, finrank_quatSubspace_two_real Q hn,
    rpow_two_sub_one_eq]
  ring

/-- Exact natural-number dimension formula for `gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔
quatSubspace Q 3)` (`𝔞_± = C^{0\overline{23}}`). -/
theorem finrank_gradeZero_sup_quatTwoThree :
    finrank K ↥(gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3)) =
      1 + finrank K (quatSubspace Q 2) + finrank K (quatSubspace Q 3) := by
  let b := Module.finBasis K V
  have h23 : quatSubspace Q 2 ⊔ quatSubspace Q 3 =
      natPredSpan Q b (fun j ↦ (j : ZMod 4) = 2 ∨ (j : ZMod 4) = 3) := by
    rw [quatSubspace_eq_natPredSpan Q b 2, quatSubspace_eq_natPredSpan Q b 3, natPredSpan_sup]
  rw [finrank_sup_of_natPredSpan Q b (gradeSubmodule_eq_natPredSpan Q b 0) h23
      (by rintro _ rfl h; rcases h with h | h <;> revert h <;> decide),
    finrank_gradeSubmodule_zero, finrank_quatSubspace_sup_of_ne Q (by decide : (2 : ZMod 4) ≠ 3),
    add_assoc]

/-- Closed-form real dimension of `gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3)`
(`𝔞_± = C^{0\overline{23}}`) for `0 < finrank K V`. -/
theorem finrank_gradeZero_sup_quatTwoThree_real (hn : 0 < finrank K V) :
    (finrank K ↥(gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3)) : ℝ) =
      1 + (2 : ℝ) ^ ((finrank K V : ℝ) - 1) -
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) *
          (Real.sin (Real.pi * finrank K V / 4) + Real.cos (Real.pi * finrank K V / 4)) := by
  rw [finrank_gradeZero_sup_quatTwoThree, Nat.cast_add, Nat.cast_add, Nat.cast_one,
    finrank_quatSubspace_two_real Q hn, finrank_quatSubspace_three_real Q hn,
    rpow_two_sub_one_eq]
  ring

/-- Exact natural-number dimension formula for `gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔
quatSubspace Q 2)` (`𝔟_± = C^{0\overline{12}}`). -/
theorem finrank_gradeZero_sup_quatOneTwo :
    finrank K ↥(gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2)) =
      1 + finrank K (quatSubspace Q 1) + finrank K (quatSubspace Q 2) := by
  let b := Module.finBasis K V
  have h12 : quatSubspace Q 1 ⊔ quatSubspace Q 2 =
      natPredSpan Q b (fun j ↦ (j : ZMod 4) = 1 ∨ (j : ZMod 4) = 2) := by
    rw [quatSubspace_eq_natPredSpan Q b 1, quatSubspace_eq_natPredSpan Q b 2, natPredSpan_sup]
  rw [finrank_sup_of_natPredSpan Q b (gradeSubmodule_eq_natPredSpan Q b 0) h12
      (by rintro _ rfl h; rcases h with h | h <;> revert h <;> decide),
    finrank_gradeSubmodule_zero, finrank_quatSubspace_sup_of_ne Q (by decide : (1 : ZMod 4) ≠ 2),
    add_assoc]

/-- Closed-form real dimension of `gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2)`
(`𝔟_± = C^{0\overline{12}}`) for `0 < finrank K V`. -/
theorem finrank_gradeZero_sup_quatOneTwo_real (hn : 0 < finrank K V) :
    (finrank K ↥(gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2)) : ℝ) =
      1 + (2 : ℝ) ^ ((finrank K V : ℝ) - 1) +
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) *
          (Real.sin (Real.pi * finrank K V / 4) - Real.cos (Real.pi * finrank K V / 4)) := by
  rw [finrank_gradeZero_sup_quatOneTwo, Nat.cast_add, Nat.cast_add, Nat.cast_one,
    finrank_quatSubspace_one_real Q hn, finrank_quatSubspace_two_real Q hn,
    rpow_two_sub_one_eq]
  ring

/-- Exact natural-number dimension formula for `gradeSubmodule Q 0 ⊔ quatSubspace Q 2`
(`𝔮^± = C^{0\overline{2}}`). -/
theorem finrank_gradeZero_sup_quatTwo :
    finrank K ↥(gradeSubmodule Q 0 ⊔ quatSubspace Q 2) =
      1 + finrank K (quatSubspace Q 2) := by
  let b := Module.finBasis K V
  rw [finrank_sup_of_natPredSpan Q b (gradeSubmodule_eq_natPredSpan Q b 0)
      (quatSubspace_eq_natPredSpan Q b 2) (by rintro _ rfl h; revert h; decide),
    finrank_gradeSubmodule_zero]

/-- Closed-form real dimension of `gradeSubmodule Q 0 ⊔ quatSubspace Q 2`
(`𝔮^± = C^{0\overline{2}}`) for `0 < finrank K V`. -/
theorem finrank_gradeZero_sup_quatTwo_real (hn : 0 < finrank K V) :
    (finrank K ↥(gradeSubmodule Q 0 ⊔ quatSubspace Q 2) : ℝ) =
      1 + (2 : ℝ) ^ ((finrank K V : ℝ) - 2) -
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) * Real.cos (Real.pi * finrank K V / 4) := by
  rw [finrank_gradeZero_sup_quatTwo, Nat.cast_add, Nat.cast_one,
    finrank_quatSubspace_two_real Q hn]
  ring

/-- Exact natural-number dimension formula for `gradeSubmodule Q 0 ⊔ quatSubspace Q 2 ⊔
gradeSubmodule Q (finrank K V)` (`𝔮' = C^{0\overline{2}n}`) when `0 < finrank K V` and
`(finrank K V : ZMod 4) ≠ 2`. -/
theorem finrank_gradeZero_sup_quatTwo_sup_top (hn : 0 < finrank K V)
    (hmod : (finrank K V : ZMod 4) ≠ 2) :
    finrank K ↥(gradeSubmodule Q 0 ⊔ quatSubspace Q 2 ⊔ gradeSubmodule Q (finrank K V)) =
      2 + finrank K (quatSubspace Q 2) := by
  let b := Module.finBasis K V
  have h02 : gradeSubmodule Q 0 ⊔ quatSubspace Q 2 =
      natPredSpan Q b (fun j ↦ j = 0 ∨ (j : ZMod 4) = 2) := by
    rw [gradeSubmodule_eq_natPredSpan Q b 0, quatSubspace_eq_natPredSpan Q b 2, natPredSpan_sup]
  have hdisj (j : ℕ) : j = 0 ∨ (j : ZMod 4) = 2 → j = finrank K V → False := by
    rintro (rfl | h2) htop
    · omega
    · exact hmod (htop ▸ h2)
  rw [finrank_sup_of_natPredSpan Q b h02
      (gradeSubmodule_eq_natPredSpan Q b (finrank K V)) hdisj,
    finrank_gradeZero_sup_quatTwo, finrank_gradeSubmodule_top]
  omega

/-- Closed-form real dimension of `gradeSubmodule Q 0 ⊔ quatSubspace Q 2 ⊔
gradeSubmodule Q (finrank K V)` (`𝔮' = C^{0\overline{2}n}`) when `0 < finrank K V` and
`(finrank K V : ZMod 4) ≠ 2`. -/
theorem finrank_gradeZero_sup_quatTwo_sup_top_real (hn : 0 < finrank K V)
    (hmod : (finrank K V : ZMod 4) ≠ 2) :
    (finrank K ↥(gradeSubmodule Q 0 ⊔ quatSubspace Q 2 ⊔ gradeSubmodule Q (finrank K V)) : ℝ) =
      2 + (2 : ℝ) ^ ((finrank K V : ℝ) - 2) -
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) * Real.cos (Real.pi * finrank K V / 4) := by
  rw [finrank_gradeZero_sup_quatTwo_sup_top Q hn hmod, Nat.cast_add, Nat.cast_ofNat,
    finrank_quatSubspace_two_real Q hn]
  ring

/-- Exact natural-number dimension formula for `gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔
quatSubspace Q 3) ⊔ gradeSubmodule Q (finrank K V)` (`𝔞' = C^{0\overline{23}n}`) when
`0 < finrank K V` and `(finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = 1`. -/
theorem finrank_gradeZero_sup_quatTwoThree_sup_top (hn : 0 < finrank K V)
    (hmod : (finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = 1) :
    finrank K ↥(gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) ⊔
        gradeSubmodule Q (finrank K V)) =
      2 + finrank K (quatSubspace Q 2) + finrank K (quatSubspace Q 3) := by
  let b := Module.finBasis K V
  have h023 : gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) =
      natPredSpan Q b (fun j ↦ j = 0 ∨ ((j : ZMod 4) = 2 ∨ (j : ZMod 4) = 3)) := by
    rw [gradeSubmodule_eq_natPredSpan Q b 0, quatSubspace_eq_natPredSpan Q b 2,
      quatSubspace_eq_natPredSpan Q b 3, natPredSpan_sup, natPredSpan_sup]
  have hdisj (j : ℕ) :
      j = 0 ∨ ((j : ZMod 4) = 2 ∨ (j : ZMod 4) = 3) → j = finrank K V → False := by
    rintro (rfl | h2 | h3) htop
    · omega
    · rcases hmod with h | h <;> exact absurd ((htop ▸ h2).symm.trans h) (by decide)
    · rcases hmod with h | h <;> exact absurd ((htop ▸ h3).symm.trans h) (by decide)
  rw [finrank_sup_of_natPredSpan Q b h023
      (gradeSubmodule_eq_natPredSpan Q b (finrank K V)) hdisj,
    finrank_gradeZero_sup_quatTwoThree, finrank_gradeSubmodule_top]
  omega

/-- Closed-form real dimension of `gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) ⊔
gradeSubmodule Q (finrank K V)` (`𝔞' = C^{0\overline{23}n}`) when `0 < finrank K V` and
`(finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = 1`. -/
theorem finrank_gradeZero_sup_quatTwoThree_sup_top_real (hn : 0 < finrank K V)
    (hmod : (finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = 1) :
    (finrank K ↥(gradeSubmodule Q 0 ⊔ (quatSubspace Q 2 ⊔ quatSubspace Q 3) ⊔
        gradeSubmodule Q (finrank K V)) : ℝ) =
      2 + (2 : ℝ) ^ ((finrank K V : ℝ) - 1) -
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) *
          (Real.sin (Real.pi * finrank K V / 4) + Real.cos (Real.pi * finrank K V / 4)) := by
  rw [finrank_gradeZero_sup_quatTwoThree_sup_top Q hn hmod, Nat.cast_add, Nat.cast_add,
    Nat.cast_ofNat, finrank_quatSubspace_two_real Q hn, finrank_quatSubspace_three_real Q hn,
    rpow_two_sub_one_eq]
  ring

/-- Exact natural-number dimension formula for `gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔
quatSubspace Q 2) ⊔ gradeSubmodule Q (finrank K V)` (`𝔟' = C^{0\overline{12}n}`) when
`0 < finrank K V` and `(finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = 3`. -/
theorem finrank_gradeZero_sup_quatOneTwo_sup_top (hn : 0 < finrank K V)
    (hmod : (finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = 3) :
    finrank K ↥(gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) ⊔
        gradeSubmodule Q (finrank K V)) =
      2 + finrank K (quatSubspace Q 1) + finrank K (quatSubspace Q 2) := by
  let b := Module.finBasis K V
  have h012 : gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) =
      natPredSpan Q b (fun j ↦ j = 0 ∨ ((j : ZMod 4) = 1 ∨ (j : ZMod 4) = 2)) := by
    rw [gradeSubmodule_eq_natPredSpan Q b 0, quatSubspace_eq_natPredSpan Q b 1,
      quatSubspace_eq_natPredSpan Q b 2, natPredSpan_sup, natPredSpan_sup]
  have hdisj (j : ℕ) :
      j = 0 ∨ ((j : ZMod 4) = 1 ∨ (j : ZMod 4) = 2) → j = finrank K V → False := by
    rintro (rfl | h1 | h2) htop
    · omega
    · rcases hmod with h | h <;> exact absurd ((htop ▸ h1).symm.trans h) (by decide)
    · rcases hmod with h | h <;> exact absurd ((htop ▸ h2).symm.trans h) (by decide)
  rw [finrank_sup_of_natPredSpan Q b h012
      (gradeSubmodule_eq_natPredSpan Q b (finrank K V)) hdisj,
    finrank_gradeZero_sup_quatOneTwo, finrank_gradeSubmodule_top]
  omega

/-- Closed-form real dimension of `gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) ⊔
gradeSubmodule Q (finrank K V)` (`𝔟' = C^{0\overline{12}n}`) when `0 < finrank K V` and
`(finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = 3`. -/
theorem finrank_gradeZero_sup_quatOneTwo_sup_top_real (hn : 0 < finrank K V)
    (hmod : (finrank K V : ZMod 4) = 0 ∨ (finrank K V : ZMod 4) = 3) :
    (finrank K ↥(gradeSubmodule Q 0 ⊔ (quatSubspace Q 1 ⊔ quatSubspace Q 2) ⊔
        gradeSubmodule Q (finrank K V)) : ℝ) =
      2 + (2 : ℝ) ^ ((finrank K V : ℝ) - 1) +
        (2 : ℝ) ^ ((finrank K V : ℝ) / 2 - 1) *
          (Real.sin (Real.pi * finrank K V / 4) - Real.cos (Real.pi * finrank K V / 4)) := by
  rw [finrank_gradeZero_sup_quatOneTwo_sup_top Q hn hmod, Nat.cast_add, Nat.cast_add,
    Nat.cast_ofNat, finrank_quatSubspace_one_real Q hn, finrank_quatSubspace_two_real Q hn,
    rpow_two_sub_one_eq]
  ring

end GradeAndLieDimensions

end Papers.arxiv_2205_06045
