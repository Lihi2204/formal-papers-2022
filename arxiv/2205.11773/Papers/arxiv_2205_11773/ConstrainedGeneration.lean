module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Jinhong Yuan,
   "Constrained Error Pattern Generation for GRAND", arXiv:2205.11773 (v1),
   https://arxiv.org/abs/2205.11773v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11773.Preliminaries

/-!
# Constrained Error Pattern Generation for GRAND

This module formalizes Section 3 and Figures 1--2 of Mohammad Rowshan and Jinhong Yuan,
*Constrained Error Pattern Generation for GRAND* (`arXiv:2205.11773v1`), in Lean with standard
axioms.

## Main declarations

* `syndrome`, `zeroErrorSyndrome`, `relativeSyndrome_eq`, `relativeSyndrome_eq_sum_errSupport`,
  `dotProduct_zmod2_eq_card_inter`, and `syndrome_eq_zero_iff_card_inter`: relative syndrome
  reformulation around the all-zero error pattern and characterization of vanishing syndrome via
  intersection cardinalities modulo `2`.
* `parityConstraint`, `parityConstraint_zero_iff_even`, `parityConstraint_one_iff_odd`, and
  `parityConstraint_univ_iff`: support-intersection parity constraints and overall parity check.
* `parityConstraint_two_rows_iff`, `parityConstraint_three_rows_iff`, `nestedDiffRows`,
  `pairwiseDisjoint_errSupport_nestedDiffRows`, `span_nestedDiffRows_eq`, and
  `parityConstraint_nestedDiffRows_iff`: nested support splitting for two, three, and general `p`
  nested parity-check rows, preserving row span and joint parity constraints.
* `exists_interval_perm_of_pairwiseDisjoint`, `card_inter_errSupport_perm_eq`, `ex1Perm2`, and
  `example1_joint_parity_iff`: interval permutation converting pairwise disjoint support sets into
  contiguous intervals, together with the concrete `n = 8` two-row example.
* `intervalParity`, `intervalParity_insert_two`, `intervalParity_insert_two_cases`,
  `intervalParity_phase1_split`, `intervalParity_phase2_swap`, and `example2_partitions_wL11`:
  progressive evaluation of interval parity constraints across ORBGRAND integer partitioning
  phases and verification of all partitions of `w_L = 11` for `n = 8`.

## Source correspondence

* Section 3.1, Eqs. (5)--(8) and Remark 1: `syndrome`, `zeroErrorSyndrome`, `relativeSyndrome_eq`,
  `relativeSyndrome_eq_sum_errSupport`, `dotProduct_zmod2_eq_card_inter`,
  `syndrome_eq_zero_iff_card_inter`.
* Section 3.2, Remark 2, Eq. (9): `parityConstraint`, `parityConstraint_zero_iff_even`,
  `parityConstraint_one_iff_odd`, `parityConstraint_univ_iff`.
* Section 3.2, Figure 1: `errSupport_add_of_subset`, `disjoint_errSupport_add_of_subset`,
  `parityConstraint_two_rows_iff`, `disjoint_errSupport_three_rows`, `span_three_rows_diff_eq`,
  `parityConstraint_three_rows_iff`, `nestedDiffRows`,
  `pairwiseDisjoint_errSupport_nestedDiffRows`, `span_nestedDiffRows_eq`,
  `parityConstraint_nestedDiffRows_iff`.
* Section 3.2, Eq. (10), Example 1, Eq. (11), and Remark 3 / Eq. (12):
  `exists_interval_perm_of_pairwiseDisjoint`, `card_inter_errSupport_perm_eq`, `ex1Row1`,
  `ex1Row2`, `ex1Perm2`, `example1_joint_parity_iff`.
* Section 3.3, Eqs. (13)--(14), Figure 2, and Example 2: `intervalParity`,
  `intervalParity_insert_two`, `intervalParity_insert_two_cases`, `intervalParity_phase1_split`,
  `intervalParity_phase2_swap`, `ex2Perm1`, `example2_partitions_wL11`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_11773

open Matrix Function

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private theorem zmod2_add_eq_iff (a b c : ZMod 2) : a + b = c ↔ a = c + b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide

/-! ### Section 3.1: Relative syndrome -/

section RelativeSyndrome

/-- Syndrome `s(e) = H *ᵥ (v + e)` of a binary error pattern `e` relative to hard-decision
vector `v`. -/
def syndrome {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v e : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  H *ᵥ (v + e)

/-- Definitional unfolding of `syndrome`. -/
theorem syndrome_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v e : Fin n → ZMod 2) :
    syndrome H v e = H *ᵥ (v + e) :=
  rfl

/-- Coordinatewise evaluation of `syndrome`. -/
@[simp]
theorem syndrome_apply {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v e : Fin n → ZMod 2) (j : Fin m) :
    (syndrome H v e) j = (H *ᵥ (v + e)) j :=
  rfl

/-- Zero-error syndrome `s(0) = H *ᵥ v` evaluated on the hard-decision vector `v`. -/
def zeroErrorSyndrome {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  H *ᵥ v

/-- Definitional unfolding of `zeroErrorSyndrome`. -/
theorem zeroErrorSyndrome_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    zeroErrorSyndrome H v = H *ᵥ v :=
  rfl

/-- Coordinatewise evaluation of `zeroErrorSyndrome`. -/
@[simp]
theorem zeroErrorSyndrome_apply {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) (j : Fin m) :
    (zeroErrorSyndrome H v) j = (H *ᵥ v) j :=
  rfl

/-- Evaluating `syndrome` at the all-zero error vector recovers `zeroErrorSyndrome`. -/
theorem syndrome_zero_error {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    syndrome H v 0 = zeroErrorSyndrome H v := by
  simp [syndrome_def, zeroErrorSyndrome_def]

/-- Relative syndrome decomposition:
`(syndrome H v e) j = (H.row j ⬝ᵥ e) + (zeroErrorSyndrome H v) j`. -/
theorem relativeSyndrome_eq {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v e : Fin n → ZMod 2) (j : Fin m) :
    (syndrome H v e) j = (H.row j ⬝ᵥ e) + (zeroErrorSyndrome H v) j := by
  simp only [syndrome_apply, zeroErrorSyndrome_apply, mulVec, dotProduct, row_apply,
    Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact add_comm (∑ i, H j i * v i) (∑ i, H j i * e i)

/-- Relative syndrome decomposition expressed as the sum of entries of row `j` over
`errSupport e` plus `zeroErrorSyndrome H v j`. -/
theorem relativeSyndrome_eq_sum_errSupport {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v e : Fin n → ZMod 2) (j : Fin m) :
    (syndrome H v e) j = (∑ i ∈ errSupport e, H j i) + (zeroErrorSyndrome H v) j := by
  rw [relativeSyndrome_eq]
  congr 1
  simp only [dotProduct, row_apply]
  have hterm (i : Fin n) : H j i * e i = if i ∈ errSupport e then H j i else 0 := by
    simp only [mem_errSupport]
    rcases zmod2_eq_zero_or_one (e i) with he | he <;> simp [he]
  calc
    ∑ i : Fin n, H j i * e i
        = ∑ i : Fin n, if i ∈ errSupport e then H j i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ i ∈ errSupport e, H j i := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Over `ZMod 2`, the dot product `h ⬝ᵥ e` equals the cardinality of `errSupport h ∩ errSupport e`
modulo `2`. -/
theorem dotProduct_zmod2_eq_card_inter {n : ℕ} (h e : Fin n → ZMod 2) :
    h ⬝ᵥ e = ((errSupport h ∩ errSupport e).card : ZMod 2) := by
  have hterm (i : Fin n) :
      h i * e i = if i ∈ errSupport h ∩ errSupport e then (1 : ZMod 2) else 0 := by
    simp only [Finset.mem_inter, mem_errSupport]
    rcases zmod2_eq_zero_or_one (h i) with hh | hh <;>
      rcases zmod2_eq_zero_or_one (e i) with he | he <;>
      simp [hh, he]
  calc
    h ⬝ᵥ e = ∑ i : Fin n, h i * e i := rfl
    _ = ∑ i : Fin n, if i ∈ errSupport h ∩ errSupport e then (1 : ZMod 2) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ _i ∈ errSupport h ∩ errSupport e, (1 : ZMod 2) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ((errSupport h ∩ errSupport e).card : ZMod 2) := by
        simp

/-- A binary error pattern `e` produces zero syndrome if and only if for every row `j` of `H`,
the intersection `errSupport (H.row j) ∩ errSupport e` has cardinality congruent modulo `2` to
`zeroErrorSyndrome H v j`. -/
theorem syndrome_eq_zero_iff_card_inter {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v e : Fin n → ZMod 2) :
    syndrome H v e = 0 ↔
      ∀ j : Fin m, ((errSupport (H.row j) ∩ errSupport e).card : ZMod 2) =
        zeroErrorSyndrome H v j := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Pi.zero_apply, relativeSyndrome_eq, dotProduct_zmod2_eq_card_inter, zmod2_add_eq_zero_iff]

end RelativeSyndrome

/-! ### Section 3.2: Location, parity of errors, nested support splitting, and intervals -/

section LocationAndParity

/-- Parity constraint asserting that the number of error positions in `S` has parity `b` in
`ZMod 2`. -/
def parityConstraint {n : ℕ} (S : Finset (Fin n)) (b : ZMod 2) (e : Fin n → ZMod 2) : Prop :=
  ((S ∩ errSupport e).card : ZMod 2) = b

/-- Definitional unfolding of `parityConstraint`. -/
theorem parityConstraint_def {n : ℕ} (S : Finset (Fin n)) (b : ZMod 2) (e : Fin n → ZMod 2) :
    parityConstraint S b e ↔ ((S ∩ errSupport e).card : ZMod 2) = b :=
  Iff.rfl

/-- Characterization of `parityConstraint` via intersection cardinality in `ZMod 2`. -/
@[simp]
theorem parityConstraint_iff {n : ℕ} (S : Finset (Fin n)) (b : ZMod 2) (e : Fin n → ZMod 2) :
    parityConstraint S b e ↔ ((S ∩ errSupport e).card : ZMod 2) = b :=
  Iff.rfl

/-- Vanishing syndrome is equivalent to satisfying the row support parity constraint for every
row of `H`. -/
theorem syndrome_eq_zero_iff_parityConstraint {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v e : Fin n → ZMod 2) :
    syndrome H v e = 0 ↔
      ∀ j : Fin m, parityConstraint (errSupport (H.row j)) (zeroErrorSyndrome H v j) e :=
  syndrome_eq_zero_iff_card_inter H v e

/-- Parity constraint `b = 0` holds if and only if `S ∩ errSupport e` has even cardinality. -/
theorem parityConstraint_zero_iff_even {n : ℕ} (S : Finset (Fin n)) (e : Fin n → ZMod 2) :
    parityConstraint S 0 e ↔ Even (S ∩ errSupport e).card := by
  rw [parityConstraint_iff, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Parity constraint `b = 1` holds if and only if `S ∩ errSupport e` has odd cardinality. -/
theorem parityConstraint_one_iff_odd {n : ℕ} (S : Finset (Fin n)) (e : Fin n → ZMod 2) :
    parityConstraint S 1 e ↔ Odd (S ∩ errSupport e).card := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [parityConstraint_iff, ← Nat.not_even_iff_odd, ← parityConstraint_zero_iff_even,
    parityConstraint_iff]
  constructor
  · intro h1 h0
    rw [h1] at h0
    exact h10 h0
  · intro hne
    rcases zmod2_eq_zero_or_one ((S ∩ errSupport e).card : ZMod 2) with h0 | h1
    · exact absurd h0 hne
    · exact h1

/-- Overall parity-check row `S = Finset.univ` constrains the total Hamming weight of `e`
modulo `2`. -/
theorem parityConstraint_univ_iff {n : ℕ} (b : ZMod 2) (e : Fin n → ZMod 2) :
    parityConstraint Finset.univ b e ↔ ((errSupport e).card : ZMod 2) = b := by
  simp [parityConstraint_iff]

/-- Overall parity-check row `h = 1` constrains the total Hamming weight of `e` modulo `2`. -/
theorem parityConstraint_errSupport_one_iff {n : ℕ} (b : ZMod 2) (e : Fin n → ZMod 2) :
    parityConstraint (errSupport (1 : Fin n → ZMod 2)) b e ↔
      ((errSupport e).card : ZMod 2) = b := by
  rw [errSupport_one, parityConstraint_univ_iff]

/-! #### Nested support splitting (Figure 1) -/

/-- When `errSupport h₂ ⊆ errSupport h₁`, the support of `h₁ + h₂` over `ZMod 2` equals the set
difference `errSupport h₁ \ errSupport h₂`. -/
theorem errSupport_add_of_subset {n : ℕ} {h₁ h₂ : Fin n → ZMod 2}
    (hsub : errSupport h₂ ⊆ errSupport h₁) :
    errSupport (h₁ + h₂) = errSupport h₁ \ errSupport h₂ := by
  have h1plus1 : (1 : ZMod 2) + 1 = 0 := by decide
  ext i
  simp only [mem_errSupport, Pi.add_apply, Finset.mem_sdiff]
  by_cases hi₂ : h₂ i = 0
  · simp [hi₂]
  · have hi₁ : h₁ i ≠ 0 := mem_errSupport.mp (hsub (mem_errSupport.mpr hi₂))
    rcases zmod2_eq_zero_or_one (h₁ i) with h10 | h11
    · exact absurd h10 hi₁
    · rcases zmod2_eq_zero_or_one (h₂ i) with h20 | h21
      · exact absurd h20 hi₂
      · simp [h11, h21, h1plus1]

/-- When `errSupport h₂ ⊆ errSupport h₁`, `errSupport (h₁ + h₂)` and `errSupport h₂` are
disjoint. -/
theorem disjoint_errSupport_add_of_subset {n : ℕ} {h₁ h₂ : Fin n → ZMod 2}
    (hsub : errSupport h₂ ⊆ errSupport h₁) :
    Disjoint (errSupport (h₁ + h₂)) (errSupport h₂) := by
  rw [errSupport_add_of_subset hsub]
  exact Finset.sdiff_disjoint

/-- Two-row support splitting preserves joint parity constraints while replacing `errSupport h₁`
by the disjoint difference `errSupport (h₁ + h₂)`. -/
theorem parityConstraint_two_rows_iff {n : ℕ} {h₁ h₂ : Fin n → ZMod 2}
    (hsub : errSupport h₂ ⊆ errSupport h₁) (s₁ s₂ : ZMod 2) (e : Fin n → ZMod 2) :
    parityConstraint (errSupport h₁) s₁ e ∧ parityConstraint (errSupport h₂) s₂ e ↔
      parityConstraint (errSupport (h₁ + h₂)) (s₁ + s₂) e ∧
        parityConstraint (errSupport h₂) s₂ e := by
  have hunion :
      errSupport h₁ ∩ errSupport e =
        (errSupport (h₁ + h₂) ∩ errSupport e) ∪ (errSupport h₂ ∩ errSupport e) := by
    rw [errSupport_add_of_subset hsub]
    ext i
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hi₁, hie⟩
      by_cases hi₂ : i ∈ errSupport h₂
      · exact Or.inr ⟨hi₂, hie⟩
      · exact Or.inl ⟨⟨hi₁, hi₂⟩, hie⟩
    · rintro (⟨⟨hi₁, _⟩, hie⟩ | ⟨hi₂, hie⟩)
      · exact ⟨hi₁, hie⟩
      · exact ⟨hsub hi₂, hie⟩
  have hdisj :
      Disjoint (errSupport (h₁ + h₂) ∩ errSupport e) (errSupport h₂ ∩ errSupport e) :=
    (disjoint_errSupport_add_of_subset hsub).mono Finset.inter_subset_left Finset.inter_subset_left
  have hcard :
      ((errSupport h₁ ∩ errSupport e).card : ZMod 2) =
        ((errSupport (h₁ + h₂) ∩ errSupport e).card : ZMod 2) +
          ((errSupport h₂ ∩ errSupport e).card : ZMod 2) := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  simp only [parityConstraint_iff, hcard]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h2] at h1
    exact ⟨(zmod2_add_eq_iff _ _ _).mp h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    refine ⟨?_, rfl⟩
    calc
      s₁ + s₂ + s₂ = s₁ + (s₂ + s₂) := by abel
      _ = s₁ := by rw [zmod2_add_self, add_zero]

/-- Three-row nested chain `errSupport h₃ ⊆ errSupport h₂` and `errSupport h₂ ⊆ errSupport h₁`
splits into pairwise disjoint supports `errSupport (h₁ + h₂)`, `errSupport (h₂ + h₃)`, and
`errSupport h₃`. -/
theorem disjoint_errSupport_three_rows {n : ℕ} {h₁ h₂ h₃ : Fin n → ZMod 2}
    (hsub₂₁ : errSupport h₂ ⊆ errSupport h₁) (hsub₃₂ : errSupport h₃ ⊆ errSupport h₂) :
    Disjoint (errSupport (h₁ + h₂)) (errSupport (h₂ + h₃)) ∧
      Disjoint (errSupport (h₁ + h₂)) (errSupport h₃) ∧
      Disjoint (errSupport (h₂ + h₃)) (errSupport h₃) := by
  have hd₁₂ : Disjoint (errSupport (h₁ + h₂)) (errSupport h₂) :=
    disjoint_errSupport_add_of_subset hsub₂₁
  have hd₂₃ : Disjoint (errSupport (h₂ + h₃)) (errSupport h₃) :=
    disjoint_errSupport_add_of_subset hsub₃₂
  have hsub₂₃_in_₂ : errSupport (h₂ + h₃) ⊆ errSupport h₂ := by
    rw [errSupport_add_of_subset hsub₃₂]
    exact Finset.sdiff_subset
  exact ⟨hd₁₂.mono_right hsub₂₃_in_₂, hd₁₂.mono_right hsub₃₂, hd₂₃⟩

/-- Replacing `(h₁, h₂, h₃)` by `(h₁ + h₂, h₂ + h₃, h₃)` preserves the `ZMod 2`-row span. -/
theorem span_three_rows_diff_eq {n : ℕ} (h₁ h₂ h₃ : Fin n → ZMod 2) :
    Submodule.span (ZMod 2) ({h₁ + h₂, h₂ + h₃, h₃} : Set (Fin n → ZMod 2)) =
      Submodule.span (ZMod 2) ({h₁, h₂, h₃} : Set (Fin n → ZMod 2)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hh₁ : h₁ ∈ Submodule.span (ZMod 2) ({h₁, h₂, h₃} : Set (Fin n → ZMod 2)) :=
      Submodule.subset_span (by simp)
    have hh₂ : h₂ ∈ Submodule.span (ZMod 2) ({h₁, h₂, h₃} : Set (Fin n → ZMod 2)) :=
      Submodule.subset_span (by simp)
    have hh₃ : h₃ ∈ Submodule.span (ZMod 2) ({h₁, h₂, h₃} : Set (Fin n → ZMod 2)) :=
      Submodule.subset_span (by simp)
    rcases hx with heq | heq | heq <;> rw [heq]
    · exact Submodule.add_mem _ hh₁ hh₂
    · exact Submodule.add_mem _ hh₂ hh₃
    · exact hh₃
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hd₁ : h₁ + h₂ ∈ Submodule.span (ZMod 2) ({h₁ + h₂, h₂ + h₃, h₃} : Set (Fin n → ZMod 2)) :=
      Submodule.subset_span (by simp)
    have hd₂ : h₂ + h₃ ∈ Submodule.span (ZMod 2) ({h₁ + h₂, h₂ + h₃, h₃} : Set (Fin n → ZMod 2)) :=
      Submodule.subset_span (by simp)
    have hd₃ : h₃ ∈ Submodule.span (ZMod 2) ({h₁ + h₂, h₂ + h₃, h₃} : Set (Fin n → ZMod 2)) :=
      Submodule.subset_span (by simp)
    have hh₂ : h₂ ∈ Submodule.span (ZMod 2) ({h₁ + h₂, h₂ + h₃, h₃} : Set (Fin n → ZMod 2)) := by
      have hsum := Submodule.add_mem _ hd₂ hd₃
      have heq : (h₂ + h₃) + h₃ = h₂ := by
        ext i
        simp only [Pi.add_apply]
        calc
          h₂ i + h₃ i + h₃ i = h₂ i + (h₃ i + h₃ i) := by abel
          _ = h₂ i := by rw [zmod2_add_self, add_zero]
      rwa [heq] at hsum
    rcases hx with heq | heq | heq <;> rw [heq]
    · have hsum := Submodule.add_mem _ hd₁ hh₂
      have heq1 : (h₁ + h₂) + h₂ = h₁ := by
        ext i
        simp only [Pi.add_apply]
        calc
          h₁ i + h₂ i + h₂ i = h₁ i + (h₂ i + h₂ i) := by abel
          _ = h₁ i := by rw [zmod2_add_self, add_zero]
      rwa [heq1] at hsum
    · exact hh₂
    · exact hd₃

/-- Three-row nested support splitting preserves joint parity constraints with transformed
syndromes `(s₁ + s₂, s₂ + s₃, s₃)`. -/
theorem parityConstraint_three_rows_iff {n : ℕ} {h₁ h₂ h₃ : Fin n → ZMod 2}
    (hsub₂₁ : errSupport h₂ ⊆ errSupport h₁) (hsub₃₂ : errSupport h₃ ⊆ errSupport h₂)
    (s₁ s₂ s₃ : ZMod 2) (e : Fin n → ZMod 2) :
    parityConstraint (errSupport h₁) s₁ e ∧
        parityConstraint (errSupport h₂) s₂ e ∧
        parityConstraint (errSupport h₃) s₃ e ↔
      parityConstraint (errSupport (h₁ + h₂)) (s₁ + s₂) e ∧
        parityConstraint (errSupport (h₂ + h₃)) (s₂ + s₃) e ∧
        parityConstraint (errSupport h₃) s₃ e := by
  have h12 := parityConstraint_two_rows_iff hsub₂₁ s₁ s₂ e
  have h23 := parityConstraint_two_rows_iff hsub₃₂ s₂ s₃ e
  constructor
  · rintro ⟨hc1, hc2, hc3⟩
    exact ⟨(h12.mp ⟨hc1, hc2⟩).1, (h23.mp ⟨hc2, hc3⟩).1, hc3⟩
  · rintro ⟨hd1, hd2, hd3⟩
    obtain ⟨hc2, hc3⟩ := h23.mpr ⟨hd2, hd3⟩
    exact ⟨(h12.mpr ⟨hd1, hc2⟩).1, hc2, hc3⟩

/-- Backward-differenced rows `h r + h (r + 1)` (with `h (p - 1)` unchanged) for a nested
chain of `p` rows. -/
def nestedDiffRows {p n : ℕ} (h : Fin p → (Fin n → ZMod 2)) (r : Fin p) : Fin n → ZMod 2 :=
  if hr : r.val + 1 < p then h r + h ⟨r.val + 1, hr⟩ else h r

/-- Backward-differenced syndrome bits corresponding to `nestedDiffRows`. -/
def nestedDiffSyndrome {p : ℕ} (s : Fin p → ZMod 2) (r : Fin p) : ZMod 2 :=
  if hr : r.val + 1 < p then s r + s ⟨r.val + 1, hr⟩ else s r

/-- Support of each backward-differenced row in an antitone support chain. -/
theorem errSupport_nestedDiffRows {p n : ℕ} {h : Fin p → (Fin n → ZMod 2)}
    (hanti : ∀ r : Fin p, (hr : r.val + 1 < p) → errSupport (h ⟨r.val + 1, hr⟩) ⊆ errSupport (h r))
    (r : Fin p) :
    errSupport (nestedDiffRows h r) =
      if hr : r.val + 1 < p then
        errSupport (h r) \ errSupport (h ⟨r.val + 1, hr⟩)
      else errSupport (h r) := by
  unfold nestedDiffRows
  split_ifs with hr
  · exact errSupport_add_of_subset (hanti r hr)
  · rfl

private theorem antitone_errSupport_of_step {p n : ℕ} {h : Fin p → (Fin n → ZMod 2)}
    (hanti : ∀ r : Fin p, (hr : r.val + 1 < p) → errSupport (h ⟨r.val + 1, hr⟩) ⊆ errSupport (h r))
    {r₁ r₂ : Fin p} (hle : r₁.val ≤ r₂.val) :
    errSupport (h r₂) ⊆ errSupport (h r₁) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  induction k generalizing r₂ with
  | zero =>
    have heq : r₂ = r₁ := Fin.ext (by omega)
    subst heq
    exact Finset.Subset.rfl
  | succ k ih =>
    have hrprev : r₁.val + k < p := by omega
    let rprev : Fin p := ⟨r₁.val + k, hrprev⟩
    have hrsucc : rprev.val + 1 < p := by
      change r₁.val + k + 1 < p
      omega
    have heq : r₂ = ⟨rprev.val + 1, hrsucc⟩ := by
      apply Fin.ext
      change r₂.val = r₁.val + k + 1
      omega
    rw [heq]
    exact (hanti rprev hrsucc).trans (ih (by change r₁.val ≤ r₁.val + k; omega) rfl)

/-- In an antitone support chain of `p` rows, the backward-differenced rows have pairwise
disjoint supports. -/
theorem pairwiseDisjoint_errSupport_nestedDiffRows {p n : ℕ} {h : Fin p → (Fin n → ZMod 2)}
    (hanti : ∀ r : Fin p, (hr : r.val + 1 < p) →
      errSupport (h ⟨r.val + 1, hr⟩) ⊆ errSupport (h r)) :
    Pairwise (Disjoint on fun r ↦ errSupport (nestedDiffRows h r)) := by
  have hsub_self (r : Fin p) : errSupport (nestedDiffRows h r) ⊆ errSupport (h r) := by
    rw [errSupport_nestedDiffRows hanti]
    split_ifs
    · exact Finset.sdiff_subset
    · exact Finset.Subset.rfl
  have hlt_disj {r₁ r₂ : Fin p} (hlt : r₁.val < r₂.val) :
      Disjoint (errSupport (nestedDiffRows h r₁)) (errSupport (nestedDiffRows h r₂)) := by
    have hr₁ : r₁.val + 1 < p := by omega
    rw [errSupport_nestedDiffRows hanti r₁, dite_eq_left hr₁]
    have hsub₂ : errSupport (nestedDiffRows h r₂) ⊆ errSupport (h ⟨r₁.val + 1, hr₁⟩) :=
      (hsub_self r₂).trans (antitone_errSupport_of_step hanti (by
        change r₁.val + 1 ≤ r₂.val
        omega))
    exact Finset.sdiff_disjoint.mono_right hsub₂
  intro r₁ r₂ hne
  rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
  · exact hlt_disj hlt
  · exact absurd (Fin.ext heq) hne
  · exact (hlt_disj hgt).symm

/-- Backward-differencing a `p`-tuple of rows preserves the `ZMod 2`-row span. -/
theorem span_nestedDiffRows_eq {p n : ℕ} (h : Fin p → (Fin n → ZMod 2)) :
    Submodule.span (ZMod 2) (Set.range (nestedDiffRows h)) =
      Submodule.span (ZMod 2) (Set.range h) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    unfold nestedDiffRows
    split_ifs with hr
    · exact Submodule.add_mem _ (Submodule.subset_span ⟨r, rfl⟩)
        (Submodule.subset_span ⟨⟨r.val + 1, hr⟩, rfl⟩)
    · exact Submodule.subset_span ⟨r, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    suffices hmem : ∀ (d : ℕ) (k : ℕ) (hk : k < p), p - 1 - k = d →
        h ⟨k, hk⟩ ∈ Submodule.span (ZMod 2) (Set.range (nestedDiffRows h)) from
      hmem (p - 1 - r.val) r.val r.isLt rfl
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hnot : ¬ k + 1 < p := by omega
      have hdiff : nestedDiffRows h ⟨k, hk⟩ = h ⟨k, hk⟩ := dite_eq_right hnot
      rw [← hdiff]
      exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < p := by omega
      have hdiff : nestedDiffRows h ⟨k, hk⟩ = h ⟨k, hk⟩ + h ⟨k + 1, hk1⟩ := dite_eq_left hk1
      have hnext := ih (k + 1) hk1 (by omega)
      have hcur : nestedDiffRows h ⟨k, hk⟩ ∈
          Submodule.span (ZMod 2) (Set.range (nestedDiffRows h)) :=
        Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      have hsum := Submodule.add_mem _ hcur hnext
      have heq : (h ⟨k, hk⟩ + h ⟨k + 1, hk1⟩) + h ⟨k + 1, hk1⟩ = h ⟨k, hk⟩ := by
        ext i
        simp only [Pi.add_apply]
        calc
          h ⟨k, hk⟩ i + h ⟨k + 1, hk1⟩ i + h ⟨k + 1, hk1⟩ i
              = h ⟨k, hk⟩ i + (h ⟨k + 1, hk1⟩ i + h ⟨k + 1, hk1⟩ i) := by abel
          _ = h ⟨k, hk⟩ i := by rw [zmod2_add_self, add_zero]
      rwa [hdiff, heq] at hsum

/-- General `p`-row nested support splitting preserves joint parity constraints. -/
theorem parityConstraint_nestedDiffRows_iff {p n : ℕ} {h : Fin p → (Fin n → ZMod 2)}
    (hanti : ∀ r : Fin p, (hr : r.val + 1 < p) → errSupport (h ⟨r.val + 1, hr⟩) ⊆ errSupport (h r))
    (s : Fin p → ZMod 2) (e : Fin n → ZMod 2) :
    (∀ r : Fin p, parityConstraint (errSupport (h r)) (s r) e) ↔
      (∀ r : Fin p,
        parityConstraint (errSupport (nestedDiffRows h r)) (nestedDiffSyndrome s r) e) := by
  constructor
  · intro hall r
    unfold nestedDiffRows nestedDiffSyndrome
    split_ifs with hr
    · exact ((parityConstraint_two_rows_iff (hanti r hr) (s r) (s ⟨r.val + 1, hr⟩) e).mp
        ⟨hall r, hall ⟨r.val + 1, hr⟩⟩).1
    · exact hall r
  · intro hall r
    suffices hstep : ∀ (d : ℕ) (k : ℕ) (hk : k < p), p - 1 - k = d →
        parityConstraint (errSupport (h ⟨k, hk⟩)) (s ⟨k, hk⟩) e from
      hstep (p - 1 - r.val) r.val r.isLt rfl
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hnot : ¬ k + 1 < p := by omega
      have hrow : nestedDiffRows h ⟨k, hk⟩ = h ⟨k, hk⟩ := dite_eq_right hnot
      have hsyn : nestedDiffSyndrome s ⟨k, hk⟩ = s ⟨k, hk⟩ := dite_eq_right hnot
      have hc := hall ⟨k, hk⟩
      rwa [hrow, hsyn] at hc
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < p := by omega
      have hnext := ih (k + 1) hk1 (by omega)
      have hc := hall ⟨k, hk⟩
      have hrow : nestedDiffRows h ⟨k, hk⟩ = h ⟨k, hk⟩ + h ⟨k + 1, hk1⟩ := dite_eq_left hk1
      have hsyn : nestedDiffSyndrome s ⟨k, hk⟩ = s ⟨k, hk⟩ + s ⟨k + 1, hk1⟩ := dite_eq_left hk1
      rw [hrow, hsyn] at hc
      exact ((parityConstraint_two_rows_iff (hanti ⟨k, hk⟩ hk1) (s ⟨k, hk⟩) (s ⟨k + 1, hk1⟩) e).mpr
        ⟨hc, hnext⟩).1

/-! #### Interval permutation and reliability-ordered counting (Eqs. (10), (12), Remark 3) -/

/-- Any pairwise disjoint family of `p` subsets of `Fin n` can be mapped by a single coordinate
permutation `π₂ : Equiv.Perm (Fin n)` into contiguous intervals `[L r, U r]`. -/
theorem exists_interval_perm_of_pairwiseDisjoint {p n : ℕ} {S : Fin p → Finset (Fin n)}
    (hdisj : Pairwise (Disjoint on S)) :
    ∃ (π₂ : Equiv.Perm (Fin n)) (L U : Fin p → ℕ),
      ∀ (r : Fin p) (i : Fin n), i ∈ S r ↔ L r ≤ (π₂ i).val ∧ (π₂ i).val ≤ U r := by
  classical
  let unionS : Finset (Fin n) := Finset.univ.biUnion S
  let rem : Finset (Fin n) := Finset.univ \ unionS
  let offset : Fin p → ℕ := fun r ↦
    ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' < r), (S r').card
  let rank : Fin n → ℕ := fun i ↦
    if h : ∃ r, i ∈ S r then
      let r := Classical.choose h
      offset r + ((S r).filter (fun j ↦ j < i)).card
    else
      (∑ r' : Fin p, (S r').card) + (rem.filter (fun j ↦ j < i)).card
  have hoffset_mono : ∀ {r₁ r₂ : Fin p}, r₁ < r₂ → offset r₁ + (S r₁).card ≤ offset r₂ := by
    intro r₁ r₂ hlt
    have hsub :
        insert r₁ (Finset.univ.filter (fun r' ↦ r' < r₁)) ⊆
          Finset.univ.filter (fun r' ↦ r' < r₂) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with rfl | hx
      · exact hlt
      · exact lt_trans hx hlt
    have hnot : r₁ ∉ Finset.univ.filter (fun r' ↦ r' < r₁) := by simp
    calc
      offset r₁ + (S r₁).card
          = ∑ r' ∈ insert r₁ (Finset.univ.filter (fun r' ↦ r' < r₁)), (S r').card := by
            rw [Finset.sum_insert hnot, add_comm]
      _ ≤ offset r₂ := Finset.sum_le_sum_of_subset hsub
  have hoffset_le_total : ∀ r : Fin p, offset r + (S r).card ≤ ∑ r' : Fin p, (S r').card := by
    intro r
    have hsub : insert r (Finset.univ.filter (fun r' ↦ r' < r)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnot : r ∉ Finset.univ.filter (fun r' ↦ r' < r) := by simp
    calc
      offset r + (S r).card
          = ∑ r' ∈ insert r (Finset.univ.filter (fun r' ↦ r' < r)), (S r').card := by
            rw [Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ r' : Fin p, (S r').card := Finset.sum_le_sum_of_subset hsub
  have hfilter_lt_card : ∀ (A : Finset (Fin n)) {i : Fin n}, i ∈ A →
      (A.filter (fun j ↦ j < i)).card < A.card := by
    intro A i hi
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
    have hmem := hsub hi
    simp at hmem
  have hrank_mem : ∀ {r : Fin p} {i : Fin n}, i ∈ S r →
      rank i = offset r + ((S r).filter (fun j ↦ j < i)).card := by
    intro r i hi
    have hex : ∃ r', i ∈ S r' := ⟨r, hi⟩
    have hr_eq : Classical.choose hex = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) hi
    simp only [rank, dite_eq_left hex, hr_eq]
  have hrank_notMem : ∀ {i : Fin n}, i ∉ unionS →
      rank i = (∑ r' : Fin p, (S r').card) + (rem.filter (fun j ↦ j < i)).card := by
    intro i hnot
    have hno : ¬ ∃ r, i ∈ S r := by
      rintro ⟨r, hr⟩
      exact hnot (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩)
    simp only [rank, dite_eq_right hno]
  have hrank_lt : ∀ i : Fin n, rank i < n := by
    intro i
    have hpart : unionS.card + rem.card = n := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ unionS),
        Finset.card_univ, Fintype.card_fin]
    have hunion_card : unionS.card = ∑ r' : Fin p, (S r').card :=
      Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ hdisj hne
    by_cases hi : i ∈ unionS
    · rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩
      rw [hrank_mem hir]
      have hlt1 := hfilter_lt_card (S r) hir
      have htot := hoffset_le_total r
      omega
    · rw [hrank_notMem hi]
      have hirem : i ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      have hlt2 := hfilter_lt_card rem hirem
      omega
  have hfilter_inj : ∀ (A : Finset (Fin n)) {a b : Fin n}, a ∈ A → b ∈ A →
      (A.filter (fun j ↦ j < a)).card = (A.filter (fun j ↦ j < b)).card → a = b := by
    intro A a b ha hb hcard
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hsub : insert a (A.filter (fun j ↦ j < a)) ⊆ A.filter (fun j ↦ j < b) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
        rcases hx with rfl | ⟨hxA, hxa⟩
        · exact ⟨ha, hlt⟩
        · exact ⟨hxA, lt_trans hxa hlt⟩
      have hnot : a ∉ A.filter (fun j ↦ j < a) := by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hle
      omega
    · rfl
    · have hsub : insert b (A.filter (fun j ↦ j < b)) ⊆ A.filter (fun j ↦ j < a) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
        rcases hx with rfl | ⟨hxA, hxb⟩
        · exact ⟨hb, hgt⟩
        · exact ⟨hxA, lt_trans hxb hgt⟩
      have hnot : b ∉ A.filter (fun j ↦ j < b) := by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hle
      omega
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    by_cases ha : a ∈ unionS <;> by_cases hb : b ∈ unionS
    · rcases Finset.mem_biUnion.mp ha with ⟨ra, _, hra⟩
      rcases Finset.mem_biUnion.mp hb with ⟨rb, _, hrb⟩
      rw [hrank_mem hra, hrank_mem hrb] at hab
      rcases lt_trichotomy ra rb with hlt | rfl | hgt
      · have h1 := hfilter_lt_card (S ra) hra
        have h2 := hoffset_mono hlt
        omega
      · exact hfilter_inj (S ra) hra hrb (by omega)
      · have h1 := hfilter_lt_card (S rb) hrb
        have h2 := hoffset_mono hgt
        omega
    · rcases Finset.mem_biUnion.mp ha with ⟨ra, _, hra⟩
      rw [hrank_mem hra, hrank_notMem hb] at hab
      have h1 := hfilter_lt_card (S ra) hra
      have h2 := hoffset_le_total ra
      omega
    · rcases Finset.mem_biUnion.mp hb with ⟨rb, _, hrb⟩
      rw [hrank_notMem ha, hrank_mem hrb] at hab
      have h1 := hfilter_lt_card (S rb) hrb
      have h2 := hoffset_le_total rb
      omega
    · rw [hrank_notMem ha, hrank_notMem hb] at hab
      have harem : a ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
      have hbrem : b ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
      exact hfilter_inj rem harem hbrem (by omega)
  let f : Fin n → Fin n := fun i ↦ ⟨rank i, hrank_lt i⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact hrank_inj (congrArg Fin.val hab)
  let π₂ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  let L : Fin p → ℕ := fun r ↦ if (S r).Nonempty then offset r else offset r + 1
  let U : Fin p → ℕ := fun r ↦ if (S r).Nonempty then offset r + (S r).card - 1 else offset r
  refine ⟨π₂, L, U, fun r i ↦ ?_⟩
  have hpi : (π₂ i).val = rank i := rfl
  rw [hpi]
  dsimp only [L, U]
  split_ifs with hne
  · have hpos : 0 < (S r).card := hne.card_pos
    constructor
    · intro hi
      rw [hrank_mem hi]
      have hlt := hfilter_lt_card (S r) hi
      omega
    · rintro ⟨hlow, hhigh⟩
      by_contra hnot
      by_cases hi_u : i ∈ unionS
      · rcases Finset.mem_biUnion.mp hi_u with ⟨r', _, hir'⟩
        have hrne : r' ≠ r := fun heq ↦ hnot (heq ▸ hir')
        rw [hrank_mem hir'] at hlow hhigh
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · have h1 := hfilter_lt_card (S r') hir'
          have h2 := hoffset_mono hlt
          omega
        · have h2 := hoffset_mono hgt
          omega
      · rw [hrank_notMem hi_u] at hhigh
        have h2 := hoffset_le_total r
        omega
  · exact ⟨fun hi ↦ absurd ⟨i, hi⟩ hne, fun h ↦ by omega⟩

/-- Under reliability permutation `π₁` (`e = z ∘ π₁.symm`) and interval permutation `π₂`, the
number of errors in `S` equals the number of support indices `i` of `z` whose mapped position
`π₂ (π₁ i)` lies in `[L, U]`. -/
theorem card_inter_errSupport_perm_eq {n : ℕ} (S : Finset (Fin n)) (L U : ℕ)
    (π₁ π₂ : Equiv.Perm (Fin n)) (hS : ∀ i : Fin n, i ∈ S ↔ L ≤ (π₂ i).val ∧ (π₂ i).val ≤ U)
    (z : Fin n → ZMod 2) :
    (S ∩ errSupport (z ∘ π₁.symm)).card =
      ((errSupport z).filter (fun i ↦ L ≤ (π₂ (π₁ i)).val ∧ (π₂ (π₁ i)).val ≤ U)).card := by
  symm
  refine Finset.card_bij (fun i _ ↦ π₁ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, mem_errSupport, Finset.mem_inter, Function.comp_apply,
      Equiv.symm_apply_apply] at hi ⊢
    exact ⟨(hS (π₁ i)).mpr hi.2, hi.1⟩
  · intro a _ b _ hab
    exact π₁.injective hab
  · intro k hk
    simp only [Finset.mem_inter, mem_errSupport, Function.comp_apply] at hk
    refine ⟨π₁.symm k, ?_, Equiv.apply_symm_apply π₁ k⟩
    simp only [Finset.mem_filter, mem_errSupport, Equiv.apply_symm_apply]
    exact ⟨hk.2, (hS k).mp hk.1⟩

/-- Parity constraint on `e = z ∘ π₁.symm` expressed via the composed permutation `π₂ ∘ π₁` and
interval `[L, U]`. -/
theorem parityConstraint_perm_iff {n : ℕ} (S : Finset (Fin n)) (L U : ℕ)
    (π₁ π₂ : Equiv.Perm (Fin n)) (hS : ∀ i : Fin n, i ∈ S ↔ L ≤ (π₂ i).val ∧ (π₂ i).val ≤ U)
    (b : ZMod 2) (z : Fin n → ZMod 2) :
    parityConstraint S b (z ∘ π₁.symm) ↔
      (((errSupport z).filter
        (fun i ↦ L ≤ (π₂ (π₁ i)).val ∧ (π₂ (π₁ i)).val ≤ U)).card : ZMod 2) = b := by
  rw [parityConstraint_iff, card_inter_errSupport_perm_eq S L U π₁ π₂ hS z]

/-! #### Example 1 (`ex:h1_subset_h2` and Eq. (11)) -/

/-- First parity-check row `h_{j₁} = [1, 1, 1, 1, 0, 1, 1, 0]` in Example 1. -/
def ex1Row1 : Fin 8 → ZMod 2 := ![1, 1, 1, 1, 0, 1, 1, 0]

/-- Second parity-check row `h_{j₂} = [0, 1, 0, 1, 0, 0, 1, 0]` in Example 1. -/
def ex1Row2 : Fin 8 → ZMod 2 := ![0, 1, 0, 1, 0, 0, 1, 0]

/-- Interval permutation `π₂` of Eq. (11) mapping `{4, 7, 0, 2, 5, 1, 3, 6}` (0-based for
`{5, 8, 1, 3, 6, 2, 4, 7}`) onto `{0, 1, 2, 3, 4, 5, 6, 7}`. -/
def ex1Perm2 : Equiv.Perm (Fin 8) where
  toFun := ![2, 5, 3, 6, 0, 4, 7, 1]
  invFun := ![4, 7, 0, 2, 5, 1, 3, 6]
  left_inv := by decide
  right_inv := by decide

/-- In Example 1, `errSupport ex1Row2 ⊆ errSupport ex1Row1`. -/
theorem ex1_errSupport_subset : errSupport ex1Row2 ⊆ errSupport ex1Row1 := by
  decide

/-- In Example 1, `errSupport (ex1Row1 + ex1Row2) = {0, 2, 5}` (0-based for `{1, 3, 6}`). -/
theorem ex1_errSupport_add : errSupport (ex1Row1 + ex1Row2) = {0, 2, 5} := by
  decide

/-- In Example 1, `errSupport ex1Row2 = {1, 3, 6}` (0-based for `{2, 4, 7}`). -/
theorem ex1_errSupport_row2 : errSupport ex1Row2 = {1, 3, 6} := by
  decide

/-- Under `ex1Perm2`, `errSupport (ex1Row1 + ex1Row2)` corresponds to the interval `[2, 4]`. -/
theorem ex1_mem_diff_iff_interval (i : Fin 8) :
    i ∈ errSupport (ex1Row1 + ex1Row2) ↔ 2 ≤ (ex1Perm2 i).val ∧ (ex1Perm2 i).val ≤ 4 := by
  fin_cases i <;> decide

/-- Under `ex1Perm2`, `errSupport ex1Row2` corresponds to the interval `[5, 7]`. -/
theorem ex1_mem_row2_iff_interval (i : Fin 8) :
    i ∈ errSupport ex1Row2 ↔ 5 ≤ (ex1Perm2 i).val ∧ (ex1Perm2 i).val ≤ 7 := by
  fin_cases i <;> decide

/-- In Example 1, the joint syndrome parity constraints `s_{j₁}(0) = 1` and `s_{j₂}(0) = 0` hold
if and only if `errSupport e` has odd intersection with `[2, 4]` and even intersection with
`[5, 7]` under `ex1Perm2`. -/
theorem example1_joint_parity_iff (e : Fin 8 → ZMod 2) :
    parityConstraint (errSupport ex1Row1) 1 e ∧ parityConstraint (errSupport ex1Row2) 0 e ↔
      Odd ((errSupport e).filter (fun i ↦ 2 ≤ (ex1Perm2 i).val ∧ (ex1Perm2 i).val ≤ 4)).card ∧
        Even ((errSupport e).filter
          (fun i ↦ 5 ≤ (ex1Perm2 i).val ∧ (ex1Perm2 i).val ≤ 7)).card := by
  rw [parityConstraint_two_rows_iff ex1_errSupport_subset 1 0 e]
  have h10 : (1 + 0 : ZMod 2) = 1 := by decide
  rw [h10, parityConstraint_one_iff_odd, parityConstraint_zero_iff_even]
  have hcard1 :
      (errSupport (ex1Row1 + ex1Row2) ∩ errSupport e).card =
        ((errSupport e).filter (fun i ↦ 2 ≤ (ex1Perm2 i).val ∧ (ex1Perm2 i).val ≤ 4)).card := by
    congr 1
    ext i
    simp only [Finset.mem_inter, Finset.mem_filter, ex1_mem_diff_iff_interval, and_comm]
  have hcard2 :
      (errSupport ex1Row2 ∩ errSupport e).card =
        ((errSupport e).filter (fun i ↦ 5 ≤ (ex1Perm2 i).val ∧ (ex1Perm2 i).val ≤ 7)).card := by
    congr 1
    ext i
    simp only [Finset.mem_inter, Finset.mem_filter, ex1_mem_row2_iff_interval, and_comm]
  rw [hcard1, hcard2]

end LocationAndParity

/-! ### Section 3.3: Progressive evaluation of constraints (Eqs. (13)--(14), Figure 2, Example 2) -/

section ProgressiveEvaluation

/-- Partial interval parity `s_j^*(e)` over a subset `Z` of reliability-ordered support indices,
counting modulo `2` how many elements `i ∈ Z` satisfy `inInterval i = true`. -/
def intervalParity {n : ℕ} (inInterval : Fin n → Bool) (Z : Finset (Fin n)) : ZMod 2 :=
  ((Z.filter (fun i ↦ inInterval i = true)).card : ZMod 2)

/-- Definitional unfolding of `intervalParity`. -/
theorem intervalParity_def {n : ℕ} (inInterval : Fin n → Bool) (Z : Finset (Fin n)) :
    intervalParity inInterval Z = ((Z.filter (fun i ↦ inInterval i = true)).card : ZMod 2) :=
  rfl

/-- `intervalParity` on the empty set is `0`. -/
@[simp]
theorem intervalParity_empty {n : ℕ} (inInterval : Fin n → Bool) :
    intervalParity inInterval ∅ = 0 := by
  simp [intervalParity_def]

/-- `intervalParity` on a singleton `{i}` is `1` if `inInterval i = true` and `0` otherwise. -/
theorem intervalParity_singleton {n : ℕ} (inInterval : Fin n → Bool) (i : Fin n) :
    intervalParity inInterval {i} = if inInterval i then 1 else 0 := by
  rw [intervalParity_def]
  by_cases hi : inInterval i = true
  · simp [Finset.filter_singleton, hi]
  · simp [Finset.filter_singleton, hi]

/-- Inserting a fresh element `i ∉ Z` updates `intervalParity` by adding `1` in `ZMod 2` if and
only if `inInterval i = true`. -/
theorem intervalParity_insert {n : ℕ} (inInterval : Fin n → Bool) {Z : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ Z) :
    intervalParity inInterval (insert i Z) =
      intervalParity inInterval Z + if inInterval i then 1 else 0 := by
  rw [intervalParity_def, intervalParity_def, Finset.filter_insert]
  split_ifs with hcond
  · have hnot : i ∉ Z.filter (fun j ↦ inInterval j = true) := by simp [hi]
    rw [Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
  · simp

/-- When `inInterval i` tests whether `L ≤ (π₂ (π₁ i)).val ≤ U`, `intervalParity` on
`errSupport z` equals the left-hand side of `parityConstraint S b (z ∘ π₁.symm)`. -/
theorem intervalParity_eq_card_inter {n : ℕ} (S : Finset (Fin n)) (L U : ℕ)
    (π₁ π₂ : Equiv.Perm (Fin n)) (hS : ∀ i : Fin n, i ∈ S ↔ L ≤ (π₂ i).val ∧ (π₂ i).val ≤ U)
    (z : Fin n → ZMod 2) :
    intervalParity (fun i ↦ decide (L ≤ (π₂ (π₁ i)).val ∧ (π₂ (π₁ i)).val ≤ U))
        (errSupport z) =
      ((S ∩ errSupport (z ∘ π₁.symm)).card : ZMod 2) := by
  rw [intervalParity_def, card_inter_errSupport_perm_eq S L U π₁ π₂ hS z]
  simp only [decide_eq_true_eq]

/-- Progressive evaluation formula (Eq. (14)): inserting two distinct fresh elements
`i₁, i₂ ∉ ZStar` updates `intervalParity` by
`(if inInterval i₁ then 1 else 0) + (if inInterval i₂ then 1 else 0)` in `ZMod 2`. -/
theorem intervalParity_insert_two {n : ℕ} (inInterval : Fin n → Bool)
    {ZStar : Finset (Fin n)} {i₁ i₂ : Fin n}
    (hne : i₁ ≠ i₂) (hi₁ : i₁ ∉ ZStar) (hi₂ : i₂ ∉ ZStar) :
    intervalParity inInterval (insert i₁ (insert i₂ ZStar)) =
      intervalParity inInterval ZStar +
        (if inInterval i₁ then 1 else 0) + (if inInterval i₂ then 1 else 0) := by
  have hi₁' : i₁ ∉ insert i₂ ZStar := by simp [hne, hi₁]
  rw [intervalParity_insert inInterval hi₁', intervalParity_insert inInterval hi₂]
  abel

/-- Three-case form of Eq. (14): `intervalParity` on `insert i₁ (insert i₂ ZStar)` equals
`intervalParity inInterval ZStar` when both or neither of `i₁, i₂` lie in the interval, and
`intervalParity inInterval ZStar + 1` when exactly one lies in the interval. -/
theorem intervalParity_insert_two_cases {n : ℕ} (inInterval : Fin n → Bool)
    {ZStar : Finset (Fin n)} {i₁ i₂ : Fin n}
    (hne : i₁ ≠ i₂) (hi₁ : i₁ ∉ ZStar) (hi₂ : i₂ ∉ ZStar) :
    (inInterval i₁ = true ∧ inInterval i₂ = true →
        intervalParity inInterval (insert i₁ (insert i₂ ZStar)) =
          intervalParity inInterval ZStar) ∧
      ((inInterval i₁ = true ↔ inInterval i₂ = false) →
        intervalParity inInterval (insert i₁ (insert i₂ ZStar)) =
          intervalParity inInterval ZStar + 1) ∧
      (inInterval i₁ = false ∧ inInterval i₂ = false →
        intervalParity inInterval (insert i₁ (insert i₂ ZStar)) =
          intervalParity inInterval ZStar) := by
  rw [intervalParity_insert_two inInterval hne hi₁ hi₂]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    simp only [h1, h2, ↓reduceIte]
    calc
      intervalParity inInterval ZStar + 1 + 1
          = intervalParity inInterval ZStar + ((1 : ZMod 2) + 1) := by abel
      _ = intervalParity inInterval ZStar := by rw [zmod2_add_self, add_zero]
  · intro hxor
    cases hb₁ : inInterval i₁ <;> cases hb₂ : inInterval i₂
    · exact absurd (hxor.mpr hb₂) (by simp [hb₁])
    · simp
    · simp
    · exact absurd (hxor.mp hb₁) (by simp [hb₂])
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- Phase 1 progressive evaluation (Figure 2 vertical transition): splitting an element `m ∉ ZStar`
into two distinct elements `i₁, i₂ ∉ ZStar` computes the child `intervalParity` directly from
the saved partial parity `intervalParity inInterval ZStar`. -/
theorem intervalParity_phase1_split {n : ℕ} (inInterval : Fin n → Bool)
    {ZStar : Finset (Fin n)} {m i₁ i₂ : Fin n}
    (hm : m ∉ ZStar) (hne : i₁ ≠ i₂) (hi₁ : i₁ ∉ ZStar) (hi₂ : i₂ ∉ ZStar) :
    intervalParity inInterval (insert m ZStar) =
        intervalParity inInterval ZStar + (if inInterval m then 1 else 0) ∧
      intervalParity inInterval (insert i₁ (insert i₂ ZStar)) =
        intervalParity inInterval ZStar +
          (if inInterval i₁ then 1 else 0) + (if inInterval i₂ then 1 else 0) :=
  ⟨intervalParity_insert inInterval hm, intervalParity_insert_two inInterval hne hi₁ hi₂⟩

/-- Phase 2 progressive evaluation (Figure 2 horizontal transition): replacing `{a, b}` by
alternative pair `{i₁, i₂}` over the same unchanged prefix `ZStar` reuses
`intervalParity inInterval ZStar`. -/
theorem intervalParity_phase2_swap {n : ℕ} (inInterval : Fin n → Bool)
    {ZStar : Finset (Fin n)} {a b i₁ i₂ : Fin n}
    (hab : a ≠ b) (ha : a ∉ ZStar) (hb : b ∉ ZStar)
    (hne : i₁ ≠ i₂) (hi₁ : i₁ ∉ ZStar) (hi₂ : i₂ ∉ ZStar) :
    intervalParity inInterval (insert a (insert b ZStar)) =
        intervalParity inInterval ZStar +
          (if inInterval a then 1 else 0) + (if inInterval b then 1 else 0) ∧
      intervalParity inInterval (insert i₁ (insert i₂ ZStar)) =
        intervalParity inInterval ZStar +
          (if inInterval i₁ then 1 else 0) + (if inInterval i₂ then 1 else 0) :=
  ⟨intervalParity_insert_two inInterval hab ha hb,
    intervalParity_insert_two inInterval hne hi₁ hi₂⟩

/-! #### Example 2 (`ex:partitions_w_L=11` and Figure 2) -/

/-- Reliability permutation `π₁ : {1,...,8} → {8,1,5,6,3,7,2,4}` in Example 2 (0-based on
`Fin 8`: `[7, 0, 4, 5, 2, 6, 1, 3]`). -/
def ex2Perm1 : Equiv.Perm (Fin 8) where
  toFun := ![7, 0, 4, 5, 2, 6, 1, 3]
  invFun := ![1, 6, 4, 7, 2, 3, 5, 0]
  left_inv := by decide
  right_inv := by decide

private theorem ex2_card_distincts_11 : (Nat.Partition.distincts 11).card = 12 := by
  have heq : boundedDistinctPartitions 11 11 = Nat.Partition.distincts 11 := by
    ext p
    simp only [mem_boundedDistinctPartitions, Nat.Partition.distincts, Finset.mem_filter,
      Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _ x hx
    exact Nat.Partition.le_of_mem_parts hx
  rw [← heq, ← card_logisticWeight_eq_card_boundedDistinctPartitions 11 11]
  decide

private theorem ex2_card_bounded_8_11 : (boundedDistinctPartitions 8 11).card = 9 := by
  rw [← card_logisticWeight_eq_card_boundedDistinctPartitions 8 11]
  decide

private theorem ex2_vec_finset_iff (z : Fin 8 → ZMod 2) (hz : logisticWeight z = 11) :
    ((errSupport ex1Row2 ∩ errSupport (z ∘ ex2Perm1.symm)).card : ZMod 2) = 0 ↔
      errSupport z = {1, 3, 4} ∨ errSupport z = {0, 1, 2, 4} := by
  have hzero :
      (Finset.univ.filter (fun w : Fin 8 → ZMod 2 ↦
        decide (logisticWeight w = 11 ∧
          ¬ (((errSupport ex1Row2 ∩ errSupport (w ∘ ex2Perm1.symm)).card : ZMod 2) = 0 ↔
            errSupport w = {1, 3, 4} ∨ errSupport w = {0, 1, 2, 4})))).card = 0 := by
    decide
  have hemp := Finset.card_eq_zero.mp hzero
  have hnotmem : z ∉ Finset.univ.filter _ := hemp ▸ Finset.notMem_empty z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
    not_not] at hnotmem
  exact hnotmem hz

private theorem mem_fin8_iff_exists_val (S : Finset (Fin 8)) (k : Fin 8) :
    k ∈ S ↔ ∃ a ∈ S, a.val = k.val :=
  ⟨fun hk ↦ ⟨k, hk, rfl⟩, fun ⟨_, ha, hval⟩ ↦ Fin.ext hval ▸ ha⟩

private theorem ex2_map_eq_542_iff (S : Finset (Fin 8)) :
    S.val.map (fun i : Fin 8 ↦ i.val + 1) = {5, 4, 2} ↔ S = {1, 3, 4} := by
  have hnodup1 : (S.val.map (fun i : Fin 8 ↦ i.val + 1)).Nodup :=
    S.nodup.map (fun a b hab ↦ Fin.ext (by omega))
  have hnodup2 : ({5, 4, 2} : Multiset ℕ).Nodup := by decide
  rw [Multiset.Nodup.ext hnodup1 hnodup2, Finset.ext_iff]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hall i
    have hmem := hall (i.val + 1)
    rw [mem_fin8_iff_exists_val]
    fin_cases i <;> simpa using hmem
  · intro hS x
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hS] at hi
      fin_cases i <;> simp at hi <;> decide
    · intro hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with h5 | h4 | h2
      · rw [h5]; exact ⟨4, (hS 4).mpr (by decide), rfl⟩
      · rw [h4]; exact ⟨3, (hS 3).mpr (by decide), rfl⟩
      · rw [h2]; exact ⟨1, (hS 1).mpr (by decide), rfl⟩

private theorem ex2_map_eq_5321_iff (S : Finset (Fin 8)) :
    S.val.map (fun i : Fin 8 ↦ i.val + 1) = {5, 3, 2, 1} ↔ S = {0, 1, 2, 4} := by
  have hnodup1 : (S.val.map (fun i : Fin 8 ↦ i.val + 1)).Nodup :=
    S.nodup.map (fun a b hab ↦ Fin.ext (by omega))
  have hnodup2 : ({5, 3, 2, 1} : Multiset ℕ).Nodup := by decide
  rw [Multiset.Nodup.ext hnodup1 hnodup2, Finset.ext_iff]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hall i
    have hmem := hall (i.val + 1)
    rw [mem_fin8_iff_exists_val]
    fin_cases i <;> simpa using hmem
  · intro hS x
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hS] at hi
      fin_cases i <;> simp at hi <;> decide
    · intro hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with h5 | h3 | h2 | h1
      · rw [h5]; exact ⟨4, (hS 4).mpr (by decide), rfl⟩
      · rw [h3]; exact ⟨2, (hS 2).mpr (by decide), rfl⟩
      · rw [h2]; exact ⟨1, (hS 1).mpr (by decide), rfl⟩
      · rw [h1]; exact ⟨0, (hS 0).mpr (by decide), rfl⟩

private theorem ex2_vec_iff (z : Fin 8 → ZMod 2) (hz : logisticWeight z = 11) :
    parityConstraint (errSupport ex1Row2) 0 (z ∘ ex2Perm1.symm) ↔
      (errSupport z).val.map (fun i : Fin 8 ↦ i.val + 1) = {5, 4, 2} ∨
        (errSupport z).val.map (fun i : Fin 8 ↦ i.val + 1) = {5, 3, 2, 1} := by
  rw [parityConstraint_iff, ex2_vec_finset_iff z hz, ex2_map_eq_542_iff, ex2_map_eq_5321_iff]

/-- Verification of Example 2 (`n = 8`, `w_L = 11`, constraint `ex1Row2` with syndrome `0`) and
Figure 2:
(a) there are `12` distinct integer partitions of `11`;
(b) `9` of them have all parts bounded above by `8` (excluding `{11}`, `{10, 1}`, and `{9, 2}`);
(c) among those `9` bounded partitions, `e = z ∘ ex2Perm1.symm` satisfies
`parityConstraint (errSupport ex1Row2) 0 e` if and only if the partition has parts `{5, 4, 2}` or
`{5, 3, 2, 1}`, leaving exactly `2` valid partitions. -/
theorem example2_partitions_wL11 :
    (Nat.Partition.distincts 11).card = 12 ∧
      (boundedDistinctPartitions 8 11).card = 9 ∧
      (∀ (p : Nat.Partition 11) (hp : p ∈ boundedDistinctPartitions 8 11),
        parityConstraint (errSupport ex1Row2) 0
            (((orbgrandPartitionEquiv 8 11).symm ⟨p, hp⟩).1 ∘ ex2Perm1.symm) ↔
          p.parts = {5, 4, 2} ∨ p.parts = {5, 3, 2, 1}) ∧
      ((boundedDistinctPartitions 8 11).attach.filter (fun p ↦
        decide (((errSupport ex1Row2 ∩
          errSupport (((orbgrandPartitionEquiv 8 11).symm p).1 ∘ ex2Perm1.symm)).card : ZMod 2) =
            0))).card = 2 := by
  refine ⟨ex2_card_distincts_11, ex2_card_bounded_8_11, ?_, ?_⟩
  · intro p hp
    let z := (orbgrandPartitionEquiv 8 11).symm ⟨p, hp⟩
    have hparts : p.parts = (errSupport z.1).val.map (fun i : Fin 8 ↦ i.val + 1) := by
      have h :=
        congrArg (fun q ↦ q.1.parts) ((orbgrandPartitionEquiv 8 11).apply_symm_apply ⟨p, hp⟩)
      exact h.symm
    rw [hparts]
    exact ex2_vec_iff z.1 z.2
  · have hbij :
        ((boundedDistinctPartitions 8 11).attach.filter (fun p ↦
          decide (((errSupport ex1Row2 ∩
            errSupport (((orbgrandPartitionEquiv 8 11).symm p).1 ∘ ex2Perm1.symm)).card :
              ZMod 2) = 0))).card =
          (Finset.univ.filter (fun z : Fin 8 → ZMod 2 ↦
            decide (logisticWeight z = 11 ∧
              ((errSupport ex1Row2 ∩ errSupport (z ∘ ex2Perm1.symm)).card : ZMod 2) =
                0))).card := by
      symm
      refine Finset.card_bij
        (fun (z : Fin 8 → ZMod 2) (hz : z ∈ Finset.univ.filter _) ↦
          orbgrandPartitionEquiv 8 11
            ⟨z, (of_decide_eq_true (Finset.mem_filter.mp hz).2).1⟩)
        ?_ ?_ ?_
      · intro z hz
        obtain ⟨hw, hpar⟩ := of_decide_eq_true (Finset.mem_filter.mp hz).2
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, decide_eq_true_eq]
        have hsymm :
            ((orbgrandPartitionEquiv 8 11).symm (orbgrandPartitionEquiv 8 11 ⟨z, hw⟩)).1 = z :=
          congrArg Subtype.val ((orbgrandPartitionEquiv 8 11).symm_apply_apply ⟨z, hw⟩)
        rw [hsymm]
        exact hpar
      · intro z₁ hz₁ z₂ hz₂ heq
        exact congrArg Subtype.val ((orbgrandPartitionEquiv 8 11).injective heq)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, decide_eq_true_eq] at hp
        let z := (orbgrandPartitionEquiv 8 11).symm p
        refine ⟨z.1, ?_, (orbgrandPartitionEquiv 8 11).apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact ⟨z.2, hp⟩
    rw [hbij]
    decide

end ProgressiveEvaluation

end Papers.arxiv_2205_11773
