module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajendra Bhatia, Rajesh Sharma, "Extensions
   of the Schur majorisation inequalities", arXiv:2204.11299v1, https://arxiv.org/abs/2204.11299.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11299.ExtremeEigenvalues

/-!
# Trace–Gershgorin Prefix Schur Majorization Strengthening (Theorem 2)

For finite Hermitian matrices over `[RCLike 𝕜]` (`ℝ` and `ℂ`), this module formalizes Theorem 2
and `(2.9)` of Rajendra Bhatia and Rajesh Sharma, "Extensions of the Schur majorisation
inequalities" (`arXiv:2204.11299v1`), proved under standard Lean axioms on the principal submatrix
index set `principalPrefixIndexSet r t = {0, ..., r - 1, t}` (`r ≤ t.1`):

- **Denominator nonnegativity, strict positivity, and zero-denominator guard**:
  `principalPrefix_denom_nonneg`, `principalPrefix_denom_pos`, and
  `sum_norm_sq_eq_zero_of_principalPrefix_denom_eq_zero`.
- **Principal submatrix inequality `(2.9)` and Theorem 2 `(1.9)`**:
  `submatrix_sum_eigenvaluesInc_prefix_le_sub_div`,
  `sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div`,
  `sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div_of_nondiag`, and the literal `t.1 = r`
  coincidence `sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div_of_val_eq`.

## Source correspondence

`main.tex`:
-  (eq. `(2.9)`, repaired index set `{1, ..., r, t}`):
  `submatrix_sum_eigenvaluesInc_prefix_le_sub_div`.
- ,  (Theorem 2, eq. `(1.9)`, repaired index set `{1, ..., r, t}`):
  `sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div`,
  `sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div_of_nondiag`, and
  `sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div_of_val_eq`.
-/

public section

namespace Papers.arxiv_2204_11299

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

section PrincipalPrefixTraceGershgorin

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma submatrix_principalPrefix_offDiagSqSum_last {n r : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (t : Fin n) (ht : r ≤ t.1) :
    (A.submatrix (principalPrefixInsertEmbed t ht)
        (principalPrefixInsertEmbed t ht)).offDiagSqSum (Fin.last r) =
      ∑ s : Fin r, ‖A t ⟨s.1, by omega⟩‖ ^ 2 := by
  rw [offDiagSqSum_def]
  symm
  refine Finset.sum_bij (fun (s : Fin r) _ ↦ s.castSucc) (fun s _ ↦ ?_) ?_ ?_ fun s _ ↦ ?_
  · simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_last, and_true]
    exact Nat.ne_of_lt s.isLt
  · intro a _ b _ hab
    exact Fin.castSucc_injective r hab
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Fin.ext_iff, Fin.val_last,
      and_true] at hj
    refine ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · simp only [submatrix_apply, principalPrefixInsertEmbed_last,
      principalPrefixInsertEmbed_castSucc]

private lemma submatrix_principalPrefix_offDiagRowSum {n r : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (t : Fin n) (ht : r ≤ t.1) (i : Fin (r + 1)) :
    (A.submatrix (principalPrefixInsertEmbed t ht)
        (principalPrefixInsertEmbed t ht)).offDiagRowSum i =
      ∑ s ∈ (principalPrefixIndexSet r t).erase (principalPrefixInsertEmbed t ht i),
        ‖A (principalPrefixInsertEmbed t ht i) s‖ := by
  set f := principalPrefixInsertEmbed t ht
  rw [offDiagRowSum_def, ← image_principalPrefixInsertEmbed t ht]
  refine Finset.sum_bij (fun j _ ↦ f j) (fun j hj ↦ ?_) (fun a _ b _ hab ↦ f.injective hab)
    ?_ (fun _ _ ↦ rfl)
  · rw [Finset.mem_erase] at hj ⊢
    exact ⟨f.injective.ne hj.1, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
  · intro s hs
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨hs_ne, j, rfl⟩ := hs
    refine ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hs_ne (congrArg f h), Finset.mem_univ _⟩, rfl⟩

private lemma submatrix_principalPrefix_inf'_eq {n r : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (t : Fin n) (ht : r ≤ t.1) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ RCLike.re ((A.submatrix (principalPrefixInsertEmbed t ht)
          (principalPrefixInsertEmbed t ht)) i i) -
          (A.submatrix (principalPrefixInsertEmbed t ht)
            (principalPrefixInsertEmbed t ht)).offDiagRowSum i) =
      (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
        (fun i ↦ RCLike.re (A i i) -
          ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖) := by
  set f := principalPrefixInsertEmbed t ht
  have hterm : ∀ i : Fin (r + 1),
      RCLike.re ((A.submatrix f f) i i) - (A.submatrix f f).offDiagRowSum i =
        RCLike.re (A (f i) (f i)) -
          ∑ s ∈ (principalPrefixIndexSet r t).erase (f i), ‖A (f i) s‖ := fun i ↦ by
    rw [submatrix_apply, submatrix_principalPrefix_offDiagRowSum A t ht i]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' (principalPrefixIndexSet_nonempty r t) _ fun i hi ↦ ?_
    rw [← image_principalPrefixInsertEmbed t ht] at hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.inf'_le (fun k ↦ RCLike.re ((A.submatrix f f) k k) -
      (A.submatrix f f).offDiagRowSum k) (Finset.mem_univ j)).trans_eq (hterm j)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    rw [hterm j]
    refine Finset.inf'_le (fun i ↦ RCLike.re (A i i) -
      ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖) ?_
    rw [← image_principalPrefixInsertEmbed t ht]
    exact Finset.mem_image_of_mem f (Finset.mem_univ j)

/-- Nonnegativity of the principal-submatrix Gershgorin denominator on
`principalPrefixIndexSet r t`. -/
theorem principalPrefix_denom_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (r : ℕ) (t : Fin n) :
    0 ≤ RCLike.re (A t t) -
      (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
        (fun i ↦ RCLike.re (A i i) - ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖) := by
  have hmem : t ∈ principalPrefixIndexSet r t := by
    simp only [mem_principalPrefixIndexSet, true_or]
  have hle := Finset.inf'_le
    (fun i ↦ RCLike.re (A i i) - ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖) hmem
  have hsum : 0 ≤ ∑ s ∈ (principalPrefixIndexSet r t).erase t, ‖A t s‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith

/-- Under monotone diagonal real parts and a nonzero off-diagonal entry inside
`principalPrefixIndexSet r t` (with `r ≤ t.1`), the principal-submatrix Gershgorin denominator is
strictly positive. -/
theorem principalPrefix_denom_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (r : ℕ) (t : Fin n)
    (ht : r ≤ t.1) (hmono : Monotone (fun i ↦ RCLike.re (A i i)))
    (hpnd : ∃ i ∈ principalPrefixIndexSet r t,
      ∃ j ∈ principalPrefixIndexSet r t, i ≠ j ∧ A i j ≠ 0) :
    0 < RCLike.re (A t t) -
      (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
        (fun i ↦ RCLike.re (A i i) - ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖) := by
  obtain ⟨i, hi, j, hj, hij, hne⟩ := hpnd
  have hit : i ≤ t := by
    rcases (mem_principalPrefixIndexSet r t i).mp hi with rfl | hir
    · exact le_rfl
    · exact Fin.le_def.mpr (Nat.le_of_lt (lt_of_lt_of_le hir ht))
  have hdiag : RCLike.re (A i i) ≤ RCLike.re (A t t) := hmono hit
  have hj_mem : j ∈ (principalPrefixIndexSet r t).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hsum_pos : 0 < ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hne)
      (Finset.single_le_sum (fun l _ ↦ norm_nonneg (A i l)) hj_mem)
  have hinf_le := Finset.inf'_le
    (fun k ↦ RCLike.re (A k k) - ∑ s ∈ (principalPrefixIndexSet r t).erase k, ‖A k s‖) hi
  linarith

/-- If the principal-submatrix Gershgorin denominator on `principalPrefixIndexSet r t` vanishes
(for `r ≤ t.1`), then the off-diagonal squared norm sum `∑_{s < r} ‖A t s‖ ^ 2` vanishes. -/
theorem sum_norm_sq_eq_zero_of_principalPrefix_denom_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    (r : ℕ) (t : Fin n) (ht : r ≤ t.1)
    (h0 : RCLike.re (A t t) -
      (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
        (fun i ↦ RCLike.re (A i i) - ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖) = 0) :
    ∑ s : Fin r, ‖A t ⟨s.1, by omega⟩‖ ^ 2 = 0 := by
  rw [← submatrix_principalPrefix_offDiagSqSum_last A t ht]
  refine offDiagSqSum_eq_zero_of_diag_sub_inf'_eq_zero
    (A.submatrix (principalPrefixInsertEmbed t ht) (principalPrefixInsertEmbed t ht)) ?_
  rw [submatrix_apply, principalPrefixInsertEmbed_last, submatrix_principalPrefix_inf'_eq A t ht]
  exact h0

/-- Principal-submatrix prefix inequality (eq. `(2.9)`, repaired index set `{0, ..., r - 1, t}`)
for the `(r + 1) × (r + 1)` principal submatrix indexed by `principalPrefixInsertEmbed t ht`. -/
theorem submatrix_sum_eigenvaluesInc_prefix_le_sub_div {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (r : ℕ) (t : Fin n) (ht : r ≤ t.1) :
    ∑ i : Fin r, (hA.submatrix (principalPrefixInsertEmbed t ht)).eigenvaluesInc
        ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ i : Fin r, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        (∑ s : Fin r, ‖A t ⟨s.1, by omega⟩‖ ^ 2) /
          (RCLike.re (A t t) -
            (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
              (fun i ↦ RCLike.re (A i i) -
                ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖)) := by
  have hP : (A.submatrix (principalPrefixInsertEmbed t ht)
      (principalPrefixInsertEmbed t ht)).IsHermitian :=
    hA.submatrix (principalPrefixInsertEmbed t ht)
  have h28 := sum_eigenvaluesInc_init_le_sum_diag_sub_div hP
  have hlhs : ∑ i : Fin r, hP.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ =
      ∑ i : Fin (r + 1 - 1), hP.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  have hlast : (⟨(r + 1) - 1, Nat.sub_lt (Nat.succ_pos r) zero_lt_one⟩ : Fin (r + 1)) =
      Fin.last r := Fin.ext rfl
  have hsq : (A.submatrix (principalPrefixInsertEmbed t ht)
      (principalPrefixInsertEmbed t ht)).offDiagSqSum
      ⟨(r + 1) - 1, Nat.sub_lt (Nat.succ_pos r) zero_lt_one⟩ =
      ∑ s : Fin r, ‖A t ⟨s.1, by omega⟩‖ ^ 2 := by
    rw [hlast]
    exact submatrix_principalPrefix_offDiagSqSum_last A t ht
  have hlast_diag :
      RCLike.re ((A.submatrix (principalPrefixInsertEmbed t ht)
          (principalPrefixInsertEmbed t ht))
        ⟨(r + 1) - 1, Nat.sub_lt (Nat.succ_pos r) zero_lt_one⟩
        ⟨(r + 1) - 1, Nat.sub_lt (Nat.succ_pos r) zero_lt_one⟩) = RCLike.re (A t t) := by
    rw [hlast, submatrix_apply, principalPrefixInsertEmbed_last]
  have hinf := submatrix_principalPrefix_inf'_eq A t ht
  rw [hlhs]
  rw [sum_diag_submatrix_principalPrefix A t ht, hsq, hlast_diag, hinf] at h28
  exact h28

/-- **Prefix Schur majorization strengthening (Theorem 2, eq. `(1.9)`, repaired index set
`{0, ..., r - 1, t}`)**: for any Hermitian matrix `A` and `r ≤ t.1`, the sum of the `r` smallest
eigenvalues of `A` is bounded above by `∑_{i < r} re a_{ii}` minus the trace–Gershgorin
correction on `principalPrefixIndexSet r t`. -/
theorem sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (r : ℕ) (t : Fin n) (ht : r ≤ t.1) :
    ∑ i : Fin r, hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ i : Fin r, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        (∑ s : Fin r, ‖A t ⟨s.1, by omega⟩‖ ^ 2) /
          (RCLike.re (A t t) -
            (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
              (fun i ↦ RCLike.re (A i i) -
                ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖)) :=
  (sum_eigenvaluesInc_prefix_le_submatrix hA t ht).trans
    (submatrix_sum_eigenvaluesInc_prefix_le_sub_div hA r t ht)

/-- **Prefix Schur majorization strengthening under standing monotone-diagonal and non-diagonal
principal-submatrix hypotheses**: under `hmono` and `hpnd`, the principal-submatrix Gershgorin
denominator is strictly positive and eq. `(1.9)` holds. -/
theorem sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div_of_nondiag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (r : ℕ) (t : Fin n) (ht : r ≤ t.1)
    (hmono : Monotone (fun i ↦ RCLike.re (A i i)))
    (hpnd : ∃ i ∈ principalPrefixIndexSet r t,
      ∃ j ∈ principalPrefixIndexSet r t, i ≠ j ∧ A i j ≠ 0) :
    0 < RCLike.re (A t t) -
        (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
          (fun i ↦ RCLike.re (A i i) -
            ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖) ∧
      ∑ i : Fin r, hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
        ∑ i : Fin r, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
          (∑ s : Fin r, ‖A t ⟨s.1, by omega⟩‖ ^ 2) /
            (RCLike.re (A t t) -
              (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
                (fun i ↦ RCLike.re (A i i) -
                  ∑ s ∈ (principalPrefixIndexSet r t).erase i, ‖A i s‖)) :=
  ⟨principalPrefix_denom_pos A r t ht hmono hpnd,
    sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div hA r t ht⟩

/-- When `t.1 = r` (1-based `t = r + 1`), the repaired prefix bound coincides identically with the
literal formula summing off-diagonal moduli over `{0, ..., r} \ {i}`. -/
theorem sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div_of_val_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (r : ℕ) (t : Fin n) (ht : t.1 = r) :
    ∑ i : Fin r, hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; omega⟩ ≤
      ∑ i : Fin r, RCLike.re (A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) -
        (∑ s : Fin r, ‖A t ⟨s.1, by omega⟩‖ ^ 2) /
          (RCLike.re (A t t) -
            (principalPrefixIndexSet r t).inf' (principalPrefixIndexSet_nonempty r t)
              (fun i ↦ RCLike.re (A i i) -
                ∑ s ∈ (Finset.univ.filter fun s : Fin n ↦ s.1 < r + 1).erase i, ‖A i s‖)) := by
  simpa only [← principalPrefixIndexSet_eq_filter_lt_succ r ht] using
    sum_eigenvaluesInc_prefix_le_sub_offDiagSqSum_div hA r t (le_of_eq ht.symm)

end PrincipalPrefixTraceGershgorin

end Papers.arxiv_2204_11299
