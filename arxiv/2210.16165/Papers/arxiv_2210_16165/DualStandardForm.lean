module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manish K Gupta, "On Modular Gray Map", arXiv:2210.16165 (v1), https://arxiv.org/abs/2210.16165.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_16165.PBasis

/-!
# Dual Standard-Form Generator Matrices over $\mathbb{Z}_{p^s}$

This file formalizes the explicit back-substitution generator matrix $H$ for the Euclidean dual of
a standard-form linear code over `ZMod (p ^ s)` and the associated dual cardinality and exponent
identities from Section 2 of Manish K Gupta, *On Modular Gray Map* (`arXiv:2210.16165v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16165.DualStandardRow`, `Papers.arxiv_2210_16165.dualBackSubBlock`,
  `Papers.arxiv_2210_16165.dualStandardFormMatrix`: row index type, recursive back-substitution
  blocks, and generator matrix for the Euclidean dual of a standard-form code.
* `Papers.arxiv_2210_16165.standardFormMatrix_mul_dualStandardFormMatrix_transpose`:
  orthogonality relation `standardFormMatrix p s k A * (dualStandardFormMatrix p s k A)ᵀ = 0`.
* `Papers.arxiv_2210_16165.standardFormPExponent_add_dual`,
  `Papers.arxiv_2210_16165.sub_standardFormPExponent_eq_sum`: additive and subtractive
  identities between `standardFormPExponent s k` and `∑ i : Fin s, (i.val + 1) * k i.succ`.
* `Papers.arxiv_2210_16165.euclideanDual_ringGeneratedBy_standardForm`: equality between the
  Euclidean dual of `ringGeneratedBy (standardFormMatrix p s k A)` and
  `ringGeneratedBy (dualStandardFormMatrix p s k A)`.
* `Papers.arxiv_2210_16165.card_euclideanDual_ringGeneratedBy_standardForm`,
  `Papers.arxiv_2210_16165.card_euclideanDual_ringGeneratedBy_standardForm_eq_pow`: cardinality
  of the Euclidean dual of a standard-form code in subtraction and explicit sum forms.

## Source correspondence

* `mgray.tex` (`arXiv:2210.16165v1`):
  * Lines 253–267: dual generator matrix `H` for the Euclidean dual `C^⊥` of a standard-form code,
    dual cardinality `|C^⊥| = p ^ (s n - k)`, and exponent identity `s n - k = ∑_{i=1}^s i k_i`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_16165

open Matrix

/-! ### Dual standard-form generator matrix and Euclidean duality -/

section DualStandardForm

/-- Row index type `(i : Fin s) × Fin (k i.castSucc.rev)` for the dual standard-form generator
matrix, where `i.castSucc.rev.val = s - i.val`. -/
abbrev DualStandardRow (s : ℕ) (k : Fin (s + 1) → ℕ) := (i : Fin s) × Fin (k i.castSucc.rev)

/-- Explicit back-substitution blocks defining the dual generator matrix associated with
`standardFormMatrix p s k A`. -/
def dualBackSubBlock (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    (i : Fin s) (j : Fin (s + 1)) :
    Matrix (Fin (k i.castSucc.rev)) (Fin (k j)) (ZMod (p ^ s)) :=
  if hgt : i.castSucc.rev.val < j.val then 0
  else if j = i.castSucc.rev then Matrix.of fun r c ↦ if r.val = c.val then 1 else 0
  else - ∑ j' : Fin (s + 1),
    if hj' : j.val < j'.val then dualBackSubBlock p s k A i j' * (A ⟨j.val, by omega⟩ j' hj')ᵀ
    else 0
termination_by s - j.val
decreasing_by omega

/-- Blocks `dualBackSubBlock p s k A i j` vanish to the right of the anti-diagonal block
(`i.castSucc.rev.val < j.val`). -/
theorem dualBackSubBlock_of_gt (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    {i : Fin s} {j : Fin (s + 1)} (hgt : i.castSucc.rev.val < j.val) :
    dualBackSubBlock p s k A i j = 0 := by
  rw [dualBackSubBlock, dite_eq_left_of_eq_true (eq_true hgt)]

/-- Anti-diagonal block `dualBackSubBlock p s k A i i.castSucc.rev` is the identity matrix. -/
@[simp]
theorem dualBackSubBlock_self (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    (i : Fin s) :
    dualBackSubBlock p s k A i i.castSucc.rev = Matrix.of fun r c ↦ if r = c then 1 else 0 := by
  rw [dualBackSubBlock]; simp [Fin.ext_iff]

/-- Recurrence formula for `dualBackSubBlock p s k A i j` to the left of the anti-diagonal block
(`j.val < i.castSucc.rev.val`). -/
theorem dualBackSubBlock_of_lt (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    {i : Fin s} {j : Fin (s + 1)} (hlt : j.val < i.castSucc.rev.val) :
    dualBackSubBlock p s k A i j = - ∑ j' : Fin (s + 1),
      if hj' : j.val < j'.val then dualBackSubBlock p s k A i j' * (A ⟨j.val, by omega⟩ j' hj')ᵀ
      else 0 := by
  rw [dualBackSubBlock]
  have h1 : ¬ s - i.val < j.val := by
    have hrev : i.castSucc.rev.val = s - i.val := by simp [Fin.val_rev]
    omega
  have h2 : j ≠ i.castSucc.rev := fun h ↦ by subst h; simp at hlt
  simp [h1, h2]

private lemma dualBackSubBlock_apply_of_eq (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    {i : Fin s} {j : Fin (s + 1)} (heq : j = i.castSucc.rev)
    (r : Fin (k i.castSucc.rev)) (c : Fin (k j)) :
    dualBackSubBlock p s k A i j r c = if r.val = c.val then 1 else 0 := by
  subst heq; simp [Fin.ext_iff]

/-- Dual standard-form generator matrix constructed explicitly via back-substitution from
`standardFormMatrix p s k A`. -/
def dualStandardFormMatrix (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    Matrix (DualStandardRow s k) (StandardCol s k) (ZMod (p ^ s)) :=
  Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦ (p : ZMod (p ^ s)) ^ i.val * dualBackSubBlock p s k A i j r c

/-- Entry formula for `dualStandardFormMatrix p s k A`. -/
@[simp]
theorem dualStandardFormMatrix_apply (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    (i : Fin s) (r : Fin (k i.castSucc.rev)) (j : Fin (s + 1)) (c : Fin (k j)) :
    dualStandardFormMatrix p s k A ⟨i, r⟩ ⟨j, c⟩ =
      (p : ZMod (p ^ s)) ^ i.val * dualBackSubBlock p s k A i j r c :=
  (rfl)

/-- Every row of `standardFormMatrix p s k A` is orthogonal to every row of
`dualStandardFormMatrix p s k A` under the standard dot product over `ZMod (p ^ s)`. -/
theorem standardFormMatrix_mul_dualStandardFormMatrix_transpose (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    standardFormMatrix p s k A * (dualStandardFormMatrix p s k A)ᵀ = 0 := by
  ext ⟨u, a⟩ ⟨i, r⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sigma]
  rcases lt_trichotomy u.val i.castSucc.rev.val with hlt | heq | hgt
  · have hterm (j : Fin (s + 1)) : ∑ c : Fin (k j), standardFormMatrix p s k A ⟨u, a⟩ ⟨j, c⟩ *
        dualStandardFormMatrix p s k A ⟨i, r⟩ ⟨j, c⟩ =
        (p : ZMod (p ^ s)) ^ u.val * (p : ZMod (p ^ s)) ^ i.val *
          ((if j = u.castSucc then dualBackSubBlock p s k A i u.castSucc r a else 0) +
            if hju : u.val < j.val then (dualBackSubBlock p s k A i j * (A u j hju)ᵀ) r a
            else 0) := by
      rcases lt_trichotomy u.val j.val with hju | hjeq | hjgt
      · have hne : j ≠ u.castSucc := fun h ↦ by subst h; simp at hju
        simp only [hne, ↓reduceIte, zero_add, hju, ↓reduceDIte, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [standardFormMatrix_apply_of_lt p s k A hju, dualStandardFormMatrix_apply]; ring
      · have hj' : j = u.castSucc := Fin.ext (by simp [hjeq]); subst hj'
        simp only [↓reduceIte, Fin.val_castSucc, lt_self_iff_false, ↓reduceDIte, add_zero,
          standardFormMatrix_apply_castSucc, dualStandardFormMatrix_apply]
        have h1 : ∀ c : Fin (k u.castSucc),
            (if a = c then (p : ZMod (p ^ s)) ^ u.val else 0) *
              ((p : ZMod (p ^ s)) ^ i.val * dualBackSubBlock p s k A i u.castSucc r c) =
            if c = a then (p : ZMod (p ^ s)) ^ u.val * (p : ZMod (p ^ s)) ^ i.val *
              dualBackSubBlock p s k A i u.castSucc r a else 0 := fun c ↦ by
          by_cases hca : a = c
          · subst hca; simp only [↓reduceIte]; ring
          · simp [hca, Ne.symm hca]
        rw [Finset.sum_congr rfl fun c _ ↦ h1 c]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · have hne : j ≠ u.castSucc := fun h ↦ by subst h; simp at hjgt
        have hnot : ¬ u.val < j.val := by omega
        simp only [hne, ↓reduceIte, hnot, ↓reduceDIte, add_zero, mul_zero]
        exact Finset.sum_eq_zero fun c _ ↦ by
          rw [standardFormMatrix_apply_of_gt p s k A hjgt, zero_mul]
    simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hback := congrFun (congrFun
      (dualBackSubBlock_of_lt p s k A (j := u.castSucc) (by simpa using hlt)) r) a
    simp only [Matrix.neg_apply, Matrix.sum_apply, Fin.val_castSucc] at hback
    have hsum_eq : ∑ x : Fin (s + 1),
        (if hj' : u.val < x.val then (dualBackSubBlock p s k A i x * (A u x hj')ᵀ) r a else 0) =
        ∑ x : Fin (s + 1), ((if hj' : u.val < x.val then
          dualBackSubBlock p s k A i x * (A ⟨u.val, by omega⟩ x hj')ᵀ
        else (0 : Matrix (Fin (k i.castSucc.rev)) (Fin (k u.castSucc)) (ZMod (p ^ s)))) r a) :=
      Finset.sum_congr rfl fun x _ ↦ by by_cases h : u.val < x.val <;> simp [h]
    rw [hsum_eq, hback, neg_add_cancel, mul_zero]
  · have hu : u.castSucc = i.castSucc.rev := Fin.ext (by simp [heq])
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    rcases lt_trichotomy j.val i.castSucc.rev.val with hj | hj | hj
    · rw [standardFormMatrix_apply_of_gt p s k A (by rwa [← Fin.val_castSucc u, hu]), zero_mul]
    · have hj_eq : j = u.castSucc := Fin.ext (by rw [Fin.val_castSucc, heq, ← hj]); subst hj_eq
      rw [standardFormMatrix_apply_castSucc, dualStandardFormMatrix_apply]; split_ifs with h1
      · subst h1; rw [dualBackSubBlock_apply_of_eq p s k A hu r a]; split_ifs
        · have hrev : i.castSucc.rev.val = s - i.val := by simp [Fin.val_rev]
          rw [← mul_assoc, ← pow_add, show u.val + i.val = s by omega, pow_char_zmod_pow_eq_zero,
            zero_mul]
        · simp
      · simp
    · simp [dualStandardFormMatrix_apply, dualBackSubBlock_of_gt p s k A hj]
  · refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hju : j.val < u.val
    · rw [standardFormMatrix_apply_of_gt p s k A hju, zero_mul]
    · have hgt' : i.castSucc.rev.val < j.val := by omega
      simp [dualStandardFormMatrix_apply, dualBackSubBlock_of_gt p s k A hgt']

/-- Sum of the `p`-dimension exponent `standardFormPExponent s k` and the dual exponent
`∑ i : Fin s, (i.val + 1) * k i.succ` equals `s * ∑ j, k j`. -/
theorem standardFormPExponent_add_dual (s : ℕ) (k : Fin (s + 1) → ℕ) :
    standardFormPExponent s k + ∑ i : Fin s, (i.val + 1) * k i.succ =
      s * ∑ j : Fin (s + 1), k j := by
  cases s with
  | zero => rw [standardFormPExponent_def]; simp
  | succ s' =>
    rw [standardFormPExponent_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hcombine : (∑ i : Fin s', (s' + 1 - i.succ.val) * k i.succ.castSucc) +
        ∑ i : Fin s', (i.castSucc.val + 1) * k i.castSucc.succ =
        ∑ i : Fin s', (s' + 1) * k i.castSucc.succ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.succ_castSucc]
      rw [← add_mul]; congr 1; omega
    have hsplit_all : (s' + 1) * ∑ j : Fin (s' + 2), k j = (s' + 1) * k 0 +
        (∑ i : Fin s', (s' + 1) * k i.castSucc.succ) + (s' + 1) * k (Fin.last (s' + 1)) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, mul_add, mul_add, Finset.mul_sum]
      simp only [Fin.succ_castSucc, Fin.succ_last]; abel
    rw [hsplit_all]; simp only [Fin.val_zero, Nat.sub_zero, Fin.castSucc_zero, Fin.val_last,
      Fin.succ_last]; rw [← hcombine]; abel

/-- Subtracting `standardFormPExponent s k` from `s * ∑ j, k j` yields the explicit dual exponent
`∑ i : Fin s, (i.val + 1) * k i.succ`. -/
theorem sub_standardFormPExponent_eq_sum (s : ℕ) (k : Fin (s + 1) → ℕ) :
    s * (∑ j, k j) - standardFormPExponent s k = ∑ i : Fin s, (i.val + 1) * k i.succ := by
  have h := standardFormPExponent_add_dual s k
  omega

private lemma card_ringGeneratedBy_dualStandardForm (p s : ℕ) [Fact p.Prime] (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    Nat.card (ringGeneratedBy (dualStandardFormMatrix p s k A)) =
      p ^ (∑ i : Fin s, (i.val + 1) * k i.succ) := by
  let kRev : Fin (s + 1) → ℕ := fun j ↦ k j.rev
  let B : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (kRev i.castSucc)) (Fin (kRev j)) (ZMod (p ^ s)) :=
    fun i j _ ↦ dualBackSubBlock p s k A i j.rev
  let eColRev : StandardCol s kRev ≃ StandardCol s k :=
    { toFun := fun ⟨j, c⟩ ↦ ⟨j.rev, c⟩
      invFun := fun ⟨j, c⟩ ↦ ⟨j.rev, Fin.cast (by simp [kRev]) c⟩
      left_inv := fun ⟨j, c⟩ ↦ Sigma.ext (Fin.rev_rev j)
        (by rw [Fin.heq_ext_iff (by simp)]; simp)
      right_inv := fun ⟨j, c⟩ ↦ Sigma.ext (Fin.rev_rev j)
        (by rw [Fin.heq_ext_iff (by simp)]; simp) }
  have hsub : (dualStandardFormMatrix p s k A).submatrix id eColRev =
      standardFormMatrix p s kRev B := by
    ext ⟨i, r⟩ ⟨j, c⟩; rw [Matrix.submatrix_apply, id_eq]
    change dualStandardFormMatrix p s k A ⟨i, r⟩ ⟨j.rev, c⟩ = _
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · rw [standardFormMatrix_apply_of_lt p s kRev B hlt, dualStandardFormMatrix_apply]
    · have hj : j = i.castSucc := Fin.ext (by simp [heq]); subst hj
      rw [standardFormMatrix_apply_castSucc, dualStandardFormMatrix_apply, dualBackSubBlock_self]
      simp only [Matrix.of_apply]; split_ifs <;> simp
    · have hgt' : i.castSucc.rev.val < j.rev.val := by
        simp only [Fin.val_rev, Fin.val_castSucc]; omega
      rw [standardFormMatrix_apply_of_gt p s kRev B hgt, dualStandardFormMatrix_apply,
        dualBackSubBlock_of_gt p s k A hgt']; simp
  have hcard_eq : Nat.card (ringGeneratedBy (dualStandardFormMatrix p s k A)) =
      Nat.card (ringGeneratedBy (standardFormMatrix p s kRev B)) := by
    rw [← hsub, ringGeneratedBy_submatrix_equiv]
    exact Nat.card_congr ((LinearEquiv.funCongrLeft (ZMod (p ^ s)) (ZMod (p ^ s))
      eColRev).submoduleMap (ringGeneratedBy (dualStandardFormMatrix p s k A))).toEquiv
  rw [hcard_eq, card_ringGeneratedBy_standardForm]; congr 1; rw [standardFormPExponent_def]
  let eRev : Fin s ≃ Fin s :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  refine Finset.sum_equiv eRev (fun _ ↦ by simp only [Finset.mem_univ]) (fun i _ ↦ ?_)
  have hrev_val : s - i.val = (eRev i).val + 1 := by
    simp only [eRev, Equiv.coe_fn_mk, Fin.val_rev]; omega
  have hrev_idx : i.castSucc.rev = (eRev i).succ := by
    ext; simp only [eRev, Equiv.coe_fn_mk, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
  dsimp only [kRev]; rw [hrev_val, hrev_idx]

/-- The Euclidean dual of `ringGeneratedBy (standardFormMatrix p s k A)` coincides with
`ringGeneratedBy (dualStandardFormMatrix p s k A)`. -/
theorem euclideanDual_ringGeneratedBy_standardForm (p s : ℕ) [Fact p.Prime] (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    (ringGeneratedBy (standardFormMatrix p s k A)).euclideanDual =
      ringGeneratedBy (dualStandardFormMatrix p s k A) := by
  let G := standardFormMatrix p s k A; let H := dualStandardFormMatrix p s k A
  have hle : ringGeneratedBy H ≤ (ringGeneratedBy G).euclideanDual := by
    rw [ringGeneratedBy_le_iff]; intro r; rw [mem_euclideanDual_ringGeneratedBy_iff]; ext u
    simpa [Matrix.mulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using
      congrFun (congrFun (standardFormMatrix_mul_dualStandardFormMatrix_transpose p s k A) u) r
  have : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out (p := Nat.Prime p)).ne_zero⟩
  have hprod := natCard_mul_natCard_euclideanDual_zmod (ringGeneratedBy G)
  rw [card_ringGeneratedBy_standardForm, card_standardCol, ← pow_mul,
    ← standardFormPExponent_add_dual s k, pow_add] at hprod
  have hcard_dual : Nat.card (ringGeneratedBy G).euclideanDual =
      p ^ (∑ i : Fin s, (i.val + 1) * k i.succ) :=
    mul_left_cancel₀ (pow_pos (Fact.out (p := Nat.Prime p)).pos _).ne' hprod
  have hcard_eq : Nat.card (ringGeneratedBy H : Set (StandardCol s k → ZMod (p ^ s))) =
      Nat.card ((ringGeneratedBy G).euclideanDual : Set (StandardCol s k → ZMod (p ^ s))) :=
    (card_ringGeneratedBy_dualStandardForm p s k A).trans hcard_dual.symm
  have hset : (ringGeneratedBy H : Set (StandardCol s k → ZMod (p ^ s))) =
      ((ringGeneratedBy G).euclideanDual : Set (StandardCol s k → ZMod (p ^ s))) :=
    Set.eq_of_subset_of_ncard_le (SetLike.coe_subset_coe.mpr hle)
      (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard_eq])
  exact SetLike.ext' (Set.ext fun x ↦ (Set.ext_iff.mp hset x).symm)

/-- Cardinality of the Euclidean dual of a standard-form code in subtraction form
`p ^ (s * (∑ j, k j) - standardFormPExponent s k)`. -/
theorem card_euclideanDual_ringGeneratedBy_standardForm (p s : ℕ) [Fact p.Prime]
    (k : Fin (s + 1) → ℕ) (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    Nat.card ((ringGeneratedBy (standardFormMatrix p s k A)).euclideanDual) =
      p ^ (s * (∑ j, k j) - standardFormPExponent s k) := by
  rw [euclideanDual_ringGeneratedBy_standardForm, card_ringGeneratedBy_dualStandardForm,
    sub_standardFormPExponent_eq_sum]

/-- Cardinality of the Euclidean dual of a standard-form code in explicit sum form
`p ^ (∑ i : Fin s, (i.val + 1) * k i.succ)`. -/
theorem card_euclideanDual_ringGeneratedBy_standardForm_eq_pow (p s : ℕ) [Fact p.Prime]
    (k : Fin (s + 1) → ℕ) (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    Nat.card ((ringGeneratedBy (standardFormMatrix p s k A)).euclideanDual) =
      p ^ (∑ i : Fin s, (i.val + 1) * k i.succ) := by
  rw [euclideanDual_ringGeneratedBy_standardForm, card_ringGeneratedBy_dualStandardForm]

end DualStandardForm

end Papers.arxiv_2210_16165
