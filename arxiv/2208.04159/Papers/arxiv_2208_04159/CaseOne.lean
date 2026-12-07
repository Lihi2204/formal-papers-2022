module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v2), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04159.BlockReduction
public import Papers.arxiv_2208_04159.Construction
public import Papers.arxiv_2208_04159.DetLemma

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Case 1 Polynomial-Annihilator Invertibility and Example `1` for MSR Codes

This module formalizes the Case 1 (`z = ![z₁, 0, 0, 0, 0, 0, 0]`, `r = 3 * z₁`) invertibility proof
for `msrParityMatrix z₁ (3 * z₁) lam` (`Section \ref{MDS}`, Case 1) and the concrete `(6, 0)` /
`z₁ = 2` verification in `Example \ref{ex:1}` of Wang–Li–Hu–Ye (`arXiv:2208.04159v2`).

## Main declarations

* **Annihilator polynomials and Toeplitz annihilator (`\eqref{eq:gai}`–`\eqref{eq:defa}`)**:
  `Papers.arxiv_2208_04159.case1G`, `Papers.arxiv_2208_04159.natDegree_case1G_le`,
  `Papers.arxiv_2208_04159.case1F`, `Papers.arxiv_2208_04159.natDegree_case1F_le`,
  `Papers.arxiv_2208_04159.poly_mul_vandermondeCol`,
  `Papers.arxiv_2208_04159.case1Annihilator`,
  `Papers.arxiv_2208_04159.case1_annihilator_mul_msrParityMatrix`.
* **Normalized `Q` reduction and Case 1 right-kernel triviality (`\eqref{eq:st1}`)**:
  `Papers.arxiv_2208_04159.case1QCol`, `Papers.arxiv_2208_04159.case1Q`,
  `Papers.arxiv_2208_04159.case1Scale`,
  `Papers.arxiv_2208_04159.case1Q_eq_diag_mul_qbarMatrix`,
  `Papers.arxiv_2208_04159.case1Q_mulVec_eq_zero`,
  `Papers.arxiv_2208_04159.det_case1Q_reindex_ne_zero`,
  `Papers.arxiv_2208_04159.case1_step1_eq_zero`,
  `Papers.arxiv_2208_04159.case1_mulVec_eq_zero`,
  `Papers.arxiv_2208_04159.canonBlockMat_case1_mulVec_eq_zero`.
* **Concrete `Example \ref{ex:1}` (`z₁ = 2`, `\eqref{eq:add2}`–`\eqref{eq:add3}`)**:
  `Papers.arxiv_2208_04159.case1_example_annihilator_mul`,
  `Papers.arxiv_2208_04159.case1_example_Q`.

## Source correspondence

`main.tex`:
* Case 1 (`\eqref{eq:gai}`–`\eqref{eq:xcl}`, lines 915–1338):
  `Papers.arxiv_2208_04159.case1G`, `Papers.arxiv_2208_04159.case1F`,
  `Papers.arxiv_2208_04159.case1Annihilator`, `Papers.arxiv_2208_04159.case1Q`,
  `Papers.arxiv_2208_04159.case1Q_eq_diag_mul_qbarMatrix`,
  `Papers.arxiv_2208_04159.det_case1Q_reindex_ne_zero`,
  `Papers.arxiv_2208_04159.case1_step1_eq_zero`,
  `Papers.arxiv_2208_04159.case1_mulVec_eq_zero`,
  `Papers.arxiv_2208_04159.canonBlockMat_case1_mulVec_eq_zero`.
* `Example \ref{ex:1}` (`\eqref{eq:add2}`–`\eqref{eq:add3}`, lines 1069–1073):
  `Papers.arxiv_2208_04159.case1_example_annihilator_mul`,
  `Papers.arxiv_2208_04159.case1_example_Q`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open scoped Matrix

/-! ### Case 1 (`z = ![z₁, 0, 0, 0, 0, 0, 0]`, `r = 3 * z₁`) and `Example \ref{ex:1}` -/

section Case1Invertibility

/-- Quadratic annihilator factor `g_{a, i}(x)` for group `i : Fin z₁` at subpacket row
`a : Fin (2 ^ z₁)`. -/
noncomputable def case1G {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F)
    (a : Fin (2 ^ z₁)) (i : Fin z₁) : Polynomial F :=
  if msrBitAt z₁ a i = false then
    (Polynomial.X - Polynomial.C (lam ⟨6 * i.1, by omega⟩)) *
      (Polynomial.X - Polynomial.C (lam ⟨6 * i.1 + 4, by omega⟩))
  else
    (Polynomial.X - Polynomial.C (lam ⟨6 * i.1 + 3, by omega⟩)) *
      (Polynomial.X - Polynomial.C (lam ⟨6 * i.1 + 5, by omega⟩))

/-- Unfolding identity for `case1G`. -/
theorem case1G_def {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F)
    (a : Fin (2 ^ z₁)) (i : Fin z₁) :
    case1G z₁ lam a i =
      if msrBitAt z₁ a i = false then
        (Polynomial.X - Polynomial.C (lam ⟨6 * i.1, by omega⟩)) *
          (Polynomial.X - Polynomial.C (lam ⟨6 * i.1 + 4, by omega⟩))
      else
        (Polynomial.X - Polynomial.C (lam ⟨6 * i.1 + 3, by omega⟩)) *
          (Polynomial.X - Polynomial.C (lam ⟨6 * i.1 + 5, by omega⟩)) := rfl

@[simp, grind =]
theorem case1G_eval {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F)
    (a : Fin (2 ^ z₁)) (i : Fin z₁) (x : F) :
    (case1G z₁ lam a i).eval x =
      if msrBitAt z₁ a i = false then
        (x - lam ⟨6 * i.1, by omega⟩) * (x - lam ⟨6 * i.1 + 4, by omega⟩)
      else (x - lam ⟨6 * i.1 + 3, by omega⟩) * (x - lam ⟨6 * i.1 + 5, by omega⟩) := by
  rw [case1G_def]; split_ifs <;> simp

/-- `case1G z₁ lam a i` has degree at most `2`. -/
theorem natDegree_case1G_le {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F)
    (a : Fin (2 ^ z₁)) (i : Fin z₁) : (case1G z₁ lam a i).natDegree ≤ 2 := by
  rw [case1G_def]
  split_ifs <;> exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (Polynomial.natDegree_X_sub_C_le _) (Polynomial.natDegree_X_sub_C_le _))

/-- Annihilator polynomial `f_a(x) = ∏ i, g_{a, i}(x)` for subpacket row `a : Fin (2 ^ z₁)`. -/
noncomputable def case1F {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F)
    (a : Fin (2 ^ z₁)) : Polynomial F := ∏ i : Fin z₁, case1G z₁ lam a i

/-- Unfolding identity for `case1F`. -/
theorem case1F_def {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F)
    (a : Fin (2 ^ z₁)) : case1F z₁ lam a = ∏ i : Fin z₁, case1G z₁ lam a i := rfl

@[simp, grind =]
theorem case1F_eval {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F)
    (a : Fin (2 ^ z₁)) (x : F) :
    (case1F z₁ lam a).eval x = ∏ i : Fin z₁, (case1G z₁ lam a i).eval x := by
  rw [case1F_def, Polynomial.eval_prod]

/-- Degree bound `natDegree (case1F z₁ lam a) ≤ 2 * z₁`. -/
theorem natDegree_case1F_le {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F)
    (a : Fin (2 ^ z₁)) : (case1F z₁ lam a).natDegree ≤ 2 * z₁ := by
  rw [case1F_def]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ ↦ natDegree_case1G_le z₁ lam a i).trans (by simp [Nat.mul_comm])

private lemma case1F_eval_root_false {F : Type*} [CommRing F] {z₁ : ℕ}
    (lam : Fin (6 * z₁) → F) {a : Fin (2 ^ z₁)} {i : Fin z₁} (ha : msrBitAt z₁ a i = false) :
    (case1F z₁ lam a).eval (lam ⟨6 * i.1, by omega⟩) = 0 ∧
      (case1F z₁ lam a).eval (lam ⟨6 * i.1 + 4, by omega⟩) = 0 := by
  constructor <;> rw [case1F_eval] <;> exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ha])

private lemma case1F_eval_root_true {F : Type*} [CommRing F] {z₁ : ℕ}
    (lam : Fin (6 * z₁) → F) {a : Fin (2 ^ z₁)} {i : Fin z₁} (ha : msrBitAt z₁ a i = true) :
    (case1F z₁ lam a).eval (lam ⟨6 * i.1 + 3, by omega⟩) = 0 ∧
      (case1F z₁ lam a).eval (lam ⟨6 * i.1 + 5, by omega⟩) = 0 := by
  constructor <;> rw [case1F_eval] <;> exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ha])

private lemma case1F_eval_insert_false_ne_zero {F : Type*} [CommRing F] [IsDomain F] {m : ℕ}
    {lam : Fin (6 * (m + 1)) → F} (hlam : Function.Injective lam)
    (i : Fin (m + 1)) (u : Bool) (b : Fin (2 ^ m)) :
    (case1F (m + 1) lam (msrInsertBitAt m i false b)).eval
      (lam ⟨6 * i.1 + 1 + u.toNat, by cases u <;> simp <;> omega⟩) ≠ 0 := by
  rw [case1F_eval, Finset.prod_ne_zero_iff]; intro j _; rw [case1G_eval]
  let idx : Fin (6 * (m + 1)) := ⟨6 * i.1 + 1 + u.toNat, by cases u <;> simp <;> omega⟩
  have h1 : ∀ c : Fin (6 * (m + 1)), c ≠ idx → lam idx - lam c ≠ 0 := fun c hc ↦
    sub_ne_zero.mpr (hlam.ne hc.symm)
  split_ifs <;> refine mul_ne_zero (h1 _ ?_) (h1 _ ?_) <;>
    intro heq <;> have hv := congrArg Fin.val heq <;> cases u <;> simp [idx] at hv <;> omega

private lemma case1F_eval_partner_mul_msrGamma {F : Type*} [Field F] {m : ℕ}
    {lam : Fin (6 * (m + 1)) → F} (hlam : Function.Injective lam)
    (i : Fin (m + 1)) (u : Bool) (b : Fin (2 ^ m)) :
    msrGamma lam i u *
        (case1F (m + 1) lam (msrInsertBitAt m i false b)).eval
          (lam ⟨6 * i.1 + 1 + u.toNat, by cases u <;> simp <;> omega⟩) =
      -(case1F (m + 1) lam (msrInsertBitAt m i true b)).eval
        (lam ⟨6 * i.1 + 1 + u.toNat, by cases u <;> simp <;> omega⟩) := by
  let x := lam ⟨6 * i.1 + 1 + u.toNat, by cases u <;> simp <;> omega⟩
  have hprod_other :
      (∏ j ∈ Finset.univ.erase i,
          (case1G (m + 1) lam (msrInsertBitAt m i true b) j).eval x) =
        ∏ j ∈ Finset.univ.erase i,
          (case1G (m + 1) lam (msrInsertBitAt m i false b) j).eval x := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1; simp [case1G_eval]
  have h0 := Finset.mul_prod_erase (Finset.univ : Finset (Fin (m + 1)))
    (fun j ↦ (case1G (m + 1) lam (msrInsertBitAt m i false b) j).eval x) (Finset.mem_univ i)
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin (m + 1)))
    (fun j ↦ (case1G (m + 1) lam (msrInsertBitAt m i true b) j).eval x) (Finset.mem_univ i)
  rw [case1F_eval, case1F_eval, ← h0, ← h1, hprod_other]
  have hg0 : (case1G (m + 1) lam (msrInsertBitAt m i false b) i).eval x =
      (x - lam ⟨6 * i.1, by omega⟩) * (x - lam ⟨6 * i.1 + 4, by omega⟩) := by simp [case1G_eval]
  have hg1 : (case1G (m + 1) lam (msrInsertBitAt m i true b) i).eval x =
      (x - lam ⟨6 * i.1 + 3, by omega⟩) * (x - lam ⟨6 * i.1 + 5, by omega⟩) := by simp [case1G_eval]
  rw [hg0, hg1, msrGamma_def]
  have hden := msrGamma_denominator_ne_zero hlam i u
  change (-((x - lam ⟨6 * i.1 + 3, by omega⟩) * (x - lam ⟨6 * i.1 + 5, by omega⟩)) /
      ((x - lam ⟨6 * i.1, by omega⟩) * (x - lam ⟨6 * i.1 + 4, by omega⟩))) *
      (((x - lam ⟨6 * i.1, by omega⟩) * (x - lam ⟨6 * i.1 + 4, by omega⟩)) * _) =
    -(((x - lam ⟨6 * i.1 + 3, by omega⟩) * (x - lam ⟨6 * i.1 + 5, by omega⟩)) * _)
  rw [← mul_assoc, div_mul_cancel₀ _ hden]; ring

/-- General Toeplitz-annihilator-times-Vandermonde identity: multiplying a shifted coefficient
row of `p` (`h + p.natDegree ≤ r`) against `vandermondeCol r x` gives
`p.eval x * vandermondeCol h x`. -/
theorem poly_mul_vandermondeCol {R : Type*} [CommSemiring R] {h r : ℕ}
    (p : Polynomial R) (hp : h + p.natDegree ≤ r) (x : R) (k : Fin h) :
    (∑ m : Fin r, (if k.1 ≤ m.1 then p.coeff (m.1 - k.1) else 0) * vandermondeCol r x m) =
      p.eval x * vandermondeCol h x k := by
  let S := Finset.univ.filter fun m : Fin r ↦ k.1 ≤ m.1 ∧ m.1 - k.1 ≤ p.natDegree
  have hS : (∑ m : Fin r, (if k.1 ≤ m.1 then p.coeff (m.1 - k.1) else 0) *
      vandermondeCol r x m) = ∑ m ∈ S, p.coeff (m.1 - k.1) * x ^ m.1 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2.1]
    · intro m _ hmS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hmS
      by_cases hkm : k.1 ≤ m.1
      · simp [hkm, Polynomial.coeff_eq_zero_of_natDegree_lt (hmS hkm)]
      · simp [hkm]
  rw [hS]
  have hbij : (∑ m ∈ S, p.coeff (m.1 - k.1) * x ^ m.1) =
      ∑ d ∈ Finset.range (p.natDegree + 1), p.coeff d * x ^ (k.1 + d) := by
    refine Finset.sum_bij (fun m _ ↦ m.1 - k.1)
      (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2.2))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hm₁).2.1; have h2 := (Finset.mem_filter.mp hm₂).2.1
        omega))
      (fun d hd ↦ ⟨⟨k.1 + d, by have := Finset.mem_range.mp hd; have := k.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by
          have := Finset.mem_range.mp hd; simp; omega⟩, by simp⟩)
      (fun m hm ↦ by rw [Nat.add_sub_cancel' (Finset.mem_filter.mp hm).2.1])
  rw [hbij, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [vandermondeCol_apply, pow_add]; ring

/-- Block-diagonal annihilator matrix `F` (`(2^z₁ * z₁) × (2^z₁ * 3z₁)`) encoding `case1F`. -/
noncomputable def case1Annihilator {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F) :
    Matrix (Fin (2 ^ z₁) × Fin z₁) (Fin (2 ^ z₁) × Fin (3 * z₁)) F :=
  Matrix.of fun (a₁, k) (a₂, m) ↦
    if a₁ = a₂ ∧ k.1 ≤ m.1 then (case1F z₁ lam a₁).coeff (m.1 - k.1) else 0

/-- Unfolding identity for `case1Annihilator`. -/
theorem case1Annihilator_def {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F) :
    case1Annihilator z₁ lam =
      Matrix.of fun (a₁, k) (a₂, m) ↦
        if a₁ = a₂ ∧ k.1 ≤ m.1 then (case1F z₁ lam a₁).coeff (m.1 - k.1) else 0 := rfl

@[simp, grind =]
theorem case1Annihilator_apply {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F)
    (row : Fin (2 ^ z₁) × Fin z₁) (col : Fin (2 ^ z₁) × Fin (3 * z₁)) :
    case1Annihilator z₁ lam row col =
      if row.1 = col.1 ∧ row.2.1 ≤ col.2.1 then
        (case1F z₁ lam row.1).coeff (col.2.1 - row.2.1)
      else 0 := rfl

private lemma case1Annihilator_dot_vandermonde {F : Type*} [CommRing F] (z₁ : ℕ)
    (lam : Fin (6 * z₁) → F) (a : Fin (2 ^ z₁)) (k : Fin z₁) (x : F) :
    (∑ m : Fin (3 * z₁),
      (if k.1 ≤ m.1 then (case1F z₁ lam a).coeff (m.1 - k.1) else 0) *
        vandermondeCol (3 * z₁) x m) =
      (case1F z₁ lam a).eval x * vandermondeCol z₁ x k :=
  poly_mul_vandermondeCol (case1F z₁ lam a) (by have := natDegree_case1F_le z₁ lam a; omega) x k

/-- Explicit entry formula for `case1Annihilator z₁ lam * msrParityMatrix z₁ (3 * z₁) lam`. -/
theorem case1_annihilator_mul_msrParityMatrix {F : Type*} [CommRing F] (z₁ : ℕ)
    (lam : Fin (6 * z₁) → F) (a : Fin (2 ^ z₁)) (k : Fin z₁) (p : Fin (3 * z₁))
    (b : Fin (2 ^ z₁)) :
    (case1Annihilator z₁ lam * msrParityMatrix z₁ (3 * z₁) lam) (a, k) (p, b) =
      let i : Fin z₁ := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
      if p.1 % 3 = 0 then
        if a = b ∧ msrBitAt z₁ a i = true then
          (case1F z₁ lam a).eval (lam ⟨6 * i.1 + 1, by omega⟩) *
            vandermondeCol z₁ (lam ⟨6 * i.1 + 1, by omega⟩) k
        else if msrBitAt z₁ a i = false ∧ msrBitAt z₁ b i = true ∧
            ∀ j ≠ i, msrBitAt z₁ a j = msrBitAt z₁ b j then
          -(case1F z₁ lam a).eval (lam ⟨6 * i.1 + 1, by omega⟩) *
            vandermondeCol z₁ (lam ⟨6 * i.1 + 1, by omega⟩) k
        else 0
      else if p.1 % 3 = 1 then
        if a = b ∧ msrBitAt z₁ a i = false then
          (case1F z₁ lam a).eval (lam ⟨6 * i.1 + 2, by omega⟩) *
            vandermondeCol z₁ (lam ⟨6 * i.1 + 2, by omega⟩) k
        else if msrBitAt z₁ a i = true ∧ msrBitAt z₁ b i = false ∧
            ∀ j ≠ i, msrBitAt z₁ a j = msrBitAt z₁ b j then
          -(case1F z₁ lam a).eval (lam ⟨6 * i.1 + 2, by omega⟩) *
            vandermondeCol z₁ (lam ⟨6 * i.1 + 2, by omega⟩) k
        else 0
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun m _ ↦ by simp [ha'.symm])
    (fun ha ↦ absurd (Finset.mem_univ a) ha)]
  have hsum : (∑ m : Fin (3 * z₁),
      case1Annihilator z₁ lam (a, k) (a, m) * msrParityMatrix z₁ (3 * z₁) lam (a, m) (p, b)) =
      ∑ m : Fin (3 * z₁), (if k.1 ≤ m.1 then (case1F z₁ lam a).coeff (m.1 - k.1) else 0) *
        msrBlockVec z₁ (3 * z₁) lam p a b m := Finset.sum_congr rfl fun m _ ↦ by simp
  rw [hsum]; dsimp only; set i : Fin z₁ := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
  have hm_lt : p.1 % 3 < 3 := Nat.mod_lt p.1 (by decide)
  rcases (by omega : p.1 % 3 = 0 ∨ p.1 % 3 = 1 ∨ p.1 % 3 = 2) with hm | hm | hm
  · have hblk : msrBlockVec z₁ (3 * z₁) lam p =
        msrBlockVec z₁ (3 * z₁) lam ⟨3 * i.1, by dsimp [i]; omega⟩ := by
      congr 1; exact Fin.ext (by dsimp [i]; omega)
    rw [ite_eq_left hm, hblk]; simp_rw [msrBlockVec_three_mul]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl]
      by_cases hai : msrBitAt z₁ a i = false
      · have hidx : (⟨6 * i.1 + (msrBitAt z₁ a i).toNat, by simp [hai]⟩ : Fin (6 * z₁)) =
            ⟨6 * i.1, by omega⟩ := Fin.ext (by simp [hai])
        rw [hidx, case1Annihilator_dot_vandermonde, (case1F_eval_root_false lam hai).1, zero_mul]
        simp [hai]
      · have htrue : msrBitAt z₁ a i = true := Bool.eq_true_of_not_eq_false hai
        have hidx : (⟨6 * i.1 + (msrBitAt z₁ a i).toNat, by simp [htrue]; omega⟩ :
            Fin (6 * z₁)) = ⟨6 * i.1 + 1, by omega⟩ := Fin.ext (by simp [htrue])
        rw [hidx, case1Annihilator_dot_vandermonde, ite_eq_left ⟨rfl, htrue⟩]
    · simp only [hab, false_and, ↓reduceIte]
      split_ifs with hpart
      · simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, case1Annihilator_dot_vandermonde]
        rw [(case1F_eval_root_false lam hpart.1).1, zero_mul, zero_sub, neg_mul]
      · simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · have hblk : msrBlockVec z₁ (3 * z₁) lam p =
        msrBlockVec z₁ (3 * z₁) lam ⟨3 * i.1 + 1, by dsimp [i]; omega⟩ := by
      congr 1; exact Fin.ext (by dsimp [i]; omega)
    rw [ite_eq_right (by rw [hm]; decide), ite_eq_left hm, hblk]
    simp_rw [msrBlockVec_three_mul_add_one]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl]
      by_cases hai : msrBitAt z₁ a i = false
      · have hidx : (⟨6 * i.1 + 2 + (msrBitAt z₁ a i).toNat, by simp [hai]; omega⟩ :
            Fin (6 * z₁)) = ⟨6 * i.1 + 2, by omega⟩ := Fin.ext (by simp [hai])
        rw [hidx, case1Annihilator_dot_vandermonde, ite_eq_left ⟨rfl, hai⟩]
      · have htrue : msrBitAt z₁ a i = true := Bool.eq_true_of_not_eq_false hai
        have hidx : (⟨6 * i.1 + 2 + (msrBitAt z₁ a i).toNat, by simp [htrue]; omega⟩ :
            Fin (6 * z₁)) = ⟨6 * i.1 + 3, by omega⟩ := Fin.ext (by simp [htrue])
        rw [hidx, case1Annihilator_dot_vandermonde, (case1F_eval_root_true lam htrue).1, zero_mul]
        simp [htrue]
    · simp only [hab, false_and, ↓reduceIte]
      split_ifs with hpart
      · simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, case1Annihilator_dot_vandermonde]
        rw [(case1F_eval_root_true lam hpart.1).1, zero_mul, zero_sub, neg_mul]
      · simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · have hblk : msrBlockVec z₁ (3 * z₁) lam p =
        msrBlockVec z₁ (3 * z₁) lam ⟨3 * i.1 + 2, by dsimp [i]; omega⟩ := by
      congr 1; exact Fin.ext (by dsimp [i]; omega)
    rw [ite_eq_right (by rw [hm]; decide), ite_eq_right (by rw [hm]; decide), hblk]
    simp_rw [msrBlockVec_three_mul_add_two]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl, case1Annihilator_dot_vandermonde]
      by_cases hai : msrBitAt z₁ a i = false
      · have hidx : (⟨6 * i.1 + 4 + (msrBitAt z₁ a i).toNat, by simp [hai]; omega⟩ :
            Fin (6 * z₁)) = ⟨6 * i.1 + 4, by omega⟩ := Fin.ext (by simp [hai])
        rw [hidx, (case1F_eval_root_false lam hai).2, zero_mul]
      · have htrue : msrBitAt z₁ a i = true := Bool.eq_true_of_not_eq_false hai
        have hidx : (⟨6 * i.1 + 4 + (msrBitAt z₁ a i).toNat, by simp [htrue]; omega⟩ :
            Fin (6 * z₁)) = ⟨6 * i.1 + 5, by omega⟩ := Fin.ext (by simp [htrue])
        rw [hidx, (case1F_eval_root_true lam htrue).2, zero_mul]
    · simp [hab]

/-- Column embedding selecting the `2^{z₁} z₁` nonzero columns of `F * M`. -/
def case1QCol (z₁ : ℕ) : (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1)) → Fin (3 * z₁) × Fin (2 ^ z₁) :=
  match z₁ with
  | 0 => fun c ↦ Fin.elim0 c.1.1
  | m + 1 => fun ⟨⟨i, u⟩, b⟩ ↦
    (⟨3 * i.1 + u.toNat, by cases u <;> simp <;> omega⟩, msrInsertBitAt m i (!u) b)

/-- Unfolding identity for `case1QCol`. -/
theorem case1QCol_def (z₁ : ℕ) :
    case1QCol z₁ =
      match z₁ with
      | 0 => fun c ↦ Fin.elim0 c.1.1
      | m + 1 => fun ⟨⟨i, u⟩, b⟩ ↦
        (⟨3 * i.1 + u.toNat, by cases u <;> simp <;> omega⟩, msrInsertBitAt m i (!u) b) := rfl

@[simp, grind =]
theorem case1QCol_apply_succ (m : ℕ) (i : Fin (m + 1)) (u : Bool) (b : Fin (2 ^ m)) :
    case1QCol (m + 1) ((i, u), b) =
      (⟨3 * i.1 + u.toNat, by cases u <;> simp <;> omega⟩, msrInsertBitAt m i (!u) b) := rfl

private lemma case1QCol_injective (z₁ : ℕ) : Function.Injective (case1QCol z₁) := by
  cases z₁ with
  | zero => exact fun c ↦ Fin.elim0 c.1.1
  | succ m =>
    rintro ⟨⟨i₁, u₁⟩, b₁⟩ ⟨⟨i₂, u₂⟩, b₂⟩ h
    have hp := congrArg (fun x ↦ x.1.1) h; have hb := congrArg Prod.snd h
    simp only [case1QCol_apply_succ] at hp hb
    have hu : u₁ = u₂ := by cases u₁ <;> cases u₂ <;> simp at hp ⊢ <;> omega
    subst hu; have hi : i₁ = i₂ := Fin.ext (by omega); subst hi
    exact congrArg _ (msrInsertBitAt_injective m i₁ (!u₁) hb)

private lemma case1_annihilator_mul_eq_zero_of_notMem_range (z₁ : ℕ) {F : Type*} [CommRing F]
    (lam : Fin (6 * z₁) → F) (row : Fin (2 ^ z₁) × Fin z₁) (col : Fin (3 * z₁) × Fin (2 ^ z₁))
    (hcol : col ∉ Set.range (case1QCol z₁)) :
    (case1Annihilator z₁ lam * msrParityMatrix z₁ (3 * z₁) lam) row col = 0 := by
  rcases row with ⟨a, k⟩; rcases col with ⟨p, b⟩
  cases z₁ with
  | zero => exact Fin.elim0 k
  | succ m =>
    rw [case1_annihilator_mul_msrParityMatrix]; dsimp only
    let i : Fin (m + 1) := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
    have hcontra : ∀ (u : Bool), p.1 % 3 = u.toNat → msrBitAt (m + 1) b i = !u → False := by
      intro u hmod hbi; apply hcol
      refine ⟨((i, u), msrDropBitAt m i b), Prod.ext ?_ ?_⟩
      · simp only [case1QCol_apply_succ]; apply Fin.ext
        cases u <;> dsimp [i] <;> simp at hmod ⊢ <;> omega
      · simp only [case1QCol_apply_succ]; rw [← hbi]; exact msrInsertBitAt_msrDropBitAt m i b
    split_ifs with hm0 h1 h2 hm1 h3 h4
    · exact absurd (hcontra false hm0 (by rw [← h1.1]; exact h1.2)) id
    · exact absurd (hcontra false hm0 h2.2.1) id
    · rfl
    · exact absurd (hcontra true hm1 (by rw [← h3.1]; exact h3.2)) id
    · exact absurd (hcontra true hm1 h4.2.1) id
    · rfl
    · rfl

/-- Square matrix `Q` (`2^{z₁} z₁ × 2^{z₁} z₁`) formed by the active columns of `F * M`. -/
noncomputable def case1Q {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F) :
    Matrix (Fin (2 ^ z₁) × Fin z₁) ((Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))) F :=
  (case1Annihilator z₁ lam * msrParityMatrix z₁ (3 * z₁) lam).submatrix id (case1QCol z₁)

/-- Unfolding identity for `case1Q`. -/
theorem case1Q_def {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F) :
    case1Q z₁ lam =
      (case1Annihilator z₁ lam * msrParityMatrix z₁ (3 * z₁) lam).submatrix id (case1QCol z₁) := rfl

@[simp, grind =]
theorem case1Q_apply {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F)
    (row : Fin (2 ^ z₁) × Fin z₁) (col : (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))) :
    case1Q z₁ lam row col =
      (case1Annihilator z₁ lam * msrParityMatrix z₁ (3 * z₁) lam) row (case1QCol z₁ col) := rfl

/-- Diagonal column scaling factors relating `case1Q z₁ lam` to `qbarMatrix`. -/
noncomputable def case1Scale {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F) :
    (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1)) → F :=
  match z₁, lam with
  | 0, _ => fun c ↦ Fin.elim0 c.1.1
  | m + 1, lam => fun ⟨⟨i, u⟩, b⟩ ↦
    (if u then 1 else -1) *
      (case1F (m + 1) lam (msrInsertBitAt m i false b)).eval
        (lam ⟨6 * i.1 + 1 + u.toNat, by cases u <;> simp <;> omega⟩)

/-- Unfolding identity for `case1Scale`. -/
theorem case1Scale_def {F : Type*} [CommRing F] (z₁ : ℕ) (lam : Fin (6 * z₁) → F) :
    case1Scale z₁ lam =
      match z₁, lam with
      | 0, _ => fun c ↦ Fin.elim0 c.1.1
      | m + 1, lam => fun ⟨⟨i, u⟩, b⟩ ↦
        (if u then 1 else -1) *
          (case1F (m + 1) lam (msrInsertBitAt m i false b)).eval
            (lam ⟨6 * i.1 + 1 + u.toNat, by cases u <;> simp <;> omega⟩) := rfl

@[simp, grind =]
theorem case1Scale_apply_succ {F : Type*} [CommRing F] (m : ℕ) (lam : Fin (6 * (m + 1)) → F)
    (i : Fin (m + 1)) (u : Bool) (b : Fin (2 ^ m)) :
    case1Scale (m + 1) lam ((i, u), b) =
      (if u then 1 else -1) *
        (case1F (m + 1) lam (msrInsertBitAt m i false b)).eval
          (lam ⟨6 * i.1 + 1 + u.toNat, by cases u <;> simp <;> omega⟩) := rfl

private theorem case1Scale_ne_zero {F : Type*} [CommRing F] [IsDomain F] {z₁ : ℕ}
    {lam : Fin (6 * z₁) → F} (hlam : Function.Injective lam)
    (c : (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))) :
    case1Scale z₁ lam c ≠ 0 := by
  cases z₁ with
  | zero => exact Fin.elim0 c.1.1
  | succ m =>
    rcases c with ⟨⟨i, u⟩, b⟩; rw [case1Scale_apply_succ]
    exact mul_ne_zero (by cases u <;> simp) (case1F_eval_insert_false_ne_zero hlam i u b)

/-- Matrix factorization expressing `case1Q z₁ lam` over a field as
`qbarMatrix z₁ lam' (msrGamma lam) * Matrix.diagonal (case1Scale z₁ lam)` when `1 ≤ z₁`. -/
theorem case1Q_eq_diag_mul_qbarMatrix {F : Type*} [Field F] {z₁ : ℕ} (hz₁ : 1 ≤ z₁)
    (lam : Fin (6 * z₁) → F) (hlam : Function.Injective lam) :
    case1Q z₁ lam =
      qbarMatrix z₁ (fun i u ↦ lam ⟨6 * i.1 + 1 + u.toNat, by cases u <;> simp <;> omega⟩)
        (msrGamma lam) * Matrix.diagonal (case1Scale z₁ lam) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z₁ ≠ 0)
  ext ⟨a, k⟩ ⟨⟨i, u⟩, b⟩
  rw [Matrix.mul_diagonal, qbarMatrix_apply_succ, case1Q_apply, case1QCol_apply_succ,
    case1_annihilator_mul_msrParityMatrix, case1Scale_apply_succ]
  let a0 := msrInsertBitAt m i false b; let a1 := msrInsertBitAt m i true b
  have hneq : a0 ≠ a1 := by simp [a0, a1, msrInsertBitAt_inj]
  have hpart01 : ∀ j ≠ i, msrBitAt (m + 1) a0 j = msrBitAt (m + 1) a1 j := fun j hj ↦ by
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj; simp [a0, a1]
  have hdrop_ne : a ≠ a0 → a ≠ a1 → msrDropBitAt m i a ≠ b := fun ha0 ha1 h ↦ by
    cases hai : msrBitAt (m + 1) a i
    · exact ha0 (by have h0 := (msrInsertBitAt_msrDropBitAt m i a).symm; rwa [hai, h] at h0)
    · exact ha1 (by have h1 := (msrInsertBitAt_msrDropBitAt m i a).symm; rwa [hai, h] at h1)
  cases u
  · simp only [Bool.not_false, Bool.toNat_false, add_zero, Bool.false_eq_true, ↓reduceIte]
    have hdiv : (⟨(3 * i.1) / 3, by
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]; exact i.2⟩ : Fin (m + 1)) = i :=
      Fin.ext (Nat.mul_div_cancel_left _ (by decide : 0 < 3))
    have hmod : (3 * i.1) % 3 = 0 := Nat.mul_mod_right 3 i.1
    have hlam0 : (⟨6 * ((3 * i.1) / 3) + 1, by
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]; have := i.2; omega⟩ :
        Fin (6 * (m + 1))) = ⟨6 * i.1 + 1, by omega⟩ :=
      Fin.ext (by simp [Nat.mul_div_cancel_left _ (by decide : 0 < 3)])
    rw [hdiv, ite_eq_left hmod, hlam0]
    by_cases ha0 : a = a0
    · subst ha0
      have hpt : msrBitAt (m + 1) a0 i = false ∧ msrBitAt (m + 1) a1 i = true ∧
          ∀ j ≠ i, msrBitAt (m + 1) a0 j = msrBitAt (m + 1) a1 j :=
        ⟨by simp [a0], by simp [a1], hpart01⟩
      rw [ite_eq_right (fun h ↦ absurd h.1 hneq), ite_eq_left hpt, ite_eq_left rfl]; ring
    · by_cases ha1 : a = a1
      · subst ha1; have hgamma := case1F_eval_partner_mul_msrGamma hlam i false b
        simp only [Bool.toNat_false, add_zero] at hgamma
        rw [ite_eq_left ⟨rfl, by simp [a1]⟩, ite_eq_right ha0, ite_eq_left rfl]
        rw [show (case1F (m + 1) lam a1).eval (lam ⟨6 * i.1 + 1, by omega⟩) =
          -(msrGamma lam i false * (case1F (m + 1) lam a0).eval (lam ⟨6 * i.1 + 1, by omega⟩)) from
          by rw [hgamma, neg_neg]]; ring
      · have hno : ¬ (msrBitAt (m + 1) a i = false ∧ msrBitAt (m + 1) a1 i = true ∧
            ∀ j ≠ i, msrBitAt (m + 1) a j = msrBitAt (m + 1) a1 j) := by
          rintro ⟨-, -, hj⟩; apply hdrop_ne ha0 ha1; apply msrBitAt_ext; intro j'
          rw [msrBitAt_msrDropBitAt, hj (i.succAbove j') (Fin.succAbove_ne i j')]; simp [a1]
        rw [ite_eq_right (fun h ↦ absurd h.1 ha1), ite_eq_right hno, ite_eq_right ha0,
          ite_eq_right ha1, zero_mul]
  · simp only [Bool.not_true, Bool.toNat_true, ↓reduceIte]
    have hdiv3 : (3 * i.1 + 1) / 3 = i.1 := by
      rw [Nat.mul_add_div (by decide : 0 < 3) i.1 1]; simp
    have hdiv : (⟨(3 * i.1 + 1) / 3, by rw [hdiv3]; exact i.2⟩ : Fin (m + 1)) = i :=
      Fin.ext hdiv3
    have hmod : (3 * i.1 + 1) % 3 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right, zero_add]
    have hlam1 : (⟨6 * ((3 * i.1 + 1) / 3) + 2, by rw [hdiv3]; have := i.2; omega⟩ :
        Fin (6 * (m + 1))) = ⟨6 * i.1 + 1 + 1, by omega⟩ := Fin.ext (by simp [hdiv3])
    have hlam1' : (⟨6 * i.1 + 2, by omega⟩ : Fin (6 * (m + 1))) =
        ⟨6 * i.1 + 1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [hdiv, ite_eq_right (by rw [hmod]; decide), ite_eq_left hmod, hlam1]
    by_cases ha0 : a = a0
    · subst ha0
      rw [ite_eq_left ⟨rfl, by simp [a0]⟩, ite_eq_left rfl]; ring
    · by_cases ha1 : a = a1
      · subst ha1; have hgamma := case1F_eval_partner_mul_msrGamma hlam i true b
        simp only [Bool.toNat_true] at hgamma
        have hpt : msrBitAt (m + 1) a1 i = true ∧ msrBitAt (m + 1) a0 i = false ∧
            ∀ j ≠ i, msrBitAt (m + 1) a1 j = msrBitAt (m + 1) a0 j :=
          ⟨by simp [a1], by simp [a0], fun j hj ↦ (hpart01 j hj).symm⟩
        rw [ite_eq_right (fun h ↦ absurd h.1 ha0), ite_eq_left hpt, ite_eq_right ha0,
          ite_eq_left rfl]
        rw [← hlam1'] at hgamma ⊢; rw [← hgamma]; ring
      · have hno : ¬ (msrBitAt (m + 1) a i = true ∧ msrBitAt (m + 1) a0 i = false ∧
            ∀ j ≠ i, msrBitAt (m + 1) a j = msrBitAt (m + 1) a0 j) := by
          rintro ⟨-, -, hj⟩; apply hdrop_ne ha0 ha1; apply msrBitAt_ext; intro j'
          rw [msrBitAt_msrDropBitAt, hj (i.succAbove j') (Fin.succAbove_ne i j')]; simp [a0]
        rw [ite_eq_right (fun h ↦ absurd h.1 ha0), ite_eq_right hno, ite_eq_right ha0,
          ite_eq_right ha1, zero_mul]

/-- Trivial kernel of `case1Q z₁ lam` whenever `lam` is injective and `γ_{6i+1} ≠ γ_{6i+2}`. -/
theorem case1Q_mulVec_eq_zero {F : Type*} [Field F] {z₁ : ℕ} {lam : Fin (6 * z₁) → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin z₁, msrGamma lam i false ≠ msrGamma lam i true)
    {v : (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1)) → F}
    (hv : case1Q z₁ lam *ᵥ v = 0) : v = 0 := by
  cases z₁ with
  | zero => ext c; exact Fin.elim0 c.1.1
  | succ m =>
    rw [case1Q_eq_diag_mul_qbarMatrix (Nat.succ_pos m) lam hlam, ← Matrix.mulVec_mulVec] at hv
    have hlam' : ∀ i j : Fin (m + 1), i < j → ∀ u₁ u₂ : Bool,
        lam ⟨6 * i.1 + 1 + u₁.toNat, by cases u₁ <;> simp <;> omega⟩ ≠
          lam ⟨6 * j.1 + 1 + u₂.toNat, by cases u₂ <;> simp <;> omega⟩ := by
      intro i j hij u₁ u₂; refine hlam.ne (Fin.ne_of_val_ne ?_)
      cases u₁ <;> cases u₂ <;> simp <;> omega
    have hdiag0 := eq_zero_of_qbarMatrix_mulVec_eq_zero hlam' hγ hv
    ext c; have hc := congrFun hdiag0 c; rw [Matrix.mulVec_diagonal] at hc
    exact (mul_eq_zero.mp hc).resolve_left (case1Scale_ne_zero hlam c)

/-- Determinant nonvanishing (`Lemma \ref{lm:det}`) for the active column matrix
`case1Q z₁ lam` reindexed onto a square index set via `qbarRowEquiv z₁`. -/
theorem det_case1Q_reindex_ne_zero {F : Type*} [Field F] {z₁ : ℕ} {lam : Fin (6 * z₁) → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin z₁, msrGamma lam i false ≠ msrGamma lam i true) :
    ((case1Q z₁ lam).reindex (qbarRowEquiv z₁) (Equiv.refl _)).det ≠ 0 := by
  let Msq := (case1Q z₁ lam).reindex (qbarRowEquiv z₁) (Equiv.refl _)
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff (M := Msq)]
  rintro ⟨y, hy0, hy⟩
  apply hy0
  exact case1Q_mulVec_eq_zero hlam hγ (by
    ext ⟨a, l⟩
    simpa [Msq, Matrix.mulVec, dotProduct] using congrFun hy (qbarRowEquiv z₁ (a, l)))

/-- First-stage kernel vanishing: if `msrParityMatrix z₁ (3 * z₁) lam *ᵥ y = 0`, then
`y (3i, b) = 0` for `b_i = true` and `y (3i + 1, b) = 0` for `b_i = false`. -/
theorem case1_step1_eq_zero {F : Type*} [Field F] {z₁ : ℕ} {lam : Fin (6 * z₁) → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin z₁, msrGamma lam i false ≠ msrGamma lam i true)
    {y : Fin (3 * z₁) × Fin (2 ^ z₁) → F}
    (hy : msrParityMatrix z₁ (3 * z₁) lam *ᵥ y = 0) :
    (∀ (i : Fin z₁) (b : Fin (2 ^ z₁)), msrBitAt z₁ b i = true →
      y (⟨3 * i.1, by omega⟩, b) = 0) ∧
    (∀ (i : Fin z₁) (b : Fin (2 ^ z₁)), msrBitAt z₁ b i = false →
      y (⟨3 * i.1 + 1, by omega⟩, b) = 0) := by
  cases z₁ with
  | zero => exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    have hmul :
        (case1Annihilator (m + 1) lam * msrParityMatrix (m + 1) (3 * (m + 1)) lam) *ᵥ y = 0 := by
      rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
    have hQ : case1Q (m + 1) lam *ᵥ (fun c ↦ y (case1QCol (m + 1) c)) = 0 := by
      ext row
      have hrow := congrFun hmul row; rw [Matrix.mulVec, dotProduct] at hrow ⊢
      have hinj := case1QCol_injective (m + 1)
      have hsub : (∑ col ∈ Finset.univ.image (case1QCol (m + 1)),
          (case1Annihilator (m + 1) lam * msrParityMatrix (m + 1) (3 * (m + 1)) lam) row col *
            y col) = 0 := by
        rw [Finset.sum_subset (Finset.subset_univ _)]
        · exact hrow
        · intro col _ hcol_nmem
          have h0 := case1_annihilator_mul_eq_zero_of_notMem_range (m + 1) lam row col
            (by simpa [Finset.mem_image] using hcol_nmem)
          simp [h0]
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)] at hsub; exact hsub
    have hyQ := case1Q_mulVec_eq_zero hlam hγ hQ
    refine ⟨fun i b hbi ↦ ?_, fun i b hbi ↦ ?_⟩
    · have h := congrFun hyQ ((i, false), msrDropBitAt m i b)
      have hb_eq : msrInsertBitAt m i (!false) (msrDropBitAt m i b) = b := by
        rw [Bool.not_false, ← hbi]; exact msrInsertBitAt_msrDropBitAt m i b
      rw [case1QCol_apply_succ, hb_eq] at h; simpa using h
    · have h := congrFun hyQ ((i, true), msrDropBitAt m i b)
      have hb_eq : msrInsertBitAt m i (!true) (msrDropBitAt m i b) = b := by
        rw [Bool.not_true, ← hbi]; exact msrInsertBitAt_msrDropBitAt m i b
      rw [case1QCol_apply_succ, hb_eq] at h; simpa using h

/-- Full Case 1 invertibility: `msrParityMatrix z₁ (3 * z₁) lam` has trivial right kernel whenever
`lam` is injective and `γ_{6i+1} ≠ γ_{6i+2}` for all `i : Fin z₁`. -/
theorem case1_mulVec_eq_zero {F : Type*} [Field F] {z₁ : ℕ} {lam : Fin (6 * z₁) → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin z₁, msrGamma lam i false ≠ msrGamma lam i true)
    {y : Fin (3 * z₁) × Fin (2 ^ z₁) → F}
    (hy : msrParityMatrix z₁ (3 * z₁) lam *ᵥ y = 0) : y = 0 := by
  have ⟨hy0, hy1⟩ := case1_step1_eq_zero hlam hγ hy
  have hy_rem : ∀ (b : Fin (2 ^ z₁)) (i : Fin z₁),
      (msrBitAt z₁ b i = false → y (⟨3 * i.1, by omega⟩, b) = 0) ∧
      (msrBitAt z₁ b i = true → y (⟨3 * i.1 + 1, by omega⟩, b) = 0) ∧
      y (⟨3 * i.1 + 2, by omega⟩, b) = 0 := by
    intro b
    let α₁ : Fin z₁ → Fin (6 * z₁) := fun i ↦
      if msrBitAt z₁ b i = false then ⟨6 * i.1, by omega⟩ else ⟨6 * i.1 + 3, by omega⟩
    let α₂ : Fin z₁ → Fin (6 * z₁) := fun i ↦
      ⟨6 * i.1 + 4 + (msrBitAt z₁ b i).toNat, by cases msrBitAt z₁ b i <;> simp <;> omega⟩
    let α : Fin z₁ ⊕ Fin z₁ → Fin (6 * z₁) := Sum.elim α₁ α₂
    have hα_inl : ∀ i, (α (Sum.inl i)).1 = 6 * i.1 ∨ (α (Sum.inl i)).1 = 6 * i.1 + 3 :=
      fun i ↦ by dsimp [α, α₁]; split_ifs <;> [left; right] <;> rfl
    have hα_inr : ∀ i, (α (Sum.inr i)).1 = 6 * i.1 + 4 ∨ (α (Sum.inr i)).1 = 6 * i.1 + 5 :=
      fun i ↦ by dsimp [α, α₂]; cases msrBitAt z₁ b i <;> [left; right] <;> rfl
    have hα_inj : Function.Injective α := by
      rintro (i₁ | i₁) (i₂ | i₂) h <;> have hv := congrArg Fin.val h
      · rcases hα_inl i₁ with h1 | h1 <;> rcases hα_inl i₂ with h2 | h2 <;>
          exact congrArg Sum.inl (Fin.ext (by omega))
      · exfalso; rcases hα_inl i₁ with h1 | h1 <;> rcases hα_inr i₂ with h2 | h2 <;> omega
      · exfalso; rcases hα_inr i₁ with h1 | h1 <;> rcases hα_inl i₂ with h2 | h2 <;> omega
      · rcases hα_inr i₁ with h1 | h1 <;> rcases hα_inr i₂ with h2 | h2 <;>
          exact congrArg Sum.inr (Fin.ext (by omega))
    have hli := linearIndependent_vandermondeCol_of_card_le (R := F) (ι := Fin z₁ ⊕ Fin z₁)
      (r := 3 * z₁) (by simp; omega) (hlam.comp hα_inj)
    let c : Fin z₁ ⊕ Fin z₁ → F := Sum.elim
      (fun i ↦ if msrBitAt z₁ b i = false then y (⟨3 * i.1, by omega⟩, b)
        else y (⟨3 * i.1 + 1, by omega⟩, b))
      (fun i ↦ y (⟨3 * i.1 + 2, by omega⟩, b))
    have hlin : (∑ s : Fin z₁ ⊕ Fin z₁, c s • vandermondeCol (3 * z₁) (lam (α s))) = 0 := by
      ext l; rw [Finset.sum_apply, Pi.zero_apply]
      have hrow := congrFun hy (b, l); rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hrow
      let e : Fin z₁ × Fin 3 ≃ Fin (3 * z₁) :=
        { toFun := fun (i, m) ↦ ⟨3 * i.1 + m.1, by omega⟩
          invFun := fun p ↦
            (⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩, ⟨p.1 % 3, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun (i, m) ↦ Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
          right_inv := fun p ↦ Fin.ext (by dsimp; omega) }
      rw [← e.sum_comp (fun p ↦ ∑ b' : Fin (2 ^ z₁),
        msrParityMatrix z₁ (3 * z₁) lam (b, l) (p, b') * y (p, b')), Fintype.sum_prod_type] at hrow
      have hterm : ∀ i : Fin z₁,
          (∑ m : Fin 3, ∑ b' : Fin (2 ^ z₁),
            msrParityMatrix z₁ (3 * z₁) lam (b, l) (e (i, m), b') * y (e (i, m), b')) =
          c (Sum.inl i) * vandermondeCol (3 * z₁) (lam (α (Sum.inl i))) l +
            c (Sum.inr i) * vandermondeCol (3 * z₁) (lam (α (Sum.inr i))) l := by
        intro i; rw [Fin.sum_univ_three]; simp only [msrParityMatrix_apply]
        have he0 : e (i, 0) = ⟨3 * i.1, by omega⟩ := rfl
        have he1 : e (i, 1) = ⟨3 * i.1 + 1, by omega⟩ := rfl
        have he2 : e (i, 2) = ⟨3 * i.1 + 2, by omega⟩ := rfl
        rw [he0, he1, he2]
        have h0 : (∑ b' : Fin (2 ^ z₁),
            msrBlockVec z₁ (3 * z₁) lam ⟨3 * i.1, by omega⟩ b b' l *
              y (⟨3 * i.1, by omega⟩, b')) =
            if msrBitAt z₁ b i = false then
              y (⟨3 * i.1, by omega⟩, b) * vandermondeCol (3 * z₁) (lam ⟨6 * i.1, by omega⟩) l
            else 0 := by
          simp only [msrBlockVec_three_mul]; rw [Finset.sum_eq_single b]
          · by_cases hbi : msrBitAt z₁ b i = false
            · have hidx : (⟨6 * i.1 + (msrBitAt z₁ b i).toNat, by simp [hbi]⟩ :
                  Fin (6 * z₁)) = ⟨6 * i.1, by omega⟩ := Fin.ext (by simp [hbi])
              rw [hidx, ite_eq_left rfl, ite_eq_left hbi, mul_comm]
            · have htrue : msrBitAt z₁ b i = true := Bool.eq_true_of_not_eq_false hbi
              rw [ite_eq_left rfl, ite_eq_right (fun h ↦ absurd (h.symm.trans htrue) (by decide)),
                hy0 i b htrue, mul_zero]
          · intro b' _ hb'; rw [ite_eq_right (fun h ↦ absurd h hb'.symm)]
            split_ifs with hpart
            · rw [hy0 i b' hpart.2.1, mul_zero]
            · rw [Pi.zero_apply, zero_mul]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        have h1 : (∑ b' : Fin (2 ^ z₁),
            msrBlockVec z₁ (3 * z₁) lam ⟨3 * i.1 + 1, by omega⟩ b b' l *
              y (⟨3 * i.1 + 1, by omega⟩, b')) =
            if msrBitAt z₁ b i = true then
              y (⟨3 * i.1 + 1, by omega⟩, b) *
                vandermondeCol (3 * z₁) (lam ⟨6 * i.1 + 3, by omega⟩) l
            else 0 := by
          simp only [msrBlockVec_three_mul_add_one]; rw [Finset.sum_eq_single b]
          · by_cases hbi : msrBitAt z₁ b i = false
            · rw [ite_eq_left rfl, ite_eq_right (fun h ↦ absurd (hbi.symm.trans h) (by decide)),
                hy1 i b hbi, mul_zero]
            · have htrue : msrBitAt z₁ b i = true := Bool.eq_true_of_not_eq_false hbi
              have hidx : (⟨6 * i.1 + 2 + (msrBitAt z₁ b i).toNat, by simp [htrue]; omega⟩ :
                  Fin (6 * z₁)) = ⟨6 * i.1 + 3, by omega⟩ := Fin.ext (by simp [htrue])
              rw [hidx, ite_eq_left rfl, ite_eq_left htrue, mul_comm]
          · intro b' _ hb'; rw [ite_eq_right (fun h ↦ absurd h hb'.symm)]
            split_ifs with hpart
            · rw [hy1 i b' hpart.2.1, mul_zero]
            · rw [Pi.zero_apply, zero_mul]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        have h2 : (∑ b' : Fin (2 ^ z₁),
            msrBlockVec z₁ (3 * z₁) lam ⟨3 * i.1 + 2, by omega⟩ b b' l *
              y (⟨3 * i.1 + 2, by omega⟩, b')) =
            y (⟨3 * i.1 + 2, by omega⟩, b) *
              vandermondeCol (3 * z₁) (lam ⟨6 * i.1 + 4 + (msrBitAt z₁ b i).toNat,
                by cases msrBitAt z₁ b i <;> simp <;> omega⟩) l := by
          simp only [msrBlockVec_three_mul_add_two]
          rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb'.symm])
            (fun hb ↦ absurd (Finset.mem_univ b) hb), ite_eq_left rfl, mul_comm]
        rw [h0, h1, h2]; dsimp [c, α, α₁, α₂]
        by_cases hbi : msrBitAt z₁ b i = false
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero]
        · have htrue : msrBitAt z₁ b i = true := Bool.eq_true_of_not_eq_false hbi
          simp only [htrue, Bool.true_eq_false, ↓reduceIte, Bool.toNat_true]; ring
      simp_rw [hterm, Finset.sum_add_distrib] at hrow
      rw [Fintype.sum_sum_type]; simp only [Pi.smul_apply, smul_eq_mul]; exact hrow
    have hc0 := Fintype.linearIndependent_iff.mp hli c hlin
    intro i; have hci := hc0 (Sum.inl i); have hci2 := hc0 (Sum.inr i); dsimp [c] at hci hci2
    refine ⟨fun h ↦ by simpa [h] using hci, fun h ↦ by simpa [h] using hci, hci2⟩
  ext ⟨p, b⟩
  let i : Fin z₁ := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
  have hm_lt : p.1 % 3 < 3 := Nat.mod_lt p.1 (by decide)
  rcases (by omega : p.1 % 3 = 0 ∨ p.1 % 3 = 1 ∨ p.1 % 3 = 2) with hm | hm | hm
  · rw [show p = ⟨3 * i.1, by dsimp [i]; omega⟩ from Fin.ext (by dsimp [i]; omega)]
    cases hbi : msrBitAt z₁ b i <;> [exact (hy_rem b i).1 hbi; exact hy0 i b hbi]
  · rw [show p = ⟨3 * i.1 + 1, by dsimp [i]; omega⟩ from Fin.ext (by dsimp [i]; omega)]
    cases hbi : msrBitAt z₁ b i <;> [exact hy1 i b hbi; exact (hy_rem b i).2.1 hbi]
  · rw [show p = ⟨3 * i.1 + 2, by dsimp [i]; omega⟩ from Fin.ext (by dsimp [i]; omega)]
    exact (hy_rem b i).2.2

/-- Canonical-block formulation of Case 1 invertibility:
`canonBlockMat ![z₁, 0, 0, 0, 0, 0, 0] (3 * z₁) lam *ᵥ y = 0 → y = 0`. -/
theorem canonBlockMat_case1_mulVec_eq_zero {F : Type*} [Field F] {z₁ : ℕ}
    {lam : Fin (6 * canonSumZ ![z₁, 0, 0, 0, 0, 0, 0]) → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin z₁,
      msrGamma (fun j : Fin (6 * z₁) ↦
          lam ⟨j.1, by rw [canonSumZ_case1]; exact j.2⟩) i false ≠
        msrGamma (fun j : Fin (6 * z₁) ↦
          lam ⟨j.1, by rw [canonSumZ_case1]; exact j.2⟩) i true)
    {y : Fin (canonCountZ ![z₁, 0, 0, 0, 0, 0, 0]) ×
      Fin (2 ^ canonSumZ ![z₁, 0, 0, 0, 0, 0, 0]) → F}
    (hy : canonBlockMat ![z₁, 0, 0, 0, 0, 0, 0] (3 * z₁) lam *ᵥ y = 0) : y = 0 := by
  let lam' : Fin (6 * z₁) → F := fun j : Fin (6 * z₁) ↦
    lam ⟨j.1, by rw [canonSumZ_case1]; exact j.2⟩
  have hlam' : Function.Injective lam' := fun j₁ j₂ h ↦ Fin.ext (congrArg Fin.val (hlam h))
  let eCnt := finCongr (canonCountZ_case1 z₁)
  let ePow := finCongr (congrArg (2 ^ ·) (canonSumZ_case1 z₁))
  let y' : Fin (3 * z₁) × Fin (2 ^ z₁) → F := fun (p, b) ↦ y (eCnt.symm p, ePow.symm b)
  have hblk_cast : ∀ {v w : ℕ} (hw : v = w) (lam0 : Fin (6 * v) → F) (p0 : Fin (3 * v))
      (a0 b0 : Fin (2 ^ v)),
      msrBlockVec v (3 * z₁) lam0 p0 a0 b0 =
        msrBlockVec w (3 * z₁) (fun j ↦ lam0 ⟨j.1, by rw [hw]; exact j.2⟩)
          (finCongr (congrArg (3 * ·) hw) p0) (finCongr (congrArg (2 ^ ·) hw) a0)
          (finCongr (congrArg (2 ^ ·) hw) b0) := by
    intro v w hw; subst hw; intros; rfl
  have hy' : msrParityMatrix z₁ (3 * z₁) lam' *ᵥ y' = 0 := by
    ext ⟨a, l⟩; have ha := congrFun hy (ePow.symm a, l)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at ha ⊢
    let e := eCnt.prodCongr ePow; rw [← e.sum_comp, ← ha]
    refine Finset.sum_congr rfl fun ⟨t, b⟩ _ ↦ ?_
    have hval := canonNodeEmb_case1 z₁ t
    have hcast := congrFun (hblk_cast (canonSumZ_case1 z₁) lam
      (canonNodeEmb ![z₁, 0, 0, 0, 0, 0, 0] t) (ePow.symm a) b) l
    have ha_eq : msrBlockVec (canonSumZ ![z₁, 0, 0, 0, 0, 0, 0]) (3 * z₁) lam
        (canonNodeEmb ![z₁, 0, 0, 0, 0, 0, 0] t) (ePow.symm a) b l =
        msrBlockVec z₁ (3 * z₁) lam' (eCnt t) a (ePow b) l := by
      simpa [eCnt, ePow, lam', hval, Fin.ext_iff] using hcast
    simp only [msrParityMatrix_apply, canonBlockMat_apply, y', e, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.symm_apply_apply]
    rw [ha_eq]
  have hy'_zero := case1_mulVec_eq_zero hlam' hγ hy'
  ext ⟨t, b⟩; simpa [y', eCnt, ePow] using congrFun hy'_zero (eCnt t, ePow b)

/-- Concrete verification at `z₁ = 2, r = 6`: explicit nonzero and vanishing entries of
`case1Annihilator 2 lam * msrParityMatrix 2 6 lam` over any commutative ring. -/
theorem case1_example_annihilator_mul {F : Type*} [CommRing F] (lam : Fin 12 → F)
    (a : Fin 4) (k : Fin 2) (p : Fin 6) (b : Fin 4) :
    (case1Annihilator 2 lam * msrParityMatrix 2 6 lam) (a, k) (p, b) =
      match p.1 with
      | 0 =>
        if a = 0 ∧ b = 1 then -(case1F 2 lam 0).eval (lam 1) * vandermondeCol 2 (lam 1) k
        else if a = 1 ∧ b = 1 then (case1F 2 lam 1).eval (lam 1) * vandermondeCol 2 (lam 1) k
        else if a = 2 ∧ b = 3 then -(case1F 2 lam 2).eval (lam 1) * vandermondeCol 2 (lam 1) k
        else if a = 3 ∧ b = 3 then (case1F 2 lam 3).eval (lam 1) * vandermondeCol 2 (lam 1) k
        else 0
      | 1 =>
        if a = 0 ∧ b = 0 then (case1F 2 lam 0).eval (lam 2) * vandermondeCol 2 (lam 2) k
        else if a = 1 ∧ b = 0 then -(case1F 2 lam 1).eval (lam 2) * vandermondeCol 2 (lam 2) k
        else if a = 2 ∧ b = 2 then (case1F 2 lam 2).eval (lam 2) * vandermondeCol 2 (lam 2) k
        else if a = 3 ∧ b = 2 then -(case1F 2 lam 3).eval (lam 2) * vandermondeCol 2 (lam 2) k
        else 0
      | 3 =>
        if a = 0 ∧ b = 2 then -(case1F 2 lam 0).eval (lam 7) * vandermondeCol 2 (lam 7) k
        else if a = 1 ∧ b = 3 then -(case1F 2 lam 1).eval (lam 7) * vandermondeCol 2 (lam 7) k
        else if a = 2 ∧ b = 2 then (case1F 2 lam 2).eval (lam 7) * vandermondeCol 2 (lam 7) k
        else if a = 3 ∧ b = 3 then (case1F 2 lam 3).eval (lam 7) * vandermondeCol 2 (lam 7) k
        else 0
      | 4 =>
        if a = 0 ∧ b = 0 then (case1F 2 lam 0).eval (lam 8) * vandermondeCol 2 (lam 8) k
        else if a = 1 ∧ b = 1 then (case1F 2 lam 1).eval (lam 8) * vandermondeCol 2 (lam 8) k
        else if a = 2 ∧ b = 0 then -(case1F 2 lam 2).eval (lam 8) * vandermondeCol 2 (lam 8) k
        else if a = 3 ∧ b = 1 then -(case1F 2 lam 3).eval (lam 8) * vandermondeCol 2 (lam 8) k
        else 0
      | _ => 0 := by
  rw [case1_annihilator_mul_msrParityMatrix]
  have hbit0 : ∀ x : Fin 4, msrBitAt 2 x 0 = decide (x.1 % 2 = 1) := by
    intro x; fin_cases x <;> decide
  have hbit1 : ∀ x : Fin 4, msrBitAt 2 x 1 = decide (2 ≤ x.1) := by
    intro x; fin_cases x <;> decide
  fin_cases p <;> fin_cases a <;> fin_cases b <;> simp [hbit0, hbit1, Fin.forall_fin_two]

/-- Concrete verification at `z₁ = 2, r = 6`: explicit entries of the active column submatrix
`case1Q 2 lam` over any commutative ring. -/
theorem case1_example_Q {F : Type*} [CommRing F] (lam : Fin 12 → F)
    (a : Fin 4) (k : Fin 2) (c : (Fin 2 × Bool) × Fin 2) :
    case1Q 2 lam (a, k) c =
      match c with
      | ((0, false), 0) =>
        if a = 0 then -(case1F 2 lam 0).eval (lam 1) * vandermondeCol 2 (lam 1) k
        else if a = 1 then (case1F 2 lam 1).eval (lam 1) * vandermondeCol 2 (lam 1) k else 0
      | ((0, false), 1) =>
        if a = 2 then -(case1F 2 lam 2).eval (lam 1) * vandermondeCol 2 (lam 1) k
        else if a = 3 then (case1F 2 lam 3).eval (lam 1) * vandermondeCol 2 (lam 1) k else 0
      | ((0, true), 0) =>
        if a = 0 then (case1F 2 lam 0).eval (lam 2) * vandermondeCol 2 (lam 2) k
        else if a = 1 then -(case1F 2 lam 1).eval (lam 2) * vandermondeCol 2 (lam 2) k else 0
      | ((0, true), 1) =>
        if a = 2 then (case1F 2 lam 2).eval (lam 2) * vandermondeCol 2 (lam 2) k
        else if a = 3 then -(case1F 2 lam 3).eval (lam 2) * vandermondeCol 2 (lam 2) k else 0
      | ((1, false), 0) =>
        if a = 0 then -(case1F 2 lam 0).eval (lam 7) * vandermondeCol 2 (lam 7) k
        else if a = 2 then (case1F 2 lam 2).eval (lam 7) * vandermondeCol 2 (lam 7) k else 0
      | ((1, false), 1) =>
        if a = 1 then -(case1F 2 lam 1).eval (lam 7) * vandermondeCol 2 (lam 7) k
        else if a = 3 then (case1F 2 lam 3).eval (lam 7) * vandermondeCol 2 (lam 7) k else 0
      | ((1, true), 0) =>
        if a = 0 then (case1F 2 lam 0).eval (lam 8) * vandermondeCol 2 (lam 8) k
        else if a = 2 then -(case1F 2 lam 2).eval (lam 8) * vandermondeCol 2 (lam 8) k else 0
      | ((1, true), 1) =>
        if a = 1 then (case1F 2 lam 1).eval (lam 8) * vandermondeCol 2 (lam 8) k
        else if a = 3 then -(case1F 2 lam 3).eval (lam 8) * vandermondeCol 2 (lam 8) k else 0 := by
  rcases c with ⟨⟨i, u⟩, b⟩
  rw [case1Q_apply, case1QCol_apply_succ, case1_example_annihilator_mul]
  fin_cases i <;> cases u <;> fin_cases b <;> fin_cases a <;> rfl

end Case1Invertibility

end Papers.arxiv_2208_04159
