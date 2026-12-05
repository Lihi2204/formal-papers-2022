module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Araya, Masaaki Harada, Koji
   Momihara, "Hadamard matrices related to a certain series of ternary self-dual codes",
   arXiv:2205.15498v1, https://arxiv.org/abs/2205.15498, DOI:
   https://doi.org/10.1007/s10623-022-01127-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HadamardMatrix.WeighingMatrix
public import PaperLib.InformationTheory.Coding.TernarySelfDual
public import Papers.arxiv_2205_15498.NebeVillarCode

import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hadamard Matrix Characterization, Self-Duality, and Equivalence for $NV^{(a)}(p)$

Formalizes Sections 2.3 and 3 of `arXiv:2205.15498v1` under standard Lean axioms:

1. **Szekeres SDS equivalence (`Theorem 4`, `Lemma lem:SDS`)**: exact identification of
   `nvHadamard p 1` and diagonal equivalence of `nvHadamard p (-1)` with Szekeres SDS matrices,
   yielding `(nvHadamard p a).IsHadamard` for all primes `p % 8 = 5` and `a ∈ {1, -1}`.
2. **Matrix identities for `X, Y, B_w, B_{εw}`**: `X ^ 2 + Y ^ 2 = -p • 1`, `X * Y = Y * X`,
   skew-symmetry and `B_w ^ 2 = B_{εw} ^ 2 = -p • 1`, and `B_w * B_{εw} + B_{εw} * B_w = 0`.
3. **Self-duality and rank**: `(nvGenMatrix p a) * (nvGenMatrix p a)ᵀ = 0`, `rank = p + 1`, and
   `(nvCode p a).IsSelfDual` for all primes `p % 8 = 5` (`p % 24 = 5` and `p % 24 = 13`).
4. **Monomial equivalence**: `TauCeti.IsMonomialEquivalent (nvCode p 1) (nvCode p (-1))` for all
   primes `p % 8 = 5`, including `p = 29`.
5. **Section 3 main results**: `2(p + 1)` Hadamard-matrix weight codewords in `nvCode p a`
   (`p % 24 = 5`), `(a • nvHadamard p a).IsSkewHadamard`, and generation by `nvHadamard p a`.
-/

public section

namespace Papers.arxiv_2205_15498

open scoped BigOperators Matrix OnePoint

private def boolBlock {α R : Type*} (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix α α R) :
    Matrix (Bool × α) (Bool × α) R :=
  Matrix.of fun
    | (false, u), (false, v) => M₀₀ u v | (false, u), (true, v) => M₀₁ u v
    | (true, u), (false, v) => M₁₀ u v | (true, u), (true, v) => M₁₁ u v

private lemma boolBlock_add {α R : Type*} [Add R] (A B C D A' B' C' D' : Matrix α α R) :
    boolBlock A B C D + boolBlock A' B' C' D' =
      boolBlock (A + A') (B + B') (C + C') (D + D') := by ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> rfl

private lemma boolBlock_neg {α R : Type*} [Neg R] (A B C D : Matrix α α R) :
    -boolBlock A B C D = boolBlock (-A) (-B) (-C) (-D) := by ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> rfl

private lemma boolBlock_smul {α R : Type*} [SMul ℤ R] (c : ℤ) (A B C D : Matrix α α R) :
    c • boolBlock A B C D =
      boolBlock (c • A) (c • B) (c • C) (c • D) := by ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> rfl

private lemma boolBlock_one {α R : Type*} [DecidableEq α] [Zero R] [One R] :
    (1 : Matrix (Bool × α) (Bool × α) R) = boolBlock 1 0 0 1 := by
  ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp [boolBlock, Matrix.one_apply]

private lemma boolBlock_zero {α R : Type*} [Zero R] :
    boolBlock (0 : Matrix α α R) 0 0 0 = 0 := by ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> rfl

private lemma boolBlock_transpose {α R : Type*} (A B C D : Matrix α α R) :
    (boolBlock A B C D)ᵀ = boolBlock Aᵀ Cᵀ Bᵀ Dᵀ := by ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> rfl

private lemma boolBlock_mul {α R : Type*} [Fintype α] [NonUnitalNonAssocSemiring R]
    (A B C D A' B' C' D' : Matrix α α R) :
    boolBlock A B C D * boolBlock A' B' C' D' =
      boolBlock (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  ext ⟨_ | _, u⟩ ⟨_ | _, v⟩ <;> simp [boolBlock, Matrix.mul_apply, Fintype.sum_prod_type, add_comm]

private lemma nvHadamard_eq_boolBlock (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvHadamard p a =
      boolBlock (nvMatrixA p a) (nvMatrixB p a) (-(nvMatrixB p a)ᵀ) (nvMatrixA p a)ᵀ := by
  ext ⟨_ | _, u⟩ ⟨_ | _, v⟩ <;>
    simp only [boolBlock, Matrix.of_apply, nvHadamard_false_false, nvHadamard_false_true,
      nvHadamard_true_false, nvHadamard_true_true, nvMatrixA_def, nvMatrixB_def,
      Matrix.neg_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := u)]
  ring

/-! ### 1. Szekeres SDS Equivalence and Hadamard Property (`p % 8 = 5`) -/

private lemma card_zmod_mod_eight {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    Fintype.card (ZMod p) % 8 = 5 := by simpa [ZMod.card p] using hp

private lemma card_bool_prod_onePoint (p : ℕ) [Fact p.Prime] :
    Fintype.card (Bool × OnePoint (ZMod p)) = 2 * (p + 1) := by
  rw [Fintype.card_prod, Fintype.card_bool, OnePoint.card_onePoint, ZMod.card p]

private lemma zmod4_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

private lemma exists_mem_quarticCoset {p : ℕ} [Fact p.Prime]
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) {x : ZMod p} (hx : x ≠ 0) :
    ∃ i : ZMod 4, x ∈ FiniteField.quarticCoset ω i := by
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  have hmem : x ∈ Finset.univ.biUnion (FiniteField.quarticCoset ω) := by
    rw [FiniteField.biUnion_quarticCoset hω']; exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem; exact ⟨i, hi⟩

private lemma mem_quarticCoset_iff_of_mem {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) {x : ZMod p} {i : ZMod 4}
    (hi : x ∈ FiniteField.quarticCoset ω i) (j : ZMod 4) :
    (x ∈ FiniteField.quarticCoset ω j) ↔ i = j := by
  have hF := card_zmod_mod_eight hp
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  exact ⟨fun hj ↦ by_contra fun hij ↦
    (Finset.disjoint_left.mp (FiniteField.disjoint_quarticCoset hF hω' hij)) hi hj,
    fun hij ↦ hij ▸ hi⟩

private lemma exists_isPrimitiveRoot_zmod (p : ℕ) [hp : Fact p.Prime] :
    ∃ ω : ZMod p, IsPrimitiveRoot ω (p - 1) := by
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨(g : ZMod p), ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · have hgpow : g ^ (p - 1) = 1 := by rw [← hord, pow_orderOf_eq_one]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hgpow
  · have hgpow : g ^ l = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hl)
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one hgpow

/-- Specialization of the Wallis--Whiteman / Szekeres supplementary difference set Hadamard
construction (`Lemma lem:SDS`). -/
theorem isHadamard_sds_of_pair {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} {D₁ D₂ : Finset G}
    (hD : Finset.IsDifferenceFamily (2 * m + 1) (fun _ : Fin 2 ↦ m) (m - 1) ![D₁, D₂]) :
    (Matrix.sdsHadamardMatrix D₁ D₂).IsHadamard :=
  hD.isHadamard_sdsHadamardMatrix

private lemma quarticCoset_ite_eq_neg_typeOne {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) {i₁ i₂ j₁ j₂ : ZMod 4} {x y : ZMod p}
    (hcos : ∀ i : ZMod 4, (if i = i₁ ∨ i = i₂ then (1 : ℤ) else -1) =
      -(if i = j₁ ∨ i = j₂ then 1 else -1)) :
    (if y = x then (1 : ℤ)
      else if y - x ∈ FiniteField.quarticCoset ω i₁ ∪ FiniteField.quarticCoset ω i₂
        then 1 else -1) =
      -Finset.typeOneMatrix (FiniteField.quarticCoset ω j₁ ∪ FiniteField.quarticCoset ω j₂)
        x y := by
  classical
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  rw [Finset.typeOneMatrix_apply]
  by_cases hyx : y = x
  · subst hyx; simp [FiniteField.zero_notMem_quarticCoset hω']
  · obtain ⟨i, hi⟩ := exists_mem_quarticCoset hω (sub_ne_zero.mpr hyx)
    simp only [hyx, ↓reduceIte, Finset.mem_union, mem_quarticCoset_iff_of_mem hp hω hi]
    exact hcos i

/-- Exact entrywise equality identifying `nvHadamard p 1` with the Szekeres SDS Hadamard
matrix `H(C_2 ∪ C_{2+ε}, C_0 ∪ C_{ε+2})` for all primes `p % 8 = 5`. -/
theorem nvHadamard_one_eq_sdsHadamardMatrix {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) :
    let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
    nvHadamard p 1 =
      Matrix.sdsHadamardMatrix
        (FiniteField.quarticCoset ω 2 ∪ FiniteField.quarticCoset ω (2 + ε))
        (FiniteField.quarticCoset ω 0 ∪ FiniteField.quarticCoset ω (ε + 2)) := by
  classical
  have hε := (neg_two_mem_quarticCoset_ite hp hω).2; dsimp only at hε ⊢
  have hA' : let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
      ∀ x y : ZMod p, nvMatrixA' p 1 x y = -Finset.typeOneMatrix
        (FiniteField.quarticCoset ω 2 ∪ FiniteField.quarticCoset ω (2 + ε)) x y := by
    intro ε x y; dsimp only [ε]; rw [nvMatrixA'_apply_eq_quarticCoset hp hω]
    refine quarticCoset_ite_eq_neg_typeOne hp hω fun i ↦ ?_
    rcases hε with hε | hε <;> simp only [hε] <;>
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> decide
  have hB' : let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
      ∀ x y : ZMod p, nvMatrixB' p 1 x y = -Finset.typeOneMatrix
        (FiniteField.quarticCoset ω 0 ∪ FiniteField.quarticCoset ω (ε + 2)) x y := by
    intro ε x y; dsimp only [ε]; rw [nvMatrixB'_apply_eq_quarticCoset hp hω]
    refine quarticCoset_ite_eq_neg_typeOne hp hω fun i ↦ ?_
    rcases hε with hε | hε <;> simp only [hε] <;>
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> decide
  rw [nvHadamard_eq_boolBlock]
  ext ⟨_ | _, u⟩ ⟨_ | _, v⟩ <;> cases u using OnePoint.rec <;> cases v using OnePoint.rec
  all_goals first
    | (simp [boolBlock]; done)
    | (simp only [boolBlock, Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply,
        nvMatrixA_coe_coe, nvMatrixB_coe_coe, Matrix.sdsHadamardMatrix_false_coe_false_coe,
        Matrix.sdsHadamardMatrix_false_coe_true_coe, Matrix.sdsHadamardMatrix_true_coe_false_coe,
        Matrix.sdsHadamardMatrix_true_coe_true_coe]
       first | exact hA' _ _ | exact hB' _ _
             | simpa only [neg_neg] using congrArg Neg.neg (hB' _ _))

private lemma ite_neg_one_eq_typeOne {p : ℕ} [Fact p.Prime] {ω : ZMod p}
    (hω : IsPrimitiveRoot ω (p - 1)) (i j : ZMod 4) (x y : ZMod p) :
    (if y = x then (-1 : ℤ)
      else if y - x ∈ FiniteField.quarticCoset ω i ∪ FiniteField.quarticCoset ω j
        then 1 else -1) =
      Finset.typeOneMatrix (FiniteField.quarticCoset ω i ∪ FiniteField.quarticCoset ω j) x y := by
  classical
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  rw [Finset.typeOneMatrix_apply]
  by_cases hyx : y = x <;> [subst hyx; simp [hyx]]
  simp [FiniteField.zero_notMem_quarticCoset hω']

/-- Diagonal `±1` scaling identifying `nvHadamard p (-1)` with
`Matrix.sdsHadamardMatrix (C_0 ∪ C_ε) (C_2 ∪ C_ε)` for all primes `p % 8 = 5`. -/
theorem nvHadamard_neg_one_eq_diagonal_sds {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) (i j : Bool × OnePoint (ZMod p)) :
    let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
    let uRow : Bool × OnePoint (ZMod p) → ℤˣ := fun q ↦ if q.2 = ∞ then 1 else -1
    let uCol : Bool × OnePoint (ZMod p) → ℤˣ := fun q ↦ if q.2 = ∞ then -1 else 1
    (uRow i : ℤ) * nvHadamard p (-1) i j * (uCol j : ℤ) =
      Matrix.sdsHadamardMatrix
        (FiniteField.quarticCoset ω 0 ∪ FiniteField.quarticCoset ω ε)
        (FiniteField.quarticCoset ω 2 ∪ FiniteField.quarticCoset ω ε) i j := by
  classical
  dsimp only
  rw [nvHadamard_eq_boolBlock]
  rcases i with ⟨_ | _, u⟩ <;> rcases j with ⟨_ | _, v⟩ <;>
    cases u using OnePoint.rec <;> cases v using OnePoint.rec
  all_goals first
    | (simp [boolBlock]; done)
    | (simp only [boolBlock, Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply,
        nvMatrixA_coe_coe, nvMatrixB_coe_coe, OnePoint.coe_ne_infty, ↓reduceIte,
        Units.val_neg, Units.val_one, Matrix.sdsHadamardMatrix_false_coe_false_coe,
        Matrix.sdsHadamardMatrix_false_coe_true_coe, Matrix.sdsHadamardMatrix_true_coe_false_coe,
        Matrix.sdsHadamardMatrix_true_coe_true_coe]
       (first | rw [nvMatrixA'_apply_eq_quarticCoset hp hω]
              | rw [nvMatrixB'_apply_eq_quarticCoset hp hω])
       rw [ite_neg_one_eq_typeOne hω]; ring)

/-- **Theorem 4 (case `a = 1`)**: `nvHadamard p 1` is Hadamard equivalent to
`Matrix.sdsHadamardMatrix (C_2 ∪ C_{2+ε}) (C_0 ∪ C_{ε+2})`. -/
theorem isHadamardEquiv_nvHadamard_one_sds {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) :
    let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
    (nvHadamard p 1).IsHadamardEquiv
      (Matrix.sdsHadamardMatrix
        (FiniteField.quarticCoset ω 2 ∪ FiniteField.quarticCoset ω (2 + ε))
        (FiniteField.quarticCoset ω 0 ∪ FiniteField.quarticCoset ω (ε + 2))) := by
  classical
  dsimp only
  rw [nvHadamard_one_eq_sdsHadamardMatrix hp hω]

/-- **Theorem 4 (case `a = -1`)**: `nvHadamard p (-1)` is Hadamard equivalent to
`Matrix.sdsHadamardMatrix (C_0 ∪ C_ε) (C_2 ∪ C_ε)`. -/
theorem isHadamardEquiv_nvHadamard_neg_one_sds {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) :
    let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
    (nvHadamard p (-1)).IsHadamardEquiv
      (Matrix.sdsHadamardMatrix
        (FiniteField.quarticCoset ω 0 ∪ FiniteField.quarticCoset ω ε)
        (FiniteField.quarticCoset ω 2 ∪ FiniteField.quarticCoset ω ε)) := by
  classical
  dsimp only
  set ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
  let uRow : Bool × OnePoint (ZMod p) → ℤˣ := fun q ↦ if q.2 = ∞ then 1 else -1
  let uCol : Bool × OnePoint (ZMod p) → ℤˣ := fun q ↦ if q.2 = ∞ then -1 else 1
  have hmem : ∀ s : ℤˣ, (s : ℤ) ∈ unitary ℤ := fun s ↦ by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Unitary.mem_iff]
  have heq :
      Matrix.of (fun i j ↦ (uRow i : ℤ) * nvHadamard p (-1) i j * (uCol j : ℤ)) =
        Matrix.sdsHadamardMatrix
          (FiniteField.quarticCoset ω 0 ∪ FiniteField.quarticCoset ω ε)
          (FiniteField.quarticCoset ω 2 ∪ FiniteField.quarticCoset ω ε) := by
    ext i j; exact nvHadamard_neg_one_eq_diagonal_sds hp hω i j
  rw [← heq]
  exact (Matrix.IsHadamardEquiv.of_mul_mul (nvHadamard p (-1))
    (fun i ↦ hmem (uRow i)) (fun j ↦ hmem (uCol j))).symm

private lemma isDifferenceFamily_swap {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k lam : ℕ} {D₁ D₂ : Finset G}
    (h : Finset.IsDifferenceFamily v (fun _ : Fin 2 ↦ k) lam ![D₁, D₂]) :
    Finset.IsDifferenceFamily v (fun _ : Fin 2 ↦ k) lam ![D₂, D₁] := by
  obtain ⟨hv, h1, h2, hdiff⟩ := Finset.isDifferenceFamily_pair_iff.mp h
  exact Finset.isDifferenceFamily_pair_iff.mpr
    ⟨hv, h2, h1, fun g hg ↦ by rw [add_comm]; exact hdiff g hg⟩

private lemma isHadamard_sdsHadamardMatrix_quarticCoset_swap {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) (i : ZMod 4) :
    (Matrix.sdsHadamardMatrix
      (FiniteField.quarticCoset ω (i + 1) ∪ FiniteField.quarticCoset ω (i + 2))
      (FiniteField.quarticCoset ω i ∪ FiniteField.quarticCoset ω (i + 1))).IsHadamard := by
  have hdf := isDifferenceFamily_swap (FiniteField.isDifferenceFamily_quarticCoset_union hF hω i)
  have hq : Fintype.card F = 2 * ((Fintype.card F - 1) / 2) + 1 := by omega
  have hlam : (Fintype.card F - 3) / 2 = (Fintype.card F - 1) / 2 - 1 := by omega
  rw [hlam] at hdf; nth_rw 1 [hq] at hdf; exact hdf.isHadamard_sdsHadamardMatrix

private lemma isHadamard_szekeres_one {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) :
    let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
    (Matrix.sdsHadamardMatrix
      (FiniteField.quarticCoset ω 2 ∪ FiniteField.quarticCoset ω (2 + ε))
      (FiniteField.quarticCoset ω 0 ∪ FiniteField.quarticCoset ω (ε + 2))).IsHadamard := by
  classical
  have hε := (neg_two_mem_quarticCoset_ite hp hω).2; dsimp only at hε ⊢
  have hF := card_zmod_mod_eight hp
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  rcases hε with hε | hε <;> simp only [hε]
  · have h := FiniteField.isHadamard_sdsHadamardMatrix_quarticCoset hF hω' 2
    rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
      Finset.union_comm (FiniteField.quarticCoset ω 3)] at h
    simpa [show (2 : ZMod 4) + 1 = 3 by decide, show (1 : ZMod 4) + 2 = 3 by decide] using h
  · have h := isHadamard_sdsHadamardMatrix_quarticCoset_swap hF hω' 0
    rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 2 = 2 by decide,
      Finset.union_comm (FiniteField.quarticCoset ω 1)] at h
    simpa [show (2 : ZMod 4) + 3 = 1 by decide, show (3 : ZMod 4) + 2 = 1 by decide] using h

private lemma isHadamard_szekeres_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) :
    let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
    (Matrix.sdsHadamardMatrix
      (FiniteField.quarticCoset ω 0 ∪ FiniteField.quarticCoset ω ε)
      (FiniteField.quarticCoset ω 2 ∪ FiniteField.quarticCoset ω ε)).IsHadamard := by
  classical
  have hε := (neg_two_mem_quarticCoset_ite hp hω).2; dsimp only at hε ⊢
  have hF := card_zmod_mod_eight hp
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  rcases hε with hε | hε <;> simp only [hε]
  · have h := FiniteField.isHadamard_sdsHadamardMatrix_quarticCoset hF hω' 0
    rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 2 = 2 by decide,
      Finset.union_comm (FiniteField.quarticCoset ω 1)] at h
    exact h
  · have h := isHadamard_sdsHadamardMatrix_quarticCoset_swap hF hω' 2
    rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
      Finset.union_comm (FiniteField.quarticCoset ω 3)] at h
    exact h

/-- `nvHadamard p a` is a Hadamard matrix of order `2(p + 1)` for every prime `p % 8 = 5` and
`a ∈ {1, -1}`. -/
theorem isHadamard_nvHadamard_of_mod_eight {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {a : ℤ} (ha : a = 1 ∨ a = -1) : (nvHadamard p a).IsHadamard := by
  obtain ⟨ω, hω⟩ := exists_isPrimitiveRoot_zmod p
  rcases ha with rfl | rfl
  · rw [nvHadamard_one_eq_sdsHadamardMatrix hp hω]; exact isHadamard_szekeres_one hp hω
  · exact (isHadamardEquiv_nvHadamard_neg_one_sds hp hω).isHadamard
      (isHadamard_szekeres_neg_one hp hω)

/-! ### 2. Fundamental Identities for `X, Y, B_w, B_{εw}` (`p % 8 = 5`) -/

private lemma nvBlockW_eq_boolBlock (p : ℕ) [Fact p.Prime] :
    nvBlockW p = boolBlock (nvMatrixX p) (nvMatrixY p) (-(nvMatrixY p)ᵀ) (nvMatrixX p)ᵀ := by
  ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> rfl

private lemma nvBlockEpsW_eq_boolBlock (p : ℕ) [Fact p.Prime] :
    nvBlockEpsW p = boolBlock (-(nvMatrixY p)ᵀ) (nvMatrixX p)ᵀ (-nvMatrixX p) (-nvMatrixY p) := by
  ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> rfl

private lemma nvHadamard_one_mul_transpose_blocks {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    nvMatrixA p 1 * (nvMatrixA p 1)ᵀ + nvMatrixB p 1 * (nvMatrixB p 1)ᵀ =
        (2 * (p + 1 : ℤ)) • 1 ∧
      -(nvMatrixA p 1 * nvMatrixB p 1) + nvMatrixB p 1 * nvMatrixA p 1 = 0 := by
  have hH := (Matrix.isHadamard_int_iff_isPmOne.mp
    (isHadamard_nvHadamard_of_mod_eight hp (Or.inl rfl))).2
  rw [nvHadamard_eq_boolBlock, boolBlock_transpose, Matrix.transpose_neg,
    Matrix.transpose_transpose, boolBlock_mul, card_bool_prod_onePoint, boolBlock_one,
    boolBlock_smul, Matrix.mul_neg] at hH
  refine ⟨?_, ?_⟩ <;> ext u v
  · exact congrArg (fun M : Matrix _ _ ℤ ↦ M (false, u) (false, v)) hH
  · exact congrArg (fun M : Matrix _ _ ℤ ↦ M (false, u) (true, v)) hH

private lemma nvMatrixA_one_eq {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    nvMatrixA p 1 = 1 + nvMatrixX p + nvMatrixY p := by
  rw [nvMatrixA_def, nvMatrixY_transpose hp, sub_neg_eq_add, one_smul]; abel

private lemma nvMatrixB_one_eq {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    nvMatrixB p 1 = 1 + nvMatrixY p - nvMatrixX p := by
  rw [nvMatrixB_def, nvMatrixX_transpose hp, one_smul]; abel

/-- For every prime `p % 8 = 5`, `X ^ 2 + Y ^ 2 = -p • 1`. -/
theorem nvMatrixX_sq_add_nvMatrixY_sq {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    nvMatrixX p ^ 2 + nvMatrixY p ^ 2 = -(p : ℤ) • 1 := by
  have h := (nvHadamard_one_mul_transpose_blocks hp).1
  rw [nvMatrixA_one_eq hp, nvMatrixB_one_eq hp] at h
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
    nvMatrixX_transpose hp, nvMatrixY_transpose hp] at h
  have halg :
      (1 + nvMatrixX p + nvMatrixY p) * (1 + -nvMatrixX p + -nvMatrixY p) +
          (1 + nvMatrixY p - nvMatrixX p) * (1 + -nvMatrixY p - -nvMatrixX p) =
        (2 : ℤ) • (1 : Matrix (OnePoint (ZMod p)) (OnePoint (ZMod p)) ℤ) -
          (2 : ℤ) • (nvMatrixX p ^ 2 + nvMatrixY p ^ 2) := by
    simp only [two_smul, add_mul, mul_add, sub_mul, mul_sub, mul_neg, one_mul, mul_one, sq]; abel
  rw [halg] at h; ext u v
  have huv := congr_fun₂ h u v
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at huv ⊢
  by_cases heq : u = v <;> simp only [heq, ↓reduceIte, mul_one, mul_zero] at huv ⊢ <;> omega

/-- For every prime `p % 8 = 5`, `X` and `Y` commute: `X * Y = Y * X`. -/
theorem nvMatrixX_mul_nvMatrixY {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    nvMatrixX p * nvMatrixY p = nvMatrixY p * nvMatrixX p := by
  have h := (nvHadamard_one_mul_transpose_blocks hp).2
  rw [nvMatrixA_one_eq hp, nvMatrixB_one_eq hp] at h
  have halg :
      -((1 + nvMatrixX p + nvMatrixY p) * (1 + nvMatrixY p - nvMatrixX p)) +
          (1 + nvMatrixY p - nvMatrixX p) * (1 + nvMatrixX p + nvMatrixY p) =
        (2 : ℤ) • (nvMatrixY p * nvMatrixX p - nvMatrixX p * nvMatrixY p) := by
    simp only [two_smul, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]; abel
  rw [halg] at h; ext u v
  have huv := congr_fun₂ h u v
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at huv; omega

/-- For `p % 8 = 5`, `B_w` is skew-symmetric: `(nvBlockW p)ᵀ = -nvBlockW p`. -/
theorem nvBlockW_transpose {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    (nvBlockW p)ᵀ = -nvBlockW p := by
  rw [nvBlockW_eq_boolBlock, boolBlock_transpose, boolBlock_neg]
  simp only [Matrix.transpose_neg, nvMatrixX_transpose hp, nvMatrixY_transpose hp, neg_neg]

/-- For `p % 8 = 5`, `B_{εw}` is skew-symmetric: `(nvBlockEpsW p)ᵀ = -nvBlockEpsW p`. -/
theorem nvBlockEpsW_transpose {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    (nvBlockEpsW p)ᵀ = -nvBlockEpsW p := by
  rw [nvBlockEpsW_eq_boolBlock, boolBlock_transpose, boolBlock_neg]
  simp only [Matrix.transpose_neg, nvMatrixX_transpose hp, nvMatrixY_transpose hp, neg_neg]

/-- For `p % 8 = 5`, `(nvBlockW p) ^ 2 = -p • 1`. -/
theorem nvBlockW_sq {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    nvBlockW p ^ 2 = -(p : ℤ) • 1 := by
  rw [sq, nvBlockW_eq_boolBlock, nvMatrixX_transpose hp, nvMatrixY_transpose hp, neg_neg,
    boolBlock_mul, Matrix.mul_neg, Matrix.neg_mul, neg_mul_neg, ← sq, ← sq,
    add_comm (nvMatrixY p ^ 2), nvMatrixX_sq_add_nvMatrixY_sq hp, nvMatrixX_mul_nvMatrixY hp,
    add_neg_cancel, boolBlock_one, boolBlock_smul, smul_zero]

/-- For `p % 8 = 5`, `(nvBlockEpsW p) ^ 2 = -p • 1`. -/
theorem nvBlockEpsW_sq {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    nvBlockEpsW p ^ 2 = -(p : ℤ) • 1 := by
  rw [sq, nvBlockEpsW_eq_boolBlock, nvMatrixX_transpose hp, nvMatrixY_transpose hp, neg_neg,
    boolBlock_mul]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [← sq, ← sq, add_comm (nvMatrixY p ^ 2), nvMatrixX_sq_add_nvMatrixY_sq hp,
    nvMatrixX_mul_nvMatrixY hp, neg_add_cancel, boolBlock_one, boolBlock_smul, smul_zero]

/-- For `p % 8 = 5`, `B_w` and `B_{εw}` anticommute: `B_w * B_{εw} + B_{εw} * B_w = 0`. -/
theorem nvBlockW_mul_add_mul_nvBlockEpsW {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    nvBlockW p * nvBlockEpsW p + nvBlockEpsW p * nvBlockW p = 0 := by
  rw [nvBlockW_eq_boolBlock, nvBlockEpsW_eq_boolBlock, nvMatrixX_transpose hp,
    nvMatrixY_transpose hp, neg_neg, boolBlock_mul, boolBlock_mul, boolBlock_add]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, nvMatrixX_mul_nvMatrixY hp, ← boolBlock_zero]
  congr 1 <;> abel

/-! ### 3. Self-Duality and Rank of `NV^{(a)}(p)` (`p % 8 = 5`) -/

private lemma mod_24_cases_of_prime {p : ℕ} [hp : Fact p.Prime] (h8 : p % 8 = 5) :
    p % 24 = 5 ∨ p % 24 = 13 := by
  have h3 : p % 3 ≠ 0 := fun hmod ↦ by
    have := (hp.out.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hmod)).resolve_left (by decide)
    omega
  omega

private lemma nvGenMatrixInt_mul_transpose_of_mod_24_eq_five {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 5) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    nvGenMatrixInt p a * (nvGenMatrixInt p a)ᵀ = (1 + (p : ℤ)) • 1 := by
  have hp8 : p % 8 = 5 := by omega
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  rw [nvGenMatrixInt_of_mod_24_eq_five hp, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, nvBlockW_transpose hp8]
  have hmul : (a • (1 : Matrix (Bool × OnePoint (ZMod p)) _ ℤ) + nvBlockW p) *
      (a • 1 + -nvBlockW p) = (a * a) • 1 - nvBlockW p ^ 2 := by
    simp only [add_mul, mul_add, mul_neg, smul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_smul, sq]; abel
  rw [hmul, ha2, one_smul, nvBlockW_sq hp8, neg_smul, sub_neg_eq_add, add_smul, one_smul]

private lemma nvGenMatrixInt_mul_transpose_of_mod_24_eq_thirteen {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 13) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    nvGenMatrixInt p a * (nvGenMatrixInt p a)ᵀ = (1 + 2 * (p : ℤ)) • 1 := by
  have hp8 : p % 8 = 5 := by omega
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  rw [nvGenMatrixInt_of_mod_24_eq_thirteen hp, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, nvBlockW_transpose hp8, nvBlockEpsW_transpose hp8]
  have hmul : (a • (1 : Matrix (Bool × OnePoint (ZMod p)) _ ℤ) + nvBlockW p + nvBlockEpsW p) *
      (a • 1 + -nvBlockW p + -nvBlockEpsW p) = (a * a) • 1 - (nvBlockW p ^ 2 + nvBlockEpsW p ^ 2 +
        (nvBlockW p * nvBlockEpsW p + nvBlockEpsW p * nvBlockW p)) := by
    simp only [add_mul, mul_add, mul_neg, smul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_smul, sq]; abel
  rw [hmul, ha2, one_smul, nvBlockW_sq hp8, nvBlockEpsW_sq hp8,
    nvBlockW_mul_add_mul_nvBlockEpsW hp8, neg_smul, add_zero, add_smul, one_smul, two_mul,
    add_smul]; abel

private lemma map_intCast_smul_one {n : Type*} [DecidableEq n] {c : ℤ} (hc : (3 : ℤ) ∣ c) :
    ((c • (1 : Matrix n n ℤ)).map (Int.cast : ℤ → ZMod 3)) = 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_mul,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hc, zero_mul, Matrix.zero_apply]

/-- For every prime `p % 8 = 5` and `a ∈ {1, -1}`, the generator matrix rows of `NV^{(a)}(p)` are
pairwise Euclidean orthogonal over `ZMod 3`. -/
theorem nvGenMatrix_mul_transpose_eq_zero {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {a : ℤ} (ha : a = 1 ∨ a = -1) :
    nvGenMatrix p a * (nvGenMatrix p a)ᵀ = 0 := by
  have hcast : ∀ M : Matrix (Bool × OnePoint (ZMod p)) (Bool × OnePoint (ZMod p)) ℤ,
      (M.map (Int.cast : ℤ → ZMod 3)) * ((M.map (Int.cast : ℤ → ZMod 3))ᵀ) =
        (M * Mᵀ).map (Int.cast : ℤ → ZMod 3) := fun M ↦ by ext i j; simp [Matrix.mul_apply]
  rw [nvGenMatrix_def, hcast]
  rcases mod_24_cases_of_prime hp with hp24 | hp24
  · rw [nvGenMatrixInt_mul_transpose_of_mod_24_eq_five hp24 ha]
    exact map_intCast_smul_one ⟨((p + 1) / 3 : ℕ), by omega⟩
  · rw [nvGenMatrixInt_mul_transpose_of_mod_24_eq_thirteen hp24 ha]
    exact map_intCast_smul_one ⟨((1 + 2 * p) / 3 : ℕ), by omega⟩

/-- For every prime `p % 8 = 5` and `a : ℤ`,
`nvGenMatrix p a + (nvGenMatrix p a)ᵀ = (2 * (a : ZMod 3)) • 1`. -/
theorem nvGenMatrix_add_transpose {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) (a : ℤ) :
    nvGenMatrix p a + (nvGenMatrix p a)ᵀ = (2 * (a : ZMod 3)) • 1 := by
  have hZ : nvGenMatrixInt p a + (nvGenMatrixInt p a)ᵀ = (2 * a) • 1 := by
    rw [nvGenMatrixInt_def]
    split_ifs
    · rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
        nvBlockW_transpose hp, nvBlockEpsW_transpose hp, two_mul, add_smul]; abel
    · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
        nvBlockW_transpose hp, two_mul, add_smul]; abel
  ext i j
  have hij := congrArg (Int.cast : ℤ → ZMod 3) (congr_fun₂ hZ i j)
  simpa [nvGenMatrix_apply, Matrix.smul_apply, Matrix.one_apply] using hij

private lemma card_le_rank_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {c : ZMod 3} (hc : c ≠ 0) :
    Fintype.card n ≤ (c • (1 : Matrix n n (ZMod 3))).rank := by
  let e : Fin (Fintype.card n) ↪ n := (Fintype.equivFin n).symm.toEmbedding
  have hsub : (c • (1 : Matrix n n (ZMod 3))).submatrix e e = c • 1 := by
    ext i j; simp [Matrix.one_apply, e]
  have hdet : ((c • (1 : Matrix n n (ZMod 3))).submatrix e e).det ≠ 0 := by
    rw [hsub, Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hc
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨e, e, hdet⟩

private lemma two_mul_zmod3_ne_zero {a : ℤ} (ha : a = 1 ∨ a = -1) :
    2 * (a : ZMod 3) ≠ 0 := by rcases ha with rfl | rfl <;> decide

/-- For every prime `p % 8 = 5` and `a ∈ {1, -1}`, the Nebe--Villar ternary code `NV^{(a)}(p)`
is Euclidean self-dual. -/
theorem isSelfDual_nvCode {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {a : ℤ} (ha : a = 1 ∨ a = -1) : (nvCode p a).IsSelfDual := by
  rw [nvCode_def]
  refine Matrix.generatedBy_isSelfDual_of_mul_transpose_eq_zero_and_card_le
    (nvGenMatrix p a) (nvGenMatrix_mul_transpose_eq_zero hp ha) ?_
  have h1 := card_le_rank_smul_one (n := Bool × OnePoint (ZMod p)) (two_mul_zmod3_ne_zero ha)
  rw [← nvGenMatrix_add_transpose hp a] at h1
  have h2 := Matrix.rank_add_le (nvGenMatrix p a) (nvGenMatrix p a)ᵀ
  rw [Matrix.rank_transpose, ← two_mul] at h2
  exact h1.trans h2

/-- For every prime `p % 8 = 5` and `a ∈ {1, -1}`, `(nvGenMatrix p a).rank = p + 1`. -/
theorem rank_nvGenMatrix {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {a : ℤ} (ha : a = 1 ∨ a = -1) : (nvGenMatrix p a).rank = p + 1 := by
  have h2 := (isSelfDual_nvCode hp ha).two_mul_finrank_eq_card
  rw [nvCode_def, Matrix.finrank_generatedBy, card_bool_prod_onePoint] at h2; omega

/-- For every prime `p % 8 = 5` and `a ∈ {1, -1}`, `NV^{(a)}(p)` has dimension `p + 1`. -/
theorem finrank_nvCode {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {a : ℤ} (ha : a = 1 ∨ a = -1) : Module.finrank (ZMod 3) (nvCode p a) = p + 1 := by
  rw [nvCode_def, Matrix.finrank_generatedBy, rank_nvGenMatrix hp ha]

/-! ### 4. Monomial Equivalence `NV^{(1)}(p) ≅ NV^{(-1)}(p)` (`p % 8 = 5`, including `p = 29`) -/

/-- Coordinate involution on `Bool × OnePoint (ZMod p)` fixing `∞` and negating `x ↦ -x` on both
halves. -/
@[expose] def nvNegEquivPerm (p : ℕ) : Equiv.Perm (Bool × OnePoint (ZMod p)) :=
  Equiv.prodCongr (Equiv.refl Bool) (OnePoint.negEquiv (ZMod p))

/-- Definitional expansion of `nvNegEquivPerm`. -/
theorem nvNegEquivPerm_def (p : ℕ) :
    nvNegEquivPerm p = Equiv.prodCongr (Equiv.refl Bool) (OnePoint.negEquiv (ZMod p)) := rfl

/-- `nvNegEquivPerm` fixes the point at infinity in both halves. -/
@[simp, grind =] theorem nvNegEquivPerm_apply_infty (p : ℕ) (b : Bool) :
    nvNegEquivPerm p (b, ∞) = (b, ∞) := rfl

/-- `nvNegEquivPerm` negates finite coordinates in both halves. -/
@[simp, grind =] theorem nvNegEquivPerm_apply_coe (p : ℕ) (b : Bool) (x : ZMod p) :
    nvNegEquivPerm p (b, (x : OnePoint (ZMod p))) =
      (b, ((-x : ZMod p) : OnePoint (ZMod p))) := rfl

/-- `nvNegEquivPerm` is an involution. -/
@[simp] theorem nvNegEquivPerm_symm (p : ℕ) :
    (nvNegEquivPerm p).symm = nvNegEquivPerm p := by
  rw [nvNegEquivPerm_def, Equiv.prodCongr_symm, Equiv.refl_symm, OnePoint.negEquiv_symm]

/-- Coordinate sign vector on `Bool × OnePoint (ZMod p)` sending `(_, ∞) ↦ -1` and
`(_, coe x) ↦ 1`. -/
@[expose] def nvNegSigns (p : ℕ) : Bool × OnePoint (ZMod p) → ℤˣ :=
  fun q ↦ if q.2 = ∞ then (-1 : ℤˣ) else 1

/-- Definitional expansion of `nvNegSigns`. -/
theorem nvNegSigns_def (p : ℕ) :
    nvNegSigns p = fun q ↦ if q.2 = ∞ then (-1 : ℤˣ) else 1 := rfl

/-- `nvNegSigns` takes value `-1` at `∞` in both halves. -/
@[simp, grind =] theorem nvNegSigns_infty (p : ℕ) (b : Bool) :
    nvNegSigns p (b, ∞) = -1 := by simp [nvNegSigns]

/-- `nvNegSigns` takes value `1` at every finite coordinate in both halves. -/
@[simp, grind =] theorem nvNegSigns_coe (p : ℕ) (b : Bool) (x : ZMod p) :
    nvNegSigns p (b, (x : OnePoint (ZMod p))) = 1 := by simp [nvNegSigns]

private lemma nvNegEquivPerm_apply (p : ℕ) (b : Bool) (u : OnePoint (ZMod p)) :
    nvNegEquivPerm p (b, u) = (b, OnePoint.negEquiv (ZMod p) u) := rfl

private lemma nvNegSigns_bool (p : ℕ) (b : Bool) (u : OnePoint (ZMod p)) :
    nvNegSigns p (b, u) = nvNegSigns p (false, u) := rfl

private lemma nvMatrixX_signed_negEquiv {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    (u v : OnePoint (ZMod p)) :
    (nvNegSigns p (false, u) : ℤ) *
        nvMatrixX p (OnePoint.negEquiv (ZMod p) u) (OnePoint.negEquiv (ZMod p) v) *
        (nvNegSigns p (false, v) : ℤ) =
      -nvMatrixX p u v := by
  cases u using OnePoint.rec <;> cases v using OnePoint.rec
  all_goals first
    | (simp [OnePoint.negEquiv_infty, OnePoint.negEquiv_coe]; done)
    | (rename_i x y
       simp only [nvNegSigns_coe, Units.val_one, OnePoint.negEquiv_coe, nvMatrixX_coe_coe,
         rXMatrix_apply, one_mul, mul_one]
       rw [show (-y : ZMod p) - (-x : ZMod p) = -(y - x) by ring, quarticEntry_neg hp])

private lemma nvMatrixY_signed_negEquiv {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    (u v : OnePoint (ZMod p)) :
    (nvNegSigns p (false, u) : ℤ) *
        nvMatrixY p (OnePoint.negEquiv (ZMod p) u) (OnePoint.negEquiv (ZMod p) v) *
        (nvNegSigns p (false, v) : ℤ) =
      -nvMatrixY p u v := by
  cases u using OnePoint.rec <;> cases v using OnePoint.rec
  all_goals first
    | (simp [OnePoint.negEquiv_infty, OnePoint.negEquiv_coe]; done)
    | (rename_i x y
       simp only [nvNegSigns_coe, Units.val_one, OnePoint.negEquiv_coe, nvMatrixY_coe_coe,
         rYMatrix_apply, one_mul, mul_one]
       rw [show 2 * ((-y : ZMod p) - (-x : ZMod p)) = -(2 * (y - x)) by ring,
         quarticEntry_neg hp])

private lemma nvGenMatrixInt_one_signed_conj {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    (i j : Bool × OnePoint (ZMod p)) :
    (nvNegSigns p i : ℤ) * nvGenMatrixInt p 1 (nvNegEquivPerm p i) (nvNegEquivPerm p j) *
        (nvNegSigns p j : ℤ) =
      -nvGenMatrixInt p (-1) i j := by
  have hX := nvMatrixX_signed_negEquiv hp; have hY := nvMatrixY_signed_negEquiv hp
  have hXt := nvMatrixX_transpose hp; have hYt := nvMatrixY_transpose hp
  have hid : (nvNegSigns p i : ℤ) *
      (1 : Matrix (Bool × OnePoint (ZMod p)) _ ℤ) (nvNegEquivPerm p i) (nvNegEquivPerm p j) *
      (nvNegSigns p j : ℤ) = (1 : Matrix (Bool × OnePoint (ZMod p)) _ ℤ) i j := by
    by_cases hij : i = j
    · subst hij; rcases Int.units_eq_one_or (nvNegSigns p i) with h | h <;> simp [h]
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne
        fun heq ↦ hij ((nvNegEquivPerm p).injective heq)]
  have hBw : (nvNegSigns p i : ℤ) *
      nvBlockW p (nvNegEquivPerm p i) (nvNegEquivPerm p j) * (nvNegSigns p j : ℤ) =
      -nvBlockW p i j := by
    rcases i with ⟨_ | _, u⟩ <;> rcases j with ⟨_ | _, v⟩ <;>
      rw [nvNegEquivPerm_apply, nvNegEquivPerm_apply, nvNegSigns_bool p _ u, nvNegSigns_bool p _ v]
    · simpa [nvBlockW_false_false] using hX u v
    · simpa [nvBlockW_false_true] using hY u v
    · simp only [nvBlockW_true_false, hYt, Matrix.neg_apply, neg_neg]; exact hY u v
    · simpa only [nvBlockW_true_true, hXt, Matrix.neg_apply, mul_neg, neg_mul] using
        congrArg Neg.neg (hX u v)
  have hBeps : (nvNegSigns p i : ℤ) *
      nvBlockEpsW p (nvNegEquivPerm p i) (nvNegEquivPerm p j) * (nvNegSigns p j : ℤ) =
      -nvBlockEpsW p i j := by
    rcases i with ⟨_ | _, u⟩ <;> rcases j with ⟨_ | _, v⟩ <;>
      rw [nvNegEquivPerm_apply, nvNegEquivPerm_apply, nvNegSigns_bool p _ u, nvNegSigns_bool p _ v]
    · simp only [nvBlockEpsW_false_false, hYt, Matrix.neg_apply, neg_neg]; exact hY u v
    · simpa only [nvBlockEpsW_false_true, hXt, Matrix.neg_apply, mul_neg, neg_mul] using
        congrArg Neg.neg (hX u v)
    · simpa [nvBlockEpsW_true_false, mul_neg, neg_mul, neg_neg] using congrArg Neg.neg (hX u v)
    · simpa [nvBlockEpsW_true_true, mul_neg, neg_mul, neg_neg] using congrArg Neg.neg (hY u v)
  rw [nvGenMatrixInt_def, nvGenMatrixInt_def]
  split_ifs <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, neg_one_mul] <;>
    linarith

/-- For every prime `p % 8 = 5`, `NV^{(1)}(p)` and `NV^{(-1)}(p)` are monomially equivalent. -/
theorem isMonomialEquivalent_nvCode_one_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    TauCeti.IsMonomialEquivalent (nvCode p 1) (nvCode p (-1)) := by
  rw [TauCeti.isMonomialEquivalent_iff]
  refine ⟨fun q ↦ Units.map (Int.castRingHom (ZMod 3)) (nvNegSigns p q), nvNegEquivPerm p, ?_⟩
  rw [TauCeti.monomialEquiv_eq_signedEquiv_of_intUnits _ _ (nvNegSigns p) (fun _ ↦ rfl)]
  set f := TauCeti.signedEquiv (R := ZMod 3) (nvNegSigns p) (nvNegEquivPerm p)
  have hsq : ∀ q, (nvNegSigns p q : ZMod 3) * (nvNegSigns p q : ZMod 3) = 1 := fun q ↦ by
    rcases Int.units_eq_one_or (nvNegSigns p q) with h | h <;> simp [h]
  have hf_row : ∀ i : Bool × OnePoint (ZMod p),
      f ((nvGenMatrix p 1).row (nvNegEquivPerm p i)) =
        -(nvNegSigns p i : ZMod 3) • (nvGenMatrix p (-1)).row i := by
    intro i; ext j
    simp only [f, TauCeti.signedEquiv_apply, nvNegEquivPerm_symm, Pi.smul_apply, smul_eq_mul,
      Matrix.row_apply, nvGenMatrix_apply]
    have hcast := congrArg (Int.cast : ℤ → ZMod 3) (nvGenMatrixInt_one_signed_conj hp i j)
    have hj_inv : nvNegSigns p (nvNegEquivPerm p j) = nvNegSigns p j := by
      rcases j with ⟨b, u⟩; cases u using OnePoint.rec <;> simp
    push_cast at hcast; rw [hj_inv]
    calc (nvNegSigns p j : ZMod 3) *
          (nvGenMatrixInt p 1 (nvNegEquivPerm p i) (nvNegEquivPerm p j) : ZMod 3)
        = (nvNegSigns p i : ZMod 3) * ((nvNegSigns p i : ZMod 3) *
            (nvGenMatrixInt p 1 (nvNegEquivPerm p i) (nvNegEquivPerm p j) : ZMod 3) *
            (nvNegSigns p j : ZMod 3)) := by
          rw [← one_mul ((nvNegSigns p j : ZMod 3) * _), ← hsq i]; ring
      _ = -(nvNegSigns p i : ZMod 3) * (nvGenMatrixInt p (-1) i j : ZMod 3) := by
          rw [hcast]; ring
  rw [nvCode_def, nvCode_def, Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows]
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    have hinv : nvNegEquivPerm p (nvNegEquivPerm p i) = i := by
      nth_rw 2 [← nvNegEquivPerm_symm p]; exact (nvNegEquivPerm p).apply_symm_apply i
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, ← hinv, hf_row]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have hmem : f ((nvGenMatrix p 1).row (nvNegEquivPerm p i)) ∈
        (Submodule.span (ZMod 3) (Set.range (nvGenMatrix p 1).row)).map f.toLinearMap :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨nvNegEquivPerm p i, rfl⟩)
    have hsmul := Submodule.smul_mem _ (-(nvNegSigns p i : ZMod 3)) hmem
    rw [hf_row i, smul_smul, neg_mul_neg, hsq i, one_smul] at hsmul; exact hsmul

/-- `NV^{(1)}(29) ≅ NV^{(-1)}(29)` (`main.tex`, Proposition in Section 2.3). -/
theorem isMonomialEquivalent_nvCode29_one_neg_one :
    have : Fact (Nat.Prime 29) := ⟨by decide⟩
    TauCeti.IsMonomialEquivalent (nvCode 29 1) (nvCode 29 (-1)) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact isMonomialEquivalent_nvCode_one_neg_one (p := 29) (by decide)

/-! ### 5. Section 3 Main Theorem, Skew Property, and Generating Property -/

/-- For every prime `p % 24 = 5` and `a ∈ {1, -1}`, `nvHadamard p a` is a Hadamard matrix of
order `2(p + 1)`. -/
theorem isHadamard_nvHadamard {p : ℕ} [Fact p.Prime] (hp : p % 24 = 5)
    {a : ℤ} (ha : a = 1 ∨ a = -1) : (nvHadamard p a).IsHadamard :=
  isHadamard_nvHadamard_of_mod_eight (by omega) ha

/-- **Main Theorem (`\label{thm}` of `main.tex`)**: for every prime `p % 24 = 5` and `a ∈ {1, -1}`,
the ternary self-dual code `NV^{(a)}(p)` of length `2(p + 1)` contains `2(p + 1)` codewords of
Hamming weight `2(p + 1)` whose lifted integer rows form a Hadamard matrix of order `2(p + 1)`. -/
theorem nvCode_contains_hadamard_weight_codewords {p : ℕ} [Fact p.Prime] (hp : p % 24 = 5)
    {a : ℤ} (ha : a = 1 ∨ a = -1) :
    ∃ H : Matrix (Bool × OnePoint (ZMod p)) (Bool × OnePoint (ZMod p)) ℤ,
      H.IsHadamard ∧
      ∀ i, (fun j ↦ (H i j : ZMod 3)) ∈ nvCode p a ∧
        hammingNorm (fun j ↦ (H i j : ZMod 3)) = 2 * (p + 1) := by
  refine ⟨nvHadamard p a, isHadamard_nvHadamard hp ha, fun i ↦ ?_⟩
  have hpm := (Matrix.isHadamard_int_iff_isPmOne.mp (isHadamard_nvHadamard hp ha)).1
  have hnz : ∀ j, (nvHadamard p a i j : ZMod 3) ≠ 0 := fun j ↦ by
    rcases hpm i j with h1 | h1 <;> rw [h1] <;> decide
  refine ⟨nvHadamard_row_cast_mem_nvCode hp a i, ?_⟩
  rw [hammingNorm, Finset.filter_true_of_mem (fun j _ ↦ hnz j), Finset.card_univ,
    card_bool_prod_onePoint]

private lemma nvHadamard_add_transpose {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) (a : ℤ) :
    nvHadamard p a + (nvHadamard p a)ᵀ = (2 * a) • 1 := by
  have hA : nvMatrixA p a + (nvMatrixA p a)ᵀ = (2 * a) • 1 := by
    rw [nvMatrixA_def, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one, nvMatrixX_transpose hp, nvMatrixY_transpose hp,
      two_mul, add_smul]; abel
  rw [nvHadamard_eq_boolBlock, boolBlock_transpose]
  simp only [Matrix.transpose_neg, Matrix.transpose_transpose]
  rw [boolBlock_add, hA, add_comm (nvMatrixA p a)ᵀ, hA, add_neg_cancel, neg_add_cancel,
    ← smul_zero (2 * a), ← boolBlock_smul, ← boolBlock_one]

/-- For every prime `p % 8 = 5` and `a ∈ {1, -1}`, `a • nvHadamard p a` is a skew-Hadamard
matrix. -/
theorem isSkewHadamard_smul_nvHadamard_of_mod_eight {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {a : ℤ} (ha : a = 1 ∨ a = -1) : (a • nvHadamard p a).IsSkewHadamard := by
  rw [Matrix.isSkewHadamard_iff]
  have hH := isHadamard_nvHadamard_of_mod_eight hp ha
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · rcases ha with rfl | rfl
    · simpa using hH
    · simpa using (Matrix.IsHadamardEquiv.neg (nvHadamard p (-1))).isHadamard hH
  · rw [Matrix.transpose_smul, ← smul_add, nvHadamard_add_transpose hp a, smul_smul,
      show a * (2 * a) = 2 * (a * a) by ring, ha2, mul_one]

/-- Skew-Hadamard proposition (`main.tex`, Section 3): for every prime `p % 24 = 5` and
`a ∈ {1, -1}`, `a • nvHadamard p a` is a skew-Hadamard matrix. -/
theorem isSkewHadamard_smul_nvHadamard {p : ℕ} [Fact p.Prime] (hp : p % 24 = 5)
    {a : ℤ} (ha : a = 1 ∨ a = -1) : (a • nvHadamard p a).IsSkewHadamard :=
  isSkewHadamard_smul_nvHadamard_of_mod_eight (by omega) ha

/-- Generating proposition (`main.tex`, Section 3): for every prime `p % 24 = 5` and
`a ∈ {1, -1}`, the ternary reduction of `nvHadamard p a` generates `nvCode p a`. -/
theorem generatedBy_nvHadamard_eq_nvCode {p : ℕ} [Fact p.Prime] (hp : p % 24 = 5)
    {a : ℤ} (ha : a = 1 ∨ a = -1) :
    ((nvHadamard p a).map (Int.cast : ℤ → ZMod 3)).generatedBy = nvCode p a := by
  set H3 : Matrix (Bool × OnePoint (ZMod p)) (Bool × OnePoint (ZMod p)) (ZMod 3) :=
    (nvHadamard p a).map Int.cast
  have hle : H3.generatedBy ≤ nvCode p a :=
    Matrix.generatedBy_le_iff.mpr (nvHadamard_row_cast_mem_nvCode hp a)
  have hadd : H3 + H3ᵀ = (2 * (a : ZMod 3)) • 1 := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ZMod 3)
      (congr_fun₂ (nvHadamard_add_transpose (by omega : p % 8 = 5) a) i j)
    simpa [H3, Matrix.smul_apply, Matrix.one_apply] using hij
  have hcard : 2 * (p + 1) ≤ 2 * H3.rank := by
    have h1 := card_le_rank_smul_one (n := Bool × OnePoint (ZMod p)) (two_mul_zmod3_ne_zero ha)
    rw [card_bool_prod_onePoint, ← hadd] at h1
    have h2 := Matrix.rank_add_le H3 H3ᵀ
    rw [Matrix.rank_transpose, ← two_mul] at h2; exact h1.trans h2
  have hfin_le := Submodule.finrank_mono hle
  rw [Matrix.finrank_generatedBy, finrank_nvCode (by omega) ha] at hfin_le
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [Matrix.finrank_generatedBy, finrank_nvCode (by omega) ha]; omega

end Papers.arxiv_2205_15498
