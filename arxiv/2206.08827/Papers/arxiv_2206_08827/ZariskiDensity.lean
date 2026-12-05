module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saikat Panja and Sachchidanand Prasad, "The image of polynomials and Waring type problems on
upper triangular matrix algebras", arXiv:2206.08827, https://arxiv.org/abs/2206.08827, Journal of
Algebra (2023), DOI https://doi.org/10.1016/j.jalgebra.2023.04.027. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_08827.Prelim
public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Upper-Triangular Diagonalization, Zariski Density, and Word Maps on Borel Subgroups

Formalization of `sec_mainthm.tex` (lines 6–86: `\label{lem:equivalence}`) and
`sec_group_map.tex` (lines 1–36: `\label{thm:groupMap}`) of
*The image of polynomials and Waring type problems on upper triangular matrix algebras*
(Saikat Panja and Sachchidanand Prasad, `arXiv:2206.08827`), strictly inside
`namespace Papers.arxiv_2206_08827`:

1. **Diagonalization by upper-triangular conjugation (`sec_mainthm.tex`)**:
   - `exists_upperTriangular_conj_eq_diagonal`: every upper-triangular matrix in `T_m(K)` with
     pairwise distinct diagonal entries is conjugate in `T_m(K)ˣ` to its diagonal matrix, proved
     by clearing superdiagonals via transvections `I + t E_{ij}`.
   - `exists_upperTriangularGroup_conj_eq_diagonal`: the corresponding conjugation theorem inside
     `TauCeti.upperTriangularGroup (Fin m) K`.
2. **Polynomial images of order-zero polynomials (`sec_mainthm.tex`)**:
   - `distinctDiag_subset_polyImage`: over an algebraically closed field `K`, every matrix in
     `T_m(K)` with pairwise distinct diagonal entries lies in `p(T_m(K))` when `p` has zero
     constant term and order `0`.
   - `dense_distinctDiag_upperTriangular` and `dense_polyImage_of_hasPolyOrder_zero`: Zariski
     density in `(T_m(K), Module.zariskiTopology K (UpperTriangularAlg K m))`.
3. **Word maps on `T_m(K)ˣ` and Borel subgroups of `GL_m(K)` (`sec_group_map.tex`)**:
   - `wordImage`, `wordExponentSum`, and `subgroupMatrixZariskiTopology` (proved to agree on
     `TauCeti.upperTriangularGroup (Fin m) K` with the subspace topology from
     `Module.zariskiTopology K (UpperTriangularAlg K m)`).
   - `not_dense_wordImage_commutator_upperTriangularGroup`: over every algebraically closed field
     `K`, the commutator word `w = x_0 x_1 x_0⁻¹ x_1⁻¹` is not a group law of `T_2(K)ˣ`, yet its
     word image is not Zariski dense in `T_2(K)ˣ`.
   - `dense_wordImage_upperTriangularGroup`, `dense_wordImage_upperTriangularGroup_iff`,
     `dense_wordImage_borelSubgroup`, and `dense_wordImage_borelSubgroup_iff`: the sharp repaired
     theorem showing that `w(T_m(K)ˣ)` and `w(B)` (for every Borel subgroup `B` of `GL_m(K)` cut
     out by a Borel Hopf ideal) are Zariski dense whenever `w` is not a group law of `Kˣ`
     (equivalently, some variable has nonzero exponent sum in `w`), and that this hypothesis is
     also necessary for `m ≥ 1`.

## Main declarations

- `Papers.arxiv_2206_08827.exists_upperTriangular_conj_eq_diagonal`
- `Papers.arxiv_2206_08827.exists_upperTriangularGroup_conj_eq_diagonal`
- `Papers.arxiv_2206_08827.distinctDiag_subset_polyImage`
- `Papers.arxiv_2206_08827.dense_distinctDiag_upperTriangular`
- `Papers.arxiv_2206_08827.dense_polyImage_of_hasPolyOrder_zero`
- `Papers.arxiv_2206_08827.wordImage`, `Papers.arxiv_2206_08827.wordExponentSum`
- `Papers.arxiv_2206_08827.subgroupMatrixZariskiTopology`
- `Papers.arxiv_2206_08827.not_dense_wordImage_commutator_upperTriangularGroup`
- `Papers.arxiv_2206_08827.dense_wordImage_upperTriangularGroup`
- `Papers.arxiv_2206_08827.dense_wordImage_borelSubgroup`

## Formalization Notes

In `sec_group_map.tex` (`\label{thm:groupMap}`, lines 5–7), the hypothesis that `w ∈ F_n` is "not
a group law" is insufficient for `m ≥ 2`: for every algebraically closed field `K`, the commutator
word `w = [x_0, x_1]` is not a group law of `T_2(K)ˣ` (nor of all groups), yet every commutator in
`T_2(K)ˣ` has diagonal `(1, 1)`, confining `w(T_2(K)ˣ)` to a proper Zariski-closed subset
(`not_dense_wordImage_commutator_upperTriangularGroup`). Requiring that `w` is not a group law of
`Kˣ` (equivalently `∃ v : Fin n → Kˣ, FreeGroup.lift v w ≠ 1`, i.e. `w ∉ [F_n, F_n]`) repairs the
statement and is both sufficient and necessary for `m ≥ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2206_08827

open FreeAlgebra Algebra

/-! ### 1. Upper-triangular conjugation diagonalization -/

section Diagonalization

variable {K : Type*} [Field K] {m : ℕ}

private lemma single_mul_apply (i j : Fin m) (t : K) (M : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    (Matrix.single i j t * M) a b = if a = i then t * M j b else 0 := by
  rw [Matrix.mul_apply]
  by_cases ha : a = i
  · subst ha
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : i ≠ a := Ne.symm ha
    simp [hne]

private lemma mul_single_apply (M : Matrix (Fin m) (Fin m) K) (i j : Fin m) (t : K) (a b : Fin m) :
    (M * Matrix.single i j t) a b = if b = j then M a i * t else 0 := by
  rw [Matrix.mul_apply]
  by_cases hb : b = j
  · subst hb
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : j ≠ b := Ne.symm hb
    simp [hne]

private lemma single_mul_single_self_eq_zero {i j : Fin m} (hij : i < j) (t : K) :
    Matrix.single i j t * Matrix.single i j t = (0 : Matrix (Fin m) (Fin m) K) := by
  ext a b
  rw [single_mul_apply]
  split_ifs with ha
  · have hne : i ≠ j := hij.ne
    simp [hne]
  · rfl

private def transvectionUnit {i j : Fin m} (hij : i < j) (t : K) : (UpperTriangularAlg K m)ˣ where
  val := ⟨1 + Matrix.single i j t,
    Matrix.BlockTriangular.add Matrix.blockTriangular_one
      (Matrix.blockTriangular_single hij.le t)⟩
  inv := ⟨1 - Matrix.single i j t,
    Matrix.BlockTriangular.sub Matrix.blockTriangular_one
      (Matrix.blockTriangular_single hij.le t)⟩
  val_inv := by
    ext a b
    have hsq := single_mul_single_self_eq_zero hij t
    have hmul : (1 + Matrix.single i j t) * (1 - Matrix.single i j t) =
        (1 : Matrix (Fin m) (Fin m) K) := by
      rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hsq, sub_zero, sub_add_cancel]
    exact congrFun (congrFun hmul a) b
  inv_val := by
    ext a b
    have hsq := single_mul_single_self_eq_zero hij t
    have hmul : (1 - Matrix.single i j t) * (1 + Matrix.single i j t) =
        (1 : Matrix (Fin m) (Fin m) K) := by
      rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq, add_zero,
        add_sub_cancel_right]
    exact congrFun (congrFun hmul a) b

private lemma coe_transvectionUnit_conj_apply (A : UpperTriangularAlg K m) {i j : Fin m}
    (hij : i < j) (t : K) (a b : Fin m) :
    (((↑(transvectionUnit hij t) * A * ↑(transvectionUnit hij t)⁻¹ : UpperTriangularAlg K m) :
        Matrix (Fin m) (Fin m) K)) a b =
      (A : Matrix (Fin m) (Fin m) K) a b +
        (if a = i then t * (A : Matrix (Fin m) (Fin m) K) j b else 0) -
        (if b = j then (A : Matrix (Fin m) (Fin m) K) a i * t else 0) := by
  let M : Matrix (Fin m) (Fin m) K := A
  let E : Matrix (Fin m) (Fin m) K := Matrix.single i j t
  have hMji : M j i = 0 := A.2 hij
  have hEME : (E * M * E) a b = 0 := by
    rw [mul_single_apply, single_mul_apply, hMji, mul_zero]
    split_ifs <;> simp
  have hexpand : (1 + E) * M * (1 - E) = M + E * M - M * E - E * M * E := by
    noncomm_ring
  change ((1 + E) * M * (1 - E)) a b = _
  rw [hexpand]
  simp only [Matrix.sub_apply, Matrix.add_apply, hEME, sub_zero]
  rw [single_mul_apply, mul_single_apply]

private lemma coe_transvectionUnit_conj_diag (A : UpperTriangularAlg K m) {i j : Fin m}
    (hij : i < j) (t : K) (a : Fin m) :
    (((↑(transvectionUnit hij t) * A * ↑(transvectionUnit hij t)⁻¹ : UpperTriangularAlg K m) :
        Matrix (Fin m) (Fin m) K)) a a = (A : Matrix (Fin m) (Fin m) K) a a := by
  rw [coe_transvectionUnit_conj_apply]
  have hji : (A : Matrix (Fin m) (Fin m) K) j i = 0 := A.2 hij
  by_cases hai : a = i
  · subst hai
    simp [hij.ne, hji]
  · by_cases haj : a = j
    · subst haj
      simp [hij.ne', hji]
    · simp [hai, haj]

private lemma coe_transvectionUnit_conj_eq_of_gap_le (A : UpperTriangularAlg K m) {i j : Fin m}
    (hij : i < j) (t : K) {a b : Fin m} (hgap : (b : ℕ) - (a : ℕ) ≤ (j : ℕ) - (i : ℕ))
    (hne : (a, b) ≠ (i, j)) :
    (((↑(transvectionUnit hij t) * A * ↑(transvectionUnit hij t)⁻¹ : UpperTriangularAlg K m) :
        Matrix (Fin m) (Fin m) K)) a b = (A : Matrix (Fin m) (Fin m) K) a b := by
  rw [coe_transvectionUnit_conj_apply]
  have h1 : (if a = i then t * (A : Matrix (Fin m) (Fin m) K) j b else 0) = 0 := by
    split_ifs with hai
    · rcases hai with rfl
      have hbj : b < j := by
        have hne_b : b ≠ j := fun h ↦ hne (Prod.ext rfl h)
        have hle : (b : ℕ) ≤ (j : ℕ) := by
          have : (a : ℕ) < (j : ℕ) := hij
          omega
        exact lt_of_le_of_ne hle hne_b
      rw [A.2 hbj, mul_zero]
    · rfl
  have h2 : (if b = j then (A : Matrix (Fin m) (Fin m) K) a i * t else 0) = 0 := by
    split_ifs with hbj
    · rcases hbj with rfl
      have hia : i < a := by
        have hne_a : a ≠ i := fun h ↦ hne (Prod.ext h rfl)
        have hle : (i : ℕ) ≤ (a : ℕ) := by
          have : (i : ℕ) < (b : ℕ) := hij
          omega
        exact lt_of_le_of_ne hle hne_a.symm
      rw [A.2 hia, zero_mul]
    · rfl
  rw [h1, h2, add_zero, sub_zero]

private lemma exists_conj_clear_superdiag [DecidableEq K] (d : ℕ) :
    ∀ (c : ℕ) (A : UpperTriangularAlg K m),
      (Function.Injective fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i) →
      (∀ a b : Fin m, a < b → (b : ℕ) - (a : ℕ) < d → (A : Matrix (Fin m) (Fin m) K) a b = 0) →
      (Finset.univ.filter fun p : Fin m × Fin m ↦
        p.1 < p.2 ∧ (p.2 : ℕ) - (p.1 : ℕ) = d ∧
          (A : Matrix (Fin m) (Fin m) K) p.1 p.2 ≠ 0).card ≤ c →
      ∃ P : (UpperTriangularAlg K m)ˣ,
        (∀ a : Fin m,
          (((↑P * A * ↑P⁻¹ : UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K)) a a =
            (A : Matrix (Fin m) (Fin m) K) a a) ∧
        (∀ a b : Fin m, a < b → (b : ℕ) - (a : ℕ) ≤ d →
          (((↑P * A * ↑P⁻¹ : UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K)) a b = 0) := by
  intro c
  induction c with
  | zero =>
    intro A _ hlow hcard
    refine ⟨1, fun a ↦ by simp, fun a b hab hle ↦ ?_⟩
    simp only [Units.val_one, one_mul, inv_one, mul_one]
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlow a b hab hlt
    · by_contra hne
      have hmem : (a, b) ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦
          p.1 < p.2 ∧ (p.2 : ℕ) - (p.1 : ℕ) = d ∧
            (A : Matrix (Fin m) (Fin m) K) p.1 p.2 ≠ 0) := by
        simp [hab, heq, hne]
      have hpos : 0 < (Finset.univ.filter fun p : Fin m × Fin m ↦
          p.1 < p.2 ∧ (p.2 : ℕ) - (p.1 : ℕ) = d ∧
            (A : Matrix (Fin m) (Fin m) K) p.1 p.2 ≠ 0).card :=
        Finset.card_pos.mpr ⟨(a, b), hmem⟩
      omega
  | succ c ih =>
    intro A hdiag hlow hcard
    let S := Finset.univ.filter fun p : Fin m × Fin m ↦
      p.1 < p.2 ∧ (p.2 : ℕ) - (p.1 : ℕ) = d ∧ (A : Matrix (Fin m) (Fin m) K) p.1 p.2 ≠ 0
    by_cases hS : S.Nonempty
    · obtain ⟨⟨i, j⟩, hij_mem⟩ := hS
      have hij_props : i < j ∧ (j : ℕ) - (i : ℕ) = d ∧
          (A : Matrix (Fin m) (Fin m) K) i j ≠ 0 := by
        simpa [S] using hij_mem
      rcases hij_props with ⟨hij, hgap, _⟩
      let t : K := (A : Matrix (Fin m) (Fin m) K) i j *
        ((A : Matrix (Fin m) (Fin m) K) i i - (A : Matrix (Fin m) (Fin m) K) j j)⁻¹
      let Q : (UpperTriangularAlg K m)ˣ := transvectionUnit hij t
      let A' : UpperTriangularAlg K m := ↑Q * A * ↑Q⁻¹
      have hA'_diag : ∀ a : Fin m,
          (A' : Matrix (Fin m) (Fin m) K) a a = (A : Matrix (Fin m) (Fin m) K) a a :=
        coe_transvectionUnit_conj_diag A hij t
      have hA'_inj : Function.Injective fun a : Fin m ↦ (A' : Matrix (Fin m) (Fin m) K) a a := by
        intro a b hab
        exact hdiag (by simpa [hA'_diag] using hab)
      have hA'_low : ∀ a b : Fin m, a < b → (b : ℕ) - (a : ℕ) < d →
          (A' : Matrix (Fin m) (Fin m) K) a b = 0 := by
        intro a b hab hlt
        have hne : (a, b) ≠ (i, j) := by
          intro h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          omega
        rw [coe_transvectionUnit_conj_eq_of_gap_le A hij t (by omega) hne]
        exact hlow a b hab hlt
      have hA'_ij : (A' : Matrix (Fin m) (Fin m) K) i j = 0 := by
        have hdiff : (A : Matrix (Fin m) (Fin m) K) i i - (A : Matrix (Fin m) (Fin m) K) j j ≠ 0 :=
          sub_ne_zero.mpr (hdiag.ne hij.ne)
        rw [coe_transvectionUnit_conj_apply]
        simp only [↓reduceIte, t]
        have hcalc : (A : Matrix (Fin m) (Fin m) K) i j +
            (A : Matrix (Fin m) (Fin m) K) i j *
              ((A : Matrix (Fin m) (Fin m) K) i i - (A : Matrix (Fin m) (Fin m) K) j j)⁻¹ *
              (A : Matrix (Fin m) (Fin m) K) j j -
            (A : Matrix (Fin m) (Fin m) K) i i *
              ((A : Matrix (Fin m) (Fin m) K) i j *
                ((A : Matrix (Fin m) (Fin m) K) i i - (A : Matrix (Fin m) (Fin m) K) j j)⁻¹) =
            (A : Matrix (Fin m) (Fin m) K) i j *
              (1 - ((A : Matrix (Fin m) (Fin m) K) i i - (A : Matrix (Fin m) (Fin m) K) j j) *
                ((A : Matrix (Fin m) (Fin m) K) i i - (A : Matrix (Fin m) (Fin m) K) j j)⁻¹) := by
          ring
        rw [hcalc, mul_inv_cancel₀ hdiff, sub_self, mul_zero]
      let S' := Finset.univ.filter fun p : Fin m × Fin m ↦
        p.1 < p.2 ∧ (p.2 : ℕ) - (p.1 : ℕ) = d ∧ (A' : Matrix (Fin m) (Fin m) K) p.1 p.2 ≠ 0
      have hS'_sub : S' ⊆ S.erase (i, j) := by
        intro ⟨a, b⟩ hab_mem
        have hab_props : a < b ∧ (b : ℕ) - (a : ℕ) = d ∧
            (A' : Matrix (Fin m) (Fin m) K) a b ≠ 0 := by
          simpa [S'] using hab_mem
        rcases hab_props with ⟨hab, hgap_ab, hne_ab⟩
        have hne_ij : (a, b) ≠ (i, j) := by
          intro h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact hne_ab hA'_ij
        refine Finset.mem_erase.mpr ⟨hne_ij, ?_⟩
        have heq_ab : (A' : Matrix (Fin m) (Fin m) K) a b = (A : Matrix (Fin m) (Fin m) K) a b :=
          coe_transvectionUnit_conj_eq_of_gap_le A hij t (by omega) hne_ij
        simpa [S, ← heq_ab] using ⟨hab, hgap_ab, hne_ab⟩
      have hcard' : S'.card ≤ c := by
        have hcardS : S.card ≤ c + 1 := hcard
        have h1 : S'.card ≤ (S.erase (i, j)).card := Finset.card_le_card hS'_sub
        have h2 : (S.erase (i, j)).card = S.card - 1 := Finset.card_erase_of_mem hij_mem
        omega
      obtain ⟨P', hP'_diag, hP'_clear⟩ := ih A' hA'_inj hA'_low hcard'
      refine ⟨P' * Q, fun a ↦ ?_, fun a b hab hle ↦ ?_⟩
      · have hassoc : (↑(P' * Q) * A * ↑(P' * Q)⁻¹ : UpperTriangularAlg K m) =
            ↑P' * A' * ↑P'⁻¹ := by
          simp only [A', Units.val_mul, mul_inv_rev, mul_assoc]
        rw [hassoc, hP'_diag a, hA'_diag a]
      · have hassoc : (↑(P' * Q) * A * ↑(P' * Q)⁻¹ : UpperTriangularAlg K m) =
            ↑P' * A' * ↑P'⁻¹ := by
          simp only [A', Units.val_mul, mul_inv_rev, mul_assoc]
        rw [hassoc]
        exact hP'_clear a b hab hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨1, fun a ↦ by simp, fun a b hab hle ↦ ?_⟩
      simp only [Units.val_one, one_mul, inv_one, mul_one]
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlow a b hab hlt
      · by_contra hne
        have hmem : (a, b) ∈ S := by simp [S, hab, heq, hne]
        rw [hS] at hmem
        exact Finset.notMem_empty _ hmem

private lemma exists_conj_clear_lt (d : ℕ) (A : UpperTriangularAlg K m)
    (hdiag : Function.Injective fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i) :
    ∃ P : (UpperTriangularAlg K m)ˣ,
      (∀ a : Fin m,
        (((↑P * A * ↑P⁻¹ : UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K)) a a =
          (A : Matrix (Fin m) (Fin m) K) a a) ∧
      (∀ a b : Fin m, a < b → (b : ℕ) - (a : ℕ) < d →
        (((↑P * A * ↑P⁻¹ : UpperTriangularAlg K m) : Matrix (Fin m) (Fin m) K)) a b = 0) := by
  classical
  induction d with
  | zero =>
    exact ⟨1, fun a ↦ by simp, fun _ _ _ hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
  | succ d ih =>
    obtain ⟨P₁, hP₁_diag, hP₁_clear⟩ := ih
    let A₁ : UpperTriangularAlg K m := ↑P₁ * A * ↑P₁⁻¹
    have hA₁_inj : Function.Injective fun a : Fin m ↦ (A₁ : Matrix (Fin m) (Fin m) K) a a := by
      intro a b hab
      exact hdiag (by simpa [A₁, hP₁_diag] using hab)
    obtain ⟨P₂, hP₂_diag, hP₂_clear⟩ :=
      exists_conj_clear_superdiag d (m * m) A₁ hA₁_inj hP₁_clear
        (by
          calc (Finset.univ.filter _).card
              ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_filter_le _ _
            _ = m * m := by simp)
    refine ⟨P₂ * P₁, fun a ↦ ?_, fun a b hab hlt ↦ ?_⟩
    · have hassoc : (↑(P₂ * P₁) * A * ↑(P₂ * P₁)⁻¹ : UpperTriangularAlg K m) =
          ↑P₂ * A₁ * ↑P₂⁻¹ := by
        simp only [A₁, Units.val_mul, mul_inv_rev, mul_assoc]
      rw [hassoc, hP₂_diag a, hP₁_diag a]
    · have hassoc : (↑(P₂ * P₁) * A * ↑(P₂ * P₁)⁻¹ : UpperTriangularAlg K m) =
          ↑P₂ * A₁ * ↑P₂⁻¹ := by
        simp only [A₁, Units.val_mul, mul_inv_rev, mul_assoc]
      rw [hassoc]
      exact hP₂_clear a b hab (Nat.lt_succ_iff.mp hlt)

/-- **Upper-triangular diagonalization (`sec_mainthm.tex`):**
every matrix `A ∈ T_m(K)` with pairwise distinct diagonal entries is conjugate by a unit
`P ∈ T_m(K)ˣ` to the diagonal matrix sharing its diagonal entries. -/
theorem exists_upperTriangular_conj_eq_diagonal
    (A : UpperTriangularAlg K m)
    (hdiag : Function.Injective fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i) :
    ∃ P : (UpperTriangularAlg K m)ˣ,
      (P : UpperTriangularAlg K m) * A * (↑P⁻¹ : UpperTriangularAlg K m) =
        ⟨Matrix.diagonal (fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i),
          Matrix.blockTriangular_diagonal _⟩ := by
  obtain ⟨P, hP_diag, hP_clear⟩ := exists_conj_clear_lt m A hdiag
  refine ⟨P, ?_⟩
  let B : UpperTriangularAlg K m := ↑P * A * ↑P⁻¹
  apply Subtype.ext
  ext a b
  change (B : Matrix (Fin m) (Fin m) K) a b =
    Matrix.diagonal (fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i) a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Matrix.diagonal_apply_ne _ hab.ne]
    exact hP_clear a b hab (by omega)
  · rw [Matrix.diagonal_apply_eq]
    exact hP_diag a
  · rw [Matrix.diagonal_apply_ne _ hba.ne']
    exact B.2 hba

end Diagonalization

/-- Canonical inclusion of the invertible upper-triangular group `T_m(K)ˣ` into the
upper-triangular matrix algebra `T_m(K)`. -/
def upperTriangularGroupToAlg (K : Type*) [Field K] (m : ℕ)
    (g : TauCeti.upperTriangularGroup (Fin m) K) : UpperTriangularAlg K m :=
  ⟨((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K),
    TauCeti.UpperTriangularGroup.isUpperTriangular g⟩

/-- Definitional unfolding of `upperTriangularGroupToAlg`. -/
theorem upperTriangularGroupToAlg_def (K : Type*) [Field K] (m : ℕ)
    (g : TauCeti.upperTriangularGroup (Fin m) K) :
    upperTriangularGroupToAlg K m g =
      ⟨((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K),
        TauCeti.UpperTriangularGroup.isUpperTriangular g⟩ :=
  rfl

/-- Underlying matrix of `upperTriangularGroupToAlg`. -/
@[simp, grind =]
theorem coe_upperTriangularGroupToAlg {K : Type*} [Field K] {m : ℕ}
    (g : TauCeti.upperTriangularGroup (Fin m) K) :
    (upperTriangularGroupToAlg K m g : Matrix (Fin m) (Fin m) K) =
      ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) :=
  rfl

/-- `upperTriangularGroupToAlg` is injective. -/
theorem upperTriangularGroupToAlg_injective (K : Type*) [Field K] (m : ℕ) :
    Function.Injective (upperTriangularGroupToAlg K m) := by
  intro g₁ g₂ h
  apply Subtype.ext
  apply Units.ext
  exact congrArg Subtype.val h

/-- Group-level version of `\label{lem:equivalence}` inside
`TauCeti.upperTriangularGroup (Fin m) K`: every invertible upper-triangular matrix with pairwise
distinct diagonal entries is conjugate in `T_m(K)ˣ` to the diagonal matrix with the same diagonal
entries. -/
theorem exists_upperTriangularGroup_conj_eq_diagonal {K : Type*} [Field K] {m : ℕ}
    (A : TauCeti.upperTriangularGroup (Fin m) K)
    (hdiag : Function.Injective fun i : Fin m ↦
      ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i i) :
    ∃ P : TauCeti.upperTriangularGroup (Fin m) K,
      P * A * P⁻¹ =
        TauCeti.UpperTriangularGroup.diagonalHom (TauCeti.UpperTriangularGroup.diag A) := by
  obtain ⟨P, hP⟩ := exists_upperTriangular_conj_eq_diagonal
    (upperTriangularGroupToAlg K m A) hdiag
  let P_gl : GL (Fin m) K := Units.map (UpperTriangularAlg K m).val.toMonoidHom P
  have hP_mem : P_gl ∈ TauCeti.upperTriangularGroup (Fin m) K :=
    TauCeti.UpperTriangularGroup.mem_iff.mpr (P : UpperTriangularAlg K m).2
  refine ⟨⟨P_gl, hP_mem⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  have hmat := congrArg Subtype.val hP
  change (P_gl : Matrix (Fin m) (Fin m) K) * ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      ((P_gl⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
    ((TauCeti.UpperTriangularGroup.diagonalHom (TauCeti.UpperTriangularGroup.diag A) :
      GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  rw [TauCeti.UpperTriangularGroup.coe_diagonalHom, TauCeti.diagGL_coe]
  have hleft : (P_gl : Matrix (Fin m) (Fin m) K) * ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      ((P_gl⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      (((↑P * upperTriangularGroupToAlg K m A * ↑P⁻¹ : UpperTriangularAlg K m) :
        Matrix (Fin m) (Fin m) K)) := rfl
  rw [hleft, hmat]
  ext i j
  simp [TauCeti.UpperTriangularGroup.diag_apply_val]

/-! ### 2. Distinct-diagonal matrices in polynomial images -/

section PolyImageDiagonal

/-- Conjugation by a unit `P ∈ Aˣ` commutes with evaluating any noncommutative polynomial
`p : FreeAlgebra R X`. -/
theorem conj_lift_eq_lift_conj {R A X : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (P : Aˣ) (u : X → A) (p : FreeAlgebra R X) :
    (P : A) * FreeAlgebra.lift R u p * (↑P⁻¹ : A) =
      FreeAlgebra.lift R (fun i ↦ (P : A) * u i * (↑P⁻¹ : A)) p := by
  let conjHom : A →ₐ[R] A :=
    { toFun := fun a ↦ (P : A) * a * (↑P⁻¹ : A)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [mul_assoc, Units.inv_mul_cancel_left]
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [mul_add, add_mul]
      commutes' := fun r ↦ by
        rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one] }
  have hcomp : conjHom.comp (FreeAlgebra.lift R u) =
      FreeAlgebra.lift R (fun i ↦ (P : A) * u i * (↑P⁻¹ : A)) := by
    ext x
    simp [conjHom]
  exact DFunLike.congr_fun hcomp p

private def diagUpperTriangularAlgHom (K : Type*) [CommSemiring K] (m : ℕ) :
    (Fin m → K) →ₐ[K] UpperTriangularAlg K m where
  toFun d := ⟨Matrix.diagonal d, Matrix.blockTriangular_diagonal d⟩
  map_one' := Subtype.ext Matrix.diagonal_one
  map_mul' d₁ d₂ := Subtype.ext (Matrix.diagonal_mul_diagonal d₁ d₂).symm
  map_zero' := Subtype.ext Matrix.diagonal_zero
  map_add' d₁ d₂ := Subtype.ext (Matrix.diagonal_add d₁ d₂).symm
  commutes' r := by
    apply Subtype.ext
    change Matrix.diagonal (fun _ : Fin m ↦ r) = algebraMap K (Matrix (Fin m) (Fin m) K) r
    ext i j
    rw [Algebra.algebraMap_eq_smul_one]
    by_cases h : i = j <;> simp [h]

/-- **Distinct-diagonal matrices lie in the image of order-zero polynomials
(`sec_mainthm.tex`):** over an algebraically closed field `K`, if `p : FreeAlgebra K (Fin n)`
has zero constant term and order `0`, then every upper-triangular matrix in `T_m(K)` with pairwise
distinct diagonal entries belongs to `p(T_m(K))`. -/
theorem distinctDiag_subset_polyImage {K : Type*} [Field K] [IsAlgClosed K] {n m : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hord : HasPolyOrder K p 0) :
    {A : UpperTriangularAlg K m |
      Function.Injective fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i} ⊆ polyImage m p := by
  intro A hdiag
  obtain ⟨P, hP⟩ := exists_upperTriangular_conj_eq_diagonal A hdiag
  have hnot : ¬ SatisfiesPoly K (UpperTriangularAlg K 1) p := hasPolyOrder_zero_iff.mp hord
  have hex (i : Fin m) : ∃ v : Fin n → K,
      FreeAlgebra.lift K v p = (A : Matrix (Fin m) (Fin m) K) i i :=
    exists_lift_eq_of_hasZeroConstTerm_of_not_satisfiesPoly_one hp hnot _
  choose a ha using hex
  let u : Fin n → UpperTriangularAlg K m :=
    fun j ↦ diagUpperTriangularAlgHom K m (fun i ↦ a i j)
  have hdiag_eval : FreeAlgebra.lift K u p =
      diagUpperTriangularAlgHom K m (fun i ↦ (A : Matrix (Fin m) (Fin m) K) i i) := by
    have hcomp : (diagUpperTriangularAlgHom K m).comp (FreeAlgebra.lift K (fun j i ↦ a i j)) =
        FreeAlgebra.lift K u := by
      ext j
      simp [u]
    rw [← hcomp, AlgHom.comp_apply]
    congr 1
    funext i
    have heval : (Pi.evalAlgHom K (fun _ : Fin m ↦ K) i).comp
        (FreeAlgebra.lift K (fun j i ↦ a i j)) = FreeAlgebra.lift K (a i) := by
      ext j
      simp
    have hi := DFunLike.congr_fun heval p
    simpa [ha i] using hi
  refine ⟨fun j ↦ (↑P⁻¹ : UpperTriangularAlg K m) * u j * (P : UpperTriangularAlg K m), ?_⟩
  have hconj := conj_lift_eq_lift_conj P⁻¹ u p
  simp only [inv_inv] at hconj
  dsimp only
  rw [← hconj, hdiag_eval]
  change (↑P⁻¹ : UpperTriangularAlg K m) *
      ⟨Matrix.diagonal (fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i),
        Matrix.blockTriangular_diagonal _⟩ * (P : UpperTriangularAlg K m) = A
  rw [← hP]
  simp [mul_assoc]

end PolyImageDiagonal

/-! ### 3. Zariski density in `T_m(K)` -/

private def diagEntryLinear (K : Type*) [Field K] (m : ℕ) (i : Fin m) :
    Module.Dual K (UpperTriangularAlg K m) where
  toFun A := (A : Matrix (Fin m) (Fin m) K) i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def diagDiffLinear (K : Type*) [Field K] (m : ℕ) (i j : Fin m) :
    Module.Dual K (UpperTriangularAlg K m) :=
  diagEntryLinear K m i - diagEntryLinear K m j

section ZariskiDenseAlg

variable {K : Type*} [Field K]

/-- The set of upper-triangular matrices with pairwise distinct diagonal entries is Zariski open
in `(T_m(K), Module.zariskiTopology K (UpperTriangularAlg K m))`. -/
theorem isOpen_distinctDiag_upperTriangular (m : ℕ) :
    @IsOpen (UpperTriangularAlg K m) (Module.zariskiTopology K (UpperTriangularAlg K m))
      {A : UpperTriangularAlg K m |
        Function.Injective fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i} := by
  classical
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
  let s : Finset (Module.Dual K (UpperTriangularAlg K m)) :=
    pairs.image fun p ↦ diagDiffLinear K m p.1 p.2
  have heq : {A : UpperTriangularAlg K m |
      Function.Injective fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i} =
      {A : UpperTriangularAlg K m | ∀ φ ∈ s, φ A ≠ 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, s, pairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, forall_exists_index, and_imp]
    constructor
    · intro hinj φ p hp rfl
      exact sub_ne_zero.mpr (hinj.ne hp.ne)
    · intro h i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        exact h (diagDiffLinear K m i j) (i, j) hlt rfl (sub_eq_zero.mpr hij)
      · rfl
      · exfalso
        exact h (diagDiffLinear K m j i) (j, i) hgt rfl (sub_eq_zero.mpr hij.symm)
  rw [heq]
  exact Module.isOpen_zariski_biInter_ker_compl s

/-- Over an infinite field `K`, the set of matrices in `T_m(K)` with pairwise distinct diagonal
entries is Zariski dense in `T_m(K)`. -/
theorem dense_distinctDiag_upperTriangular [Infinite K] (m : ℕ) :
    @Dense (UpperTriangularAlg K m) (Module.zariskiTopology K (UpperTriangularAlg K m))
      {A : UpperTriangularAlg K m |
        Function.Injective fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i} := by
  refine Module.dense_of_isOpen_zariski (isOpen_distinctDiag_upperTriangular m) ?_
  let d : Fin m → K := fun i ↦ Infinite.natEmbedding K i.val
  refine ⟨⟨Matrix.diagonal d, Matrix.blockTriangular_diagonal d⟩, ?_⟩
  intro i j hij
  simp only [Matrix.diagonal_apply_eq, d] at hij
  exact Fin.ext ((Infinite.natEmbedding K).injective hij)

/-- **Zariski density of order-zero polynomial images (`sec_mainthm.tex`):** over an
algebraically closed field `K`, if
`p : FreeAlgebra K (Fin n)` has zero constant term and order `0`, then `p(T_m(K))` is Zariski
dense in `T_m(K)`. -/
theorem dense_polyImage_of_hasPolyOrder_zero [IsAlgClosed K] {n m : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hord : HasPolyOrder K p 0) :
    @Dense (UpperTriangularAlg K m) (Module.zariskiTopology K (UpperTriangularAlg K m))
      (polyImage m p) :=
  let _ : TopologicalSpace (UpperTriangularAlg K m) :=
    Module.zariskiTopology K (UpperTriangularAlg K m)
  (dense_distinctDiag_upperTriangular (K := K) m).mono (distinctDiag_subset_polyImage hp hord)

end ZariskiDenseAlg

/-! ### 4. Word maps on `T_m(K)ˣ` and Borel subgroups of `GL_m(K)` -/

section WordMaps

/-- The image `w(G) = { FreeGroup.lift u w | u : Fin n → G }` of a free-group word
`w : FreeGroup (Fin n)` evaluated on a group `G`. -/
def wordImage (G : Type*) [Group G] {n : ℕ} (w : FreeGroup (Fin n)) : Set G :=
  Set.range fun u : Fin n → G ↦ FreeGroup.lift u w

/-- Definitional unfolding of `wordImage`. -/
theorem wordImage_def (G : Type*) [Group G] {n : ℕ} (w : FreeGroup (Fin n)) :
    wordImage G w = Set.range fun u : Fin n → G ↦ FreeGroup.lift u w :=
  rfl

/-- Membership characterization for `wordImage`. -/
@[simp, grind =]
theorem mem_wordImage_iff {G : Type*} [Group G] {n : ℕ} {w : FreeGroup (Fin n)} {g : G} :
    g ∈ wordImage G w ↔ ∃ u : Fin n → G, FreeGroup.lift u w = g :=
  Iff.rfl

/-- Group homomorphisms intertwine evaluation of free-group words. -/
theorem map_freeGroup_lift {G H : Type*} [Group G] [Group H] {n : ℕ}
    (φ : G →* H) (u : Fin n → G) (w : FreeGroup (Fin n)) :
    φ (FreeGroup.lift u w) = FreeGroup.lift (φ ∘ u) w := by
  have hcomp : φ.comp (FreeGroup.lift u) = FreeGroup.lift (φ ∘ u) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  exact DFunLike.congr_fun hcomp w

/-- Group isomorphisms transport `wordImage G w` onto `wordImage H w`. -/
theorem mulEquiv_image_wordImage {G H : Type*} [Group G] [Group H] {n : ℕ}
    (e : G ≃* H) (w : FreeGroup (Fin n)) :
    e '' wordImage G w = wordImage H w := by
  ext y
  constructor
  · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
    exact ⟨e ∘ u, (map_freeGroup_lift e.toMonoidHom u w).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨FreeGroup.lift (e.symm ∘ v) w, ⟨e.symm ∘ v, rfl⟩, ?_⟩
    change e.toMonoidHom (FreeGroup.lift (e.symm ∘ v) w) = FreeGroup.lift v w
    rw [map_freeGroup_lift e.toMonoidHom (e.symm ∘ v) w]
    have hcomp : (e.toMonoidHom ∘ (e.symm ∘ v)) = v := by
      ext i
      simp
    rw [hcomp]

/-- The total exponent sum of the `i`-th generator in a free-group word `w : FreeGroup (Fin n)`. -/
def wordExponentSum {n : ℕ} (w : FreeGroup (Fin n)) (i : Fin n) : ℤ :=
  Multiplicative.toAdd
    (FreeGroup.lift (fun j : Fin n ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1) w)

/-- Definitional unfolding of `wordExponentSum`. -/
theorem wordExponentSum_def {n : ℕ} (w : FreeGroup (Fin n)) (i : Fin n) :
    wordExponentSum w i =
      Multiplicative.toAdd
        (FreeGroup.lift (fun j : Fin n ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1) w) :=
  rfl

/-- Evaluating a free-group word `w : FreeGroup (Fin n)` in any commutative group `A` equals the
product of the generators raised to their exponent sums in `w`. -/
theorem freeGroup_lift_eq_prod_zpow {A : Type*} [CommGroup A] {n : ℕ}
    (v : Fin n → A) (w : FreeGroup (Fin n)) :
    FreeGroup.lift v w = ∏ i : Fin n, (v i) ^ wordExponentSum w i := by
  let φ : FreeGroup (Fin n) →* A :=
    { toFun := fun x ↦ ∏ i : Fin n, (v i) ^ wordExponentSum x i
      map_one' := by
        simp [wordExponentSum]
      map_mul' := fun x y ↦ by
        have hsum (i : Fin n) :
            wordExponentSum (x * y) i = wordExponentSum x i + wordExponentSum y i := by
          simp [wordExponentSum, map_mul]
        simp_rw [hsum, zpow_add]
        exact Finset.prod_mul_distrib }
  have hcomp : FreeGroup.lift v = φ := by
    apply FreeGroup.ext_hom
    intro j
    simp only [FreeGroup.lift_apply_of, φ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.prod_eq_single j]
    · simp [wordExponentSum]
    · intro i _ hij
      have hji : j ≠ i := hij.symm
      simp [wordExponentSum, hji]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  exact DFunLike.congr_fun hcomp w

/-- Over an algebraically closed field `K`, if a word `w : FreeGroup (Fin n)` is not a group law
of `Kˣ`, then its word map on `Kˣ` is surjective. -/
theorem exists_lift_units_eq_of_exists_ne_one {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {w : FreeGroup (Fin n)} (hw : ∃ v : Fin n → Kˣ, FreeGroup.lift v w ≠ 1) (c : Kˣ) :
    ∃ u : Fin n → Kˣ, FreeGroup.lift u w = c := by
  have hex_exp : ∃ i₀ : Fin n, wordExponentSum w i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨v, hv⟩ := hw
    apply hv
    rw [freeGroup_lift_eq_prod_zpow]
    simp [hall]
  obtain ⟨i₀, he⟩ := hex_exp
  let e : ℤ := wordExponentSum w i₀
  let k : ℕ := e.natAbs
  have hk : 0 < k := Int.natAbs_pos.mpr he
  let d : Kˣ := if 0 < e then c else c⁻¹
  let q : Polynomial K := Polynomial.X ^ k - Polynomial.C (d : K)
  have hdeg : q.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hk]
    exact_mod_cast hk.ne'
  obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root q hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr_root
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_pow hk.ne'] at hr_root
    exact d.ne_zero hr_root.symm
  let r_u : Kˣ := Units.mk0 r hr_ne
  have hr_pow : r_u ^ k = d := by
    apply Units.ext
    simpa [r_u] using hr_root
  have hr_zpow : r_u ^ e = c := by
    by_cases hpos : 0 < e
    · have hek : e = (k : ℤ) := by
        dsimp [k]
        omega
      rw [hek, zpow_natCast, hr_pow]
      simp [d, hpos]
    · have hek : e = -(k : ℤ) := by
        dsimp [k]
        omega
      rw [hek, zpow_neg, zpow_natCast, hr_pow]
      simp [d, hpos]
  refine ⟨fun i ↦ if i = i₀ then r_u else 1, ?_⟩
  rw [freeGroup_lift_eq_prod_zpow, Finset.prod_eq_single i₀]
  · simpa [e] using hr_zpow
  · intro i _ hi
    simp [hi]
  · intro hi₀
    exact absurd (Finset.mem_univ i₀) hi₀

/-- Over an algebraically closed field `K`, if a word `w : FreeGroup (Fin n)` is not a group law
of `Kˣ`, then every matrix in `T_m(K)ˣ` with pairwise distinct diagonal entries lies in
`w(T_m(K)ˣ)`. -/
theorem distinctDiag_subset_wordImage_upperTriangularGroup {K : Type*} [Field K] [IsAlgClosed K]
    {n m : ℕ} {w : FreeGroup (Fin n)} (hw : ∃ v : Fin n → Kˣ, FreeGroup.lift v w ≠ 1) :
    {A : TauCeti.upperTriangularGroup (Fin m) K |
      Function.Injective fun i : Fin m ↦
        ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i i} ⊆
      wordImage (TauCeti.upperTriangularGroup (Fin m) K) w := by
  intro A hdiag
  obtain ⟨P, hP⟩ := exists_upperTriangularGroup_conj_eq_diagonal A hdiag
  have hex (i : Fin m) : ∃ v : Fin n → Kˣ,
      FreeGroup.lift v w = TauCeti.UpperTriangularGroup.diag A i :=
    exists_lift_units_eq_of_exists_ne_one hw _
  choose a ha using hex
  let u : Fin n → TauCeti.upperTriangularGroup (Fin m) K :=
    fun j ↦ TauCeti.UpperTriangularGroup.diagonalHom (fun i ↦ a i j)
  have hu : FreeGroup.lift u w =
      TauCeti.UpperTriangularGroup.diagonalHom (TauCeti.UpperTriangularGroup.diag A) := by
    have hcomp : FreeGroup.lift u w =
        TauCeti.UpperTriangularGroup.diagonalHom (FreeGroup.lift (fun j i ↦ a i j) w) :=
      (map_freeGroup_lift TauCeti.UpperTriangularGroup.diagonalHom (fun j i ↦ a i j) w).symm
    rw [hcomp]
    congr 1
    funext i
    have hev := map_freeGroup_lift (Pi.evalMonoidHom (fun _ : Fin m ↦ Kˣ) i) (fun j k ↦ a k j) w
    change (Pi.evalMonoidHom (fun _ : Fin m ↦ Kˣ) i) (FreeGroup.lift (fun j k ↦ a k j) w) = _
    rw [hev]
    exact ha i
  refine ⟨fun j ↦ P⁻¹ * u j * P, ?_⟩
  have hconj := map_freeGroup_lift (MulAut.conj P⁻¹).toMonoidHom u w
  have hfun : ((MulAut.conj P⁻¹).toMonoidHom ∘ u) = fun j ↦ P⁻¹ * u j * P := by
    funext j
    simp
  rw [hfun] at hconj
  dsimp only
  rw [← hconj]
  change P⁻¹ * FreeGroup.lift u w * P = A
  rw [hu, ← hP]
  group

/-- The subspace Zariski topology on a subgroup `H ≤ GL (Fin m) K`, induced from
`Module.zariskiTopology K (Matrix (Fin m) (Fin m) K)` along the canonical matrix inclusion. -/
@[instance_reducible]
noncomputable def subgroupMatrixZariskiTopology (K : Type*) [Field K] (m : ℕ)
    (H : Subgroup (GL (Fin m) K)) : TopologicalSpace H :=
  TopologicalSpace.induced
    (fun g : H ↦ ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
    (Module.zariskiTopology K (Matrix (Fin m) (Fin m) K))

/-- Definitional unfolding of `subgroupMatrixZariskiTopology`. -/
theorem subgroupMatrixZariskiTopology_def (K : Type*) [Field K] (m : ℕ)
    (H : Subgroup (GL (Fin m) K)) :
    subgroupMatrixZariskiTopology K m H =
      TopologicalSpace.induced
        (fun g : H ↦ ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (Module.zariskiTopology K (Matrix (Fin m) (Fin m) K)) :=
  rfl

private def upperTriangularProjLinear (K : Type*) [Field K] (m : ℕ) :
    Matrix (Fin m) (Fin m) K →ₗ[K] UpperTriangularAlg K m where
  toFun M :=
    ⟨Matrix.of fun i j ↦ if i ≤ j then M i j else 0, fun i j hij ↦ by
      have hij' : j < i := hij
      simp [not_le.mpr hij']⟩
  map_add' M₁ M₂ := by
    ext i j
    by_cases h : i ≤ j <;> simp [h]
  map_smul' c M := by
    ext i j
    by_cases h : i ≤ j <;> simp [h]

/-- The Zariski topology `Module.zariskiTopology K (UpperTriangularAlg K m)` coincides with the
subspace topology induced from `Module.zariskiTopology K (Matrix (Fin m) (Fin m) K)`. -/
theorem upperTriangularAlg_zariskiTopology_eq_induced (K : Type*) [Field K] (m : ℕ) :
    Module.zariskiTopology K (UpperTriangularAlg K m) =
      TopologicalSpace.induced
        (fun A : UpperTriangularAlg K m ↦ (A : Matrix (Fin m) (Fin m) K))
        (Module.zariskiTopology K (Matrix (Fin m) (Fin m) K)) := by
  let _ : TopologicalSpace (UpperTriangularAlg K m) :=
    Module.zariskiTopology K (UpperTriangularAlg K m)
  let _ : TopologicalSpace (Matrix (Fin m) (Fin m) K) :=
    Module.zariskiTopology K (Matrix (Fin m) (Fin m) K)
  let ι : UpperTriangularAlg K m →ₗ[K] Matrix (Fin m) (Fin m) K :=
    (UpperTriangularAlg K m).val.toLinearMap
  let π : Matrix (Fin m) (Fin m) K →ₗ[K] UpperTriangularAlg K m :=
    upperTriangularProjLinear K m
  have hleft : Function.LeftInverse π ι := by
    intro A
    ext i j
    by_cases h : i ≤ j
    · simp [π, ι, upperTriangularProjLinear, h]
    · simp [π, ι, upperTriangularProjLinear, h, A.2 (lt_of_not_ge h)]
  have hι_cont : Continuous ι := LinearMap.continuous_zariski ι
  have hπ_cont : Continuous π := LinearMap.continuous_zariski π
  refine le_antisymm (continuous_iff_le_induced.mp hι_cont) ?_
  intro U hU
  have hpre : IsOpen (π ⁻¹' U) := hπ_cont.isOpen_preimage U hU
  refine ⟨π ⁻¹' U, hpre, ?_⟩
  ext A
  change π (ι A) ∈ U ↔ A ∈ U
  rw [hleft A]

/-- On `TauCeti.upperTriangularGroup (Fin m) K`, the Zariski topology induced from
`Matrix (Fin m) (Fin m) K` agrees with the Zariski topology induced from `UpperTriangularAlg K m`
via `upperTriangularGroupToAlg`. -/
theorem subgroupMatrixZariskiTopology_upperTriangularGroup_eq_induced (K : Type*) [Field K]
    (m : ℕ) :
    subgroupMatrixZariskiTopology K m (TauCeti.upperTriangularGroup (Fin m) K) =
      TopologicalSpace.induced (upperTriangularGroupToAlg K m)
        (Module.zariskiTopology K (UpperTriangularAlg K m)) := by
  rw [subgroupMatrixZariskiTopology_def, upperTriangularAlg_zariskiTopology_eq_induced K m,
    induced_compose]
  rfl

private lemma exists_inj_units_fin {K : Type*} [Field K] [Infinite K] (m : ℕ) :
    ∃ d : Fin m → Kˣ, Function.Injective fun i : Fin m ↦ (d i : K) := by
  have hinf : Infinite {x : K // x ≠ 0} := by
    have hset : ({x : K | x ≠ 0} : Set K).Infinite := by
      have heq : ({x : K | x ≠ 0} : Set K) = Set.univ \ {0} := by
        ext x
        simp
      rw [heq]
      exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
    exact hset.to_subtype
  let f : ℕ ↪ {x : K // x ≠ 0} := Infinite.natEmbedding {x : K // x ≠ 0}
  refine ⟨fun i ↦ Units.mk0 (f i.val).1 (f i.val).2, ?_⟩
  intro i j hij
  have hsub : f i.val = f j.val := Subtype.ext (by simpa using hij)
  exact Fin.ext (f.injective hsub)

/-- Over an infinite field `K`, the subset of `TauCeti.upperTriangularGroup (Fin m) K` consisting
of matrices with pairwise distinct diagonal entries is Zariski dense. -/
theorem dense_distinctDiag_upperTriangularGroup {K : Type*} [Field K] [Infinite K] (m : ℕ) :
    @Dense (TauCeti.upperTriangularGroup (Fin m) K)
      (subgroupMatrixZariskiTopology K m (TauCeti.upperTriangularGroup (Fin m) K))
      {A : TauCeti.upperTriangularGroup (Fin m) K |
        Function.Injective fun i : Fin m ↦
          ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i i} := by
  rw [subgroupMatrixZariskiTopology_upperTriangularGroup_eq_induced K m]
  let _ : TopologicalSpace (UpperTriangularAlg K m) :=
    Module.zariskiTopology K (UpperTriangularAlg K m)
  let j := upperTriangularGroupToAlg K m
  let _ : TopologicalSpace (TauCeti.upperTriangularGroup (Fin m) K) :=
    TopologicalSpace.induced j (Module.zariskiTopology K (UpperTriangularAlg K m))
  let D : Set (TauCeti.upperTriangularGroup (Fin m) K) :=
    {A | Function.Injective fun i : Fin m ↦
      ((A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i i}
  let W : Set (UpperTriangularAlg K m) :=
    {A | (∀ i : Fin m, (A : Matrix (Fin m) (Fin m) K) i i ≠ 0) ∧
      Function.Injective fun i : Fin m ↦ (A : Matrix (Fin m) (Fin m) K) i i}
  have hW_open : IsOpen W := by
    have hdiag_open : IsOpen {A : UpperTriangularAlg K m |
        ∀ i : Fin m, (A : Matrix (Fin m) (Fin m) K) i i ≠ 0} := by
      classical
      let s : Finset (Module.Dual K (UpperTriangularAlg K m)) :=
        Finset.univ.image fun i : Fin m ↦ diagEntryLinear K m i
      have heq : {A : UpperTriangularAlg K m |
          ∀ i : Fin m, (A : Matrix (Fin m) (Fin m) K) i i ≠ 0} =
          {A : UpperTriangularAlg K m | ∀ φ ∈ s, φ A ≠ 0} := by
        ext A
        simp only [Set.mem_ofPred_eq, s, Finset.mem_image, Finset.mem_univ, true_and,
          forall_exists_index, forall_apply_eq_imp_iff]
        rfl
      rw [heq]
      exact Module.isOpen_zariski_biInter_ker_compl s
    exact hdiag_open.inter (isOpen_distinctDiag_upperTriangular m)
  have hW_ne : W.Nonempty := by
    obtain ⟨d, hd_inj⟩ := exists_inj_units_fin (K := K) m
    refine ⟨⟨Matrix.diagonal (fun i ↦ (d i : K)), Matrix.blockTriangular_diagonal _⟩, ?_, ?_⟩
    · intro i
      simp [(d i).ne_zero]
    · intro i j hij
      exact hd_inj (by simpa using hij)
  have hW_sub : W ⊆ j '' D := by
    intro A ⟨hA_nz, hA_inj⟩
    have hdet : (A : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular A.2]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hA_nz i
    let g_gl : GL (Fin m) K :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero (A : Matrix (Fin m) (Fin m) K) hdet
    have hg_mem : g_gl ∈ TauCeti.upperTriangularGroup (Fin m) K :=
      TauCeti.UpperTriangularGroup.mem_iff.mpr A.2
    refine ⟨⟨g_gl, hg_mem⟩, hA_inj, ?_⟩
    exact Subtype.ext rfl
  rw [dense_iff_inter_open]
  intro U hU hUne
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV_open, rfl⟩ := hU
  obtain ⟨g₀, hg₀⟩ := hUne
  have hV_ne : V.Nonempty := ⟨j g₀, hg₀⟩
  obtain ⟨A, hAV, hAW⟩ := Module.nonempty_inter_of_isOpen_zariski hV_open hW_open hV_ne hW_ne
  obtain ⟨g, hgD, rfl⟩ := hW_sub hAW
  exact ⟨g, hAV, hgD⟩

/-- **Repaired `\label{thm:groupMap}` (Part 1, `sec_group_map.tex`):** over an algebraically closed
field `K`, if a free-group word `w : FreeGroup (Fin n)` is not a group law of `Kˣ` (equivalently
`w ∉ [F_n, F_n]`), then `w(T_m(K)ˣ)` is Zariski dense in `T_m(K)ˣ`. -/
theorem dense_wordImage_upperTriangularGroup {K : Type*} [Field K] [IsAlgClosed K] {n m : ℕ}
    {w : FreeGroup (Fin n)} (hw : ∃ v : Fin n → Kˣ, FreeGroup.lift v w ≠ 1) :
    @Dense (TauCeti.upperTriangularGroup (Fin m) K)
      (subgroupMatrixZariskiTopology K m (TauCeti.upperTriangularGroup (Fin m) K))
      (wordImage (TauCeti.upperTriangularGroup (Fin m) K) w) :=
  let _ : TopologicalSpace (TauCeti.upperTriangularGroup (Fin m) K) :=
    subgroupMatrixZariskiTopology K m (TauCeti.upperTriangularGroup (Fin m) K)
  (dense_distinctDiag_upperTriangularGroup (K := K) m).mono
    (distinctDiag_subset_wordImage_upperTriangularGroup hw)

private lemma isOpen_zariski_entry_ne_one {K : Type*} [Field K] {m : ℕ} (i₀ : Fin m) :
    @IsOpen (Matrix (Fin m) (Fin m) K) (Module.zariskiTopology K (Matrix (Fin m) (Fin m) K))
      {M : Matrix (Fin m) (Fin m) K | M i₀ i₀ ≠ 1} := by
  let e : Matrix (Fin m) (Fin m) K ≃ₗ[K] (Fin m × Fin m → K) :=
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
      left_inv := fun M ↦ by ext i j; rfl
      right_inv := fun f ↦ by ext ⟨i, j⟩; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let b : Module.Basis (Fin m × Fin m) K (Matrix (Fin m) (Fin m) K) :=
    Module.Basis.ofEquivFun e
  have heq : {M : Matrix (Fin m) (Fin m) K | M i₀ i₀ ≠ 1} =
      {M : Matrix (Fin m) (Fin m) K |
        MvPolynomial.eval (b.equivFun M) (MvPolynomial.X (i₀, i₀) - 1) ≠ 0} := by
    ext M
    simp only [Set.mem_ofPred_eq, map_sub, MvPolynomial.eval_X, map_one, sub_ne_zero]
    rfl
  rw [heq]
  exact Module.isOpen_zariski_principal b (MvPolynomial.X (i₀, i₀) - 1)

/-- **Sharpness converse for `T_m(K)ˣ`:** for `m ≥ 1` over an infinite field `K`, if
`w(T_m(K)ˣ)` is Zariski dense in `T_m(K)ˣ`, then `w` cannot be a group law of `Kˣ`. -/
theorem exists_lift_units_ne_one_of_dense_wordImage_upperTriangularGroup {K : Type*} [Field K]
    [Infinite K] {n m : ℕ} (hm : 1 ≤ m) {w : FreeGroup (Fin n)}
    (hdense : @Dense (TauCeti.upperTriangularGroup (Fin m) K)
      (subgroupMatrixZariskiTopology K m (TauCeti.upperTriangularGroup (Fin m) K))
      (wordImage (TauCeti.upperTriangularGroup (Fin m) K) w)) :
    ∃ v : Fin n → Kˣ, FreeGroup.lift v w ≠ 1 := by
  by_contra hlaw
  push Not at hlaw
  let i₀ : Fin m := ⟨0, hm⟩
  let _ : TopologicalSpace (TauCeti.upperTriangularGroup (Fin m) K) :=
    subgroupMatrixZariskiTopology K m (TauCeti.upperTriangularGroup (Fin m) K)
  let _ : TopologicalSpace (Matrix (Fin m) (Fin m) K) :=
    Module.zariskiTopology K (Matrix (Fin m) (Fin m) K)
  let U : Set (TauCeti.upperTriangularGroup (Fin m) K) :=
    {g | ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i₀ i₀ ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_zariski_entry_ne_one (K := K) i₀).preimage continuous_induced_dom
  have hU_ne : U.Nonempty := by
    have hinf : ({(0 : K), 1} : Set K).Finite := Set.toFinite _
    obtain ⟨x, hx⟩ := (Set.infinite_univ.sdiff hinf).nonempty
    have hx0 : x ≠ 0 := fun h ↦ hx.2 (by simp [h])
    have hx1 : x ≠ 1 := fun h ↦ hx.2 (by simp [h])
    let a : Kˣ := Units.mk0 x hx0
    refine ⟨TauCeti.UpperTriangularGroup.diagonalHom (fun _ : Fin m ↦ a), ?_⟩
    change ((TauCeti.UpperTriangularGroup.diagonalHom (fun _ : Fin m ↦ a) :
      GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i₀ i₀ ≠ 1
    rw [TauCeti.UpperTriangularGroup.coe_diagonalHom, TauCeti.diagGL_coe]
    simpa [a] using hx1
  obtain ⟨g, hgU, ⟨u, rfl⟩⟩ := (dense_iff_inter_open.mp hdense) U hU_open hU_ne
  let φ : TauCeti.upperTriangularGroup (Fin m) K →* Kˣ :=
    (Pi.evalMonoidHom (fun _ : Fin m ↦ Kˣ) i₀).comp TauCeti.UpperTriangularGroup.diag
  have hdiag_one : φ (FreeGroup.lift u w) = 1 := by
    rw [map_freeGroup_lift]
    exact hlaw (φ ∘ u)
  have hentry_one :
      ((FreeGroup.lift u w : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i₀ i₀ = 1 := by
    have hval := congrArg Units.val hdiag_one
    simpa [φ, TauCeti.UpperTriangularGroup.diag_apply_val] using hval
  exact hgU hentry_one

/-- **Sharp characterization on `T_m(K)ˣ`:** for `m ≥ 1` over an algebraically closed field `K`,
`w(T_m(K)ˣ)` is Zariski dense in `T_m(K)ˣ` if and only if `w` is not a group law of `Kˣ`. -/
theorem dense_wordImage_upperTriangularGroup_iff {K : Type*} [Field K] [IsAlgClosed K]
    {n m : ℕ} (hm : 1 ≤ m) {w : FreeGroup (Fin n)} :
    @Dense (TauCeti.upperTriangularGroup (Fin m) K)
      (subgroupMatrixZariskiTopology K m (TauCeti.upperTriangularGroup (Fin m) K))
      (wordImage (TauCeti.upperTriangularGroup (Fin m) K) w) ↔
      ∃ v : Fin n → Kˣ, FreeGroup.lift v w ≠ 1 :=
  ⟨exists_lift_units_ne_one_of_dense_wordImage_upperTriangularGroup hm,
    dense_wordImage_upperTriangularGroup⟩

/-- **Counterexample to the literal statement of `\label{thm:groupMap}` (`sec_group_map.tex`,
lines 5–7):** over every algebraically closed field `K`, the commutator word
`w = x_0 x_1 x_0⁻¹ x_1⁻¹ ∈ F_2` is not a group law of `T_2(K)ˣ` (nor of all groups), yet
`w(T_2(K)ˣ)` is not Zariski dense in `T_2(K)ˣ`. -/
theorem not_dense_wordImage_commutator_upperTriangularGroup {K : Type*} [Field K]
    [IsAlgClosed K] :
    let w : FreeGroup (Fin 2) :=
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹
    (∃ u : Fin 2 → TauCeti.upperTriangularGroup (Fin 2) K, FreeGroup.lift u w ≠ 1) ∧
    ¬ @Dense (TauCeti.upperTriangularGroup (Fin 2) K)
        (subgroupMatrixZariskiTopology K 2 (TauCeti.upperTriangularGroup (Fin 2) K))
        (wordImage (TauCeti.upperTriangularGroup (Fin 2) K) w) := by
  intro w
  constructor
  · have hinf : ({(0 : K), 1} : Set K).Finite := Set.toFinite _
    obtain ⟨x, hx⟩ := (Set.infinite_univ.sdiff hinf).nonempty
    have hx0 : x ≠ 0 := fun h ↦ hx.2 (by simp [h])
    have hx1 : x ≠ 1 := fun h ↦ hx.2 (by simp [h])
    let a : Kˣ := Units.mk0 x hx0
    let g₀ : TauCeti.upperTriangularGroup (Fin 2) K :=
      TauCeti.UpperTriangularGroup.diagonalHom ![1, a]
    let tUnit : (UpperTriangularAlg K 2)ˣ :=
      transvectionUnit (by decide : (0 : Fin 2) < 1) (1 : K)
    let g₁_gl : GL (Fin 2) K := Units.map (UpperTriangularAlg K 2).val.toMonoidHom tUnit
    let g₁ : TauCeti.upperTriangularGroup (Fin 2) K :=
      ⟨g₁_gl, TauCeti.UpperTriangularGroup.mem_iff.mpr (tUnit : UpperTriangularAlg K 2).2⟩
    refine ⟨![g₀, g₁], fun heq ↦ ?_⟩
    have hcomm : g₀ * g₁ * g₀⁻¹ * g₁⁻¹ = 1 := by
      simpa [w] using heq
    have hmul : g₀ * g₁ = g₁ * g₀ := by
      calc g₀ * g₁ = (g₀ * g₁ * g₀⁻¹ * g₁⁻¹) * (g₁ * g₀) := by group
        _ = g₁ * g₀ := by rw [hcomm, one_mul]
    have h01 := congrArg
      (fun g : TauCeti.upperTriangularGroup (Fin 2) K ↦
        ((g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1) hmul
    have hg0_mat : ((g₀ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        Matrix.diagonal ![(1 : K), (a : K)] := by
      change ((TauCeti.UpperTriangularGroup.diagonalHom ![1, a] : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) = _
      rw [TauCeti.UpperTriangularGroup.coe_diagonalHom, TauCeti.diagGL_coe]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hg1_mat : ((g₁ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        (1 : Matrix (Fin 2) (Fin 2) K) + Matrix.single 0 1 1 := rfl
    have hL : (((g₀ * g₁ : TauCeti.upperTriangularGroup (Fin 2) K) : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 0 1 = 1 := by
      change (((g₀ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        ((g₁ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) 0 1 = 1
      rw [hg0_mat, hg1_mat, Matrix.mul_apply, Fin.sum_univ_two]
      simp
    have hR : (((g₁ * g₀ : TauCeti.upperTriangularGroup (Fin 2) K) : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 0 1 = (a : K) := by
      change (((g₁ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        ((g₀ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) 0 1 = (a : K)
      rw [hg0_mat, hg1_mat, Matrix.mul_apply, Fin.sum_univ_two]
      simp
    rw [hL, hR] at h01
    exact hx1 h01.symm
  · intro hdense
    obtain ⟨v, hv⟩ := exists_lift_units_ne_one_of_dense_wordImage_upperTriangularGroup
      (by decide : 1 ≤ 2) hdense
    apply hv
    simp only [w, map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_comm (v 0) (v 1), mul_assoc (v 1), mul_inv_cancel, mul_one, mul_inv_cancel]

/-! ### 5. Borel subgroups of `GL_m(K)` via Hopf-ideal conjugation -/

private theorem hopfIdealPointsSubgroup_conjugate_eq_map_conj {K : Type*} [Field K] {m : ℕ}
    (I : TauCeti.HopfIdeal K (TauCeti.GeneralLinear.coordinateHopfAlgebra K m))
    (g : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra K m →ₐ[K] K)) :
    TauCeti.GeneralLinear.hopfIdealPointsSubgroup m (I.conjugate g) K =
      (TauCeti.GeneralLinear.hopfIdealPointsSubgroup m I K).map
        (MulAut.conj (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) m g)).toMonoidHom := by
  let P : GL (Fin m) K := TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) m g
  ext h
  rw [Subgroup.mem_map_equiv]
  have hmapVal : AlgHom.mapValue (H := TauCeti.GeneralLinear.coordinateHopfAlgebra K m)
      (Algebra.ofId K K) g = g := by
    have hofId : Algebra.ofId K K = AlgHom.id K K := Subsingleton.elim _ _
    rw [hofId, AlgHom.mapValue_id]
    rfl
  let x : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra K m →ₐ[K] K) :=
    (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) m).symm ((MulAut.conj P).symm h)
  have hx_eq : TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) m (g * x * g⁻¹) = h := by
    simp only [map_mul, map_inv, x, MulEquiv.apply_symm_apply, MulAut.conj_symm_apply]
    change P * (P⁻¹ * h * P) * P⁻¹ = h
    group
  have hmem_iff := TauCeti.CommHopfAlgCat.pointConjugation_mem_conjugate_iff
    I g (CommAlgCat.of K K) x
  rw [hmapVal] at hmem_iff
  have hL : h ∈ TauCeti.GeneralLinear.hopfIdealPointsSubgroup m (I.conjugate g) K ↔
      g * x * g⁻¹ ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K m) (I.conjugate g)
        (CommAlgCat.of K K) := by
    rw [TauCeti.GeneralLinear.mem_hopfIdealPointsSubgroup_iff,
      TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    have hsymm : (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) m).symm h =
        g * x * g⁻¹ :=
      (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) m).injective (by simp [hx_eq])
    rw [hsymm]
  have hR : (MulAut.conj P).symm h ∈ TauCeti.GeneralLinear.hopfIdealPointsSubgroup m I K ↔
      x ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K m) I
        (CommAlgCat.of K K) := by
    rw [TauCeti.GeneralLinear.mem_hopfIdealPointsSubgroup_iff,
      TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  exact hL.trans (hmem_iff.trans hR.symm)

private def conjMatrixLinearEquiv {K : Type*} [Field K] {m : ℕ} (P : GL (Fin m) K) :
    Matrix (Fin m) (Fin m) K ≃ₗ[K] Matrix (Fin m) (Fin m) K where
  toFun M := (P : Matrix (Fin m) (Fin m) K) * M * ((P⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  invFun M :=
    ((P⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * M * (P : Matrix (Fin m) (Fin m) K)
  left_inv M := by
    simp only [mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, mul_one]
    rw [← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, one_mul]
  right_inv M := by
    simp only [mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, mul_one]
    rw [← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, one_mul]
  map_add' M₁ M₂ := by rw [mul_add, add_mul]
  map_smul' c M := by simp

private lemma dense_image_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (homeo : X ≃ₜ Y) (S : Set X) :
    Dense (homeo '' S) ↔ Dense S := by
  rw [dense_iff_inter_open, dense_iff_inter_open]
  constructor
  · intro h U hU hUne
    have hV_open : IsOpen (homeo.symm ⁻¹' U) := hU.preimage homeo.continuous_invFun
    obtain ⟨x₀, hx₀⟩ := hUne
    have hV_ne : (homeo.symm ⁻¹' U).Nonempty := ⟨homeo x₀, by simpa using hx₀⟩
    obtain ⟨y, hyV, ⟨x, hxS, rfl⟩⟩ := h (homeo.symm ⁻¹' U) hV_open hV_ne
    exact ⟨x, by simpa using hyV, hxS⟩
  · intro h V hV hVne
    have hU_open : IsOpen (homeo ⁻¹' V) := hV.preimage homeo.continuous_toFun
    obtain ⟨y₀, hy₀⟩ := hVne
    have hU_ne : (homeo ⁻¹' V).Nonempty := ⟨homeo.symm y₀, by simpa using hy₀⟩
    obtain ⟨x, hxU, hxS⟩ := h (homeo ⁻¹' V) hU_open hU_ne
    exact ⟨homeo x, hxU, ⟨x, hxS, rfl⟩⟩

/-- Conjugation by `P : GL (Fin m) K` restricts to a Zariski homeomorphism and group isomorphism
between `H` and `H.map (MulAut.conj P).toMonoidHom`, hence preserves Zariski density of every word
map image. -/
theorem dense_wordImage_map_conj_iff {K : Type*} [Field K] {n m : ℕ}
    (H : Subgroup (GL (Fin m) K)) (P : GL (Fin m) K) (w : FreeGroup (Fin n)) :
    @Dense (H.map (MulAut.conj P).toMonoidHom)
      (subgroupMatrixZariskiTopology K m (H.map (MulAut.conj P).toMonoidHom))
      (wordImage (H.map (MulAut.conj P).toMonoidHom) w) ↔
      @Dense H (subgroupMatrixZariskiTopology K m H) (wordImage H w) := by
  let H' : Subgroup (GL (Fin m) K) := H.map (MulAut.conj P).toMonoidHom
  let _ : TopologicalSpace H := subgroupMatrixZariskiTopology K m H
  let _ : TopologicalSpace H' := subgroupMatrixZariskiTopology K m H'
  let _ : TopologicalSpace (Matrix (Fin m) (Fin m) K) :=
    Module.zariskiTopology K (Matrix (Fin m) (Fin m) K)
  let e : H ≃* H' := MulEquiv.subgroupMap (MulAut.conj P) H
  have he_mat (g : H) :
      (((e g : H') : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        conjMatrixLinearEquiv P (((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) := by
    have hgl : ((e g : H') : GL (Fin m) K) = P * (g : GL (Fin m) K) * P⁻¹ := rfl
    rw [hgl]
    rfl
  have he_cont : Continuous e := by
    rw [continuous_induced_rng]
    change Continuous fun g : H ↦ (((e g : H') : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
    have hcomp :
        (fun g : H ↦ (((e g : H') : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) =
          (conjMatrixLinearEquiv P) ∘
            (fun g : H ↦ ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) :=
      funext he_mat
    rw [hcomp]
    exact (LinearMap.continuous_zariski (conjMatrixLinearEquiv P).toLinearMap).comp
      continuous_induced_dom
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_induced_rng]
    change Continuous fun g : H' ↦ (((e.symm g : H) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
    have hcomp :
        (fun g : H' ↦ (((e.symm g : H) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) =
          (conjMatrixLinearEquiv P).symm ∘
            (fun g : H' ↦ ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) := by
      funext g
      have hmat := he_mat (e.symm g)
      rw [e.apply_symm_apply] at hmat
      rw [Function.comp_apply, hmat, (conjMatrixLinearEquiv P).symm_apply_apply]
    rw [hcomp]
    exact (LinearMap.continuous_zariski (conjMatrixLinearEquiv P).symm.toLinearMap).comp
      continuous_induced_dom
  let homeo : H ≃ₜ H' :=
    { toEquiv := e.toEquiv
      continuous_toFun := he_cont
      continuous_invFun := he_symm_cont }
  have himg : homeo '' wordImage H w = wordImage H' w := mulEquiv_image_wordImage e w
  rw [← himg]
  exact dense_image_iff_of_homeomorph homeo (wordImage H w)

/-- **Repaired `\label{thm:groupMap}` (Part 2, `sec_group_map.tex`, Borel subgroups of `GL_m(K)`):**
over an algebraically closed field `K`, for any Borel subgroup `B` of `GL_m(K)` (cut out by a Borel
Hopf ideal `I` of `O(GL_m)`), if `w : FreeGroup (Fin n)` is not a group law of `Kˣ`, then `w(B)`
is Zariski dense in `B`. -/
theorem dense_wordImage_borelSubgroup {K : Type*} [Field K] [IsAlgClosed K] {n m : ℕ}
    (I : TauCeti.HopfIdeal K (TauCeti.GeneralLinear.coordinateHopfAlgebra K m))
    (hI : TauCeti.HopfIdeal.IsBorelOverAlgClosed K
      (TauCeti.FiniteTypeCommHopfAlgCat.of K (TauCeti.GeneralLinear.coordinateHopfAlgebra K m)) I)
    {w : FreeGroup (Fin n)} (hw : ∃ v : Fin n → Kˣ, FreeGroup.lift v w ≠ 1) :
    @Dense (TauCeti.GeneralLinear.hopfIdealPointsSubgroup m I K)
      (subgroupMatrixZariskiTopology K m (TauCeti.GeneralLinear.hopfIdealPointsSubgroup m I K))
      (wordImage (TauCeti.GeneralLinear.hopfIdealPointsSubgroup m I K) w) := by
  obtain ⟨g, rfl⟩ :=
    (TauCeti.GeneralLinear.UpperTriangular.isBorelOverAlgClosed_iff_exists_eq_conjugate I).mp hI
  rw [hopfIdealPointsSubgroup_conjugate_eq_map_conj,
    TauCeti.GeneralLinear.UpperTriangular.hopfIdealPointsSubgroup_eq,
    dense_wordImage_map_conj_iff]
  exact dense_wordImage_upperTriangularGroup hw

/-- **Sharp characterization on Borel subgroups of `GL_m(K)`:** for `m ≥ 1` over an algebraically
closed field `K` and any Borel subgroup `B` of `GL_m(K)` cut out by a Borel Hopf ideal `I`,
`w(B)` is Zariski dense in `B` if and only if `w` is not a group law of `Kˣ`. -/
theorem dense_wordImage_borelSubgroup_iff {K : Type*} [Field K] [IsAlgClosed K] {n m : ℕ}
    (hm : 1 ≤ m)
    (I : TauCeti.HopfIdeal K (TauCeti.GeneralLinear.coordinateHopfAlgebra K m))
    (hI : TauCeti.HopfIdeal.IsBorelOverAlgClosed K
      (TauCeti.FiniteTypeCommHopfAlgCat.of K (TauCeti.GeneralLinear.coordinateHopfAlgebra K m)) I)
    {w : FreeGroup (Fin n)} :
    @Dense (TauCeti.GeneralLinear.hopfIdealPointsSubgroup m I K)
      (subgroupMatrixZariskiTopology K m (TauCeti.GeneralLinear.hopfIdealPointsSubgroup m I K))
      (wordImage (TauCeti.GeneralLinear.hopfIdealPointsSubgroup m I K) w) ↔
      ∃ v : Fin n → Kˣ, FreeGroup.lift v w ≠ 1 := by
  obtain ⟨g, rfl⟩ :=
    (TauCeti.GeneralLinear.UpperTriangular.isBorelOverAlgClosed_iff_exists_eq_conjugate I).mp hI
  rw [hopfIdealPointsSubgroup_conjugate_eq_map_conj,
    TauCeti.GeneralLinear.UpperTriangular.hopfIdealPointsSubgroup_eq,
    dense_wordImage_map_conj_iff]
  exact dense_wordImage_upperTriangularGroup_iff hm

end WordMaps

end Papers.arxiv_2206_08827
