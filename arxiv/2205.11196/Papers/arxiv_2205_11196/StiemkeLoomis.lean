module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard von Stengel, "Zero-Sum Games and
   Linear Programming Duality", arXiv:2205.11196, https://arxiv.org/abs/2205.11196, DOI:
   https://doi.org/10.1287/moor.2022.0149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.BasicFeasible
public import Papers.arxiv_2205_11196.FarkasGordanVille

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Theorems of Stiemke and Loomis

This module formalizes Section 5 of Bernhard von Stengel, *Zero-Sum Games and
Linear Programming Duality* (`arXiv:2205.11196`):

- **Linear equation alternative and orthogonal complements** (Lemma 1 `\label{l-alt}`,
  `(\ref{linalt})`, `(\ref{space})`, `(\ref{RS})`, `(\ref{RSt})`): `linear_alternative`,
  `rowspace`, `nullspace`, and `mem_rowspace_iff_forall_nullspace`.
- **Stiemke's theorem (1915)** (Theorem 3 `\label{t-stiemke}`, `(\ref{stiemke})`): `StiemkeAlt`
  and `stiemke_theorem`, proved by Stiemke's induction on the number of columns via `rowspace`
  and `nullspace`.
- **Gordan's theorem from Stiemke's theorem** (Proposition 5 `\label{p-stigo}`): `GordanAlt`,
  `stiemke_implies_gordan`, and `gordan_theorem`, proved by applying `StiemkeAlt` to the transpose
  of a matrix whose columns span `nullspace A`.
- **Loomis's theorem (1946) and Loomis's direct induction proof of the minimax theorem**
  (Theorem 4 `\label{t-loomis}`): `loomis_theorem`, `loomis_implies_minimax`,
  `minimax_implies_loomis`, `loomis_induction_minimax`, and the `2 × 3` game example
  `loomis_two_by_three_example`.

## Main declarations

- `Papers.arxiv_2205_11196.linear_alternative`, `Papers.arxiv_2205_11196.rowspace`,
  `Papers.arxiv_2205_11196.nullspace`,
  `Papers.arxiv_2205_11196.mem_rowspace_iff_forall_nullspace`.
- `Papers.arxiv_2205_11196.StiemkeAlt`, `Papers.arxiv_2205_11196.stiemke_theorem`.
- `Papers.arxiv_2205_11196.GordanAlt`, `Papers.arxiv_2205_11196.stiemke_implies_gordan`,
  `Papers.arxiv_2205_11196.gordan_theorem`.
- `Papers.arxiv_2205_11196.loomis_theorem`, `Papers.arxiv_2205_11196.loomis_implies_minimax`,
  `Papers.arxiv_2205_11196.minimax_implies_loomis`,
  `Papers.arxiv_2205_11196.loomis_induction_minimax`,
  `Papers.arxiv_2205_11196.loomis_two_by_three_example`.

## Source correspondence

- `9bsum.tex` (`\label{s-sti}`, Lemma `\ref{l-alt}`, equations
  `(\ref{linalt})`, `(\ref{space})`, `(\ref{RS})`, `(\ref{RSt})`, `(\ref{stiemke})`,
  Theorem `\ref{t-stiemke}`, Proposition `\ref{p-stigo}`, Theorem `\ref{t-loomis}`, equations
  `(\ref{weak})`, `(\ref{shrink})`, `(\ref{eps})`, `(\ref{Ak})`, and the `2 × 3` matrix game
  example).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_11196

/-! ### Linear equation alternative, row space, and null space -/

section LinearAlternative

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K]

/-- **Lemma 1 (Linear equation alternative)** (`\label{l-alt}`, `(\ref{linalt})`): over any field
`K`, `A *ᵥ x = b` has no solution `x : n → K` if and only if there exists `y : m → K` with
`y ᵥ* A = 0` and `y ⬝ᵥ b ≠ 0`. -/
theorem linear_alternative (A : Matrix m n K) (b : m → K) :
    (¬ ∃ x : n → K, A *ᵥ x = b) ↔ ∃ y : m → K, y ᵥ* A = 0 ∧ y ⬝ᵥ b ≠ 0 := by
  refine ⟨fun hno ↦ ?_, fun ⟨y, hyA, hyb⟩ ⟨x, hx⟩ ↦ hyb ?_⟩
  · obtain ⟨y, hyA, hyb⟩ := (Matrix.not_exists_mulVec_eq_iff A b).mp hno
    exact ⟨y, hyA, by rw [hyb]; exact neg_ne_zero.mpr one_ne_zero⟩
  · rw [← hx, Matrix.dotProduct_mulVec, hyA, zero_dotProduct]

end LinearAlternative

section RowspaceNullspace

variable {m n K : Type*}

/-- Row space `RS(A) = {y ᵥ* A | y : m → K}` (`(\ref{space})`). -/
@[expose] def rowspace [Fintype m] [Semiring K] (A : Matrix m n K) : Set (n → K) :=
  {c : n → K | ∃ y : m → K, y ᵥ* A = c}

lemma rowspace_def [Fintype m] [Semiring K] (A : Matrix m n K) :
    rowspace A = {c : n → K | ∃ y : m → K, y ᵥ* A = c} := rfl

@[simp, grind =] lemma mem_rowspace_iff [Fintype m] [Semiring K]
    {A : Matrix m n K} {c : n → K} :
    c ∈ rowspace A ↔ ∃ y : m → K, y ᵥ* A = c := .rfl

/-- Null space `NS(A) = {x : n → K | A *ᵥ x = 0}` (`(\ref{space})`). -/
@[expose] def nullspace [Fintype n] [Semiring K] (A : Matrix m n K) : Set (n → K) :=
  {x : n → K | A *ᵥ x = 0}

lemma nullspace_def [Fintype n] [Semiring K] (A : Matrix m n K) :
    nullspace A = {x : n → K | A *ᵥ x = 0} := rfl

@[simp, grind =] lemma mem_nullspace_iff [Fintype n] [Semiring K]
    {A : Matrix m n K} {x : n → K} :
    x ∈ nullspace A ↔ A *ᵥ x = 0 := .rfl

/-- Orthogonal complement characterization (`(\ref{RS})`, `(\ref{RSt})`): `c ∈ rowspace A` if and
only if `c ⬝ᵥ x = 0` for every `x ∈ nullspace A`. -/
theorem mem_rowspace_iff_forall_nullspace [Fintype m] [Fintype n] [Field K]
    (A : Matrix m n K) (c : n → K) :
    c ∈ rowspace A ↔ ∀ x ∈ nullspace A, c ⬝ᵥ x = 0 := by
  have htr : (∃ y : m → K, y ᵥ* A = c) ↔ ∃ y : m → K, Aᵀ *ᵥ y = c := by
    simp only [Matrix.mulVec_transpose]
  rw [mem_rowspace_iff, htr, ← not_iff_not, linear_alternative Aᵀ c]
  simp only [mem_nullspace_iff, Matrix.vecMul_transpose, not_forall, dotProduct_comm]
  exact ⟨fun ⟨x, hxA, hxc⟩ ↦ ⟨x, hxA, hxc⟩, fun ⟨x, hxA, hxc⟩ ↦ ⟨x, hxA, hxc⟩⟩

end RowspaceNullspace

/-! ### Theorem 3: Stiemke's theorem (1915) -/

section Stiemke

/-- Stiemke's theorem of the alternative (`(\ref{stiemke})`) for a real matrix `A : Matrix m n ℝ`:
there is no `y : m → ℝ` with `0 ≤ y ᵥ* A` and `y ᵥ* A ≠ 0` if and only if there exists `x : n → ℝ`
with `A *ᵥ x = 0` and `∀ j, 0 < x j`. -/
@[expose] def StiemkeAlt {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : Prop :=
  (¬ ∃ y : m → ℝ, 0 ≤ y ᵥ* A ∧ y ᵥ* A ≠ 0) ↔ ∃ x : n → ℝ, A *ᵥ x = 0 ∧ ∀ j, 0 < x j

lemma stiemkeAlt_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    StiemkeAlt A =
      ((¬ ∃ y : m → ℝ, 0 ≤ y ᵥ* A ∧ y ᵥ* A ≠ 0) ↔ ∃ x : n → ℝ, A *ᵥ x = 0 ∧ ∀ j, 0 < x j) := rfl

@[simp, grind =] lemma stiemkeAlt_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    StiemkeAlt A ↔
      ((¬ ∃ y : m → ℝ, 0 ≤ y ᵥ* A ∧ y ᵥ* A ≠ 0) ↔ ∃ x : n → ℝ, A *ᵥ x = 0 ∧ ∀ j, 0 < x j) := .rfl

private lemma stiemke_backward {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (hx : ∃ x : n → ℝ, A *ᵥ x = 0 ∧ ∀ j, 0 < x j) :
    ¬ ∃ y : m → ℝ, 0 ≤ y ᵥ* A ∧ y ᵥ* A ≠ 0 := by
  rintro ⟨y, hy0, hyne⟩
  obtain ⟨x, hxA, hxpos⟩ := hx
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hyne
  have hpos : 0 < (y ᵥ* A) ⬝ᵥ x := by
    rw [dotProduct]
    exact Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (hy0 j) (hxpos j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos ((hy0 j₀).lt_of_ne' hj₀) (hxpos j₀)⟩
  have hzero : (y ᵥ* A) ⬝ᵥ x = 0 := by
    rw [← Matrix.dotProduct_mulVec, hxA, dotProduct_zero]
  linarith

private lemma stiemke_forward_fin :
    ∀ (k : ℕ) {m : Type*} [Fintype m] (A : Matrix m (Fin k) ℝ),
      (∀ c ∈ rowspace A, 0 ≤ c → c = 0) →
      ∃ x : Fin k → ℝ, A *ᵥ x = 0 ∧ ∀ j, 0 < x j
  | 0, _, _, _, _ =>
    ⟨Fin.elim0, funext fun i ↦ by simp [Matrix.mulVec, dotProduct], fun j ↦ j.elim0⟩
  | 1, m, _, A, hRS => by
    classical
    have hA0 : A = 0 := by
      ext i j
      fin_cases j
      rcases lt_trichotomy (A i 0) 0 with hlt | heq | hgt
      · have hc : ((-Pi.single i (1 : ℝ)) ᵥ* A) = 0 :=
          hRS _ ⟨-Pi.single i 1, rfl⟩ fun k ↦ by
            fin_cases k
            simp [Matrix.vecMul, dotProduct, Pi.single_apply]
            linarith
        have h0 := congrFun hc 0
        simp [Matrix.vecMul, dotProduct, Pi.single_apply] at h0
        linarith
      · exact heq
      · have hc : ((Pi.single i (1 : ℝ)) ᵥ* A) = 0 :=
          hRS _ ⟨Pi.single i 1, rfl⟩ fun k ↦ by
            fin_cases k
            simp [Matrix.vecMul, dotProduct, Pi.single_apply]
            linarith
        have h0 := congrFun hc 0
        simp [Matrix.vecMul, dotProduct, Pi.single_apply] at h0
        linarith
    exact ⟨fun _ ↦ 1, by simp [hA0], fun _ ↦ zero_lt_one⟩
  | d + 2, m, _, A, hRS => by
    classical
    by_cases hcase1 : ∃ a : Fin (d + 1) → ℝ, 0 ≤ a ∧ a ≠ 0 ∧ Fin.cons 1 (-a) ∈ rowspace A
    · obtain ⟨a, ha0, hane, y₁, hy₁⟩ := hcase1
      let y' : m → m → ℝ := fun i ↦ Pi.single i 1 - A i 0 • y₁
      let A' : Matrix m (Fin (d + 1)) ℝ := Matrix.of fun i j ↦ (y' i ᵥ* A) j.succ
      have hy'_row : ∀ i : m, y' i ᵥ* A = (Fin.cons 0 (fun j ↦ A' i j) : Fin (d + 2) → ℝ) := by
        intro i
        ext k
        refine Fin.cases ?_ (fun j ↦ rfl) k
        have h0 : (y₁ ᵥ* A) 0 = 1 := by simpa using congrFun hy₁ 0
        have h1 : (y' i ᵥ* A) 0 = ((Pi.single i (1 : ℝ)) ᵥ* A) 0 - A i 0 * (y₁ ᵥ* A) 0 := by
          simp [y', Matrix.sub_vecMul, Matrix.smul_vecMul]
        have h2 : ((Pi.single i (1 : ℝ)) ᵥ* A) 0 = A i 0 := by
          simp [Matrix.vecMul, dotProduct, Pi.single_apply]
        rw [h1, h2, h0, mul_one, sub_self]
        rfl
      have hRS' : ∀ c ∈ rowspace A', 0 ≤ c → c = 0 := by
        rintro c ⟨w, rfl⟩ hc0
        let yw : m → ℝ := ∑ i : m, w i • y' i
        have hyw : yw ᵥ* A = (Fin.cons 0 (w ᵥ* A') : Fin (d + 2) → ℝ) := by
          have hsum : yw ᵥ* A = ∑ i : m, w i • (y' i ᵥ* A) := by
            ext k
            simp only [yw, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.mul_sum, mul_assoc]
          rw [hsum]
          ext k
          refine Fin.cases ?_ (fun j ↦ ?_) k
          · simp [hy'_row]
          · simp [hy'_row, Matrix.vecMul, dotProduct]
        have hzero : (Fin.cons 0 (w ᵥ* A') : Fin (d + 2) → ℝ) = 0 := by
          refine hRS _ ⟨yw, hyw⟩ fun k ↦ ?_
          refine Fin.cases le_rfl (fun j ↦ hc0 j) k
        ext j
        exact congrFun hzero j.succ
      obtain ⟨z, hA'z, hzpos⟩ := stiemke_forward_fin (d + 1) A' hRS'
      let x₁ : ℝ := a ⬝ᵥ z
      have hx₁_pos : 0 < x₁ := by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hane
        change 0 < ∑ j, a j * z j
        exact Finset.sum_pos'
          (fun j _ ↦ mul_nonneg (ha0 j) (hzpos j).le)
          ⟨j₀, Finset.mem_univ j₀, mul_pos ((ha0 j₀).lt_of_ne' hj₀) (hzpos j₀)⟩
      let x : Fin (d + 2) → ℝ := Fin.cons x₁ z
      refine ⟨x, funext fun i ↦ ?_, fun k ↦ Fin.cases hx₁_pos hzpos k⟩
      have hi_decomp : (fun k : Fin (d + 2) ↦ A i k) =
          (Fin.cons 0 (fun j ↦ A' i j) : Fin (d + 2) → ℝ) + A i 0 • Fin.cons 1 (-a) := by
        have h1 : (Pi.single i (1 : ℝ)) ᵥ* A = y' i ᵥ* A + A i 0 • (y₁ ᵥ* A) := by
          ext k
          simp [y', Matrix.sub_vecMul, Matrix.smul_vecMul]
        rw [hy'_row i, hy₁] at h1
        ext k
        have hsingle : ((Pi.single i (1 : ℝ)) ᵥ* A) k = A i k := by
          simp [Matrix.vecMul, dotProduct, Pi.single_apply]
        rw [← hsingle]
        exact congrFun h1 k
      have hdot : (fun k : Fin (d + 2) ↦ A i k) ⬝ᵥ x = 0 := by
        rw [hi_decomp, add_dotProduct, smul_dotProduct]
        have hdot1 : (Fin.cons 0 (fun j ↦ A' i j) : Fin (d + 2) → ℝ) ⬝ᵥ x = 0 := by
          simpa [x, dotProduct, Fin.sum_univ_succ, Matrix.mulVec] using congrFun hA'z i
        have hdot2 : (Fin.cons 1 (-a) : Fin (d + 2) → ℝ) ⬝ᵥ x = 0 := by
          simp [x, x₁, dotProduct, Fin.sum_univ_succ]
        rw [hdot1, hdot2, smul_zero, add_zero]
      exact hdot
    · let Atail : Matrix m (Fin (d + 1)) ℝ := Matrix.of fun i j ↦ A i j.succ
      have hRStail : ∀ c ∈ rowspace Atail, 0 ≤ c → c = 0 := by
        rintro c ⟨y, hy⟩ hc0
        by_contra hcne
        let c₁ : ℝ := (y ᵥ* A) 0
        have hyA : y ᵥ* A = (Fin.cons c₁ (y ᵥ* Atail) : Fin (d + 2) → ℝ) := by
          ext k
          refine Fin.cases rfl (fun j ↦ ?_) k
          simp [Atail, Matrix.vecMul, dotProduct]
        rw [hy] at hyA
        rcases lt_or_ge c₁ 0 with hc₁_lt | hc₁_ge
        · apply hcase1
          let a : Fin (d + 1) → ℝ := (-c₁)⁻¹ • c
          have hpos_inv : 0 < (-c₁)⁻¹ := inv_pos.mpr (neg_pos.mpr hc₁_lt)
          refine ⟨a, fun j ↦ mul_nonneg hpos_inv.le (hc0 j),
            smul_ne_zero hpos_inv.ne' hcne, ⟨c₁⁻¹ • y, ?_⟩⟩
          rw [Matrix.smul_vecMul, hyA]
          ext k
          refine Fin.cases ?_ (fun j ↦ ?_) k
          · simp [hc₁_lt.ne]
          · simp [a, Pi.smul_apply, smul_eq_mul, inv_neg]
        · have hzero : (Fin.cons c₁ c : Fin (d + 2) → ℝ) = 0 := by
            refine hRS _ ⟨y, hyA⟩ fun k ↦ ?_
            refine Fin.cases hc₁_ge (fun j ↦ hc0 j) k
          exact hcne (funext fun j ↦ congrFun hzero j.succ)
      obtain ⟨z, hAtail_z, hzpos⟩ := stiemke_forward_fin (d + 1) Atail hRStail
      have h0z_null : Fin.cons 0 z ∈ nullspace A := by
        rw [mem_nullspace_iff]
        ext i
        simpa [Atail, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hAtail_z i
      have hex_pos0 : ∃ x' ∈ nullspace A, 0 < x' 0 := by
        by_contra hno
        push Not at hno
        have hsingle : Pi.single (0 : Fin (d + 2)) (1 : ℝ) ∈ rowspace A := by
          rw [mem_rowspace_iff_forall_nullspace]
          intro x' hx'
          have hle1 : x' 0 ≤ 0 := hno x' hx'
          have hneg_null : -x' ∈ nullspace A := by
            rw [mem_nullspace_iff, Matrix.mulVec_neg, mem_nullspace_iff.mp hx', neg_zero]
          have hle2 : -x' 0 ≤ 0 := hno (-x') hneg_null
          have hx'0 : x' 0 = 0 := by linarith
          simp [dotProduct, Pi.single_apply, hx'0]
        have hzero : Pi.single (0 : Fin (d + 2)) (1 : ℝ) = 0 :=
          hRS _ hsingle fun k ↦ by
            refine Fin.cases zero_le_one (fun j ↦ by simp) k
        simpa using congrFun hzero 0
      obtain ⟨x', hx'null, hx'0⟩ := hex_pos0
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (d + 1) ↦ |x' j.succ|)
      let zmin : ℝ := Finset.univ.inf' Finset.univ_nonempty z
      have hzmin_pos : 0 < zmin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hzpos j
      have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans
        (Finset.le_sup' (fun j : Fin (d + 1) ↦ |x' j.succ|) (Finset.mem_univ 0))
      let ε : ℝ := zmin / (M + 1)
      have hε_pos : 0 < ε := div_pos hzmin_pos (by linarith)
      refine ⟨ε • x' + Fin.cons 0 z, ?_, ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, mem_nullspace_iff.mp hx'null,
          mem_nullspace_iff.mp h0z_null, smul_zero, add_zero]
      · intro k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, add_zero]
          exact mul_pos hε_pos hx'0
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
          have h1 : ε * |x' j.succ| < zmin := by
            have hleM : |x' j.succ| ≤ M :=
              Finset.le_sup' (fun j' : Fin (d + 1) ↦ |x' j'.succ|) (Finset.mem_univ j)
            calc ε * |x' j.succ| ≤ ε * M := mul_le_mul_of_nonneg_left hleM hε_pos.le
              _ = zmin * (M / (M + 1)) := by dsimp [ε]; ring
              _ < zmin * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith))
                  hzmin_pos
              _ = zmin := mul_one zmin
          have h2 : zmin ≤ z j := Finset.inf'_le z (Finset.mem_univ j)
          have h3 : -(ε * |x' j.succ|) ≤ ε * x' j.succ := by
            rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε_pos.le
          linarith

/-- **Theorem 3 (Stiemke's theorem, 1915)** (`\label{t-stiemke}`, `(\ref{stiemke})`):
`StiemkeAlt A` holds for every real matrix `A : Matrix m n ℝ`. -/
theorem stiemke_theorem {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    StiemkeAlt A := by
  refine ⟨fun hno ↦ ?_, stiemke_backward A⟩
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' : Matrix m (Fin (Fintype.card n)) ℝ := Matrix.of fun i k ↦ A i (e.symm k)
  have hRS' : ∀ c ∈ rowspace A', 0 ≤ c → c = 0 := by
    rintro c ⟨y, rfl⟩ hc0
    have hyA : y ᵥ* A = 0 := by
      by_contra hyne
      apply hno
      refine ⟨y, fun j ↦ ?_, hyne⟩
      have hj := hc0 (e j)
      simpa [A', Matrix.vecMul, dotProduct] using hj
    ext k
    have hk := congrFun hyA (e.symm k)
    simpa [A', Matrix.vecMul, dotProduct] using hk
  obtain ⟨x', hA'x', hx'pos⟩ := stiemke_forward_fin (Fintype.card n) A' hRS'
  refine ⟨fun j ↦ x' (e j), funext fun i ↦ ?_, fun j ↦ hx'pos (e j)⟩
  have hi := congrFun hA'x' i
  have hsum : (∑ k : Fin (Fintype.card n), A i (e.symm k) * x' k) =
      ∑ j : n, A i j * x' (e j) := by
    simpa [Equiv.apply_symm_apply] using Equiv.sum_comp e.symm (fun j ↦ A i j * x' (e j))
  simpa [A', Matrix.mulVec, dotProduct, hsum] using hi

end Stiemke

/-! ### Proposition 5: Gordan's theorem from Stiemke's theorem -/

section GordanFromStiemke

/-- **Proposition 5**: Stiemke's theorem implies Gordan's theorem by taking a
spanning matrix `B` of `nullspace A` and applying `StiemkeAlt Bᵀ` (`(\ref{cNS})`, `(\ref{cRS})`).
-/
theorem stiemke_implies_gordan {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (hStiemke : ∀ {p : Type} [Fintype p] (M : Matrix p n ℝ), StiemkeAlt M) :
    GordanAlt A := by
  classical
  let K : Submodule ℝ (n → ℝ) := LinearMap.ker A.mulVecLin
  let r : ℕ := Module.finrank ℝ K
  let b : Module.Basis (Fin r) ℝ K := Module.finBasis ℝ K
  let B : Matrix n (Fin r) ℝ := Matrix.of fun j i ↦ (b i : n → ℝ) j
  have hcNS : ∀ v : n → ℝ, v ∈ nullspace A ↔ v ∈ rowspace Bᵀ := by
    intro v
    rw [mem_nullspace_iff, mem_rowspace_iff]
    refine ⟨fun hv ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hvK : v ∈ K := LinearMap.mem_ker.mpr hv
      refine ⟨b.repr ⟨v, hvK⟩, funext fun j ↦ ?_⟩
      have hrepr : (∑ i : Fin r, b.repr ⟨v, hvK⟩ i • (b i : n → ℝ)) j = v j := by
        have h0 := congrArg Subtype.val (b.sum_repr ⟨v, hvK⟩)
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrFun h0 j
      simpa [B, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hrepr
    · have hv_eq : v = ∑ i : Fin r, w i • (b i : n → ℝ) := by
        ext j
        have hj := congrFun hw j
        simpa [B, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using hj.symm
      rw [hv_eq]
      have hmem : (∑ i : Fin r, w i • (b i : n → ℝ)) ∈ K :=
        Submodule.sum_mem K fun i _ ↦ K.smul_mem (w i) (b i).2
      exact LinearMap.mem_ker.mp hmem
  have hcRS : ∀ c : n → ℝ, c ∈ rowspace A ↔ c ∈ nullspace Bᵀ := by
    intro c
    rw [mem_rowspace_iff_forall_nullspace, mem_nullspace_iff]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h x hx ↦ ?_⟩
    · have h0 := h (b i : n → ℝ) (LinearMap.mem_ker.mp (b i).2)
      simpa [B, Matrix.mulVec, dotProduct, mul_comm] using h0
    · have hxK : x ∈ K := LinearMap.mem_ker.mpr hx
      have hx_eq : x = ∑ i : Fin r, b.repr ⟨x, hxK⟩ i • (b i : n → ℝ) := by
        have h0 := congrArg Subtype.val (b.sum_repr ⟨x, hxK⟩).symm
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using h0
      rw [hx_eq, dotProduct_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]
      have hi := congrFun h i
      have hdot : c ⬝ᵥ (b i : n → ℝ) = 0 := by
        simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hi
      rw [hdot, mul_zero]
  have hst := hStiemke Bᵀ
  rw [stiemkeAlt_iff] at hst
  rw [gordanAlt_def]
  have hLHS : (¬ ∃ x : n → ℝ, 0 ≤ x ∧ x ≠ 0 ∧ A *ᵥ x = 0) ↔
      ¬ ∃ w : Fin r → ℝ, 0 ≤ w ᵥ* Bᵀ ∧ w ᵥ* Bᵀ ≠ 0 := by
    refine not_congr ⟨fun ⟨x, hx0, hxne, hxA⟩ ↦ ?_, fun ⟨w, hw0, hwne⟩ ↦ ?_⟩
    · obtain ⟨w, hw⟩ := (hcNS x).mp hxA
      exact ⟨w, hw ▸ hx0, hw ▸ hxne⟩
    · exact ⟨w ᵥ* Bᵀ, hw0, hwne, (hcNS (w ᵥ* Bᵀ)).mpr ⟨w, rfl⟩⟩
  have hRHS : (∃ c : n → ℝ, Bᵀ *ᵥ c = 0 ∧ ∀ j, 0 < c j) ↔ ∃ y : m → ℝ, ∀ j, 0 < (y ᵥ* A) j := by
    refine ⟨fun ⟨c, hc0, hcpos⟩ ↦ ?_, fun ⟨y, hypos⟩ ↦ ?_⟩
    · obtain ⟨y, hy⟩ := (hcRS c).mpr hc0
      exact ⟨y, fun j ↦ hy ▸ hcpos j⟩
    · exact ⟨y ᵥ* A, (hcRS (y ᵥ* A)).mp ⟨y, rfl⟩, hypos⟩
  exact hLHS.trans (hst.trans hRHS)

/-- **Gordan's theorem** (`(\ref{gordan})`) derived from `stiemke_theorem`. -/
theorem gordan_theorem {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    GordanAlt A :=
  stiemke_implies_gordan A (fun M ↦ stiemke_theorem M)

end GordanFromStiemke

/-! ### Theorem 4: Loomis's theorem (1946) and Loomis's direct induction proof -/

section LoomisTheorem

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Loomis's theorem implies von Neumann's minimax theorem** (`9bsum.tex:1045`) by taking
`B = Matrix.of fun _ _ ↦ 1`. -/
theorem loomis_implies_minimax (A : Matrix m n ℝ)
    (hLoomis : ∀ (M N : Matrix m n ℝ), (∀ i j, 0 < N i j) →
      ∃ (x : Convexity.StdSimplex ℝ n) (y : Convexity.StdSimplex ℝ m) (v : ℝ),
        (∀ i, (M *ᵥ ⇑x.weights) i ≤ v * (N *ᵥ ⇑x.weights) i) ∧
        ∀ j, v * ((⇑y.weights) ᵥ* N) j ≤ ((⇑y.weights) ᵥ* M) j) :
    ∃ v : ℝ, IsGameValue A v ∧
      ∀ {x : Convexity.StdSimplex ℝ n} {v' : ℝ} {y : Convexity.StdSimplex ℝ m} {u' : ℝ},
        IsMinMaxStrategy A x v' → IsMaxMinStrategy A y u' →
          u' = v ∧ v' = v ∧ IsSaddleStrategy A y x v := by
  let B : Matrix m n ℝ := Matrix.of fun _ _ ↦ 1
  obtain ⟨x₀, y₀, v, hx₀, hy₀⟩ := hLoomis A B fun _ _ ↦ zero_lt_one
  have hBx : ∀ i, (B *ᵥ ⇑x₀.weights) i = 1 := fun i ↦ by
    simp [B, Matrix.mulVec, dotProduct]
  have hyB : ∀ j, ((⇑y₀.weights) ᵥ* B) j = 1 := fun j ↦ by
    simp [B, Matrix.vecMul, dotProduct]
  have hx₀' : ∀ i, (A *ᵥ ⇑x₀.weights) i ≤ v := fun i ↦ by simpa [hBx i] using hx₀ i
  have hy₀' : ∀ j, v ≤ ((⇑y₀.weights) ᵥ* A) j := fun j ↦ by simpa [hyB j] using hy₀ j
  have hx₀_mm : IsMinMaxStrategy A x₀ v := by
    rw [isMinMaxStrategy_iff]
    refine ⟨hx₀', fun x' v' h' ↦ ?_⟩
    calc v = ∑ j, v * x'.weights j := by rw [← Finset.mul_sum, x'.total_of_fintype, mul_one]
      _ ≤ ∑ j, ((⇑y₀.weights) ᵥ* A) j * x'.weights j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hy₀' j) (x'.weights_nonneg j)
      _ = (⇑y₀.weights) ⬝ᵥ (A *ᵥ ⇑x'.weights) :=
          (Matrix.dotProduct_mulVec (⇑y₀.weights) A (⇑x'.weights)).symm
      _ ≤ ∑ i, y₀.weights i * v' :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h' i) (y₀.weights_nonneg i)
      _ = v' := by rw [← Finset.sum_mul, y₀.total_of_fintype, one_mul]
  have hy₀_mm : IsMaxMinStrategy A y₀ v := by
    rw [isMaxMinStrategy_iff]
    refine ⟨hy₀', fun y' u' h' ↦ ?_⟩
    calc u' = ∑ j, u' * x₀.weights j := by rw [← Finset.mul_sum, x₀.total_of_fintype, mul_one]
      _ ≤ ∑ j, ((⇑y'.weights) ᵥ* A) j * x₀.weights j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h' j) (x₀.weights_nonneg j)
      _ = (⇑y'.weights) ⬝ᵥ (A *ᵥ ⇑x₀.weights) :=
          (Matrix.dotProduct_mulVec (⇑y'.weights) A (⇑x₀.weights)).symm
      _ ≤ ∑ i, y'.weights i * v :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx₀' i) (y'.weights_nonneg i)
      _ = v := by rw [← Finset.sum_mul, y'.total_of_fintype, one_mul]
  refine ⟨v, isGameValue_iff.mpr ⟨⟨x₀, hx₀_mm⟩, ⟨y₀, hy₀_mm⟩⟩, fun {x v' y u'} hx hy ↦ ?_⟩
  have hv' : v' = v := hx.value_eq hx₀_mm
  have hu' : u' = v := hy.value_eq hy₀_mm
  exact ⟨hu', hv', isSaddleStrategy_iff_isMinMax_and_isMaxMin.mpr ⟨hv' ▸ hx, hu' ▸ hy⟩⟩

variable [Nonempty m] [Nonempty n]

/-- **Von Neumann's minimax theorem implies Loomis's theorem** (`9bsum.tex:1046-1054`) via the
Intermediate Value Theorem applied to the game value of `A - α • B`. -/
theorem minimax_implies_loomis {A B : Matrix m n ℝ} (hB : ∀ i j, 0 < B i j) :
    ∃ (x : Convexity.StdSimplex ℝ n) (y : Convexity.StdSimplex ℝ m) (v : ℝ),
      (∀ i, (A *ᵥ ⇑x.weights) i ≤ v * (B *ᵥ ⇑x.weights) i) ∧
      ∀ j, v * ((⇑y.weights) ᵥ* B) j ≤ ((⇑y.weights) ᵥ* A) j := by
  classical
  let val : ℝ → ℝ := fun α ↦ Classical.choose (minimax_theorem (A - α • B))
  have hval : ∀ α : ℝ, IsGameValue (A - α • B) (val α) := fun α ↦
    (Classical.choose_spec (minimax_theorem (A - α • B))).1
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : m × n ↦ B p.1 p.2)
  have hK_pos : 0 < K := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    obtain ⟨j₀⟩ := ‹Nonempty n›
    exact (hB i₀ j₀).trans_le
      (Finset.le_sup' (fun p : m × n ↦ B p.1 p.2) (Finset.mem_univ (i₀, j₀)))
  have hval_le : ∀ α β : ℝ, val α ≤ val β + K * |α - β| := by
    intro α β
    obtain ⟨⟨xβ, hxβ⟩, -⟩ := isGameValue_iff.mp (hval β)
    obtain ⟨-, ⟨yα, hyα⟩⟩ := isGameValue_iff.mp (hval α)
    have h1 : ∀ i : m, ((A - α • B) *ᵥ ⇑xβ.weights) i ≤ val β + K * |α - β| := fun i ↦ by
      have hdiff : ((A - α • B) *ᵥ ⇑xβ.weights) i =
          ((A - β • B) *ᵥ ⇑xβ.weights) i + ∑ j : n, (β - α) * B i j * xβ.weights j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum : ∑ j : n, (β - α) * B i j * xβ.weights j ≤ K * |α - β| := by
        calc ∑ j : n, (β - α) * B i j * xβ.weights j
            ≤ ∑ j : n, K * |α - β| * xβ.weights j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              refine mul_le_mul_of_nonneg_right ?_ (xβ.weights_nonneg j)
              have hBij : B i j ≤ K :=
                Finset.le_sup' (fun p : m × n ↦ B p.1 p.2) (Finset.mem_univ (i, j))
              have hba : β - α ≤ |α - β| := by
                rw [abs_sub_comm]; exact le_abs_self (β - α)
              calc (β - α) * B i j ≤ |α - β| * B i j :=
                    mul_le_mul_of_nonneg_right hba (hB i j).le
                _ ≤ |α - β| * K := mul_le_mul_of_nonneg_left hBij (abs_nonneg _)
                _ = K * |α - β| := mul_comm _ _
          _ = K * |α - β| * ∑ j : n, xβ.weights j := (Finset.mul_sum _ _ _).symm
          _ = K * |α - β| := by rw [xβ.total_of_fintype, mul_one]
      linarith [(isMinMaxStrategy_iff.mp hxβ).1 i]
    have h2 : val α ≤ ∑ i : m, yα.weights i * (val β + K * |α - β|) := by
      calc val α = ∑ j : n, val α * xβ.weights j := by
            rw [← Finset.mul_sum, xβ.total_of_fintype, mul_one]
        _ ≤ ∑ j : n, ((⇑yα.weights) ᵥ* (A - α • B)) j * xβ.weights j :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right ((isMaxMinStrategy_iff.mp hyα).1 j) (xβ.weights_nonneg j)
        _ = (⇑yα.weights) ⬝ᵥ ((A - α • B) *ᵥ ⇑xβ.weights) :=
            (Matrix.dotProduct_mulVec (⇑yα.weights) (A - α • B) (⇑xβ.weights)).symm
        _ ≤ ∑ i : m, yα.weights i * (val β + K * |α - β|) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h1 i) (yα.weights_nonneg i)
    rw [← Finset.sum_mul, yα.total_of_fintype, one_mul] at h2
    exact h2
  have hcont : Continuous val := by
    rw [Metric.continuous_iff]
    intro α ε hε
    refine ⟨ε / K, div_pos hε hK_pos, fun β hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hval_le β α
    have h2 := hval_le α β
    rw [abs_sub_comm] at h2
    have hKdist : K * |β - α| < ε := (lt_div_iff₀' hK_pos).mp hdist
    rw [abs_lt]
    constructor <;> linarith
  let bmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : m × n ↦ B p.1 p.2)
  have hbmin_pos : 0 < bmin := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hB p.1 p.2
  let amax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : m × n ↦ |A p.1 p.2|)
  have hamax_nonneg : 0 ≤ amax := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    obtain ⟨j₀⟩ := ‹Nonempty n›
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun p : m × n ↦ |A p.1 p.2|) (Finset.mem_univ (i₀, j₀)))
  let R : ℝ := (amax + 1) / bmin
  have hR_pos : 0 < R := div_pos (by linarith) hbmin_pos
  have hval_R : val R ≤ -1 := by
    obtain ⟨-, ⟨yR, hyR⟩⟩ := isGameValue_iff.mp (hval R)
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have hj₀ : val R ≤ ((⇑yR.weights) ᵥ* (A - R • B)) j₀ := (isMaxMinStrategy_iff.mp hyR).1 j₀
    have hsum : ((⇑yR.weights) ᵥ* (A - R • B)) j₀ ≤ -1 := by
      calc ((⇑yR.weights) ᵥ* (A - R • B)) j₀
          = ∑ i : m, yR.weights i * (A i j₀ - R * B i j₀) := rfl
        _ ≤ ∑ i : m, yR.weights i * (-1) := by
            refine Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left ?_ (yR.weights_nonneg i)
            have hAij : A i j₀ ≤ amax := (le_abs_self _).trans
              (Finset.le_sup' (fun p : m × n ↦ |A p.1 p.2|) (Finset.mem_univ (i, j₀)))
            have hBij : bmin ≤ B i j₀ := Finset.inf'_le _ (Finset.mem_univ (i, j₀))
            have hRb : R * bmin = amax + 1 := div_mul_cancel₀ _ hbmin_pos.ne'
            have hRB : R * bmin ≤ R * B i j₀ := mul_le_mul_of_nonneg_left hBij hR_pos.le
            linarith
        _ = -1 := by rw [← Finset.sum_mul, yR.total_of_fintype, one_mul]
    exact hj₀.trans hsum
  have hval_negR : 1 ≤ val (-R) := by
    obtain ⟨⟨xR, hxR⟩, -⟩ := isGameValue_iff.mp (hval (-R))
    obtain ⟨i₀⟩ := ‹Nonempty m›
    have hi₀ : ((A - (-R) • B) *ᵥ ⇑xR.weights) i₀ ≤ val (-R) := (isMinMaxStrategy_iff.mp hxR).1 i₀
    have hsum : 1 ≤ ((A - (-R) • B) *ᵥ ⇑xR.weights) i₀ := by
      calc (1 : ℝ) = ∑ j : n, 1 * xR.weights j := by
            simp [xR.total_of_fintype]
        _ ≤ ∑ j : n, (A i₀ j - (-R) * B i₀ j) * xR.weights j := by
            refine Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right ?_ (xR.weights_nonneg j)
            have hAij : -amax ≤ A i₀ j := neg_le.mp ((neg_le_abs _).trans
              (Finset.le_sup' (fun p : m × n ↦ |A p.1 p.2|) (Finset.mem_univ (i₀, j))))
            have hBij : bmin ≤ B i₀ j := Finset.inf'_le _ (Finset.mem_univ (i₀, j))
            have hRb : R * bmin = amax + 1 := div_mul_cancel₀ _ hbmin_pos.ne'
            have hRB : R * bmin ≤ R * B i₀ j := mul_le_mul_of_nonneg_left hBij hR_pos.le
            linarith
        _ = ((A - (-R) • B) *ᵥ ⇑xR.weights) i₀ := rfl
    exact hsum.trans hi₀
  have h0mem : (0 : ℝ) ∈ Set.Icc (val R) (val (-R)) := ⟨by linarith, by linarith⟩
  obtain ⟨v, _, hv0⟩ :=
    intermediate_value_Icc' (by linarith : -R ≤ R) hcont.continuousOn h0mem
  have hval0 : IsGameValue (A - v • B) 0 := by
    rw [← hv0]
    exact hval v
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := isGameValue_iff.mp hval0
  refine ⟨x, y, v, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := (isMinMaxStrategy_iff.mp hx).1 i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_nonpos] at hi
    exact hi
  · have hj := (isMaxMinStrategy_iff.mp hy).1 j
    simp only [Matrix.vecMul_sub, Matrix.vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_nonneg] at hj
    exact hj

/-- **Theorem 4 (Loomis's theorem, 1946)**: for matrices `A, B : Matrix m n ℝ`
with `B > 0`, there exist mixed strategies `x`, `y` and `v : ℝ` with `A *ᵥ x ≤ v • (B *ᵥ x)` and
`v • (y ᵥ* B) ≤ y ᵥ* A`. -/
theorem loomis_theorem {A B : Matrix m n ℝ} (hB : ∀ i j, 0 < B i j) :
    ∃ (x : Convexity.StdSimplex ℝ n) (y : Convexity.StdSimplex ℝ m) (v : ℝ),
      (∀ i, (A *ᵥ ⇑x.weights) i ≤ v * (B *ᵥ ⇑x.weights) i) ∧
      ∀ j, v * ((⇑y.weights) ᵥ* B) j ≤ ((⇑y.weights) ᵥ* A) j :=
  minimax_implies_loomis hB

end LoomisTheorem

/-! ### Loomis's direct induction proof of the minimax theorem and `2 × 3` game example -/

section LoomisInduction

private lemma isMinMaxStrategy_neg_transpose_iff {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {y : Convexity.StdSimplex ℝ m} {u : ℝ} :
    IsMinMaxStrategy (-Aᵀ) y (-u) ↔ IsMaxMinStrategy A y u := by
  have hvec : ∀ (w : Convexity.StdSimplex ℝ m) (j : n),
      ((-Aᵀ) *ᵥ ⇑w.weights) j = -((⇑w.weights) ᵥ* A) j := fun w j ↦ by
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [isMinMaxStrategy_iff, isMaxMinStrategy_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ ?_, fun y' u' h' ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ ?_, fun y' v' h' ↦ ?_⟩⟩
  · have := h1 j; rw [hvec] at this; linarith
  · have := h2 y' (-u') fun j ↦ by rw [hvec]; linarith [h' j]
    linarith
  · rw [hvec]; linarith [h1 j]
  · have := h2 y' (-v') fun j ↦ by have := h' j; rw [hvec] at this; linarith
    linarith

private lemma isMaxMinStrategy_neg_transpose_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {x : Convexity.StdSimplex ℝ n} {v : ℝ} :
    IsMaxMinStrategy (-Aᵀ) x (-v) ↔ IsMinMaxStrategy A x v := by
  have hvec : ∀ (w : Convexity.StdSimplex ℝ n) (i : m),
      ((⇑w.weights) ᵥ* (-Aᵀ)) i = -(A *ᵥ ⇑w.weights) i := fun w i ↦ by
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [isMaxMinStrategy_iff, isMinMaxStrategy_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun x' v' h' ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun x' u' h' ↦ ?_⟩⟩
  · have := h1 i; rw [hvec] at this; linarith
  · have := h2 x' (-v') fun i ↦ by rw [hvec]; linarith [h' i]
    linarith
  · rw [hvec]; linarith [h1 i]
  · have := h2 x' (-u') fun i ↦ by have := h' i; rw [hvec] at this; linarith
    linarith

universe u₁ u₂

private lemma loomis_row_deletion_step {m : Type u₁} {n : Type u₂}
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (A : Matrix m n ℝ) {x : Convexity.StdSimplex ℝ n} {v : ℝ}
    {y : Convexity.StdSimplex ℝ m} {u : ℝ}
    (hx : IsMinMaxStrategy A x v) (hy : IsMaxMinStrategy A y u)
    {k : m} (hk : (A *ᵥ ⇑x.weights) k < v)
    (ih : ∀ {m' : Type u₁} {n' : Type u₂} [Fintype m'] [Fintype n'] [Nonempty m'] [Nonempty n']
      (B : Matrix m' n' ℝ) {x' : Convexity.StdSimplex ℝ n'} {v' : ℝ}
      {y' : Convexity.StdSimplex ℝ m'} {u' : ℝ},
      Fintype.card m' + Fintype.card n' < Fintype.card m + Fintype.card n →
      IsMinMaxStrategy B x' v' → IsMaxMinStrategy B y' u' → u' = v') :
    u = v := by
  classical
  let instF : Fintype {i : m // i ≠ k} := Subtype.fintype _
  have hx' := isMinMaxStrategy_iff.mp hx
  have hy' := isMaxMinStrategy_iff.mp hy
  have hne_m' : Nonempty {i : m // i ≠ k} := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hall_le : ∀ i : m, (A *ᵥ ⇑x.weights) i ≤ (A *ᵥ ⇑x.weights) k := fun i ↦ by
      by_cases hik : i = k
      · rw [hik]
      · exact False.elim (hempty.false ⟨i, hik⟩)
    linarith [hx'.2 x ((A *ᵥ ⇑x.weights) k) hall_le]
  let m' := {i : m // i ≠ k}
  let A' : Matrix m' n ℝ := Matrix.of fun i j ↦ A i.1 j
  obtain ⟨xbar, vbar, hxbar⟩ := exists_isMinMaxStrategy A'
  obtain ⟨ybar, ubar, hybar⟩ := exists_isMaxMinStrategy A'
  have hxbar' := isMinMaxStrategy_iff.mp hxbar
  have hybar' := isMaxMinStrategy_iff.mp hybar
  have hcard_lt : Fintype.card m' + Fintype.card n < Fintype.card m + Fintype.card n := by
    have hlt : Fintype.card m' < Fintype.card m :=
      Fintype.card_subtype_lt (p := fun i : m ↦ i ≠ k) (x := k) (by simp)
    omega
  have hubar_eq : ubar = vbar := ih A' hcard_lt hxbar hybar
  have hvbar_le_v : vbar ≤ v := hxbar'.2 x v fun i ↦ hx'.1 i.1
  let y_lift : Convexity.StdSimplex ℝ m :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i : m ↦ if hi : i = k then 0 else ybar.weights ⟨i, hi⟩),
      fun i ↦ by
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        split_ifs with hi
        · exact le_rfl
        · exact ybar.weights_nonneg ⟨i, hi⟩,
      by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        have hsum : (∑ i : m, if hi : i = k then (0 : ℝ) else ybar.weights ⟨i, hi⟩) =
            ∑ i : m', ybar.weights i := by
          let f : m → ℝ := fun i ↦ if hi : i = k then 0 else ybar.weights ⟨i, hi⟩
          have hsub := @Finset.sum_subtype _ _ _ (fun i : m ↦ i ≠ k) instF
            (Finset.univ.filter fun i : m ↦ i ≠ k) (fun i ↦ by simp) f
          rw [Finset.sum_filter] at hsub
          have h1 : (∑ i : m, f i) =
              ∑ i : m, if i ≠ k then f i else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hik : i = k <;> simp [f, hik]
          have h2 : (∑ i : {i : m // i ≠ k}, f i.1) = ∑ i : m', ybar.weights i :=
            Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]
          exact h1.trans (hsub.trans h2)
        rw [hsum, ybar.total_of_fintype]⟩
  have hvbar_le_u : vbar ≤ u := by
    refine hy'.2 y_lift vbar fun j ↦ ?_
    have hcol : ((⇑y_lift.weights) ᵥ* A) j = ((⇑ybar.weights) ᵥ* A') j := by
      simp only [y_lift, A', Matrix.vecMul, dotProduct, Matrix.of_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply]
      let g : m → ℝ := fun i ↦ (if hi : i = k then 0 else ybar.weights ⟨i, hi⟩) * A i j
      have hsub := @Finset.sum_subtype _ _ _ (fun i : m ↦ i ≠ k) instF
        (Finset.univ.filter fun i : m ↦ i ≠ k) (fun i ↦ by simp) g
      rw [Finset.sum_filter] at hsub
      have h1 : (∑ i : m, g i) =
          ∑ i : m, if i ≠ k then g i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k <;> simp [g, hik]
      have h2 : (∑ i : {i : m // i ≠ k}, g i.1) =
          ∑ i : m', ybar.weights i * A i.1 j :=
        Finset.sum_congr rfl fun i _ ↦ by simp [g, i.2]
      exact h1.trans (hsub.trans h2)
    rw [hcol, ← hubar_eq]
    exact hybar'.1 j
  have hvbar_eq_v : vbar = v := by
    by_contra hne
    have hvbar_lt : vbar < v := hvbar_le_v.lt_of_ne hne
    let δ : ℝ := v - (A *ᵥ ⇑x.weights) k
    have hδ_pos : 0 < δ := sub_pos.mpr hk
    let M : ℝ := |(A *ᵥ ⇑xbar.weights) k - (A *ᵥ ⇑x.weights) k|
    have hM_nonneg : 0 ≤ M := abs_nonneg _
    let ε : ℝ := min 1 (δ / (M + 1))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos (by linarith))
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    let xε : Convexity.StdSimplex ℝ n :=
      ⟨Finsupp.equivFunOnFinite.symm (fun j : n ↦ (1 - ε) * x.weights j + ε * xbar.weights j),
        fun j ↦ by
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε_le_one) (x.weights_nonneg j))
            (mul_nonneg hε_pos.le (xbar.weights_nonneg j)),
        by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_add_distrib,
            ← Finset.mul_sum, x.total_of_fintype, xbar.total_of_fintype]
          ring⟩
    have hAxε : ∀ i : m, (A *ᵥ ⇑xε.weights) i =
        (1 - ε) * (A *ᵥ ⇑x.weights) i + ε * (A *ᵥ ⇑xbar.weights) i := fun i ↦ by
      simp only [xε, Matrix.mulVec, dotProduct, Finsupp.equivFunOnFinite_symm_apply_apply,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hstrict : ∀ i : m, (A *ᵥ ⇑xε.weights) i < v := fun i ↦ by
      rw [hAxε i]
      by_cases hik : i = k
      · subst hik
        have h1 : ε * |(A *ᵥ ⇑xbar.weights) i - (A *ᵥ ⇑x.weights) i| < δ := by
          have hε_le : ε ≤ δ / (M + 1) := min_le_right _ _
          have hM_nonneg : 0 ≤ M := abs_nonneg _
          calc ε * M ≤ (δ / (M + 1)) * M := mul_le_mul_of_nonneg_right hε_le hM_nonneg
            _ = δ * (M / (M + 1)) := by ring
            _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith))
                hδ_pos
            _ = δ := mul_one δ
        have h2 : ε * ((A *ᵥ ⇑xbar.weights) i - (A *ᵥ ⇑x.weights) i) ≤
            ε * |(A *ᵥ ⇑xbar.weights) i - (A *ᵥ ⇑x.weights) i| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
        dsimp only [δ] at h1
        linarith
      · have hxi : (A *ᵥ ⇑x.weights) i ≤ v := hx'.1 i
        have hxbari : (A *ᵥ ⇑xbar.weights) i ≤ vbar := hxbar'.1 ⟨i, hik⟩
        have hsub_nonneg : 0 ≤ 1 - ε := sub_nonneg.mpr hε_le_one
        nlinarith
    let v' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ (A *ᵥ ⇑xε.weights) i)
    have hv'_lt : v' < v := (Finset.sup'_lt_iff _).mpr fun i _ ↦ hstrict i
    have hv_le' : v ≤ v' := hx'.2 xε v' fun i ↦ Finset.le_sup' _ (Finset.mem_univ i)
    linarith
  exact le_antisymm (maxMin_le_minMax hx hy) (hvbar_eq_v ▸ hvbar_le_u)

private lemma loomis_induction_minimax_aux :
    ∀ (s : ℕ) {m n : Type} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
      (A : Matrix m n ℝ) {x : Convexity.StdSimplex ℝ n} {v : ℝ}
      {y : Convexity.StdSimplex ℝ m} {u : ℝ},
      Fintype.card m + Fintype.card n = s →
      IsMinMaxStrategy A x v → IsMaxMinStrategy A y u → u = v := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n _ _ _ _ A x v y u hs hx hy
    have hx' := isMinMaxStrategy_iff.mp hx
    have hy' := isMaxMinStrategy_iff.mp hy
    by_cases hrow : ∀ i : m, (A *ᵥ ⇑x.weights) i = v
    · by_cases hcol : ∀ j : n, ((⇑y.weights) ᵥ* A) j = u
      · calc u = ∑ j : n, u * x.weights j := by rw [← Finset.mul_sum, x.total_of_fintype, mul_one]
          _ = ∑ j : n, ((⇑y.weights) ᵥ* A) j * x.weights j :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]
          _ = (⇑y.weights) ⬝ᵥ (A *ᵥ ⇑x.weights) :=
              (Matrix.dotProduct_mulVec (⇑y.weights) A (⇑x.weights)).symm
          _ = ∑ i : m, y.weights i * v :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hrow i]
          _ = v := by rw [← Finset.sum_mul, y.total_of_fintype, one_mul]
      · push Not at hcol
        obtain ⟨l, hlne⟩ := hcol
        have hlt : u < ((⇑y.weights) ᵥ* A) l := (hy'.1 l).lt_of_ne' hlne
        have hlt' : ((-Aᵀ) *ᵥ ⇑y.weights) l < -u := by
          simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.neg_apply,
            Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib, mul_comm] at hlt ⊢
          linarith
        have hneg : -v = -u := loomis_row_deletion_step (-Aᵀ)
          (isMinMaxStrategy_neg_transpose_iff.mpr hy)
          (isMaxMinStrategy_neg_transpose_iff.mpr hx) hlt'
          (fun {m' n'} [Fintype m'] [Fintype n'] [Nonempty m'] [Nonempty n']
            B {x' v' y' u'} hcard hxB hyB ↦
            ih (Fintype.card m' + Fintype.card n') (by omega) B rfl hxB hyB)
        linarith
    · push Not at hrow
      obtain ⟨k, hkne⟩ := hrow
      have hlt : (A *ᵥ ⇑x.weights) k < v := (hx'.1 k).lt_of_ne hkne
      exact loomis_row_deletion_step A hx hy hlt
        (fun {m' n'} [Fintype m'] [Fintype n'] [Nonempty m'] [Nonempty n']
          B {x' v' y' u'} hcard hxB hyB ↦
          ih (Fintype.card m' + Fintype.card n') (by omega) B rfl hxB hyB)

private noncomputable def reindexSimplex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (x : Convexity.StdSimplex ℝ β) : Convexity.StdSimplex ℝ α :=
  ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ x.weights (e i)),
    fun i ↦ by
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      exact x.weights_nonneg (e i),
    by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [e.sum_comp (fun j ↦ x.weights j), x.total_of_fintype]⟩

/-- **Loomis's direct induction proof of the minimax theorem** (`9bsum.tex:1070-1122`):
by induction on `Fintype.card m + Fintype.card n`, any optimal max-min strategy `(y, u)` and
min-max strategy `(x, v)` satisfy `u = v`. -/
theorem loomis_induction_minimax {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (A : Matrix m n ℝ) {x : Convexity.StdSimplex ℝ n} {v : ℝ}
    {y : Convexity.StdSimplex ℝ m} {u : ℝ}
    (hx : IsMinMaxStrategy A x v) (hy : IsMaxMinStrategy A y u) : u = v := by
  classical
  let eₘ : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let eₙ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let B : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    Matrix.of fun i j ↦ A (eₘ i) (eₙ j)
  have hx' := isMinMaxStrategy_iff.mp hx
  have hy' := isMaxMinStrategy_iff.mp hy
  have hxB : IsMinMaxStrategy B (reindexSimplex eₙ x) v := by
    rw [isMinMaxStrategy_iff]
    refine ⟨fun i ↦ ?_, fun x' v' h' ↦ ?_⟩
    · have hmul : (B *ᵥ ⇑(reindexSimplex eₙ x).weights) i = (A *ᵥ ⇑x.weights) (eₘ i) := by
        simp only [B, reindexSimplex, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        exact eₙ.sum_comp (fun j ↦ A (eₘ i) j * x.weights j)
      rw [hmul]
      exact hx'.1 (eₘ i)
    · refine hx'.2 (reindexSimplex eₙ.symm x') v' fun i ↦ ?_
      have hmul : (A *ᵥ ⇑(reindexSimplex eₙ.symm x').weights) i =
          (B *ᵥ ⇑x'.weights) (eₘ.symm i) := by
        simp only [B, reindexSimplex, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.apply_symm_apply]
        exact (eₙ.sum_comp (fun j ↦ A i j * x'.weights (eₙ.symm j))).symm.trans
          (Finset.sum_congr rfl fun j _ ↦ by simp)
      rw [hmul]
      exact h' (eₘ.symm i)
  have hyB : IsMaxMinStrategy B (reindexSimplex eₘ y) u := by
    rw [isMaxMinStrategy_iff]
    refine ⟨fun j ↦ ?_, fun y' u' h' ↦ ?_⟩
    · have hmul : ((⇑(reindexSimplex eₘ y).weights) ᵥ* B) j = ((⇑y.weights) ᵥ* A) (eₙ j) := by
        simp only [B, reindexSimplex, Matrix.vecMul, dotProduct, Matrix.of_apply,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        exact eₘ.sum_comp (fun i ↦ y.weights i * A i (eₙ j))
      rw [hmul]
      exact hy'.1 (eₙ j)
    · refine hy'.2 (reindexSimplex eₘ.symm y') u' fun j ↦ ?_
      have hmul : ((⇑(reindexSimplex eₘ.symm y').weights) ᵥ* A) j =
          ((⇑y'.weights) ᵥ* B) (eₙ.symm j) := by
        simp only [B, reindexSimplex, Matrix.vecMul, dotProduct, Matrix.of_apply,
          Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.apply_symm_apply]
        exact (eₘ.sum_comp (fun i ↦ y'.weights (eₘ.symm i) * A i j)).symm.trans
          (Finset.sum_congr rfl fun i _ ↦ by simp)
      rw [hmul]
      exact h' (eₙ.symm j)
  exact loomis_induction_minimax_aux (Fintype.card (Fin (Fintype.card m)) +
    Fintype.card (Fin (Fintype.card n))) B rfl hxB hyB

/-- **The `2 × 3` game example from Section 5** (`9bsum.tex:1146-1157`):
for `A = !![1, 2, 0; 1, 0, 2]`, the game has value `1`, `(1/2, 1/2)` and `(1/3, 1/3, 1/3)` form a
strictly complementary pair of optimal strategies, and `(1, 0, 0)` is a pure min-max strategy. -/
theorem loomis_two_by_three_example :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 2, 0; 1, 0, 2]
    let yUnif : Convexity.StdSimplex ℝ (Fin 2) :=
      ⟨Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 2],
        fun i ↦ by fin_cases i <;> norm_num,
        by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; norm_num [Fin.sum_univ_two]⟩
    let xUnif : Convexity.StdSimplex ℝ (Fin 3) :=
      ⟨Finsupp.equivFunOnFinite.symm ![1 / 3, 1 / 3, 1 / 3],
        fun j ↦ by fin_cases j <;> norm_num,
        by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; norm_num [Fin.sum_univ_three]⟩
    let xPure0 : Convexity.StdSimplex ℝ (Fin 3) := Convexity.StdSimplex.single 0
    IsGameValue A 1 ∧
      IsMaxMinStrategy A yUnif 1 ∧
      IsMinMaxStrategy A xUnif 1 ∧
      IsMinMaxStrategy A xPure0 1 ∧
      IsSaddleStrategy A yUnif xUnif 1 ∧
      IsSaddleStrategy A yUnif xPure0 1 ∧
      (∀ i, 0 < yUnif.weights i) ∧
      (∀ j, 0 < xUnif.weights j) := by
  intro A yUnif xUnif xPure0
  have hyUnif_col : ∀ j : Fin 3, ((⇑yUnif.weights) ᵥ* A) j = 1 := fun j ↦ by
    fin_cases j <;>
      norm_num [A, yUnif, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hxUnif_row : ∀ i : Fin 2, (A *ᵥ ⇑xUnif.weights) i = 1 := fun i ↦ by
    fin_cases i <;>
      norm_num [A, xUnif, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hxPure0_row : ∀ i : Fin 2, (A *ᵥ ⇑xPure0.weights) i = 1 := fun i ↦ by
    fin_cases i <;>
      norm_num [A, xPure0, Convexity.StdSimplex.single, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hy_mm : IsMaxMinStrategy A yUnif 1 := by
    rw [isMaxMinStrategy_iff]
    refine ⟨fun j ↦ (hyUnif_col j).ge, fun y' u' h' ↦ ?_⟩
    calc u' = ∑ j : Fin 3, u' * xUnif.weights j := by
          rw [← Finset.mul_sum, xUnif.total_of_fintype, mul_one]
      _ ≤ ∑ j : Fin 3, ((⇑y'.weights) ᵥ* A) j * xUnif.weights j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h' j) (xUnif.weights_nonneg j)
      _ = (⇑y'.weights) ⬝ᵥ (A *ᵥ ⇑xUnif.weights) :=
          (Matrix.dotProduct_mulVec (⇑y'.weights) A (⇑xUnif.weights)).symm
      _ = ∑ i : Fin 2, y'.weights i * 1 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hxUnif_row i]
      _ = 1 := by rw [← Finset.sum_mul, y'.total_of_fintype, one_mul]
  have hxUnif_mm : IsMinMaxStrategy A xUnif 1 := by
    rw [isMinMaxStrategy_iff]
    refine ⟨fun i ↦ (hxUnif_row i).le, fun x' v' h' ↦ ?_⟩
    calc (1 : ℝ) = ∑ j : Fin 3, 1 * x'.weights j := by
          simp [x'.total_of_fintype]
      _ = ∑ j : Fin 3, ((⇑yUnif.weights) ᵥ* A) j * x'.weights j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hyUnif_col j]
      _ = (⇑yUnif.weights) ⬝ᵥ (A *ᵥ ⇑x'.weights) :=
          (Matrix.dotProduct_mulVec (⇑yUnif.weights) A (⇑x'.weights)).symm
      _ ≤ ∑ i : Fin 2, yUnif.weights i * v' :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h' i) (yUnif.weights_nonneg i)
      _ = v' := by rw [← Finset.sum_mul, yUnif.total_of_fintype, one_mul]
  have hxPure0_mm : IsMinMaxStrategy A xPure0 1 := by
    rw [isMinMaxStrategy_iff]
    refine ⟨fun i ↦ (hxPure0_row i).le, fun x' v' h' ↦ ?_⟩
    exact (isMinMaxStrategy_iff.mp hxUnif_mm).2 x' v' h'
  exact ⟨isGameValue_iff.mpr ⟨⟨xUnif, hxUnif_mm⟩, ⟨yUnif, hy_mm⟩⟩,
    hy_mm, hxUnif_mm, hxPure0_mm,
    isSaddleStrategy_iff_isMinMax_and_isMaxMin.mpr ⟨hxUnif_mm, hy_mm⟩,
    isSaddleStrategy_iff_isMinMax_and_isMaxMin.mpr ⟨hxPure0_mm, hy_mm⟩,
    fun i ↦ by fin_cases i <;> norm_num [yUnif],
    fun j ↦ by fin_cases j <;> norm_num [xUnif]⟩

end LoomisInduction

end Papers.arxiv_2205_11196
