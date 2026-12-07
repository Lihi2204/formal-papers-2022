module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, Sivakanth Gopi, "A construction
   of Maximally Recoverable LRCs for small number of local groups", arXiv:2212.12123 (v2),
   https://arxiv.org/abs/2212.12123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12123.Defs

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-!
# Dhar–Gopi Maximally Recoverable LRC Construction: Block Elimination and Full Rank

This module proves that for any local erasure pattern $E \subseteq \mathrm{Fin}\,g \times
\mathrm{Fin}\,r$ of size $g a + h$ (with at least $a$ erasures in each of the $g \ge 1$ local
groups), the columns of the Dhar–Gopi parity-check matrix $H$ indexed by $E$ are linearly
independent over the extension field $L$, and equivalently every square $(g a + h) \times
(g a + h)$ submatrix of $H$ supported on $E$ is invertible.

The proof follows the two-stage Schur-complement column elimination argument:

1. **Heavy-group reduction**: by pigeonhole (`exists_group_card_dgThreshold_le`), some group
   contains at least $t = a + \lceil h / g \rceil$ erasures; permuting groups places this heavy
   group at `Fin.last g'`, where $g = g' + 1$.
2. **Erasure partition and block reindexing**: in each group $i < g'$, select $a$ erased columns
   $S_i$ and set $T_i$ to be the remainder; in the heavy group, select $t$ erased columns $X$ and
   set $Y$ to be the remainder. Reindexing rows into local, stacked Vandermonde, and Gabidulin
   blocks partitions $H(E)$ into pivot columns `Piv` and remaining columns `Rem` of size
   $h + a - t$.
3. **Unified right-elimination matrix**: using local Vandermonde invertibility of $A_i(S_i)$ and
   stacked Vandermonde invertibility of $W(X) = [A_{g'}(X) ; V_{g'}(X)]$, right multiplication by
   the unit upper block-triangular matrix $U = \begin{bmatrix} I & K_1 + K_2 \\ 0 & I \end{bmatrix}$
   over $K$ clears the top-right `Piv × Rem` block of $H(E)$ and reduces the bottom-right block
   to the $(h + a - t) \times (h + a - t)$ Schur-complement Gabidulin matrix $M_4$.
4. **Vandermonde-to-Moore nonsingularity**: applying the same column elimination $U$ to the
   $(t + m) \times (t + m)$ Vandermonde matrix $F$ on $\{x_e : e \in E\}$ shows that the
   $K$-linearly combined evaluation elements $\beta''$ on `Rem` are $K$-linearly independent, so
   $M_4$ is an invertible square Moore matrix over $L$.

## Main declarations

- `Papers.arxiv_2212_12123.linearIndependent_col_dgParityCheckMatrix`: linear independence over
  $L$ of the columns of `dgParityCheckMatrix` indexed by any local erasure pattern $E$.
- `Papers.arxiv_2212_12123.isUnit_dgParityCheckMatrix_submatrix`: invertibility over $L$ of the
  square $(g a + h) \times (g a + h)$ submatrix of `dgParityCheckMatrix` on any local erasure
  pattern $E$.

## Source correspondence

- `MAIN.tex` (`arXiv:2212.12123v2`):
  - Section 2 (`\label{thm-mrsk}`, proof of full rank of $H(E)$):
    `linearIndependent_col_dgParityCheckMatrix`, `isUnit_dgParityCheckMatrix_submatrix`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_12123

/-! ### 1. Block-Row Constructors and Right-Elimination Algebra -/

section EliminationAlgebra

private abbrev dgRowA (g' a : ℕ) := Fin g' × Fin a

private abbrev dgRowW (a t : ℕ) := Fin a ⊕ Fin (t - a)

private abbrev dgPiv (g' a t : ℕ) := dgRowA g' a ⊕ dgRowW a t

private abbrev dgRem {g' : ℕ} (T_idx : Fin g' → Type*) (Y_idx : Type*) :=
  (Σ i : Fin g', T_idx i) ⊕ Y_idx

private def dgPivCols {g' a t : ℕ} {α R : Type*}
    (Z_S : Fin g' → Matrix α (Fin a) R)
    (Z_X : Matrix α (dgRowW a t) R) :
    Matrix α (dgPiv g' a t) R :=
  Matrix.of fun r p ↦ match p with
    | Sum.inl (i, j) => Z_S i r j
    | Sum.inr w => Z_X r w

private def dgRemCols {g' : ℕ} {T_idx : Fin g' → Type*} {Y_idx α R : Type*}
    (Z_T : ∀ i : Fin g', Matrix α (T_idx i) R)
    (Z_Y : Matrix α Y_idx R) :
    Matrix α (dgRem T_idx Y_idx) R :=
  Matrix.of fun r q ↦ match q with
    | Sum.inl ⟨i, j⟩ => Z_T i r j
    | Sum.inr j => Z_Y r j

private def dgBlockRow {g' a t : ℕ} {T_idx : Fin g' → Type*} {Y_idx α R : Type*}
    (Z_S : Fin g' → Matrix α (Fin a) R)
    (Z_X : Matrix α (dgRowW a t) R)
    (Z_T : ∀ i : Fin g', Matrix α (T_idx i) R)
    (Z_Y : Matrix α Y_idx R) :
    Matrix α (dgPiv g' a t ⊕ dgRem T_idx Y_idx) R :=
  Matrix.fromCols (dgPivCols Z_S Z_X) (dgRemCols Z_T Z_Y)

private theorem dgRemCols_zero {g' : ℕ} {T_idx : Fin g' → Type*} {Y_idx α R : Type*} [Zero R] :
    dgRemCols (fun i ↦ (0 : Matrix α (T_idx i) R)) (0 : Matrix α Y_idx R) = 0 := by
  ext r (⟨i, j⟩ | j) <;> rfl

private theorem fromRows_fromCols_zero {α₁ α₂ β₁ β₂ R : Type*} [Zero R]
    (A₁ : Matrix α₁ β₁ R) (A₂ : Matrix α₂ β₁ R) (B₂ : Matrix α₂ β₂ R) :
    Matrix.fromRows (Matrix.fromCols A₁ (0 : Matrix α₁ β₂ R)) (Matrix.fromCols A₂ B₂) =
      Matrix.fromBlocks A₁ 0 A₂ B₂ := by
  ext (r | r) (p | q) <;> rfl

private theorem fromRows_mul {α₁ α₂ β γ R : Type*} [Fintype β] [Mul R] [AddCommMonoid R]
    (M₁ : Matrix α₁ β R) (M₂ : Matrix α₂ β R) (N : Matrix β γ R) :
    Matrix.fromRows M₁ M₂ * N = Matrix.fromRows (M₁ * N) (M₂ * N) := by
  ext (r | r) c <;> simp [Matrix.mul_apply]

private theorem fromRows_add {α₁ α₂ β R : Type*} [Add R]
    (A₁ B₁ : Matrix α₁ β R) (A₂ B₂ : Matrix α₂ β R) :
    Matrix.fromRows A₁ A₂ + Matrix.fromRows B₁ B₂ = Matrix.fromRows (A₁ + B₁) (A₂ + B₂) := by
  ext (r | r) c <;> rfl

private theorem fromRows_dgPivCols {g' a t : ℕ} {α₁ α₂ R : Type*}
    (Z_S₁ : Fin g' → Matrix α₁ (Fin a) R) (Z_X₁ : Matrix α₁ (dgRowW a t) R)
    (Z_S₂ : Fin g' → Matrix α₂ (Fin a) R) (Z_X₂ : Matrix α₂ (dgRowW a t) R) :
    Matrix.fromRows (dgPivCols Z_S₁ Z_X₁) (dgPivCols Z_S₂ Z_X₂) =
      dgPivCols (fun i ↦ Matrix.fromRows (Z_S₁ i) (Z_S₂ i)) (Matrix.fromRows Z_X₁ Z_X₂) := by
  ext (r | r) (⟨i, j⟩ | w) <;> rfl

private def dgDiagLocal {g' a : ℕ} {R : Type*} [Zero R]
    (B_S : Fin g' → Matrix (Fin a) (Fin a) R) :
    Matrix (dgRowA g' a) (dgRowA g' a) R :=
  Matrix.of fun (i, l) (i', j) ↦ if i = i' then B_S i' l j else 0

private def dgJoinLocal {g' a : ℕ} {α R : Type*}
    (Z_S : Fin g' → Matrix α (Fin a) R) :
    Matrix α (dgRowA g' a) R :=
  Matrix.of fun r (i, j) ↦ Z_S i r j

private theorem dgPivCols_diag_zero {g' a t : ℕ} {R : Type*} [Zero R]
    (B_S : Fin g' → Matrix (Fin a) (Fin a) R) :
    dgPivCols (fun i' ↦ Matrix.of fun (i, l) j ↦ if i = i' then B_S i' l j else 0)
        (0 : Matrix (dgRowA g' a) (dgRowW a t) R) =
      Matrix.fromCols (dgDiagLocal B_S) 0 := by
  ext ⟨i, l⟩ (⟨i', j⟩ | w) <;> rfl

private theorem dgPivCols_eq_fromCols {g' a t : ℕ} {α R : Type*}
    (Z_S : Fin g' → Matrix α (Fin a) R) (Z_X : Matrix α (dgRowW a t) R) :
    dgPivCols Z_S Z_X = Matrix.fromCols (dgJoinLocal Z_S) Z_X := by
  ext r (⟨i, j⟩ | w) <;> rfl

private theorem isUnit_dgDiagLocal {g' a : ℕ} {R : Type*} [CommRing R]
    {B_S : Fin g' → Matrix (Fin a) (Fin a) R} (hB : ∀ i : Fin g', IsUnit (B_S i)) :
    IsUnit (dgDiagLocal B_S) := by
  let invMat : Matrix (dgRowA g' a) (dgRowA g' a) R :=
    Matrix.of fun (i, l) (i', j) ↦ if i = i' then (B_S i')⁻¹ l j else 0
  have hmul₁ : dgDiagLocal B_S * invMat = 1 := by
    ext ⟨i, l⟩ ⟨i', j⟩
    simp only [dgDiagLocal, invMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · by_cases hii : i = i'
      · subst hii
        have hdet : IsUnit (B_S i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hB i)
        have h1 : (B_S i * (B_S i)⁻¹) l j = (1 : Matrix (Fin a) (Fin a) R) l j := by
          rw [Matrix.mul_nonsing_inv _ hdet]
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      · simp [hii]
    · intro i'' _ hi''
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [hi''.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hmul₂ : invMat * dgDiagLocal B_S = 1 := by
    ext ⟨i, l⟩ ⟨i', j⟩
    simp only [dgDiagLocal, invMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · by_cases hii : i = i'
      · subst hii
        have hdet : IsUnit (B_S i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hB i)
        have h1 : ((B_S i)⁻¹ * B_S i) l j = (1 : Matrix (Fin a) (Fin a) R) l j := by
          rw [Matrix.nonsing_inv_mul _ hdet]
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      · simp [hii]
    · intro i'' _ hi''
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [hi''.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  exact ⟨⟨dgDiagLocal B_S, invMat, hmul₁, hmul₂⟩, rfl⟩

private def dgElimMat {g' a t : ℕ} {T_idx : Fin g' → Type*} {Y_idx K : Type*}
    [∀ i, DecidableEq (T_idx i)] [DecidableEq Y_idx] [CommRing K]
    (C₁ : ∀ i : Fin g', Matrix (Fin a) (T_idx i) K)
    (C₂_T : ∀ i : Fin g', Matrix (dgRowW a t) (T_idx i) K)
    (C₂_Y : Matrix (dgRowW a t) Y_idx K) :
    Matrix (dgPiv g' a t ⊕ dgRem T_idx Y_idx) (dgPiv g' a t ⊕ dgRem T_idx Y_idx) K :=
  let K₁_AA : Matrix (dgRowA g' a) (Σ i : Fin g', T_idx i) K :=
    Matrix.of fun (i, l) ⟨i', j⟩ ↦ if i = i' then C₁ i' l j else 0
  let K₁ : Matrix (dgPiv g' a t) (dgRem T_idx Y_idx) K :=
    Matrix.fromBlocks K₁_AA 0 0 0
  let K₂_WT : Matrix (dgRowW a t) (Σ i : Fin g', T_idx i) K :=
    Matrix.of fun w ⟨i', j⟩ ↦ C₂_T i' w j
  let K₂ : Matrix (dgPiv g' a t) (dgRem T_idx Y_idx) K :=
    Matrix.fromBlocks 0 0 K₂_WT C₂_Y
  Matrix.fromBlocks 1 (K₁ + K₂) 0 1

private theorem isUnit_dgElimMat {g' a t : ℕ} {T_idx : Fin g' → Type*} {Y_idx K : Type*}
    [∀ i, Fintype (T_idx i)] [∀ i, DecidableEq (T_idx i)] [Fintype Y_idx] [DecidableEq Y_idx]
    [CommRing K]
    (C₁ : ∀ i : Fin g', Matrix (Fin a) (T_idx i) K)
    (C₂_T : ∀ i : Fin g', Matrix (dgRowW a t) (T_idx i) K)
    (C₂_Y : Matrix (dgRowW a t) Y_idx K) :
    IsUnit (dgElimMat C₁ C₂_T C₂_Y) := by
  dsimp [dgElimMat]
  rw [Matrix.isUnit_fromBlocks_zero₂₁]
  exact ⟨isUnit_one, isUnit_one⟩

private theorem isUnit_map_of_isUnit {n K R : Type*} [Fintype n] [DecidableEq n]
    [CommRing K] [CommRing R] (φ : K →+* R) {M : Matrix n n K} (hM : IsUnit M) :
    IsUnit (M.map φ) := by
  obtain ⟨u, hu⟩ := hM
  refine ⟨⟨u.1.map φ, u.2.map φ, ?_, ?_⟩, by simp [hu]⟩
  · rw [← Matrix.map_mul, u.3]
    ext i j
    simp [Matrix.one_apply, apply_ite φ]
  · rw [← Matrix.map_mul, u.4]
    ext i j
    simp [Matrix.one_apply, apply_ite φ]

private theorem dgElimMat_apply_inl {g' a t : ℕ} {T_idx : Fin g' → Type*} {Y_idx K : Type*}
    [∀ i, DecidableEq (T_idx i)] [DecidableEq Y_idx] [CommRing K]
    (C₁ : ∀ i : Fin g', Matrix (Fin a) (T_idx i) K)
    (C₂_T : ∀ i : Fin g', Matrix (dgRowW a t) (T_idx i) K)
    (C₂_Y : Matrix (dgRowW a t) Y_idx K)
    (p : dgPiv g' a t ⊕ dgRem T_idx Y_idx) (q : dgPiv g' a t) :
    dgElimMat C₁ C₂_T C₂_Y p (Sum.inl q) = if p = Sum.inl q then 1 else 0 := by
  rcases p with p | p <;> simp [dgElimMat, Matrix.one_apply, eq_comm]

private theorem dgElimMat_apply_inr_inr {g' a t : ℕ} {T_idx : Fin g' → Type*} {Y_idx K : Type*}
    [∀ i, DecidableEq (T_idx i)] [DecidableEq Y_idx] [CommRing K]
    (C₁ : ∀ i : Fin g', Matrix (Fin a) (T_idx i) K)
    (C₂_T : ∀ i : Fin g', Matrix (dgRowW a t) (T_idx i) K)
    (C₂_Y : Matrix (dgRowW a t) Y_idx K)
    (q₁ q₂ : dgRem T_idx Y_idx) :
    dgElimMat C₁ C₂_T C₂_Y (Sum.inr q₁) (Sum.inr q₂) = if q₁ = q₂ then 1 else 0 := by
  simp [dgElimMat, Matrix.one_apply]

private theorem dgElimMat_apply_inl_inr_inl {g' a t : ℕ} {T_idx : Fin g' → Type*} {Y_idx K : Type*}
    [∀ i, DecidableEq (T_idx i)] [DecidableEq Y_idx] [CommRing K]
    (C₁ : ∀ i : Fin g', Matrix (Fin a) (T_idx i) K)
    (C₂_T : ∀ i : Fin g', Matrix (dgRowW a t) (T_idx i) K)
    (C₂_Y : Matrix (dgRowW a t) Y_idx K)
    (i' i : Fin g') (s : Fin a) (j : T_idx i) :
    dgElimMat C₁ C₂_T C₂_Y (Sum.inl (Sum.inl (i', s))) (Sum.inr (Sum.inl ⟨i, j⟩)) =
      if i' = i then C₁ i s j else 0 := by
  simp [dgElimMat]

private theorem dgElimMat_apply_inl_inr_inr {g' a t : ℕ} {T_idx : Fin g' → Type*} {Y_idx K : Type*}
    [∀ i, DecidableEq (T_idx i)] [DecidableEq Y_idx] [CommRing K]
    (C₁ : ∀ i : Fin g', Matrix (Fin a) (T_idx i) K)
    (C₂_T : ∀ i : Fin g', Matrix (dgRowW a t) (T_idx i) K)
    (C₂_Y : Matrix (dgRowW a t) Y_idx K)
    (i' : Fin g') (s : Fin a) (j : Y_idx) :
    dgElimMat C₁ C₂_T C₂_Y (Sum.inl (Sum.inl (i', s))) (Sum.inr (Sum.inr j)) = 0 := by
  simp [dgElimMat]

private theorem dgElimMat_apply_inr_inr_inl {g' a t : ℕ} {T_idx : Fin g' → Type*} {Y_idx K : Type*}
    [∀ i, DecidableEq (T_idx i)] [DecidableEq Y_idx] [CommRing K]
    (C₁ : ∀ i : Fin g', Matrix (Fin a) (T_idx i) K)
    (C₂_T : ∀ i : Fin g', Matrix (dgRowW a t) (T_idx i) K)
    (C₂_Y : Matrix (dgRowW a t) Y_idx K)
    (w : dgRowW a t) (i : Fin g') (j : T_idx i) :
    dgElimMat C₁ C₂_T C₂_Y (Sum.inl (Sum.inr w)) (Sum.inr (Sum.inl ⟨i, j⟩)) = C₂_T i w j := by
  simp [dgElimMat]

private theorem dgElimMat_apply_inr_inr_inr {g' a t : ℕ} {T_idx : Fin g' → Type*} {Y_idx K : Type*}
    [∀ i, DecidableEq (T_idx i)] [DecidableEq Y_idx] [CommRing K]
    (C₁ : ∀ i : Fin g', Matrix (Fin a) (T_idx i) K)
    (C₂_T : ∀ i : Fin g', Matrix (dgRowW a t) (T_idx i) K)
    (C₂_Y : Matrix (dgRowW a t) Y_idx K)
    (w : dgRowW a t) (j : Y_idx) :
    dgElimMat C₁ C₂_T C₂_Y (Sum.inl (Sum.inr w)) (Sum.inr (Sum.inr j)) = C₂_Y w j := by
  simp [dgElimMat]

private theorem dgBlockRow_mul_elimMat {g' a t : ℕ} {T_idx : Fin g' → Type*} {Y_idx α K R : Type*}
    [∀ i, Fintype (T_idx i)] [∀ i, DecidableEq (T_idx i)] [Fintype Y_idx] [DecidableEq Y_idx]
    [CommRing K] [CommRing R] (φ : K →+* R)
    (Z_S : Fin g' → Matrix α (Fin a) R)
    (Z_X : Matrix α (dgRowW a t) R)
    (Z_T : ∀ i : Fin g', Matrix α (T_idx i) R)
    (Z_Y : Matrix α Y_idx R)
    (C₁ : ∀ i : Fin g', Matrix (Fin a) (T_idx i) K)
    (C₂_T : ∀ i : Fin g', Matrix (dgRowW a t) (T_idx i) K)
    (C₂_Y : Matrix (dgRowW a t) Y_idx K) :
    dgBlockRow Z_S Z_X Z_T Z_Y * (dgElimMat C₁ C₂_T C₂_Y).map φ =
      dgBlockRow Z_S Z_X
        (fun i ↦ Z_T i + Z_S i * (C₁ i).map φ + Z_X * (C₂_T i).map φ)
        (Z_Y + Z_X * C₂_Y.map φ) := by
  ext r c
  rcases c with (⟨i, j⟩ | w) | (⟨i, j⟩ | j)
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (Sum.inl (i, j)))]
    · simp [dgBlockRow, dgPivCols, dgElimMat_apply_inl]
    · intro p _ hp
      rw [Matrix.map_apply, dgElimMat_apply_inl]
      split_ifs with h
      · exact False.elim (hp h)
      · simp
    · intro hp
      exact False.elim (hp (Finset.mem_univ _))
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (Sum.inr w))]
    · simp [dgBlockRow, dgPivCols, dgElimMat_apply_inl]
    · intro p _ hp
      rw [Matrix.map_apply, dgElimMat_apply_inl]
      split_ifs with h
      · exact False.elim (hp h)
      · simp
    · intro hp
      exact False.elim (hp (Finset.mem_univ _))
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hsumA :
        (∑ i' : Fin g', ∑ s : Fin a,
          dgBlockRow Z_S Z_X Z_T Z_Y r (Sum.inl (Sum.inl (i', s))) *
            ((dgElimMat C₁ C₂_T C₂_Y).map φ) (Sum.inl (Sum.inl (i', s)))
              (Sum.inr (Sum.inl ⟨i, j⟩))) =
        (Z_S i * (C₁ i).map φ) r j := by
      rw [Finset.sum_eq_single i]
      · simp [dgBlockRow, dgPivCols, dgElimMat_apply_inl_inr_inl, Matrix.mul_apply]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp [dgElimMat_apply_inl_inr_inl, hi']
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hsumW :
        (∑ w : dgRowW a t,
          dgBlockRow Z_S Z_X Z_T Z_Y r (Sum.inl (Sum.inr w)) *
            ((dgElimMat C₁ C₂_T C₂_Y).map φ) (Sum.inl (Sum.inr w))
              (Sum.inr (Sum.inl ⟨i, j⟩))) =
        (Z_X * (C₂_T i).map φ) r j := by
      simp [dgBlockRow, dgPivCols, dgElimMat_apply_inr_inr_inl, Matrix.mul_apply]
    have hsumRem :
        (∑ q : dgRem T_idx Y_idx,
          dgBlockRow Z_S Z_X Z_T Z_Y r (Sum.inr q) *
            ((dgElimMat C₁ C₂_T C₂_Y).map φ) (Sum.inr q) (Sum.inr (Sum.inl ⟨i, j⟩))) =
        Z_T i r j := by
      rw [Finset.sum_eq_single (Sum.inl ⟨i, j⟩)]
      · simp [dgBlockRow, dgRemCols, dgElimMat_apply_inr_inr]
      · intro q _ hq
        rw [Matrix.map_apply, dgElimMat_apply_inr_inr]
        split_ifs with h
        · exact False.elim (hq h)
        · simp
      · intro hq
        exact False.elim (hq (Finset.mem_univ _))
    rw [hsumA, hsumW, hsumRem]
    simp only [dgBlockRow, dgRemCols, Matrix.fromCols_apply_inr, Matrix.of_apply,
      Matrix.add_apply]
    ring
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hsumA :
        (∑ p : dgRowA g' a,
          dgBlockRow Z_S Z_X Z_T Z_Y r (Sum.inl (Sum.inl p)) *
            ((dgElimMat C₁ C₂_T C₂_Y).map φ) (Sum.inl (Sum.inl p)) (Sum.inr (Sum.inr j))) = 0 := by
      refine Finset.sum_eq_zero fun ⟨i', s⟩ _ ↦ ?_
      simp [dgElimMat_apply_inl_inr_inr]
    have hsumW :
        (∑ w : dgRowW a t,
          dgBlockRow Z_S Z_X Z_T Z_Y r (Sum.inl (Sum.inr w)) *
            ((dgElimMat C₁ C₂_T C₂_Y).map φ) (Sum.inl (Sum.inr w)) (Sum.inr (Sum.inr j))) =
        (Z_X * C₂_Y.map φ) r j := by
      simp [dgBlockRow, dgPivCols, dgElimMat_apply_inr_inr_inr, Matrix.mul_apply]
    have hsumRem :
        (∑ q : dgRem T_idx Y_idx,
          dgBlockRow Z_S Z_X Z_T Z_Y r (Sum.inr q) *
            ((dgElimMat C₁ C₂_T C₂_Y).map φ) (Sum.inr q) (Sum.inr (Sum.inr j))) =
        Z_Y r j := by
      rw [Finset.sum_eq_single (Sum.inr j)]
      · simp [dgBlockRow, dgRemCols, dgElimMat_apply_inr_inr]
      · intro q _ hq
        rw [Matrix.map_apply, dgElimMat_apply_inr_inr]
        split_ifs with h
        · exact False.elim (hq h)
        · simp
      · intro hq
        exact False.elim (hq (Finset.mem_univ _))
    rw [hsumA, hsumW, hsumRem]
    simp only [dgBlockRow, dgRemCols, Matrix.fromCols_apply_inr, Matrix.of_apply,
      Matrix.add_apply]
    ring

private theorem add_mul_neg_inv_mul_eq_zero {m n R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] {M : Matrix m m R} {N : Matrix m n R} (hM : IsUnit M) :
    N + M * (-(M⁻¹ * N)) = 0 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet,
    Matrix.one_mul, add_neg_cancel]

private theorem map_add_mul_neg_inv_mul_eq_zero {m n K R : Type*} [Fintype m] [DecidableEq m]
    [CommRing K] [CommRing R] (φ : K →+* R) {M : Matrix m m K} {N : Matrix m n K}
    (hM : IsUnit M) :
    N.map φ + M.map φ * (-(M⁻¹ * N)).map φ = 0 := by
  have hmap : (N + M * (-(M⁻¹ * N))).map φ = N.map φ + M.map φ * (-(M⁻¹ * N)).map φ := by
    rw [← Matrix.map_mul]
    ext i j
    simp [Matrix.map_apply]
  rw [← hmap, add_mul_neg_inv_mul_eq_zero hM]
  ext i j
  simp

private theorem injective_mulVec_of_isUnit_submatrix {α β n R : Type*}
    [Fintype β] [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix α β R} (e₁ : n ≃ α) (e₂ : n ≃ β)
    (hunit : IsUnit (M.submatrix e₁ e₂)) :
    Function.Injective M.mulVecLin := by
  intro v₁ v₂ hEq
  have h0 : M *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hEq
  have hsub : M.submatrix e₁ e₂ *ᵥ ((v₁ - v₂) ∘ e₂) = 0 := by
    rw [Matrix.submatrix_mulVec_equiv]
    have hcomp : ((v₁ - v₂) ∘ e₂) ∘ e₂.symm = v₁ - v₂ := by
      funext b
      simp
    rw [hcomp, h0]
    rfl
  have hcomp0 : (v₁ - v₂) ∘ e₂ = 0 :=
    Matrix.mulVec_injective_of_isUnit hunit (hsub.trans (Matrix.mulVec_zero _).symm)
  funext b
  have hb := congrFun hcomp0 (e₂.symm b)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply, Pi.sub_apply] at hb
  exact sub_eq_zero.mp hb

private theorem injective_mulVec_fromBlocks_zero₁₂ {α₁ α₂ β₁ β₂ R : Type*}
    [Fintype β₁] [Fintype β₂] [CommRing R]
    {A : Matrix α₁ β₁ R} {C : Matrix α₂ β₁ R} {D : Matrix α₂ β₂ R}
    (hA : Function.Injective A.mulVecLin) (hD : Function.Injective D.mulVecLin) :
    Function.Injective (Matrix.fromBlocks A (0 : Matrix α₁ β₂ R) C D).mulVecLin := by
  intro w₁ w₂ hEq
  have h0 : Matrix.fromBlocks A (0 : Matrix α₁ β₂ R) C D *ᵥ (w₁ - w₂) = 0 := by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hEq
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero] at h0
  have h1 : A *ᵥ ((w₁ - w₂) ∘ Sum.inl) = 0 := funext fun p ↦ congrFun h0 (Sum.inl p)
  have hw1 : (w₁ - w₂) ∘ Sum.inl = 0 :=
    hA (h1.trans (Matrix.mulVec_zero _).symm)
  have h2 : D *ᵥ ((w₁ - w₂) ∘ Sum.inr) = 0 := by
    have h2' : C *ᵥ ((w₁ - w₂) ∘ Sum.inl) + D *ᵥ ((w₁ - w₂) ∘ Sum.inr) = 0 :=
      funext fun q ↦ congrFun h0 (Sum.inr q)
    rwa [hw1, Matrix.mulVec_zero, zero_add] at h2'
  have hw2 : (w₁ - w₂) ∘ Sum.inr = 0 :=
    hD (h2.trans (Matrix.mulVec_zero _).symm)
  funext x
  rcases x with p | q
  · exact sub_eq_zero.mp (congrFun hw1 p)
  · exact sub_eq_zero.mp (congrFun hw2 q)

end EliminationAlgebra

/-! ### 2. Heavy-Group Elimination and Full Column Rank -/

section HeavyGroupProof

private theorem linearIndependent_col_dgParityCheckMatrix_of_last
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {g' r a h : ℕ}
    (x : Fin (g' + 1) × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a (g' + 1))) K L)
    {E : Finset (Fin (g' + 1) × Fin r)}
    (hE : CodingTheory.IsLocalErasureFinset (g' + 1) r a h E)
    (hlast : dgThreshold h a (g' + 1) ≤
      (Finset.univ.filter fun j : Fin r ↦ (Fin.last g', j) ∈ E).card) :
    LinearIndependent L (fun e : E ↦ (dgParityCheckMatrix (h := h) K L x b).col e) := by
  classical
  have hg : 1 ≤ g' + 1 := Nat.succ_pos g'
  let t : ℕ := dgThreshold h a (g' + 1)
  let m : ℕ := dgExtDeg h a (g' + 1)
  let E_grp (i : Fin (g' + 1)) : Finset (Fin r) :=
    Finset.univ.filter fun j : Fin r ↦ (i, j) ∈ E
  have hS_ex : ∀ i : Fin g', ∃ S : Finset (Fin r), S ⊆ E_grp i.castSucc ∧ S.card = a :=
    fun i ↦ Finset.exists_subset_card_eq (hE.2 i.castSucc)
  choose S_set hS_sub hS_card using hS_ex
  let T_set (i : Fin g') : Finset (Fin r) := E_grp i.castSucc \ S_set i
  obtain ⟨X_set, hX_sub, hX_card⟩ := Finset.exists_subset_card_eq hlast
  let Y_set : Finset (Fin r) := E_grp (Fin.last g') \ X_set
  have hcard_E_grp : ∑ i : Fin (g' + 1), (E_grp i).card = E.card := by
    have h1 : E.card = ∑ p : Fin (g' + 1) × Fin r, if p ∈ E then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  have hST_card (i : Fin g') : (S_set i).card + (T_set i).card = (E_grp i.castSucc).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (hS_sub i)]
  have hXY_card : X_set.card + Y_set.card = (E_grp (Fin.last g')).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hX_sub]
  have hrem_card : (∑ i : Fin g', (T_set i).card) + Y_set.card = h + a - t := by
    have hsum := hcard_E_grp
    rw [Fin.sum_univ_castSucc, hE.1] at hsum
    have hsum_cast : ∑ i : Fin g', (E_grp i.castSucc).card =
        g' * a + ∑ i : Fin g', (T_set i).card := by
      calc
        ∑ i : Fin g', (E_grp i.castSucc).card
            = ∑ i : Fin g', (a + (T_set i).card) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← hS_card i, hST_card i]
        _ = (∑ _i : Fin g', a) + ∑ i : Fin g', (T_set i).card := Finset.sum_add_distrib
        _ = g' * a + ∑ i : Fin g', (T_set i).card := by simp
    rw [hsum_cast, ← hXY_card, hX_card] at hsum
    have hga : (g' + 1) * a = g' * a + a := by ring
    have ht_le : t ≤ h + a := dgThreshold_le_add h a (g' + 1)
    omega
  let T_sub (i : Fin g') := {j : Fin r // j ∈ T_set i}
  let Y_sub := {j : Fin r // j ∈ Y_set}
  let eS (i : Fin g') : Fin a ≃ {j : Fin r // j ∈ S_set i} :=
    Fintype.equivOfCardEq (by simp [hS_card i])
  let eX : dgRowW a t ≃ {j : Fin r // j ∈ X_set} :=
    Fintype.equivOfCardEq
      (by simp [hX_card, t, Nat.add_sub_of_le (le_dgThreshold h a (g' + 1))])
  let eRem : Fin (h + a - t) ≃ dgRem T_sub Y_sub :=
    Fintype.equivOfCardEq (by simp [T_sub, Y_sub, hrem_card])
  let colFun : dgPiv g' a t ⊕ dgRem T_sub Y_sub → E
    | Sum.inl (Sum.inl (i, l)) =>
      ⟨(i.castSucc, (eS i l).1), (Finset.mem_filter.mp (hS_sub i (eS i l).2)).2⟩
    | Sum.inl (Sum.inr w) =>
      ⟨(Fin.last g', (eX w).1), (Finset.mem_filter.mp (hX_sub (eX w).2)).2⟩
    | Sum.inr (Sum.inl ⟨i, j⟩) =>
      ⟨(i.castSucc, j.1), (Finset.mem_filter.mp (Finset.sdiff_subset j.2)).2⟩
    | Sum.inr (Sum.inr j) =>
      ⟨(Fin.last g', j.1), (Finset.mem_filter.mp (Finset.sdiff_subset j.2)).2⟩
  have hcol_bij : Function.Bijective colFun := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ hEq
      have hval : (colFun c₁).1 = (colFun c₂).1 := congrArg Subtype.val hEq
      rcases c₁ with (⟨i₁, l₁⟩ | w₁) | (⟨i₁, j₁⟩ | j₁) <;>
        rcases c₂ with (⟨i₂, l₂⟩ | w₂) | (⟨i₂, j₂⟩ | j₂)
      · have hi : i₁ = i₂ := Fin.castSucc_inj.mp (Prod.mk.inj hval).1
        subst hi
        have hl : eS i₁ l₁ = eS i₁ l₂ := Subtype.ext (Prod.mk.inj hval).2
        rw [(eS i₁).injective hl]
      · exact False.elim (Fin.castSucc_ne_last i₁ (Prod.mk.inj hval).1)
      · have hi : i₁ = i₂ := Fin.castSucc_inj.mp (Prod.mk.inj hval).1
        subst hi
        have hj_eq : (eS i₁ l₁).1 = j₂.1 := (Prod.mk.inj hval).2
        exact False.elim
          (Finset.disjoint_left.mp Finset.disjoint_sdiff (eS i₁ l₁).2 (hj_eq ▸ j₂.2))
      · exact False.elim (Fin.castSucc_ne_last i₁ (Prod.mk.inj hval).1)
      · exact False.elim (Fin.castSucc_ne_last i₂ (Prod.mk.inj hval).1.symm)
      · rw [eX.injective (Subtype.ext (Prod.mk.inj hval).2)]
      · exact False.elim (Fin.castSucc_ne_last i₂ (Prod.mk.inj hval).1.symm)
      · have hj_eq : (eX w₁).1 = j₂.1 := (Prod.mk.inj hval).2
        exact False.elim
          (Finset.disjoint_left.mp Finset.disjoint_sdiff (eX w₁).2 (hj_eq ▸ j₂.2))
      · have hi : i₁ = i₂ := Fin.castSucc_inj.mp (Prod.mk.inj hval).1
        subst hi
        have hj_eq : j₁.1 = (eS i₁ l₂).1 := (Prod.mk.inj hval).2
        exact False.elim
          (Finset.disjoint_left.mp Finset.disjoint_sdiff (eS i₁ l₂).2 (hj_eq ▸ j₁.2))
      · exact False.elim (Fin.castSucc_ne_last i₁ (Prod.mk.inj hval).1)
      · have hi : i₁ = i₂ := Fin.castSucc_inj.mp (Prod.mk.inj hval).1
        subst hi
        rw [Subtype.ext (Prod.mk.inj hval).2]
      · exact False.elim (Fin.castSucc_ne_last i₁ (Prod.mk.inj hval).1)
      · exact False.elim (Fin.castSucc_ne_last i₂ (Prod.mk.inj hval).1.symm)
      · have hj_eq : j₁.1 = (eX w₂).1 := (Prod.mk.inj hval).2
        exact False.elim
          (Finset.disjoint_left.mp Finset.disjoint_sdiff (eX w₂).2 (hj_eq ▸ j₁.2))
      · exact False.elim (Fin.castSucc_ne_last i₂ (Prod.mk.inj hval).1.symm)
      · rw [Subtype.ext (Prod.mk.inj hval).2]
    · rintro ⟨⟨i, j⟩, hij⟩
      revert hij
      refine Fin.lastCases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i
      · have hjE : j ∈ E_grp (Fin.last g') := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩
        by_cases hjX : j ∈ X_set
        · exact ⟨Sum.inl (Sum.inr (eX.symm ⟨j, hjX⟩)), Subtype.ext (by simp [colFun])⟩
        · exact ⟨Sum.inr (Sum.inr ⟨j, Finset.mem_sdiff.mpr ⟨hjE, hjX⟩⟩), rfl⟩
      · have hjE : j ∈ E_grp i'.castSucc := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩
        by_cases hjS : j ∈ S_set i'
        · exact ⟨Sum.inl (Sum.inl (i', (eS i').symm ⟨j, hjS⟩)), Subtype.ext (by simp [colFun])⟩
        · exact ⟨Sum.inr (Sum.inl ⟨i', ⟨j, Finset.mem_sdiff.mpr ⟨hjE, hjS⟩⟩⟩), rfl⟩
  let eCol : dgPiv g' a t ⊕ dgRem T_sub Y_sub ≃ E := Equiv.ofBijective colFun hcol_bij
  let rowH_to : (Fin (g' + 1) × Fin a) ⊕ Fin h → dgPiv g' a t ⊕ Fin (h + a - t)
    | Sum.inl (i, l) =>
      Fin.lastCases (Sum.inl (Sum.inr (Sum.inl l))) (fun i' ↦ Sum.inl (Sum.inl (i', l))) i
    | Sum.inr k =>
      match (dgGlobalRowEquiv h a (g' + 1)).symm k with
      | Sum.inl l => Sum.inl (Sum.inr (Sum.inr l))
      | Sum.inr l => Sum.inr l
  let rowH_inv : dgPiv g' a t ⊕ Fin (h + a - t) → (Fin (g' + 1) × Fin a) ⊕ Fin h
    | Sum.inl (Sum.inl (i', l)) => Sum.inl (i'.castSucc, l)
    | Sum.inl (Sum.inr (Sum.inl l)) => Sum.inl (Fin.last g', l)
    | Sum.inl (Sum.inr (Sum.inr l)) => Sum.inr (dgGlobalRowEquiv h a (g' + 1) (Sum.inl l))
    | Sum.inr l => Sum.inr (dgGlobalRowEquiv h a (g' + 1) (Sum.inr l))
  let eRowH : (Fin (g' + 1) × Fin a) ⊕ Fin h ≃ dgPiv g' a t ⊕ Fin (h + a - t) :=
    { toFun := rowH_to
      invFun := rowH_inv
      left_inv := by
        rintro (⟨i, l⟩ | k)
        · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [rowH_to, rowH_inv]
        · rcases hk : (dgGlobalRowEquiv h a (g' + 1)).symm k with l | l
          · dsimp [rowH_to, rowH_inv]
            rw [hk]
            dsimp
            rw [← hk, Equiv.apply_symm_apply]
          · dsimp [rowH_to, rowH_inv]
            rw [hk]
            dsimp
            rw [← hk, Equiv.apply_symm_apply]
      right_inv := by
        rintro ((⟨i', l⟩ | (l | l)) | l) <;> simp [rowH_to, rowH_inv] }
  let A_S (i : Fin g') : Matrix (Fin a) (Fin a) K :=
    (dgLocalMatrix (a := a) K x i.castSucc).submatrix id (fun j ↦ (eS i j).1)
  let A_T (i : Fin g') : Matrix (Fin a) (T_sub i) K :=
    (dgLocalMatrix (a := a) K x i.castSucc).submatrix id (fun j ↦ j.1)
  let V_S (i : Fin g') : Matrix (Fin (t - a)) (Fin a) K :=
    (dgVandermondeBlock K x i.castSucc).submatrix id (fun j ↦ (eS i j).1)
  let V_T (i : Fin g') : Matrix (Fin (t - a)) (T_sub i) K :=
    (dgVandermondeBlock K x i.castSucc).submatrix id (fun j ↦ j.1)
  let A_X : Matrix (Fin a) (dgRowW a t) K :=
    (dgLocalMatrix (a := a) K x (Fin.last g')).submatrix id (fun j ↦ (eX j).1)
  let A_Y : Matrix (Fin a) Y_sub K :=
    (dgLocalMatrix (a := a) K x (Fin.last g')).submatrix id (fun j ↦ j.1)
  let V_X : Matrix (Fin (t - a)) (dgRowW a t) K :=
    (dgVandermondeBlock K x (Fin.last g')).submatrix id (fun j ↦ (eX j).1)
  let V_Y : Matrix (Fin (t - a)) Y_sub K :=
    (dgVandermondeBlock K x (Fin.last g')).submatrix id (fun j ↦ j.1)
  let W_X : Matrix (dgRowW a t) (dgRowW a t) K := Matrix.fromRows A_X V_X
  let W_Y : Matrix (dgRowW a t) Y_sub K := Matrix.fromRows A_Y V_Y
  let G_S (i : Fin g') : Matrix (Fin (h + a - t)) (Fin a) L :=
    (dgGabidulinBlock K L x b i.castSucc).submatrix id (fun j ↦ (eS i j).1)
  let G_T (i : Fin g') : Matrix (Fin (h + a - t)) (T_sub i) L :=
    (dgGabidulinBlock K L x b i.castSucc).submatrix id (fun j ↦ j.1)
  let G_X : Matrix (Fin (h + a - t)) (dgRowW a t) L :=
    (dgGabidulinBlock K L x b (Fin.last g')).submatrix id (fun j ↦ (eX j).1)
  let G_Y : Matrix (Fin (h + a - t)) Y_sub L :=
    (dgGabidulinBlock K L x b (Fin.last g')).submatrix id (fun j ↦ j.1)
  have hA_S : ∀ i : Fin g', IsUnit (A_S i) :=
    fun i ↦ isUnit_dgLocalMatrix_submatrix x i.castSucc (eS i)
  let eRowW : Fin t ≃ dgRowW a t :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (le_dgThreshold h a (g' + 1))))).symm
  have hWX_sub : W_X.submatrix eRowW eRowW =
      Matrix.of fun (r c : Fin t) ↦ x (Fin.last g', (eX (eRowW c)).1) ^ (r : ℕ) := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    rcases hr : eRowW r with l | l
    · have hr' : r = eRowW.symm (Sum.inl l) := by rw [← hr, Equiv.symm_apply_apply]
      have hr_val : (r : ℕ) = (l : ℕ) := by rw [hr']; simp [eRowW]
      rw [hr_val]
      rfl
    · have hr' : r = eRowW.symm (Sum.inr l) := by rw [← hr, Equiv.symm_apply_apply]
      have hr_val : (r : ℕ) = a + (l : ℕ) := by rw [hr']; simp [eRowW]
      rw [hr_val]
      rfl
  have hvX : Function.Injective (fun c : Fin t ↦ x (Fin.last g', (eX (eRowW c)).1)) := by
    intro c₁ c₂ hEq
    exact eRowW.injective (eX.injective (Subtype.ext (Prod.mk.inj (x.injective hEq)).2))
  have hWX_unit : IsUnit W_X :=
    (Matrix.isUnit_submatrix_equiv eRowW eRowW).mp
      (hWX_sub ▸ isUnit_pow_matrix_of_injective hvX)
  let C₁ (i : Fin g') : Matrix (Fin a) (T_sub i) K := -((A_S i)⁻¹ * A_T i)
  let V' (i : Fin g') : Matrix (Fin (t - a)) (T_sub i) K := V_T i + V_S i * C₁ i
  let V'' (i : Fin g') : Matrix (dgRowW a t) (T_sub i) K := Matrix.fromRows 0 (V' i)
  let C₂_T (i : Fin g') : Matrix (dgRowW a t) (T_sub i) K := -(W_X⁻¹ * V'' i)
  let C₂_Y : Matrix (dgRowW a t) Y_sub K := -(W_X⁻¹ * W_Y)
  let U := dgElimMat C₁ C₂_T C₂_Y
  let φ : K →+* L := algebraMap K L
  let H_blk : Matrix (dgPiv g' a t ⊕ Fin (h + a - t)) (dgPiv g' a t ⊕ dgRem T_sub Y_sub) L :=
    (dgParityCheckMatrix (h := h) K L x b).submatrix eRowH.symm (fun c ↦ (eCol c).1)
  let H_rowA := dgBlockRow
    (fun i' ↦ Matrix.of fun (i, l) j ↦ if i = i' then φ (A_S i' l j) else 0)
    (0 : Matrix (dgRowA g' a) (dgRowW a t) L)
    (fun i' ↦ Matrix.of fun (i, l) j ↦ if i = i' then φ (A_T i' l j) else 0)
    (0 : Matrix (dgRowA g' a) Y_sub L)
  let H_rowW := dgBlockRow
    (fun i' ↦ (Matrix.fromRows (0 : Matrix (Fin a) (Fin a) K) (V_S i')).map φ)
    (W_X.map φ)
    (fun i' ↦ (Matrix.fromRows (0 : Matrix (Fin a) (T_sub i') K) (V_T i')).map φ)
    (W_Y.map φ)
  let H_rowG := dgBlockRow G_S G_X G_T G_Y
  have hH_blk_eq : H_blk = Matrix.fromRows (Matrix.fromRows H_rowA H_rowW) H_rowG := by
    ext r c
    rcases r with (⟨i, l⟩ | (l | l)) | l <;> rcases c with (⟨i', j⟩ | w) | (⟨i', j⟩ | j)
    · simp only [H_blk, Matrix.submatrix_apply, eRowH, Equiv.coe_fn_symm_mk, rowH_inv, eCol,
        Equiv.ofBijective_apply, colFun, dgParityCheckMatrix_def, H_rowA, dgBlockRow, dgPivCols,
        Matrix.fromRows_apply_inl, Matrix.fromCols_apply_inl, Matrix.of_apply]
      by_cases hii : i = i'
      · subst hii
        simp [CodingTheory.lrcParityCheckMatrix_apply_inl_eq, dgLocalMatrixExt_apply, A_S, φ]
      · have hcast : i.castSucc ≠ i'.castSucc := fun h_eq ↦ hii (Fin.castSucc_inj.mp h_eq)
        simp [hii, CodingTheory.lrcParityCheckMatrix_apply_inl_ne _ _ hcast]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inl_ne _ _ (Fin.castSucc_ne_last i),
        H_rowA, dgBlockRow, dgPivCols]
    · simp only [H_blk, Matrix.submatrix_apply, eRowH, Equiv.coe_fn_symm_mk, rowH_inv, eCol,
        Equiv.ofBijective_apply, colFun, dgParityCheckMatrix_def, H_rowA, dgBlockRow, dgRemCols,
        Matrix.fromRows_apply_inl, Matrix.fromCols_apply_inr, Matrix.of_apply]
      by_cases hii : i = i'
      · subst hii
        simp [CodingTheory.lrcParityCheckMatrix_apply_inl_eq, dgLocalMatrixExt_apply, A_T, φ]
      · have hcast : i.castSucc ≠ i'.castSucc := fun h_eq ↦ hii (Fin.castSucc_inj.mp h_eq)
        simp [hii, CodingTheory.lrcParityCheckMatrix_apply_inl_ne _ _ hcast]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inl_ne _ _ (Fin.castSucc_ne_last i),
        H_rowA, dgBlockRow, dgRemCols]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inl_ne _ _ (Fin.castSucc_ne_last i').symm,
        H_rowW, dgBlockRow, dgPivCols]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inl_eq, dgLocalMatrixExt_apply,
        H_rowW, dgBlockRow, dgPivCols, W_X, A_X, φ]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inl_ne _ _ (Fin.castSucc_ne_last i').symm,
        H_rowW, dgBlockRow, dgRemCols]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inl_eq, dgLocalMatrixExt_apply,
        H_rowW, dgBlockRow, dgRemCols, W_Y, A_Y, φ]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inr, dgGlobalMatrix_apply_inl,
        H_rowW, dgBlockRow, dgPivCols, V_S, φ]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inr, dgGlobalMatrix_apply_inl,
        H_rowW, dgBlockRow, dgPivCols, W_X, V_X, φ]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inr, dgGlobalMatrix_apply_inl,
        H_rowW, dgBlockRow, dgRemCols, V_T, φ]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inr, dgGlobalMatrix_apply_inl,
        H_rowW, dgBlockRow, dgRemCols, W_Y, V_Y, φ]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inr, dgGlobalMatrix_apply_inr,
        H_rowG, dgBlockRow, dgPivCols, G_S]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inr, dgGlobalMatrix_apply_inr,
        H_rowG, dgBlockRow, dgPivCols, G_X]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inr, dgGlobalMatrix_apply_inr,
        H_rowG, dgBlockRow, dgRemCols, G_T]
    · simp [H_blk, eRowH, rowH_inv, eCol, colFun, dgParityCheckMatrix_def,
        CodingTheory.lrcParityCheckMatrix_apply_inr, dgGlobalMatrix_apply_inr,
        H_rowG, dgBlockRow, dgRemCols, G_Y]
  have hH_rowA_mul : H_rowA * U.map φ =
      Matrix.fromCols (Matrix.fromCols ((dgDiagLocal A_S).map φ) 0) 0 := by
    rw [dgBlockRow_mul_elimMat]
    have hT0 :
        (fun i' : Fin g' ↦
          (Matrix.of fun (i, l) j ↦ if i = i' then φ (A_T i' l j) else 0) +
          (Matrix.of fun (i, l) j ↦ if i = i' then φ (A_S i' l j) else 0) * (C₁ i').map φ +
          (0 : Matrix (dgRowA g' a) (dgRowW a t) L) * (C₂_T i').map φ) =
        fun i' ↦ (0 : Matrix (dgRowA g' a) (T_sub i') L) := by
      funext i'
      ext ⟨i, l⟩ j
      simp only [Matrix.zero_mul, add_zero, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.zero_apply]
      by_cases hii : i = i'
      · subst hii
        have hcancel :=
          congrFun (congrFun (map_add_mul_neg_inv_mul_eq_zero φ (N := A_T i) (hA_S i)) l) j
        simpa [Matrix.add_apply, Matrix.mul_apply, C₁] using hcancel
      · simp [hii]
    have hY0 : (0 : Matrix (dgRowA g' a) Y_sub L) +
        (0 : Matrix (dgRowA g' a) (dgRowW a t) L) * C₂_Y.map φ = 0 := by
      simp
    rw [hT0, hY0]
    dsimp [dgBlockRow]
    rw [dgRemCols_zero]
    ext ⟨i, l⟩ ((⟨i', j⟩ | w) | q)
    · simp only [Matrix.fromCols_apply_inl, dgPivCols, Matrix.of_apply, Matrix.map_apply,
        dgDiagLocal]
      split_ifs <;> simp
    · rfl
    · rfl
  have hV_step1 : ∀ i : Fin g',
      Matrix.fromRows (A_T i) (V_T i) + Matrix.fromRows (A_S i) (V_S i) * C₁ i = V'' i := by
    intro i
    rw [fromRows_mul, fromRows_add, add_mul_neg_inv_mul_eq_zero (hA_S i)]
  have hV_step1_H : ∀ i : Fin g',
      (Matrix.fromRows (0 : Matrix (Fin a) (T_sub i) K) (V_T i)).map φ +
        (Matrix.fromRows (0 : Matrix (Fin a) (Fin a) K) (V_S i)).map φ * (C₁ i).map φ =
      (V'' i).map φ := by
    intro i
    rw [← Matrix.map_mul]
    have hadd :
        ((Matrix.fromRows (0 : Matrix (Fin a) (T_sub i) K) (V_T i)) +
          (Matrix.fromRows (0 : Matrix (Fin a) (Fin a) K) (V_S i)) * C₁ i).map φ =
        (Matrix.fromRows (0 : Matrix (Fin a) (T_sub i) K) (V_T i)).map φ +
          ((Matrix.fromRows (0 : Matrix (Fin a) (Fin a) K) (V_S i)) * C₁ i).map φ := by
      ext r j
      simp [Matrix.map_apply]
    rw [← hadd, fromRows_mul, fromRows_add]
    simp [V'', V']
  have hH_rowW_mul : H_rowW * U.map φ =
      Matrix.fromCols
        (Matrix.fromCols
          ((dgJoinLocal fun i' ↦ Matrix.fromRows (0 : Matrix (Fin a) (Fin a) K) (V_S i')).map φ)
          (W_X.map φ))
        0 := by
    rw [dgBlockRow_mul_elimMat]
    have hT0 :
        (fun i' : Fin g' ↦
          (Matrix.fromRows (0 : Matrix (Fin a) (T_sub i') K) (V_T i')).map φ +
          (Matrix.fromRows (0 : Matrix (Fin a) (Fin a) K) (V_S i')).map φ * (C₁ i').map φ +
          W_X.map φ * (C₂_T i').map φ) =
        fun i' ↦ (0 : Matrix (dgRowW a t) (T_sub i') L) := by
      funext i'
      rw [hV_step1_H i']
      exact map_add_mul_neg_inv_mul_eq_zero φ hWX_unit
    have hY0 : W_Y.map φ + W_X.map φ * C₂_Y.map φ = 0 :=
      map_add_mul_neg_inv_mul_eq_zero φ hWX_unit
    rw [hT0, hY0]
    dsimp [dgBlockRow]
    rw [dgRemCols_zero, dgPivCols_eq_fromCols]
    congr 1
  let H₁₁ : Matrix (dgPiv g' a t) (dgPiv g' a t) L :=
    Matrix.fromBlocks
      ((dgDiagLocal A_S).map φ)
      0
      ((dgJoinLocal fun i' ↦ Matrix.fromRows (0 : Matrix (Fin a) (Fin a) K) (V_S i')).map φ)
      (W_X.map φ)
  let H₂₁ : Matrix (Fin (h + a - t)) (dgPiv g' a t) L := dgPivCols G_S G_X
  let M₄ : Matrix (Fin (h + a - t)) (dgRem T_sub Y_sub) L :=
    dgRemCols
      (fun i ↦ G_T i + G_S i * (C₁ i).map φ + G_X * (C₂_T i).map φ)
      (G_Y + G_X * C₂_Y.map φ)
  have hH_mul_U : H_blk * U.map φ = Matrix.fromBlocks H₁₁ 0 H₂₁ M₄ := by
    rw [hH_blk_eq, fromRows_mul, fromRows_mul, hH_rowA_mul, hH_rowW_mul]
    have htop :
        Matrix.fromRows
          (Matrix.fromCols (Matrix.fromCols ((dgDiagLocal A_S).map φ) 0) 0)
          (Matrix.fromCols
            (Matrix.fromCols
              ((dgJoinLocal fun i' ↦
                Matrix.fromRows (0 : Matrix (Fin a) (Fin a) K) (V_S i')).map φ)
              (W_X.map φ))
            0) =
        Matrix.fromCols H₁₁ (0 : Matrix (dgPiv g' a t) (dgRem T_sub Y_sub) L) := by
      ext (r | r) ((p | p) | q) <;> rfl
    rw [htop]
    have hbot : H_rowG * U.map φ = Matrix.fromCols H₂₁ M₄ := by
      dsimp [H_rowG, H₂₁, M₄]
      exact dgBlockRow_mul_elimMat φ G_S G_X G_T G_Y C₁ C₂_T C₂_Y
    rw [hbot, fromRows_fromCols_zero]
  have hH₁₁_inj : Function.Injective H₁₁.mulVecLin := by
    have hH₁₁_unit : IsUnit H₁₁ := by
      dsimp [H₁₁]
      rw [Matrix.isUnit_fromBlocks_zero₁₂]
      exact ⟨isUnit_map_of_isUnit φ (isUnit_dgDiagLocal hA_S),
        isUnit_map_of_isUnit φ hWX_unit⟩
    exact Matrix.mulVec_injective_of_isUnit hH₁₁_unit
  have hM₄_inj : Function.Injective M₄.mulVecLin := by
    rcases Nat.eq_zero_or_pos (h + a - t) with hrem0 | hrem_pos
    · have hempty : IsEmpty (dgRem T_sub Y_sub) := by
        refine ⟨fun q ↦ ?_⟩
        have hlt := (eRem.symm q).isLt
        omega
      intro v₁ v₂ _
      funext q
      exact False.elim (hempty.false q)
    · have hm_pos : 1 ≤ m :=
        (Nat.succ_le_of_lt hrem_pos).trans (sub_dgThreshold_le_dgExtDeg hg)
      have hm_eff : dgEffectiveDeg h a (g' + 1) = m := dgEffectiveDeg_eq_of_one_le hm_pos
      let b₀ : Module.Basis (Fin m) K L := b.reindex (finCongr hm_eff)
      have hb₀_beta : ∀ (i_grp : Fin (g' + 1)) (j_col : Fin r),
          dgBeta K L x b i_grp j_col = ∑ u : Fin m, x (i_grp, j_col) ^ (t + (u : ℕ)) • b₀ u := by
        intro i_grp j_col
        rw [dgBeta_def]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1
        dsimp [b₀]
        rw [Module.Basis.reindex_apply]
        congr 1
      let eRowF : Fin (t + m) ≃ dgRowW a t ⊕ Fin m :=
        finSumFinEquiv.symm.trans (Equiv.sumCongr eRowW (Equiv.refl (Fin m)))
      have hcard_F : Fintype.card (Fin (t + m)) =
          Fintype.card (dgPiv g' a t ⊕ dgRem T_sub Y_sub) := by
        rw [Fintype.card_fin, Fintype.card_congr eCol, Fintype.card_coe, hE.1]
        exact (dgThreshold_add_dgExtDeg hg).trans (add_comm _ _)
      let eColF : Fin (t + m) ≃ dgPiv g' a t ⊕ dgRem T_sub Y_sub :=
        Fintype.equivOfCardEq hcard_F
      let F_mat : Matrix (dgRowW a t ⊕ Fin m) (dgPiv g' a t ⊕ dgRem T_sub Y_sub) K :=
        Matrix.of fun r c ↦ x (eCol c).1 ^ (eRowF.symm r : ℕ)
      have hF_sub : F_mat.submatrix eRowF eColF =
          Matrix.of fun (r c : Fin (t + m)) ↦ x (eCol (eColF c)).1 ^ (r : ℕ) := by
        ext r c
        simp [F_mat]
      have hvF : Function.Injective (fun c : Fin (t + m) ↦ x (eCol (eColF c)).1) := by
        intro c₁ c₂ hEq
        exact eColF.injective (eCol.injective (Subtype.ext (x.injective hEq)))
      have hFU_unit : IsUnit ((F_mat * U).submatrix eRowF eColF) := by
        rw [← Matrix.submatrix_mul_equiv F_mat U eRowF eColF eColF]
        refine IsUnit.mul ?_ ?_
        · rw [hF_sub]
          exact isUnit_pow_matrix_of_injective hvF
        · exact (Matrix.isUnit_submatrix_equiv eColF eColF).mpr (isUnit_dgElimMat C₁ C₂_T C₂_Y)
      let B_S (i : Fin g') : Matrix (Fin m) (Fin a) K :=
        Matrix.of fun u j ↦ x (i.castSucc, (eS i j).1) ^ (t + (u : ℕ))
      let B_X : Matrix (Fin m) (dgRowW a t) K :=
        Matrix.of fun u w ↦ x (Fin.last g', (eX w).1) ^ (t + (u : ℕ))
      let B_T (i : Fin g') : Matrix (Fin m) (T_sub i) K :=
        Matrix.of fun u j ↦ x (i.castSucc, j.1) ^ (t + (u : ℕ))
      let B_Y : Matrix (Fin m) Y_sub K :=
        Matrix.of fun u j ↦ x (Fin.last g', j.1) ^ (t + (u : ℕ))
      let F_rowW := dgBlockRow
        (fun i' ↦ Matrix.fromRows (A_S i') (V_S i'))
        W_X
        (fun i' ↦ Matrix.fromRows (A_T i') (V_T i'))
        W_Y
      let F_rowB := dgBlockRow B_S B_X B_T B_Y
      have hF_eq : F_mat = Matrix.fromRows F_rowW F_rowB := by
        ext r c
        rcases r with (l | l) | u
        · have hr_val : (eRowF.symm (Sum.inl (Sum.inl l)) : ℕ) = (l : ℕ) := by
            simp [eRowF, eRowW]
          rcases c with (⟨i', j⟩ | w) | (⟨i', j⟩ | j) <;>
            simp [F_mat, hr_val, eCol, colFun, F_rowW, dgBlockRow, dgPivCols, dgRemCols,
              W_X, W_Y, A_S, A_X, A_T, A_Y]
        · have hr_val : (eRowF.symm (Sum.inl (Sum.inr l)) : ℕ) = a + (l : ℕ) := by
            simp [eRowF, eRowW]
          rcases c with (⟨i', j⟩ | w) | (⟨i', j⟩ | j) <;>
            simp [F_mat, hr_val, eCol, colFun, F_rowW, dgBlockRow, dgPivCols, dgRemCols,
              W_X, W_Y, V_S, V_X, V_T, V_Y]
        · have hr_val : (eRowF.symm (Sum.inr u) : ℕ) = t + (u : ℕ) := by
            simp [eRowF]
          rcases c with (⟨i', j⟩ | w) | (⟨i', j⟩ | j) <;>
            simp [F_mat, hr_val, eCol, colFun, F_rowB, dgBlockRow, dgPivCols, dgRemCols,
              B_S, B_X, B_T, B_Y]
      let F₁₁ : Matrix (dgRowW a t) (dgPiv g' a t) K :=
        dgPivCols (fun i' ↦ Matrix.fromRows (A_S i') (V_S i')) W_X
      let F₂₁ : Matrix (Fin m) (dgPiv g' a t) K := dgPivCols B_S B_X
      let M₅ : Matrix (Fin m) (dgRem T_sub Y_sub) K :=
        dgRemCols (fun i ↦ B_T i + B_S i * C₁ i + B_X * C₂_T i) (B_Y + B_X * C₂_Y)
      have hFU_blocks : F_mat * U = Matrix.fromBlocks F₁₁ 0 F₂₁ M₅ := by
        have hU_map : U = U.map (RingHom.id K) := by
          ext p q
          rfl
        rw [hF_eq, hU_map, fromRows_mul]
        have hW : F_rowW * U.map (RingHom.id K) = Matrix.fromCols F₁₁ 0 := by
          change dgBlockRow (fun i' ↦ Matrix.fromRows (A_S i') (V_S i')) W_X
              (fun i' ↦ Matrix.fromRows (A_T i') (V_T i')) W_Y *
            (dgElimMat C₁ C₂_T C₂_Y).map (RingHom.id K) = Matrix.fromCols F₁₁ 0
          rw [dgBlockRow_mul_elimMat (RingHom.id K)]
          have hT0 :
              (fun i' : Fin g' ↦
                Matrix.fromRows (A_T i') (V_T i') +
                Matrix.fromRows (A_S i') (V_S i') * (C₁ i').map (RingHom.id K) +
                W_X * (C₂_T i').map (RingHom.id K)) =
              fun i' ↦ (0 : Matrix (dgRowW a t) (T_sub i') K) := by
            funext i'
            have hmap1 : (C₁ i').map (RingHom.id K) = C₁ i' := by ext p q; rfl
            have hmap2 : (C₂_T i').map (RingHom.id K) = C₂_T i' := by ext p q; rfl
            rw [hmap1, hmap2, hV_step1 i']
            exact add_mul_neg_inv_mul_eq_zero hWX_unit
          have hY0 : W_Y + W_X * C₂_Y.map (RingHom.id K) = 0 := by
            have hmap : C₂_Y.map (RingHom.id K) = C₂_Y := by ext p q; rfl
            rw [hmap]
            exact add_mul_neg_inv_mul_eq_zero hWX_unit
          rw [hT0, hY0]
          dsimp [dgBlockRow, F₁₁]
          rw [dgRemCols_zero]
        have hB : F_rowB * U.map (RingHom.id K) = Matrix.fromCols F₂₁ M₅ := by
          change dgBlockRow B_S B_X B_T B_Y * (dgElimMat C₁ C₂_T C₂_Y).map (RingHom.id K) =
            Matrix.fromCols F₂₁ M₅
          rw [dgBlockRow_mul_elimMat (RingHom.id K)]
          ext r (p | (⟨i, j⟩ | j)) <;> rfl
        rw [hW, hB, fromRows_fromCols_zero]
      have hM₅_inj : Function.Injective M₅.mulVecLin := by
        intro v₁ v₂ hEq
        have hv0 : M₅ *ᵥ (v₁ - v₂) = 0 := by
          rw [Matrix.mulVec_sub]
          exact sub_eq_zero.mpr hEq
        let w : dgPiv g' a t ⊕ dgRem T_sub Y_sub → K := Sum.elim 0 (v₁ - v₂)
        have hw0 : (F_mat * U) *ᵥ w = 0 := by
          rw [hFU_blocks, Matrix.fromBlocks_mulVec]
          simp [w, hv0]
        have hsub0 : (F_mat * U).submatrix eRowF eColF *ᵥ (w ∘ eColF) = 0 := by
          rw [Matrix.submatrix_mulVec_equiv]
          have hcomp : (w ∘ eColF) ∘ eColF.symm = w := by
            funext c
            simp
          rw [hcomp, hw0]
          rfl
        have hcomp0 : w ∘ eColF = 0 :=
          Matrix.mulVec_injective_of_isUnit hFU_unit (hsub0.trans (Matrix.mulVec_zero _).symm)
        funext q
        have hq := congrFun hcomp0 (eColF.symm (Sum.inr q))
        simp only [Function.comp_apply, Equiv.apply_symm_apply, w, Sum.elim_inr,
          Pi.zero_apply, Pi.sub_apply] at hq
        exact sub_eq_zero.mp hq
      let β'' : dgRem T_sub Y_sub → L := fun q ↦ ∑ u : Fin m, M₅ u q • b₀ u
      have hβ''_li : LinearIndependent K β'' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum_b : ∑ u : Fin m, (M₅ *ᵥ c) u • b₀ u = 0 := by
          calc
            ∑ u : Fin m, (M₅ *ᵥ c) u • b₀ u
                = ∑ u : Fin m, ∑ q : dgRem T_sub Y_sub, (M₅ u q * c q) • b₀ u := by
                  refine Finset.sum_congr rfl fun u _ ↦ ?_
                  rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
            _ = ∑ q : dgRem T_sub Y_sub, ∑ u : Fin m, c q • (M₅ u q • b₀ u) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
                  rw [mul_comm, mul_smul]
            _ = ∑ q : dgRem T_sub Y_sub, c q • β'' q := by
                  refine Finset.sum_congr rfl fun q _ ↦ ?_
                  rw [← Finset.smul_sum]
            _ = 0 := hc
        have hMv : M₅ *ᵥ c = 0 := by
          ext u
          exact Fintype.linearIndependent_iff.mp b₀.linearIndependent (M₅ *ᵥ c) hsum_b u
        intro q
        exact congrFun (hM₅_inj (hMv.trans (Matrix.mulVec_zero _).symm)) q
      have hM₄_moore : M₄.submatrix id eRem =
          FiniteField.mooreMatrix K L (h + a - t) (β'' ∘ eRem) := by
        ext l k
        simp only [Matrix.submatrix_apply, id_eq, FiniteField.mooreMatrix_apply,
          Function.comp_apply]
        let Frob : L →ₐ[K] L := (FiniteField.frobeniusAlgHom K L) ^ (l : ℕ)
        have hFrob_eq : ∀ y : L, y ^ (Fintype.card K ^ (l : ℕ)) = Frob y := by
          intro y
          dsimp [Frob]
          rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]
        rw [hFrob_eq]
        rcases hq : eRem k with ⟨i, j⟩ | j
        · have hβ_inl : β'' (Sum.inl ⟨i, j⟩) =
              dgBeta K L x b i.castSucc j.1 +
                ∑ s : Fin a, C₁ i s j • dgBeta K L x b i.castSucc (eS i s).1 +
                ∑ w : dgRowW a t, C₂_T i w j • dgBeta K L x b (Fin.last g') (eX w).1 := by
            dsimp [β'', M₅, dgRemCols]
            have hterm : ∀ u : Fin m,
                (B_T i u j + (B_S i * C₁ i) u j + (B_X * C₂_T i) u j) • b₀ u =
                  B_T i u j • b₀ u +
                    ∑ s : Fin a, C₁ i s j • (B_S i u s • b₀ u) +
                    ∑ w : dgRowW a t, C₂_T i w j • (B_X u w • b₀ u) := by
              intro u
              rw [add_smul, add_smul, Matrix.mul_apply, Matrix.mul_apply,
                Finset.sum_smul, Finset.sum_smul]
              congr 1
              · congr 1
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [mul_comm, mul_smul]
              · refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [mul_comm, mul_smul]
            simp_rw [hterm, Finset.sum_add_distrib]
            congr 1
            · congr 1
              · rw [hb₀_beta]
                rfl
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [← Finset.smul_sum, hb₀_beta]
                rfl
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [← Finset.smul_sum, hb₀_beta]
              rfl
          have hFrob_smul : ∀ (c : K) (y : L),
              Frob (c • y) = algebraMap K L c * y ^ (Fintype.card K ^ (l : ℕ)) := by
            intro c y
            rw [map_smul, Algebra.smul_def, hFrob_eq]
          rw [hβ_inl, map_add, map_add, map_sum, map_sum]
          simp only [hFrob_smul, ← hFrob_eq]
          simp only [M₄, dgRemCols, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
            Matrix.map_apply, G_T, G_S, G_X, Matrix.submatrix_apply, id_eq,
            dgGabidulinBlock_apply, φ]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
          · refine Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
        · have hβ_inr : β'' (Sum.inr j) =
              dgBeta K L x b (Fin.last g') j.1 +
                ∑ w : dgRowW a t, C₂_Y w j • dgBeta K L x b (Fin.last g') (eX w).1 := by
            dsimp [β'', M₅, dgRemCols]
            have hterm : ∀ u : Fin m,
                (B_Y u j + (B_X * C₂_Y) u j) • b₀ u =
                  B_Y u j • b₀ u + ∑ w : dgRowW a t, C₂_Y w j • (B_X u w • b₀ u) := by
              intro u
              rw [add_smul, Matrix.mul_apply, Finset.sum_smul]
              congr 1
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [mul_comm, mul_smul]
            simp_rw [hterm, Finset.sum_add_distrib]
            congr 1
            · rw [hb₀_beta]
              rfl
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [← Finset.smul_sum, hb₀_beta]
              rfl
          have hFrob_smul : ∀ (c : K) (y : L),
              Frob (c • y) = algebraMap K L c * y ^ (Fintype.card K ^ (l : ℕ)) := by
            intro c y
            rw [map_smul, Algebra.smul_def, hFrob_eq]
          rw [hβ_inr, map_add, map_sum]
          simp only [hFrob_smul, ← hFrob_eq]
          simp only [M₄, dgRemCols, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
            Matrix.map_apply, G_Y, G_X, Matrix.submatrix_apply, id_eq,
            dgGabidulinBlock_apply, φ]
          congr 1
          refine Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
      have hM₄_unit : IsUnit (M₄.submatrix id eRem) := by
        rw [hM₄_moore]
        exact FiniteField.isUnit_mooreMatrix_of_linearIndependent
          (hβ''_li.comp eRem eRem.injective)
      exact injective_mulVec_of_isUnit_submatrix (Equiv.refl _) eRem hM₄_unit
  have hHU_inj : Function.Injective (H_blk * U.map φ).mulVecLin := by
    rw [hH_mul_U]
    exact injective_mulVec_fromBlocks_zero₁₂ hH₁₁_inj hM₄_inj
  have hH_inj : Function.Injective H_blk.mulVecLin := by
    obtain ⟨u, hu⟩ := isUnit_map_of_isUnit φ (isUnit_dgElimMat C₁ C₂_T C₂_Y)
    intro w₁ w₂ hEq
    have hw : H_blk *ᵥ (w₁ - w₂) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hEq
    let u_inv : Matrix (dgPiv g' a t ⊕ dgRem T_sub Y_sub)
        (dgPiv g' a t ⊕ dgRem T_sub Y_sub) L := ↑u⁻¹
    let w' := u_inv *ᵥ (w₁ - w₂)
    have hw' : (H_blk * U.map φ) *ᵥ w' = 0 := by
      dsimp [w', u_inv]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hu, u.mul_inv, Matrix.mul_one, hw]
    have hw'_zero : w' = 0 := hHU_inj (hw'.trans (Matrix.mulVec_zero _).symm)
    have hw_zero : w₁ - w₂ = 0 := by
      calc
        w₁ - w₂ = (1 : Matrix _ _ L) *ᵥ (w₁ - w₂) := (Matrix.one_mulVec _).symm
        _ = (↑u * u_inv) *ᵥ (w₁ - w₂) := by
          dsimp [u_inv]
          rw [u.mul_inv]
        _ = ↑u *ᵥ w' := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hw'_zero, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hw_zero
  rw [Fintype.linearIndependent_iff]
  intro c hc e
  let w : dgPiv g' a t ⊕ dgRem T_sub Y_sub → L := fun p ↦ c (eCol p)
  have hw0 : H_blk *ᵥ w = 0 := by
    ext r
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hrow := congrFun hc (eRowH.symm r)
    rw [Finset.sum_apply, Pi.zero_apply] at hrow
    rw [← hrow]
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans
      (Equiv.sum_comp eCol fun q : E ↦
        c q • (dgParityCheckMatrix (h := h) K L x b).col q.1 (eRowH.symm r))
    simp only [H_blk, Matrix.submatrix_apply, w, Matrix.col_apply, smul_eq_mul]
    exact mul_comm _ _
  have hw_eq : w = 0 := hH_inj (hw0.trans (Matrix.mulVec_zero _).symm)
  have hval := congrFun hw_eq (eCol.symm e)
  simpa [w] using hval

/-- The columns of the Dhar–Gopi parity-check matrix `dgParityCheckMatrix` indexed by any local
erasure pattern `E` of size `g * a + h` are linearly independent over `L` whenever `1 ≤ g`. -/
theorem linearIndependent_col_dgParityCheckMatrix
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (hg : 1 ≤ g)
    (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L)
    {E : Finset (Fin g × Fin r)}
    (hE : CodingTheory.IsLocalErasureFinset g r a h E) :
    LinearIndependent L (fun e : E ↦ (dgParityCheckMatrix (h := h) K L x b).col e) := by
  classical
  rcases g with _ | g'
  · omega
  obtain ⟨i₀, hi₀⟩ := exists_group_card_dgThreshold_le hg hE
  let σ : Fin (g' + 1) ≃ Fin (g' + 1) := Equiv.swap (Fin.last g') i₀
  let π : Fin (g' + 1) × Fin r ≃ Fin (g' + 1) × Fin r :=
    Equiv.prodCongr σ (Equiv.refl (Fin r))
  let x' : Fin (g' + 1) × Fin r ↪ K := π.toEmbedding.trans x
  let E' : Finset (Fin (g' + 1) × Fin r) := E.map π.symm.toEmbedding
  have hmemE' : ∀ p : Fin (g' + 1) × Fin r, p ∈ E' ↔ π p ∈ E := by
    intro p
    simp only [E', Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hp ↦ ⟨π p, hp, π.symm_apply_apply p⟩⟩
    rintro ⟨q, hq, rfl⟩
    rw [π.apply_symm_apply]
    exact hq
  have hfilter : ∀ i : Fin (g' + 1),
      (Finset.univ.filter fun j : Fin r ↦ (i, j) ∈ E') =
        (Finset.univ.filter fun j : Fin r ↦ (σ i, j) ∈ E) := by
    intro i
    ext j
    simp [hmemE', π]
  have hE' : CodingTheory.IsLocalErasureFinset (g' + 1) r a h E' := by
    refine ⟨?_, ?_⟩
    · rw [Finset.card_map, hE.1]
    · intro i
      rw [hfilter i]
      exact hE.2 (σ i)
  have hlast' : dgThreshold h a (g' + 1) ≤
      (Finset.univ.filter fun j : Fin r ↦ (Fin.last g', j) ∈ E').card := by
    rw [hfilter (Fin.last g')]
    simpa [σ] using hi₀
  have hli' := linearIndependent_col_dgParityCheckMatrix_of_last x' b hE' hlast'
  let eRowPerm : (Fin (g' + 1) × Fin a) ⊕ Fin h ≃ (Fin (g' + 1) × Fin a) ⊕ Fin h :=
    Equiv.sumCongr (Equiv.prodCongr σ (Equiv.refl (Fin a))) (Equiv.refl (Fin h))
  have hmat_eq : ∀ (row : (Fin (g' + 1) × Fin a) ⊕ Fin h) (p : Fin (g' + 1) × Fin r),
      dgParityCheckMatrix (h := h) K L x' b row p =
        dgParityCheckMatrix (h := h) K L x b (eRowPerm row) (π p) := by
    intro row p
    rcases p with ⟨i, j⟩
    rcases row with ⟨i', l⟩ | k
    · simp only [dgParityCheckMatrix_def, CodingTheory.lrcParityCheckMatrix_def,
        Matrix.fromRows_apply_inl, Matrix.of_apply, eRowPerm, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.prodCongr_apply, π]
      by_cases hii : i' = i
      · subst hii
        simp [x', π]
      · have hσ : σ i' ≠ σ i := fun h_eq ↦ hii (σ.injective h_eq)
        simp [hii, hσ]
    · simp only [dgParityCheckMatrix_def, CodingTheory.lrcParityCheckMatrix_def,
        Matrix.fromRows_apply_inr, Matrix.of_apply, eRowPerm, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.refl_apply, π, dgGlobalMatrix_def, Matrix.submatrix_apply, id_eq]
      rcases (dgGlobalRowEquiv h a (g' + 1)).symm k with l | l
      · simp [dgVandermondeBlock_def, x', π]
      · simp [dgGabidulinBlock_def, FiniteField.mooreMatrix_def, dgBeta_def, x', π]
  let eBij : E' ≃ E :=
    { toFun := fun p ↦ ⟨π p.1, (hmemE' p.1).mp p.2⟩
      invFun := fun p ↦
        ⟨π.symm p.1, (hmemE' (π.symm p.1)).mpr (by rw [π.apply_symm_apply]; exact p.2)⟩
      left_inv := fun p ↦ Subtype.ext (π.symm_apply_apply p.1)
      right_inv := fun p ↦ Subtype.ext (π.apply_symm_apply p.1) }
  rw [Fintype.linearIndependent_iff] at hli' ⊢
  intro c hc e
  have hc' : ∑ p : E', c (eBij p) • (dgParityCheckMatrix (h := h) K L x' b).col p.1 = 0 := by
    ext row
    rw [Finset.sum_apply]
    have hrow := congrFun hc (eRowPerm row)
    rw [Finset.sum_apply, Pi.zero_apply] at hrow
    rw [Pi.zero_apply, ← hrow]
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans
      (Equiv.sum_comp eBij fun q : E ↦
        c q • (dgParityCheckMatrix (h := h) K L x b).col q.1 (eRowPerm row))
    simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul, eBij, Equiv.coe_fn_mk]
    rw [hmat_eq row p.1]
  have hzero := hli' (fun p : E' ↦ c (eBij p)) hc' (eBij.symm e)
  rw [Equiv.apply_symm_apply] at hzero
  exact hzero

/-- Every square `(g * a + h) × (g * a + h)` submatrix of `dgParityCheckMatrix` indexed by a
local erasure pattern `E` is invertible over `L` whenever `1 ≤ g`. -/
theorem isUnit_dgParityCheckMatrix_submatrix
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (hg : 1 ≤ g)
    (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L)
    {E : Finset (Fin g × Fin r)}
    (hE : CodingTheory.IsLocalErasureFinset g r a h E)
    (e : Fin (g * a + h) ≃ E) :
    IsUnit ((dgParityCheckMatrix (h := h) K L x b).submatrix
      (CodingTheory.lrcRowEquiv g a h).symm (fun k ↦ (e k).1)) :=
  (CodingTheory.linearIndependent_col_lrcParityCheckMatrix_iff_isUnit
    (dgLocalMatrixExt (a := a) K L x) (dgGlobalMatrix (h := h) K L x b) e).mp
    (linearIndependent_col_dgParityCheckMatrix hg x b hE)

end HeavyGroupProof

end Papers.arxiv_2212_12123
