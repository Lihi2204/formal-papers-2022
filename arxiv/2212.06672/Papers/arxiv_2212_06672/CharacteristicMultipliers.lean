module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dina A. Grechko, Vladimir N. Belykh, Nikita
   V. Barabash, "Existence of an attractor and Horseshoe in multidimensional H\'{e}non map",
   arXiv:2212.06672, https://arxiv.org/abs/2212.06672. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06672.MapAndAuxiliary
public import PaperLib.Dynamics.DiscreteStability.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Characteristic Polynomial and Multipliers of the Multidimensional Hénon-Like Map

This module formalizes the Jacobi matrix, characteristic polynomial $\Delta_{n+1}(s)$, recurrence
relation, explicit closed-form characteristic polynomial, and $b = 0$ spectral reduction for the
$(n + 1)$-dimensional Hénon-like map $T$ from Section 6.1 (and the $b = 0$ characteristic
polynomial from Section 6.2) of Grechko–Belykh–Barabash (`arXiv:2212.06672`).

## Main declarations

- `Papers.arxiv_2212_06672.stateEquiv`,
  `Papers.arxiv_2212_06672.stateContinuousLinearEquiv`,
  `Papers.arxiv_2212_06672.stateHomeomorph`,
  `Papers.arxiv_2212_06672.henonMapFin`: coordinate identification
  $\mathbb{R} \times \mathbb{R}^n \simeq \mathbb{R}^{n+1}$ and the induced map $T$ on
  `Fin (n + 1) → ℝ`.
- `Papers.arxiv_2212_06672.henonJacobianMatrix`,
  `Papers.arxiv_2212_06672.hasFDerivAt_henonMapFin`,
  `Papers.arxiv_2212_06672.jacobianMatrix_henonMapFin`: the $(n + 1) \times (n + 1)$ Jacobi
  matrix $J(x)$ of $T$ and its identification with `Dynamics.jacobianMatrix`.
- `Papers.arxiv_2212_06672.deltaMatrix`, `Papers.arxiv_2212_06672.deltaPoly`,
  `Papers.arxiv_2212_06672.deltaPoly_eq_neg_one_pow_charpoly`: the characteristic matrix
  $J - sE$, its determinant $\Delta_{n+1}(s)$, and the sign relation to `Matrix.charpoly`.
- `Papers.arxiv_2212_06672.deltaPoly_one`, `Papers.arxiv_2212_06672.deltaPoly_two`,
  `Papers.arxiv_2212_06672.deltaPoly_recurrence`,
  `Papers.arxiv_2212_06672.deltaPoly_closed_form`,
  `Papers.arxiv_2212_06672.charpoly_henonJacobianMatrix_eq`: base cases $\Delta_2, \Delta_3$,
  recurrence relation, and closed-form formula for $(-1)^{n+1} \Delta_{n+1}(s)$ and `charpoly`.
- `Papers.arxiv_2212_06672.deltaPoly_b_zero`,
  `Papers.arxiv_2212_06672.charpoly_henonJacobianMatrix_b_zero`,
  `Papers.arxiv_2212_06672.complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero`,
  `Papers.arxiv_2212_06672.isDiscreteHyperbolic_toLin'_henonJacobianMatrix_b_zero_iff`,
  `Papers.arxiv_2212_06672.isDiscreteAttracting_toLin'_henonJacobianMatrix_b_zero_iff`,
  `Papers.arxiv_2212_06672.isDiscreteSaddle_toLin'_henonJacobianMatrix_b_zero_iff`:
  factorization $s^n(s - f'_x)$, spectrum $\{0, f'_x\}$, and stability classification at $b = 0$.

## Source correspondence

Corresponds to `ms.tex` Section 6.1 and
the $b = 0$ characteristic polynomial in
Section 6.2.

## Formalization Notes

- At `b = 0`, `ms.tex` line 619 writes
  $\Delta_{n+1} = s^n(s - f'_x)$, omitting the factor $(-1)^{n+1}$ (which equals $-1$ for even
  $n$). The exact sign-corrected determinant formula
  $\Delta_{n+1}(s) = (-1)^{n+1} s^n(s - f'_x)$ is proved in `deltaPoly_b_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2212_06672

open Matrix Polynomial

/-! ### Coordinate equivalence, `henonMapFin`, and Jacobi matrix -/

/-- Linear equivalence $\mathbb{R} \times \mathbb{R}^n \simeq_{\mathbb{R}} \mathbb{R}^{n+1}$
sending $(x, y)$ to `Fin.cons x y` and $v$ to $(v_0, \mathrm{tail}(v))$. -/
def stateEquiv (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  Fin.consLinearEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝ)

/-- Definitional equality for `stateEquiv`. -/
lemma stateEquiv_def (n : ℕ) :
    stateEquiv n = Fin.consLinearEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝ) :=
  rfl

/-- Evaluation of `stateEquiv` via `Fin.cons`. -/
@[simp]
lemma stateEquiv_apply (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    stateEquiv n p = Fin.cons p.1 p.2 :=
  rfl

/-- Evaluation of `(stateEquiv n).symm` via `Fin.tail`. -/
@[simp]
lemma stateEquiv_symm_apply (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (stateEquiv n).symm v = (v 0, Fin.tail v) :=
  rfl

/-- Continuous linear equivalence $\mathbb{R} \times \mathbb{R}^n \simeq_L \mathbb{R}^{n+1}$
underlying `stateEquiv`. -/
def stateContinuousLinearEquiv (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ)

/-- Definitional equality for `stateContinuousLinearEquiv`. -/
lemma stateContinuousLinearEquiv_def (n : ℕ) :
    stateContinuousLinearEquiv n = Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ) :=
  rfl

/-- The underlying linear equivalence of `stateContinuousLinearEquiv` is `stateEquiv`. -/
lemma stateContinuousLinearEquiv_toLinearEquiv (n : ℕ) :
    (stateContinuousLinearEquiv n).toLinearEquiv = stateEquiv n :=
  rfl

/-- Evaluation of `stateContinuousLinearEquiv` via `Fin.cons`. -/
@[simp]
lemma stateContinuousLinearEquiv_apply (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    stateContinuousLinearEquiv n p = Fin.cons p.1 p.2 :=
  rfl

/-- Evaluation of `(stateContinuousLinearEquiv n).symm` via `Fin.tail`. -/
@[simp]
lemma stateContinuousLinearEquiv_symm_apply (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (stateContinuousLinearEquiv n).symm v = (v 0, Fin.tail v) :=
  rfl

/-- Homeomorphism $\mathbb{R} \times \mathbb{R}^n \simeq_t \mathbb{R}^{n+1}$ induced by
`stateContinuousLinearEquiv`. -/
def stateHomeomorph (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ₜ (Fin (n + 1) → ℝ) :=
  (stateContinuousLinearEquiv n).toHomeomorph

/-- Definitional equality for `stateHomeomorph`. -/
lemma stateHomeomorph_def (n : ℕ) :
    stateHomeomorph n = (stateContinuousLinearEquiv n).toHomeomorph :=
  rfl

/-- Evaluation of `stateHomeomorph` via `Fin.cons`. -/
@[simp]
lemma stateHomeomorph_apply (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    stateHomeomorph n p = Fin.cons p.1 p.2 :=
  rfl

/-- Evaluation of `(stateHomeomorph n).symm` via `Fin.tail`. -/
@[simp]
lemma stateHomeomorph_symm_apply (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (stateHomeomorph n).symm v = (v 0, Fin.tail v) :=
  rfl

/-- The $(n + 1)$-dimensional Hénon-like map transported along `stateEquiv n` to
`Fin (n + 1) → ℝ`. -/
def henonMapFin (n : ℕ) (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  stateEquiv n (henonMap n f b a ((stateEquiv n).symm v))

/-- Definitional equality for `henonMapFin`. -/
lemma henonMapFin_def (n : ℕ) (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (v : Fin (n + 1) → ℝ) :
    henonMapFin n f b a v = stateEquiv n (henonMap n f b a ((stateEquiv n).symm v)) :=
  rfl

/-- Conjugacy identity relating `henonMapFin` and `henonMap` via `stateEquiv`. -/
lemma henonMapFin_conj (n : ℕ) (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (p : ℝ × (Fin n → ℝ)) :
    henonMapFin n f b a (stateEquiv n p) = stateEquiv n (henonMap n f b a p) := by
  simp [henonMapFin]

/-- Zeroth coordinate of `henonMapFin`. -/
@[simp]
lemma henonMapFin_zero (n : ℕ) (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (v : Fin (n + 1) → ℝ) :
    henonMapFin n f b a v 0 = f (v 0) + ∑ i : Fin n, v i.succ := by
  simp [henonMapFin, Fin.tail]

private lemma succ_zero_eq_one' (n : ℕ) [NeZero n] :
    (0 : Fin n).succ = (1 : Fin (n + 1)) := by
  ext
  simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ (NeZero.pos n))]

/-- First shifted coordinate of `henonMapFin`. -/
@[simp]
lemma henonMapFin_one (n : ℕ) [NeZero n] (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (v : Fin (n + 1) → ℝ) :
    henonMapFin n f b a v 1 = b * v 0 := by
  rw [← succ_zero_eq_one' n, henonMapFin, stateEquiv_apply, Fin.cons_succ]
  simp

/-- Remaining shifted coordinates of `henonMapFin`. -/
@[simp]
lemma henonMapFin_succ_succ (n : ℕ) (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (v : Fin (n + 1) → ℝ) (i : Fin (n - 1)) :
    henonMapFin n f b a v ⟨i.val + 2, by omega⟩ = a i * v ⟨i.val + 1, by omega⟩ := by
  have hi_lt : i.val + 1 < n := by omega
  have hmk : (⟨i.val + 2, by omega⟩ : Fin (n + 1)) = (⟨i.val + 1, hi_lt⟩ : Fin n).succ :=
    Fin.ext rfl
  rw [hmk, henonMapFin, stateEquiv_apply, Fin.cons_succ, stateEquiv_symm_apply,
    henonMap_snd_succ]
  simp [Fin.tail]

/-- Continuity of `henonMapFin` when `f` is continuous. -/
theorem continuous_henonMapFin {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    (b : ℝ) (a : Fin (n - 1) → ℝ) :
    Continuous (henonMapFin n f b a) := by
  change Continuous (fun v ↦
    stateHomeomorph n (henonMap n f b a ((stateHomeomorph n).symm v)))
  exact (stateHomeomorph n).continuous.comp
    ((continuous_henonMap hf b a).comp (stateHomeomorph n).symm.continuous)

/-- The $(n + 1) \times (n + 1)$ Jacobi matrix $J$ of `henonMapFin`:
row `0` is $(f'_x, 1, \dots, 1)$, entry $(1, 0)$ is $b$, subdiagonal entries $(i + 2, i + 1)$ are
$a_i$, and all other entries vanish. -/
def henonJacobianMatrix (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then
      if j.val = 0 then dfx else 1
    else if i.val = 1 ∧ j.val = 0 then b
    else if h : 2 ≤ i.val ∧ i.val = j.val + 1 then a ⟨j.val - 1, by omega⟩
    else 0

/-- Definitional equality for `henonJacobianMatrix`. -/
lemma henonJacobianMatrix_def (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ) :
    henonJacobianMatrix n dfx b a =
      Matrix.of fun i j ↦
        if i.val = 0 then
          if j.val = 0 then dfx else 1
        else if i.val = 1 ∧ j.val = 0 then b
        else if h : 2 ≤ i.val ∧ i.val = j.val + 1 then a ⟨j.val - 1, by omega⟩
        else 0 :=
  rfl

/-- Entrywise evaluation of `henonJacobianMatrix`. -/
lemma henonJacobianMatrix_apply (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ)
    (i j : Fin (n + 1)) :
    henonJacobianMatrix n dfx b a i j =
      if i.val = 0 then
        if j.val = 0 then dfx else 1
      else if i.val = 1 ∧ j.val = 0 then b
      else if h : 2 ≤ i.val ∧ i.val = j.val + 1 then a ⟨j.val - 1, by omega⟩
      else 0 :=
  rfl

/-- Top-left entry $(0, 0)$ of `henonJacobianMatrix`. -/
@[simp]
lemma henonJacobianMatrix_zero_zero (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ) :
    henonJacobianMatrix n dfx b a 0 0 = dfx := by
  simp [henonJacobianMatrix]

/-- Top-row entries $(0, j + 1)$ of `henonJacobianMatrix`. -/
@[simp]
lemma henonJacobianMatrix_zero_succ (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ)
    (j : Fin n) :
    henonJacobianMatrix n dfx b a 0 j.succ = 1 := by
  simp [henonJacobianMatrix]

/-- First-column entries $(i + 1, 0)$ of `henonJacobianMatrix`. -/
@[simp]
lemma henonJacobianMatrix_succ_zero (n : ℕ) [NeZero n] (dfx b : ℝ) (a : Fin (n - 1) → ℝ)
    (i : Fin n) :
    henonJacobianMatrix n dfx b a i.succ 0 = if i = 0 then b else 0 := by
  rw [henonJacobianMatrix_apply]
  have h0 : i.succ.val ≠ 0 := Nat.succ_ne_zero _
  have hj0 : (0 : Fin (n + 1)).val = 0 := rfl
  by_cases hi : i = 0
  · have hi1 : i.succ.val = 1 := by rw [Fin.val_succ, hi, Fin.val_zero]
    split_ifs with ha hb hc
    · exact False.elim (h0 ha)
    · rfl
    · omega
    · exact False.elim (hb ⟨hi1, hj0⟩)
  · have hi1 : i.succ.val ≠ 1 := by
      intro h
      apply hi
      ext
      simp only [Fin.val_succ, Fin.val_zero] at h ⊢
      omega
    split_ifs with ha hb hc
    · exact False.elim (h0 ha)
    · exact False.elim (hi1 hb.1)
    · omega
    · rfl

/-- Entry $(1, 0)$ of `henonJacobianMatrix`. -/
lemma henonJacobianMatrix_one_zero (n : ℕ) [NeZero n] (dfx b : ℝ) (a : Fin (n - 1) → ℝ) :
    henonJacobianMatrix n dfx b a 1 0 = b := by
  rw [← succ_zero_eq_one' n, henonJacobianMatrix_succ_zero]
  simp

/-- Bottom-right $n \times n$ block of `henonJacobianMatrix` equals `lowerShiftMatrix n a`. -/
@[simp]
lemma henonJacobianMatrix_succ_succ (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ)
    (i j : Fin n) :
    henonJacobianMatrix n dfx b a i.succ j.succ = lowerShiftMatrix n a i j := by
  rw [lowerShiftMatrix_def]
  simp only [henonJacobianMatrix, Matrix.of_apply, Fin.val_succ]
  have hi0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
  have hj0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
  simp only [hi0, ↓reduceIte, hj0, and_false]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Subdiagonal entry $(i + 2, i + 1)$ of `henonJacobianMatrix`. -/
lemma henonJacobianMatrix_add_two_add_one (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) :
    henonJacobianMatrix n dfx b a ⟨i.val + 2, by omega⟩ ⟨i.val + 1, by omega⟩ = a i := by
  have hi_lt : i.val + 1 < n := by omega
  have hj_lt : i.val < n := by omega
  have h1 : (⟨i.val + 2, by omega⟩ : Fin (n + 1)) = (⟨i.val + 1, hi_lt⟩ : Fin n).succ :=
    Fin.ext rfl
  have h2 : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = (⟨i.val, hj_lt⟩ : Fin n).succ :=
    Fin.ext rfl
  rw [h1, h2, henonJacobianMatrix_succ_succ, lowerShiftMatrix_def, Matrix.of_apply]
  have hidx : (⟨i.val, by omega⟩ : Fin (n - 1)) = i := Fin.ext rfl
  simp [hidx]

/-- Zeroth entry of `henonJacobianMatrix n dfx b a *ᵥ w`. -/
lemma henonJacobianMatrix_mulVec_zero (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ)
    (w : Fin (n + 1) → ℝ) :
    (henonJacobianMatrix n dfx b a *ᵥ w) 0 = dfx * w 0 + ∑ j : Fin n, w j.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp

/-- Shifted entries of `henonJacobianMatrix n dfx b a *ᵥ w`. -/
lemma henonJacobianMatrix_mulVec_succ (n : ℕ) [NeZero n] (dfx b : ℝ) (a : Fin (n - 1) → ℝ)
    (w : Fin (n + 1) → ℝ) (i : Fin n) :
    (henonJacobianMatrix n dfx b a *ᵥ w) i.succ =
      (if i = 0 then b * w 0 else 0) + lowerShiftMulVec a (Fin.tail w) i := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [henonJacobianMatrix_succ_zero, henonJacobianMatrix_succ_succ]
  have htail : (∑ j : Fin n, lowerShiftMatrix n a i j * w j.succ) =
      lowerShiftMulVec a (Fin.tail w) i := by
    rw [← lowerShiftMatrix_mulVec a (Fin.tail w)]
    rfl
  rw [htail]
  split_ifs <;> simp

/-- Entry $(1)$ of `henonJacobianMatrix n dfx b a *ᵥ w`. -/
lemma henonJacobianMatrix_mulVec_one (n : ℕ) [NeZero n] (dfx b : ℝ)
    (a : Fin (n - 1) → ℝ) (w : Fin (n + 1) → ℝ) :
    (henonJacobianMatrix n dfx b a *ᵥ w) 1 = b * w 0 := by
  rw [← succ_zero_eq_one' n, henonJacobianMatrix_mulVec_succ]
  simp

/-- Entry $(i + 2)$ of `henonJacobianMatrix n dfx b a *ᵥ w`. -/
lemma henonJacobianMatrix_mulVec_add_two (n : ℕ) [NeZero n] (dfx b : ℝ) (a : Fin (n - 1) → ℝ)
    (w : Fin (n + 1) → ℝ) (i : Fin (n - 1)) :
    (henonJacobianMatrix n dfx b a *ᵥ w) ⟨i.val + 2, by omega⟩ =
      a i * w ⟨i.val + 1, by omega⟩ := by
  have hi_lt : i.val + 1 < n := by omega
  have h1 : (⟨i.val + 2, by omega⟩ : Fin (n + 1)) = (⟨i.val + 1, hi_lt⟩ : Fin n).succ :=
    Fin.ext rfl
  rw [h1, henonJacobianMatrix_mulVec_succ]
  have hne : (⟨i.val + 1, hi_lt⟩ : Fin n) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp [hne, lowerShiftMulVec_succ, Fin.tail]

/-- Fréchet derivative of `henonMapFin n f b a` at `v` whenever `f` has derivative `dfx` at
`v 0`. -/
theorem hasFDerivAt_henonMapFin {n : ℕ} [NeZero n] {f : ℝ → ℝ} {dfx b : ℝ}
    {a : Fin (n - 1) → ℝ} {v : Fin (n + 1) → ℝ} (hf : HasDerivAt f dfx (v 0)) :
    HasFDerivAt (henonMapFin n f b a)
      (Matrix.toLin' (henonJacobianMatrix n dfx b a)).toContinuousLinearMap v := by
  classical
  refine hasFDerivAt_pi'.mpr fun k ↦ ?_
  let J := henonJacobianMatrix n dfx b a
  let L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := (Matrix.toLin' J).toContinuousLinearMap
  change HasFDerivAt (fun u ↦ henonMapFin n f b a u k)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).comp L) v
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · have hfn : (fun u : Fin (n + 1) → ℝ ↦ henonMapFin n f b a u 0) =
        fun u ↦ f (u 0) + ∑ j : Fin n, u j.succ := funext fun u ↦ henonMapFin_zero n f b a u
    rw [hfn]
    have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin (n + 1))).hasFDerivAt
      (x := v)
    have hf0 : HasFDerivAt (fun u : Fin (n + 1) → ℝ ↦ f (u 0))
        (dfx • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin (n + 1))) v :=
      hf.comp_hasFDerivAt v hp0
    have hsum : HasFDerivAt (fun u : Fin (n + 1) → ℝ ↦ ∑ j : Fin n, u j.succ)
        (∑ j : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j.succ) v :=
      HasFDerivAt.fun_sum fun j _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j.succ).hasFDerivAt
    have heq : dfx • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin (n + 1)) +
        ∑ j : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j.succ =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin (n + 1))).comp L := by
      ext w
      simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, L,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      exact (henonJacobianMatrix_mulVec_zero n dfx b a w).symm
    rw [← heq]
    exact hf0.add hsum
  · by_cases hi : i = 0
    · subst hi
      have hfn : (fun u : Fin (n + 1) → ℝ ↦ henonMapFin n f b a u (0 : Fin n).succ) =
          fun u ↦ b * u 0 := funext fun u ↦ by rw [succ_zero_eq_one' n, henonMapFin_one]
      rw [hfn]
      have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
        (0 : Fin (n + 1))).hasFDerivAt (x := v)
      have hb0 : HasFDerivAt (fun u : Fin (n + 1) → ℝ ↦ b * u 0)
          (b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin (n + 1))) v :=
        hp0.const_smul b
      have heq : b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin (n + 1)) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin n).succ).comp L := by
        ext w
        simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply, L, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, succ_zero_eq_one' n]
        exact (henonJacobianMatrix_mulVec_one n dfx b a w).symm
      rw [← heq]
      exact hb0
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
      have hi_lt : i.val - 1 < n - 1 := by omega
      let i' : Fin (n - 1) := ⟨i.val - 1, hi_lt⟩
      have hik : i.succ = ⟨i'.val + 2, by omega⟩ := by
        apply Fin.ext
        change i.val + 1 = (i.val - 1) + 2
        omega
      have hfn : (fun u : Fin (n + 1) → ℝ ↦ henonMapFin n f b a u i.succ) =
          fun u ↦ a i' * u ⟨i'.val + 1, by omega⟩ := by
        funext u
        rw [hik, henonMapFin_succ_succ]
      rw [hfn]
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
        (⟨i'.val + 1, by omega⟩ : Fin (n + 1))).hasFDerivAt (x := v)
      have ha_deriv : HasFDerivAt (fun u : Fin (n + 1) → ℝ ↦ a i' * u ⟨i'.val + 1, by omega⟩)
          (a i' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨i'.val + 1, by omega⟩ : Fin (n + 1))) v :=
        hp.const_smul (a i')
      have heq : a i' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
            (⟨i'.val + 1, by omega⟩ : Fin (n + 1)) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i.succ).comp L := by
        ext w
        simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply, L, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply]
        rw [hik]
        exact (henonJacobianMatrix_mulVec_add_two n dfx b a w i').symm
      rw [← heq]
      exact ha_deriv

/-- Coordinate Jacobian matrix of `henonMapFin n f b a` at `v` equals
`henonJacobianMatrix n dfx b a` whenever `HasDerivAt f dfx (v 0)`. -/
theorem jacobianMatrix_henonMapFin {n : ℕ} [NeZero n] {f : ℝ → ℝ} {dfx b : ℝ}
    {a : Fin (n - 1) → ℝ} {v : Fin (n + 1) → ℝ} (hf : HasDerivAt f dfx (v 0)) :
    Dynamics.jacobianMatrix (henonMapFin n f b a) v = henonJacobianMatrix n dfx b a :=
  Dynamics.jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_henonMapFin hf)

/-- The complexified spectrum of `fderiv ℝ (henonMapFin n f b a) v` agrees with the
complexified spectrum of `Matrix.toLin' (henonJacobianMatrix n dfx b a)`. -/
theorem complexifiedSpectrum_fderiv_henonMapFin {n : ℕ} [NeZero n] {f : ℝ → ℝ} {dfx b : ℝ}
    {a : Fin (n - 1) → ℝ} {v : Fin (n + 1) → ℝ} (hf : HasDerivAt f dfx (v 0)) :
    Dynamics.complexifiedSpectrum (fderiv ℝ (henonMapFin n f b a) v).toLinearMap =
      Dynamics.complexifiedSpectrum (Matrix.toLin' (henonJacobianMatrix n dfx b a)) := by
  rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix,
    jacobianMatrix_henonMapFin hf]

/-- Fréchet derivative of `henonMap n f b a` at `p : ℝ × (Fin n → ℝ)` conjugated by
`stateContinuousLinearEquiv n`. -/
theorem hasFDerivAt_henonMap {n : ℕ} [NeZero n] {f : ℝ → ℝ} {dfx b : ℝ}
    {a : Fin (n - 1) → ℝ} {p : ℝ × (Fin n → ℝ)} (hf : HasDerivAt f dfx p.1) :
    HasFDerivAt (henonMap n f b a)
      ((stateContinuousLinearEquiv n).symm.toContinuousLinearMap.comp
        ((Matrix.toLin' (henonJacobianMatrix n dfx b a)).toContinuousLinearMap.comp
          (stateContinuousLinearEquiv n).toContinuousLinearMap)) p := by
  have hcomp : henonMap n f b a =
      fun q ↦ (stateContinuousLinearEquiv n).symm
        (henonMapFin n f b a (stateContinuousLinearEquiv n q)) := by
    funext q
    change henonMap n f b a q =
      (stateEquiv n).symm (henonMapFin n f b a (stateEquiv n q))
    rw [henonMapFin_conj, LinearEquiv.symm_apply_apply]
  rw [hcomp]
  have hf_fin : HasFDerivAt (henonMapFin n f b a)
      (Matrix.toLin' (henonJacobianMatrix n dfx b a)).toContinuousLinearMap
      (stateContinuousLinearEquiv n p) :=
    hasFDerivAt_henonMapFin (by simpa using hf)
  exact (stateContinuousLinearEquiv n).symm.hasFDerivAt.comp p
    (hf_fin.comp p (stateContinuousLinearEquiv n).hasFDerivAt)

/-- The complexified spectrum of `fderiv ℝ (henonMap n f b a) p` agrees with the complexified
spectrum of `Matrix.toLin' (henonJacobianMatrix n dfx b a)`. -/
theorem complexifiedSpectrum_fderiv_henonMap {n : ℕ} [NeZero n] {f : ℝ → ℝ} {dfx b : ℝ}
    {a : Fin (n - 1) → ℝ} {p : ℝ × (Fin n → ℝ)} (hf : HasDerivAt f dfx p.1) :
    Dynamics.complexifiedSpectrum (fderiv ℝ (henonMap n f b a) p).toLinearMap =
      Dynamics.complexifiedSpectrum (Matrix.toLin' (henonJacobianMatrix n dfx b a)) := by
  have hfd := (hasFDerivAt_henonMap (b := b) (a := a) hf).fderiv
  have hconj : (fderiv ℝ (henonMap n f b a) p).toLinearMap =
      (stateEquiv n).symm.conj (Matrix.toLin' (henonJacobianMatrix n dfx b a)) := by
    rw [hfd]
    apply LinearMap.ext
    intro q
    rfl
  ext z
  simp only [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, hconj,
    LinearEquiv.charpoly_conj, Matrix.charpoly_toLin']

/-! ### Characteristic polynomial $\Delta_{n+1}$, recurrence, closed form, and $b = 0$ -/

/-- The characteristic matrix $J - sE$ over $\mathbb{R}[X]$ associated with
`henonJacobianMatrix n dfx b a`. -/
noncomputable def deltaMatrix (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial ℝ) :=
  (henonJacobianMatrix n dfx b a).map Polynomial.C - Matrix.scalar (Fin (n + 1)) Polynomial.X

/-- Definitional equality for `deltaMatrix`. -/
lemma deltaMatrix_def (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ) :
    deltaMatrix n dfx b a =
      (henonJacobianMatrix n dfx b a).map Polynomial.C - Matrix.scalar (Fin (n + 1)) Polynomial.X :=
  rfl

/-- Entrywise evaluation of `deltaMatrix`. -/
lemma deltaMatrix_apply (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ)
    (i j : Fin (n + 1)) :
    deltaMatrix n dfx b a i j =
      Polynomial.C (henonJacobianMatrix n dfx b a i j) -
        if i = j then Polynomial.X else 0 := by
  simp [deltaMatrix, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- Relation between `deltaMatrix` and `Matrix.charmatrix`:
`deltaMatrix n dfx b a = -(henonJacobianMatrix n dfx b a).charmatrix`. -/
lemma deltaMatrix_eq_neg_charmatrix (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ) :
    deltaMatrix n dfx b a = -(henonJacobianMatrix n dfx b a).charmatrix := by
  rw [deltaMatrix, Matrix.charmatrix, RingHom.mapMatrix_apply, neg_sub]

/-- The characteristic determinant $\Delta_{n+1}(s) = \det(J - sE)$. -/
noncomputable def deltaPoly (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ) : Polynomial ℝ :=
  (deltaMatrix n dfx b a).det

/-- Definitional equality for `deltaPoly`. -/
lemma deltaPoly_def (n : ℕ) (dfx b : ℝ) (a : Fin (n - 1) → ℝ) :
    deltaPoly n dfx b a = (deltaMatrix n dfx b a).det :=
  rfl

/-- Relation between `deltaPoly` and `Matrix.charpoly`:
$\Delta_{n+1}(s) = (-1)^{n+1} \chi_J(s)$. -/
theorem deltaPoly_eq_neg_one_pow_charpoly (n : ℕ) (dfx b : ℝ)
    (a : Fin (n - 1) → ℝ) :
    deltaPoly n dfx b a = (-1) ^ (n + 1) * (henonJacobianMatrix n dfx b a).charpoly := by
  rw [deltaPoly, deltaMatrix_eq_neg_charmatrix, Matrix.det_neg, Fintype.card_fin]
  rfl

/-- Inversion of `deltaPoly_eq_neg_one_pow_charpoly`:
$\chi_J(s) = (-1)^{n+1} \Delta_{n+1}(s)$. -/
theorem charpoly_henonJacobianMatrix_eq_neg_one_pow_deltaPoly (n : ℕ)
    (dfx b : ℝ) (a : Fin (n - 1) → ℝ) :
    (henonJacobianMatrix n dfx b a).charpoly = (-1) ^ (n + 1) * deltaPoly n dfx b a := by
  rw [deltaPoly_eq_neg_one_pow_charpoly, ← mul_assoc, ← mul_pow]
  norm_num

/-- Base case $n = 1$ (the $2 \times 2$ classical Hénon Jacobi matrix):
$\Delta_2(s) = s^2 - f'_x s - b$. -/
theorem deltaPoly_one (dfx b : ℝ) (a : Fin 0 → ℝ) :
    deltaPoly 1 dfx b a =
      Polynomial.X ^ 2 - Polynomial.C dfx * Polynomial.X - Polynomial.C b := by
  rw [deltaPoly, Matrix.det_fin_two]
  simp [deltaMatrix_apply, henonJacobianMatrix]
  ring

private lemma deltaMatrix_entry_eq_zero_of {m : ℕ} (dfx b : ℝ) (a : Fin (m + 1) → ℝ)
    {i j : Fin (m + 3)} (hi0 : i.val ≠ 0) (hij : i ≠ j)
    (h1 : ¬ (i.val = 1 ∧ j.val = 0)) (hsub : i.val ≠ j.val + 1) :
    deltaMatrix (m + 2) dfx b a i j = 0 := by
  rw [deltaMatrix_apply]
  simp only [hij, ↓reduceIte, sub_zero, henonJacobianMatrix_apply, hi0]
  split_ifs with h1' h2'
  · exact False.elim (h1 h1')
  · exact False.elim (hsub h2'.2)
  · simp

private lemma deltaMatrix_submatrix_castSucc (m : ℕ) (dfx b : ℝ) (a : Fin (m + 1) → ℝ) :
    (deltaMatrix (m + 2) dfx b a).submatrix Fin.castSucc Fin.castSucc =
      deltaMatrix (m + 1) dfx b (Fin.init a) := by
  refine Matrix.ext fun r s ↦ ?_
  simp only [Matrix.submatrix_apply, deltaMatrix_apply, Fin.castSucc_inj]
  refine congrArg (fun x : ℝ ↦ Polynomial.C x - if r = s then Polynomial.X else 0) ?_
  rw [henonJacobianMatrix_apply, henonJacobianMatrix_apply]
  simp only [Fin.val_castSucc]
  split_ifs <;> rfl

private lemma deltaMatrix_last_row_eq_zero (m : ℕ) (dfx b : ℝ) (a : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    deltaMatrix (m + 2) dfx b a (Fin.last (m + 2)) j.castSucc.castSucc = 0 := by
  refine deltaMatrix_entry_eq_zero_of dfx b a (by simp) ?_ ?_ ?_
  · intro h; have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_castSucc] at this; omega
  · simp only [Fin.val_last]; omega
  · simp only [Fin.val_last, Fin.val_castSucc]; omega

private lemma deltaMatrix_last_row_penult (m : ℕ) (dfx b : ℝ) (a : Fin (m + 1) → ℝ) :
    deltaMatrix (m + 2) dfx b a (Fin.last (m + 2)) (Fin.last (m + 1)).castSucc =
      Polynomial.C (a (Fin.last m)) := by
  have h1 : (Fin.last (m + 2) : Fin (m + 3)) = ⟨m + 2, by omega⟩ := Fin.ext rfl
  have h2 : ((Fin.last (m + 1)).castSucc : Fin (m + 3)) = ⟨m + 1, by omega⟩ := Fin.ext rfl
  have h3 : (Fin.last m : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext rfl
  rw [deltaMatrix_apply]
  have hne : (Fin.last (m + 2) : Fin (m + 3)) ≠ (Fin.last (m + 1)).castSucc := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_castSucc] at this; omega
  simp only [hne, ↓reduceIte, sub_zero]
  rw [h1, h2, h3]
  exact congrArg Polynomial.C (henonJacobianMatrix_add_two_add_one (m + 2) dfx b a ⟨m, by omega⟩)

private lemma deltaMatrix_last_row_last (m : ℕ) (dfx b : ℝ) (a : Fin (m + 1) → ℝ) :
    deltaMatrix (m + 2) dfx b a (Fin.last (m + 2)) (Fin.last (m + 2)) = -Polynomial.X := by
  rw [deltaMatrix_apply]
  simp only [↓reduceIte, henonJacobianMatrix_apply]
  split_ifs with h0 h1 h2
  · simp only [Fin.val_last] at h0; omega
  · simp only [Fin.val_last] at h1; omega
  · simp only [Fin.val_last] at h2; omega
  · simp

private lemma deltaMatrix_penult_minor_det (m : ℕ) (dfx b : ℝ) (a : Fin (m + 1) → ℝ) :
    ((deltaMatrix (m + 2) dfx b a).submatrix
        (Fin.last (m + 2)).succAbove (Fin.last (m + 1)).castSucc.succAbove).det =
      (-1) ^ (m + 1) * Polynomial.C (b * ∏ k : Fin m, a k.castSucc) := by
  let M := deltaMatrix (m + 2) dfx b a
  let j₁ : Fin (m + 3) := (Fin.last (m + 1)).castSucc
  let N : Matrix (Fin (m + 2)) (Fin (m + 2)) (Polynomial ℝ) :=
    M.submatrix (Fin.last (m + 2)).succAbove j₁.succAbove
  change N.det = _
  rw [Matrix.det_succ_column N (Fin.last (m + 1))]
  have hlast_col_zero : ∀ r : Fin (m + 1), N r.succ (Fin.last (m + 1)) = 0 := by
    intro r
    have hrow : (Fin.last (m + 2)).succAbove r.succ = r.succ.castSucc :=
      Fin.succAbove_last_apply r.succ
    have hcol : j₁.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) := by
      rw [Fin.succAbove_of_le_castSucc]
      · rfl
      · simp [j₁]
    simp only [N, Matrix.submatrix_apply, hrow, hcol]
    refine deltaMatrix_entry_eq_zero_of dfx b a (by simp) ?_ ?_ ?_
    · intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ,
        Fin.val_last] at this; omega
    · simp [Fin.val_last]
    · simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega
  have hlast_col_zero_entry : N 0 (Fin.last (m + 1)) = 1 := by
    have hrow : (Fin.last (m + 2)).succAbove 0 = (0 : Fin (m + 2)).castSucc :=
      Fin.succAbove_last_apply 0
    have hcol : j₁.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) := by
      rw [Fin.succAbove_of_le_castSucc]
      · rfl
      · simp [j₁]
    simp only [N, Matrix.submatrix_apply, hrow, hcol, M, deltaMatrix_apply]
    have hzero : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := rfl
    have hlast : Fin.last (m + 2) = (Fin.last (m + 1)).succ := rfl
    have hne : (0 : Fin (m + 3)) ≠ (Fin.last (m + 1)).succ := (Fin.succ_ne_zero _).symm
    rw [hzero, hlast]
    simp only [hne, ↓reduceIte, sub_zero, henonJacobianMatrix_zero_succ, map_one]
  rw [Fin.sum_univ_succ]
  have htail_zero : (∑ r : Fin (m + 1),
      (-1 : Polynomial ℝ) ^ ((r.succ : ℕ) + (Fin.last (m + 1) : ℕ)) *
        N r.succ (Fin.last (m + 1)) *
        (N.submatrix r.succ.succAbove (Fin.last (m + 1)).succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [hlast_col_zero r, mul_zero, zero_mul]
  rw [htail_zero, add_zero, hlast_col_zero_entry, mul_one, Fin.val_zero, zero_add,
    Fin.val_last]
  let U := N.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove
  have hU_entry : ∀ p q : Fin (m + 1),
      U p q = M p.succ.castSucc q.castSucc.castSucc := by
    intro p q
    have hp : (0 : Fin (m + 2)).succAbove p = p.succ := by rw [Fin.succAbove_zero]
    have hp' : (Fin.last (m + 2)).succAbove p.succ = p.succ.castSucc :=
      Fin.succAbove_last_apply p.succ
    have hq : (Fin.last (m + 1)).succAbove q = q.castSucc := Fin.succAbove_last_apply q
    have hlt : q.castSucc.castSucc < j₁ := by
      simp only [j₁, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
      exact q.isLt
    have hq' : j₁.succAbove q.castSucc = q.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt j₁ q.castSucc hlt
    simp only [U, N, Matrix.submatrix_apply, hp, hp', hq, hq']
  have hU_tri : U.IsUpperTriangular := by
    intro p q hqp
    rw [hU_entry p q]
    have hlt : q.val < p.val := hqp
    refine deltaMatrix_entry_eq_zero_of dfx b a (by simp) ?_ ?_ ?_
    · intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
    · simp only [Fin.val_castSucc, Fin.val_succ]; omega
    · simp only [Fin.val_castSucc, Fin.val_succ]; omega
  have hU_det : U.det = Polynomial.C (b * ∏ k : Fin m, a k.castSucc) := by
    rw [Matrix.det_of_isUpperTriangular hU_tri, Fin.prod_univ_succ]
    have hU00 : U 0 0 = Polynomial.C b := by
      rw [hU_entry 0 0]
      dsimp only [M]
      have hr : (0 : Fin (m + 1)).succ.castSucc = (0 : Fin (m + 2)).succ := Fin.ext rfl
      have hc : (0 : Fin (m + 1)).castSucc.castSucc = (0 : Fin (m + 3)) := rfl
      have hne : (0 : Fin (m + 2)).succ ≠ 0 := Fin.succ_ne_zero _
      rw [hr, hc, deltaMatrix_apply]
      simp only [hne, ↓reduceIte, sub_zero, henonJacobianMatrix_succ_zero, ↓reduceIte]
    have hU_succ : ∀ k : Fin m, U k.succ k.succ = Polynomial.C (a k.castSucc) := by
      intro k
      rw [hU_entry k.succ k.succ]
      dsimp only [M]
      have hr : k.succ.succ.castSucc = (⟨k.val + 2, by omega⟩ : Fin (m + 3)) := Fin.ext rfl
      have hc : k.succ.castSucc.castSucc = (⟨k.val + 1, by omega⟩ : Fin (m + 3)) := Fin.ext rfl
      have hne : (⟨k.val + 2, by omega⟩ : Fin (m + 3)) ≠ ⟨k.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hk : k.castSucc = (⟨k.val, by omega⟩ : Fin (m + 1)) := Fin.ext rfl
      rw [hr, hc, deltaMatrix_apply]
      simp only [hne, ↓reduceIte, sub_zero, hk]
      exact congrArg Polynomial.C
        (henonJacobianMatrix_add_two_add_one (m + 2) dfx b a ⟨k.val, by omega⟩)
    rw [hU00]
    simp_rw [hU_succ, map_mul, map_prod]
  change (-1 : Polynomial ℝ) ^ (m + 1) * U.det = _
  rw [hU_det]

/-- Linear inhomogeneous difference equation for $\Delta_{m+2}(s)$:
$\Delta_{m+2}(s) = (-1)^{m+2} b \left(\prod_{k : \mathrm{Fin}(m+1)} a_k\right) -
s\,\Delta_{m+1}(s)$. -/
theorem deltaPoly_recurrence (m : ℕ) (dfx b : ℝ) (a : Fin (m + 1) → ℝ) :
    deltaPoly (m + 2) dfx b a =
      (-1) ^ (m + 2) * Polynomial.C (b * ∏ k : Fin (m + 1), a k) -
        Polynomial.X * deltaPoly (m + 1) dfx b (Fin.init a) := by
  rw [deltaPoly, Matrix.det_succ_row (deltaMatrix (m + 2) dfx b a) (Fin.last (m + 2))]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hfirst_zero :
      (∑ j : Fin (m + 1),
        (-1 : Polynomial ℝ) ^ ((Fin.last (m + 2) : ℕ) + (j.castSucc.castSucc : ℕ)) *
          deltaMatrix (m + 2) dfx b a (Fin.last (m + 2)) j.castSucc.castSucc *
          ((deltaMatrix (m + 2) dfx b a).submatrix
            (Fin.last (m + 2)).succAbove j.castSucc.castSucc.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [deltaMatrix_last_row_eq_zero, mul_zero, zero_mul]
  rw [hfirst_zero, zero_add]
  have hpenult_sign :
      (-1 : Polynomial ℝ) ^ ((Fin.last (m + 2) : ℕ) + ((Fin.last (m + 1)).castSucc : ℕ)) =
        -1 := by
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [show m + 2 + (m + 1) = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]
    norm_num
  have hlast_sign :
      (-1 : Polynomial ℝ) ^ ((Fin.last (m + 2) : ℕ) + (Fin.last (m + 2) : ℕ)) = 1 := by
    simp only [Fin.val_last]
    rw [show m + 2 + (m + 2) = 2 * (m + 2) by omega, pow_mul]
    norm_num
  have hlast_minor :
      ((deltaMatrix (m + 2) dfx b a).submatrix
          (Fin.last (m + 2)).succAbove (Fin.last (m + 2)).succAbove).det =
        deltaPoly (m + 1) dfx b (Fin.init a) := by
    rw [Fin.succAbove_last, deltaMatrix_submatrix_castSucc, deltaPoly]
  rw [hpenult_sign, deltaMatrix_last_row_penult, deltaMatrix_penult_minor_det,
    hlast_sign, deltaMatrix_last_row_last, hlast_minor]
  have hprod_split :
      (∏ k : Fin (m + 1), a k) = (∏ k : Fin m, a k.castSucc) * a (Fin.last m) :=
    Fin.prod_univ_castSucc a
  have hsign : (-1 : Polynomial ℝ) * ((-1) ^ (m + 1)) = (-1) ^ (m + 2) := by
    ring
  calc
    -1 * Polynomial.C (a (Fin.last m)) *
          ((-1) ^ (m + 1) * Polynomial.C (b * ∏ k : Fin m, a k.castSucc)) +
        1 * -Polynomial.X * deltaPoly (m + 1) dfx b (Fin.init a)
      = ((-1) * (-1) ^ (m + 1)) *
            Polynomial.C (b * ((∏ k : Fin m, a k.castSucc) * a (Fin.last m))) -
          Polynomial.X * deltaPoly (m + 1) dfx b (Fin.init a) := by
          simp only [map_mul]
          ring
    _ = (-1) ^ (m + 2) * Polynomial.C (b * ∏ k : Fin (m + 1), a k) -
          Polynomial.X * deltaPoly (m + 1) dfx b (Fin.init a) := by
          rw [hsign, ← hprod_split]

/-- Three-dimensional case $n = 2$ ($3 \times 3$ Jacobi matrix):
$\Delta_3(s) = -s^3 + f'_x s^2 + b s + b a_0$. -/
theorem deltaPoly_two (dfx b : ℝ) (a : Fin 1 → ℝ) :
    deltaPoly 2 dfx b a =
      -Polynomial.X ^ 3 + Polynomial.C dfx * Polynomial.X ^ 2 +
        Polynomial.C b * Polynomial.X + Polynomial.C (b * a 0) := by
  rw [deltaPoly_recurrence 0 dfx b a, deltaPoly_one, Fin.prod_univ_one]
  norm_num
  ring

private lemma deltaPoly_closed_form_succ (m : ℕ) :
    ∀ (dfx b : ℝ) (a : Fin m → ℝ),
      (-1) ^ (m + 2) * deltaPoly (m + 1) dfx b a =
        Polynomial.X ^ m *
            (Polynomial.X ^ 2 - Polynomial.C dfx * Polynomial.X - Polynomial.C b) -
          Polynomial.C b * ∑ k : Fin m,
            Polynomial.C (∏ l : Fin (k.val + 1), a ⟨l.val, by omega⟩) *
              Polynomial.X ^ (m - 1 - k.val) := by
  induction m with
  | zero =>
    intro dfx b a
    rw [deltaPoly_one]
    simp
  | succ m ih =>
    intro dfx b a
    have hrec := deltaPoly_recurrence m dfx b a
    have hpow : (-1 : Polynomial ℝ) ^ (m + 1 + 2) * (-1) ^ (m + 2) = -1 := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ', mul_assoc, ← mul_pow]
      norm_num
    have hpow2 : -((-1 : Polynomial ℝ) ^ (m + 1 + 2)) = (-1) ^ (m + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ']
      ring
    calc
      (-1) ^ (m + 1 + 2) * deltaPoly (m + 1 + 1) dfx b a
        = (-1) ^ (m + 1 + 2) *
              ((-1) ^ (m + 2) * Polynomial.C (b * ∏ k : Fin (m + 1), a k) -
                Polynomial.X * deltaPoly (m + 1) dfx b (Fin.init a)) := by
            rw [hrec]
      _ = ((-1) ^ (m + 1 + 2) * (-1) ^ (m + 2)) *
              Polynomial.C (b * ∏ k : Fin (m + 1), a k) +
            Polynomial.X * ((-((-1 : Polynomial ℝ) ^ (m + 1 + 2))) *
              deltaPoly (m + 1) dfx b (Fin.init a)) := by
            ring
      _ = -Polynomial.C (b * ∏ k : Fin (m + 1), a k) +
            Polynomial.X * ((-1) ^ (m + 2) * deltaPoly (m + 1) dfx b (Fin.init a)) := by
            rw [hpow, hpow2, neg_one_mul]
      _ = -Polynomial.C (b * ∏ k : Fin (m + 1), a k) +
            Polynomial.X *
              (Polynomial.X ^ m *
                  (Polynomial.X ^ 2 - Polynomial.C dfx * Polynomial.X - Polynomial.C b) -
                Polynomial.C b * ∑ k : Fin m,
                  Polynomial.C (∏ l : Fin (k.val + 1), Fin.init a ⟨l.val, by omega⟩) *
                    Polynomial.X ^ (m - 1 - k.val)) := by
            rw [ih dfx b (Fin.init a)]
      _ = Polynomial.X ^ (m + 1) *
              (Polynomial.X ^ 2 - Polynomial.C dfx * Polynomial.X - Polynomial.C b) -
            Polynomial.C b *
              ((∑ k : Fin m,
                  Polynomial.C (∏ l : Fin (k.val + 1), a ⟨l.val, by omega⟩) *
                    Polynomial.X ^ (m - k.val)) +
                Polynomial.C (∏ l : Fin (m + 1), a l) * Polynomial.X ^ 0) := by
            have hsum_eq :
                Polynomial.X * ∑ k : Fin m,
                    Polynomial.C (∏ l : Fin (k.val + 1), Fin.init a ⟨l.val, by omega⟩) *
                      Polynomial.X ^ (m - 1 - k.val) =
                  ∑ k : Fin m,
                    Polynomial.C (∏ l : Fin (k.val + 1), a ⟨l.val, by omega⟩) *
                      Polynomial.X ^ (m - k.val) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hprod_eq :
                  (∏ l : Fin (k.val + 1), Fin.init a ⟨l.val, by omega⟩) =
                    ∏ l : Fin (k.val + 1), a ⟨l.val, by omega⟩ := by
                refine Finset.prod_congr rfl fun l _ ↦ ?_
                rfl
              have hexp : m - k.val = (m - 1 - k.val) + 1 := by omega
              rw [hprod_eq, hexp, pow_succ]
              ring
            rw [mul_sub, ← mul_assoc, ← pow_succ',
              mul_left_comm Polynomial.X (Polynomial.C b), hsum_eq, map_mul]
            ring
      _ = Polynomial.X ^ (m + 1) *
              (Polynomial.X ^ 2 - Polynomial.C dfx * Polynomial.X - Polynomial.C b) -
            Polynomial.C b * ∑ k : Fin (m + 1),
              Polynomial.C (∏ l : Fin (k.val + 1), a ⟨l.val, by omega⟩) *
                Polynomial.X ^ (m + 1 - 1 - k.val) := by
            congr 2
            rw [Fin.sum_univ_castSucc]
            refine congrArg₂ (· + ·) ?_ ?_
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [Fin.val_castSucc]
            · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self]

/-- Closed-form solution for $(-1)^{n+1} \Delta_{n+1}(s)$:
$(-1)^{n+1} \Delta_{n+1}(s) = s^{n-1}(s^2 - f'_x s - b) -
b \sum_{k : \mathrm{Fin}(n - 1)} (\prod_{l=0}^k a_l) s^{n - 2 - k}$. -/
theorem deltaPoly_closed_form (n : ℕ) [NeZero n] (dfx b : ℝ) (a : Fin (n - 1) → ℝ) :
    (-1) ^ (n + 1) * deltaPoly n dfx b a =
      Polynomial.X ^ (n - 1) *
          (Polynomial.X ^ 2 - Polynomial.C dfx * Polynomial.X - Polynomial.C b) -
        Polynomial.C b * ∑ k : Fin (n - 1),
          Polynomial.C (∏ l : Fin (k.val + 1), a ⟨l.val, by omega⟩) *
            Polynomial.X ^ (n - 2 - k.val) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  subst hm
  simpa [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega] using
    deltaPoly_closed_form_succ m dfx b a

/-- Closed-form characteristic polynomial `(henonJacobianMatrix n dfx b a).charpoly`. -/
theorem charpoly_henonJacobianMatrix_eq (n : ℕ) [NeZero n] (dfx b : ℝ)
    (a : Fin (n - 1) → ℝ) :
    (henonJacobianMatrix n dfx b a).charpoly =
      Polynomial.X ^ (n - 1) *
          (Polynomial.X ^ 2 - Polynomial.C dfx * Polynomial.X - Polynomial.C b) -
        Polynomial.C b * ∑ k : Fin (n - 1),
          Polynomial.C (∏ l : Fin (k.val + 1), a ⟨l.val, by omega⟩) *
            Polynomial.X ^ (n - 2 - k.val) := by
  rw [charpoly_henonJacobianMatrix_eq_neg_one_pow_deltaPoly, deltaPoly_closed_form]

/-- At $b = 0$, the characteristic polynomial simplifies to
`(henonJacobianMatrix n dfx 0 a).charpoly = X ^ n * (X - C dfx)`. -/
theorem charpoly_henonJacobianMatrix_b_zero (n : ℕ) [NeZero n] (dfx : ℝ)
    (a : Fin (n - 1) → ℝ) :
    (henonJacobianMatrix n dfx 0 a).charpoly =
      Polynomial.X ^ n * (Polynomial.X - Polynomial.C dfx) := by
  rw [charpoly_henonJacobianMatrix_eq]
  simp only [map_zero, sub_zero, zero_mul]
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel NeZero.one_le
  calc
    Polynomial.X ^ (n - 1) * (Polynomial.X ^ 2 - Polynomial.C dfx * Polynomial.X)
      = (Polynomial.X ^ (n - 1) * Polynomial.X) * (Polynomial.X - Polynomial.C dfx) := by ring
    _ = Polynomial.X ^ (n - 1 + 1) * (Polynomial.X - Polynomial.C dfx) := by rw [← pow_succ]
    _ = Polynomial.X ^ n * (Polynomial.X - Polynomial.C dfx) := by rw [hn]

/-- At $b = 0$, $\Delta_{n+1}(s) = (-1)^{n+1} s^n (s - f'_x)$. -/
theorem deltaPoly_b_zero (n : ℕ) [NeZero n] (dfx : ℝ) (a : Fin (n - 1) → ℝ) :
    deltaPoly n dfx 0 a =
      (-1) ^ (n + 1) * (Polynomial.X ^ n * (Polynomial.X - Polynomial.C dfx)) := by
  rw [deltaPoly_eq_neg_one_pow_charpoly, charpoly_henonJacobianMatrix_b_zero]

/-- At $b = 0$, the complexified spectrum of `henonJacobianMatrix n dfx 0 a` is `{0, ↑dfx}`. -/
theorem complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero (n : ℕ) [NeZero n] (dfx : ℝ)
    (a : Fin (n - 1) → ℝ) :
    Dynamics.complexifiedSpectrum (Matrix.toLin' (henonJacobianMatrix n dfx 0 a)) =
      {(0 : ℂ), (dfx : ℂ)} := by
  ext z
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    charpoly_henonJacobianMatrix_b_zero]
  simp [NeZero.ne n, sub_eq_zero]

/-- At $b = 0$, the complexified spectrum of `fderiv ℝ (henonMapFin n f 0 a) v` is `{0, ↑dfx}`
whenever `HasDerivAt f dfx (v 0)`. -/
theorem complexifiedSpectrum_fderiv_henonMapFin_b_zero {n : ℕ} [NeZero n] {f : ℝ → ℝ}
    {dfx : ℝ} {a : Fin (n - 1) → ℝ} {v : Fin (n + 1) → ℝ} (hf : HasDerivAt f dfx (v 0)) :
    Dynamics.complexifiedSpectrum (fderiv ℝ (henonMapFin n f 0 a) v).toLinearMap =
      {(0 : ℂ), (dfx : ℂ)} := by
  rw [complexifiedSpectrum_fderiv_henonMapFin hf,
    complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero]

/-- At $b = 0$, the complexified spectrum of `fderiv ℝ (henonMap n f 0 a) p` is `{0, ↑dfx}`
whenever `HasDerivAt f dfx p.1`. -/
theorem complexifiedSpectrum_fderiv_henonMap_b_zero {n : ℕ} [NeZero n] {f : ℝ → ℝ}
    {dfx : ℝ} {a : Fin (n - 1) → ℝ} {p : ℝ × (Fin n → ℝ)} (hf : HasDerivAt f dfx p.1) :
    Dynamics.complexifiedSpectrum (fderiv ℝ (henonMap n f 0 a) p).toLinearMap =
      {(0 : ℂ), (dfx : ℂ)} := by
  rw [complexifiedSpectrum_fderiv_henonMap hf,
    complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero]

/-- At $b = 0$, `henonJacobianMatrix n dfx 0 a` is discrete-time hyperbolic iff $|f'_x| \neq 1$. -/
theorem isDiscreteHyperbolic_toLin'_henonJacobianMatrix_b_zero_iff (n : ℕ) [NeZero n] (dfx : ℝ)
    (a : Fin (n - 1) → ℝ) :
    Dynamics.IsDiscreteHyperbolic (Matrix.toLin' (henonJacobianMatrix n dfx 0 a)) ↔
      |dfx| ≠ 1 := by
  rw [Dynamics.isDiscreteHyperbolic_iff,
    complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero]
  simp [Complex.norm_real, Real.norm_eq_abs]

/-- At $b = 0$, `henonJacobianMatrix n dfx 0 a` is discrete-time nonhyperbolic iff
$|f'_x| = 1$. -/
theorem isDiscreteNonhyperbolic_toLin'_henonJacobianMatrix_b_zero_iff (n : ℕ) [NeZero n]
    (dfx : ℝ) (a : Fin (n - 1) → ℝ) :
    Dynamics.IsDiscreteNonhyperbolic (Matrix.toLin' (henonJacobianMatrix n dfx 0 a)) ↔
      |dfx| = 1 := by
  rw [Dynamics.isDiscreteNonhyperbolic_iff,
    complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero]
  simp [Complex.norm_real, Real.norm_eq_abs]

/-- At $b = 0$, `henonJacobianMatrix n dfx 0 a` is discrete-time attracting iff $|f'_x| < 1$. -/
theorem isDiscreteAttracting_toLin'_henonJacobianMatrix_b_zero_iff (n : ℕ) [NeZero n] (dfx : ℝ)
    (a : Fin (n - 1) → ℝ) :
    Dynamics.IsDiscreteAttracting (Matrix.toLin' (henonJacobianMatrix n dfx 0 a)) ↔
      |dfx| < 1 := by
  rw [Dynamics.isDiscreteAttracting_iff,
    complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero]
  simp [Complex.norm_real, Real.norm_eq_abs]

/-- At $b = 0$, `henonJacobianMatrix n dfx 0 a` is a discrete-time saddle iff $1 < |f'_x|$. -/
theorem isDiscreteSaddle_toLin'_henonJacobianMatrix_b_zero_iff (n : ℕ) [NeZero n] (dfx : ℝ)
    (a : Fin (n - 1) → ℝ) :
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (henonJacobianMatrix n dfx 0 a)) ↔ 1 < |dfx| := by
  rw [Dynamics.isDiscreteSaddle_iff, complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero,
    isDiscreteHyperbolic_toLin'_henonJacobianMatrix_b_zero_iff,
    ← complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero n dfx a]
  rw [complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero]
  constructor
  · rintro ⟨_, _, w, hw, hgt⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · simp at hgt; linarith
    · rwa [Complex.norm_real, Real.norm_eq_abs] at hgt
  · intro hgt
    refine ⟨hgt.ne', ⟨0, Set.mem_insert _ _, by norm_num⟩,
      ⟨(dfx : ℂ), Set.mem_insert_of_mem _ rfl, ?_⟩⟩
    rwa [Complex.norm_real, Real.norm_eq_abs]

/-- At $b = 0$, `henonJacobianMatrix n dfx 0 a` is never discrete-time repelling because $0$ is
always a multiplier. -/
theorem not_isDiscreteRepelling_toLin'_henonJacobianMatrix_b_zero (n : ℕ) [NeZero n] (dfx : ℝ)
    (a : Fin (n - 1) → ℝ) :
    ¬ Dynamics.IsDiscreteRepelling (Matrix.toLin' (henonJacobianMatrix n dfx 0 a)) := by
  intro hr
  have hlt := hr 0 (by rw [complexifiedSpectrum_toLin'_henonJacobianMatrix_b_zero]; simp)
  norm_num at hlt

end Papers.arxiv_2212_06672
