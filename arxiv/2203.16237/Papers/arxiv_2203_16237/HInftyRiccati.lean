module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Karapetyan, Andrea Iannelli, John
   Lygeros, "On the Regret of $\mathcal{H}_{\infty}$ Control", arXiv:2203.16237,
   https://arxiv.org/abs/2203.16237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Papers.arxiv_2203_16237.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Coupled Generalized $\mathcal{H}_{\infty}$ Riccati Equations and Closed-Loop Stability

Formalizes the generalized $\mathcal{H}_\infty$ Riccati operators, coupling matrix
nonsingularity, positive semidefiniteness of backward Riccati iterates, closed-loop saddle-point
identities, and Schur stability of the closed-loop state matrix $F^\infty = A - B K^\infty$ from
Section II-A (`main.tex:195-245`) and Section II-B (`main.tex:301`, `main.tex:310`) of Aren
Karapetyan, Andrea Iannelli, and John Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control*
(`arXiv:2203.16237`).

## Source correspondence

- `main.tex:195-210`: invertibility of
  $\Lambda_t(\gamma)$, symmetry and positive semidefiniteness of $M \Lambda(\gamma, M)^{-1}$, and
  positive semidefiniteness of $M_t(\gamma)$ under $\gamma^2 I - M_{t+1}(\gamma) \succ 0$.
- `main.tex:219`, `main.tex:301`, `main.tex:310`: closed-loop identity
  $A - B K^\infty + \gamma^{-2} M \Lambda(\gamma, M)^{-1} A = \Lambda(\gamma, M)^{-1} A$,
  generalized Lyapunov equation for $F^\infty = A - B K^\infty$, and Schur stability of
  $F^\infty$ under detectability of $(A, C)$.
-/

public section

namespace Papers.arxiv_2203_16237

open Matrix
open scoped Matrix

section PrivateHelpers

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma dotProduct_mulVec_left {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma inv_mul_self_mul_inv {m : Type*} [Fintype m] [DecidableEq m]
    (R : Matrix m m ℝ) : R⁻¹ * R * R⁻¹ = R⁻¹ := by
  by_cases hR : IsUnit R.det
  · rw [Matrix.nonsing_inv_mul R hR, Matrix.one_mul]
  · simp [Matrix.inv_def, Ring.inverse_non_unit _ hR]

private lemma hinf_quad_identity {n : Type*} [Fintype n] [DecidableEq n]
    {γ : ℝ} (hγ : γ ≠ 0) (M : Matrix n n ℝ) :
    γ ^ 4 • (M - (γ⁻¹ ^ 2) • (M * M)) =
      M * (γ ^ 2 • (1 : Matrix n n ℝ) - M) * M +
        (γ ^ 2 • (1 : Matrix n n ℝ) - M) * M * (γ ^ 2 • (1 : Matrix n n ℝ) - M) := by
  have h1 : γ ^ 4 * γ⁻¹ ^ 2 = γ ^ 2 := by field_simp
  have h2 : γ ^ 2 * γ ^ 2 = γ ^ 4 := by ring
  calc
    γ ^ 4 • (M - (γ⁻¹ ^ 2) • (M * M))
        = γ ^ 4 • M - (γ ^ 4 * γ⁻¹ ^ 2) • (M * M) := by
          rw [smul_sub, smul_smul]
    _ = γ ^ 4 • M - γ ^ 2 • (M * M) := by rw [h1]
    _ = M * (γ ^ 2 • (1 : Matrix n n ℝ) - M) * M +
          (γ ^ 2 • (1 : Matrix n n ℝ) - M) * M * (γ ^ 2 • (1 : Matrix n n ℝ) - M) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.one_mul]
          rw [smul_sub, smul_smul, h2]
          abel

private lemma posSemidef_sub_inv_sq_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {γ : ℝ} {M : Matrix n n ℝ} (hγ : 0 < γ) (hM : M.PosSemidef)
    (hXi : (γ ^ 2 • (1 : Matrix n n ℝ) - M).PosDef) :
    (M - (γ⁻¹ ^ 2) • (M * M)).PosSemidef := by
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  set Ξ := γ ^ 2 • (1 : Matrix n n ℝ) - M
  have h1 : (M * Ξ * M).PosSemidef := by
    have htr : M * Ξ * M = Mᵀ * Ξ * M := by rw [hMsymm.eq]
    rw [htr]
    exact posSemidef_transpose_mul_mul M hXi.posSemidef
  have h2 : (Ξ * M * Ξ).PosSemidef := by
    have htr : Ξ * M * Ξ = Ξᵀ * M * Ξ := by rw [hXi.isHermitian.isSymm.eq]
    rw [htr]
    exact posSemidef_transpose_mul_mul Ξ hM
  have hsum : (γ ^ 4 • (M - (γ⁻¹ ^ 2) • (M * M))).PosSemidef := by
    rw [hinf_quad_identity hγ.ne' M]
    exact h1.add h2
  have hpos : 0 ≤ γ⁻¹ ^ 4 := by positivity
  have hscale : (γ⁻¹ ^ 4 * γ ^ 4) • (M - (γ⁻¹ ^ 2) • (M * M)) =
      M - (γ⁻¹ ^ 2) • (M * M) := by
    have hinv : γ⁻¹ ^ 4 * γ ^ 4 = 1 := by field_simp [hγ.ne']
    rw [hinv, one_smul]
  rw [← hscale, ← smul_smul]
  exact hsum.smul hpos

private lemma mul_hinfLambdaStep_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ) :
    M * hinfLambdaStep B R γ M =
      (M - (γ⁻¹ ^ 2) • (M * M)) + M * B * R⁻¹ * Bᵀ * M := by
  rw [hinfLambdaStep_def, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]
  abel

private lemma isSymm_mul_hinfLambdaStep {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ}
    (hR : R.IsSymm) (hM : M.IsSymm) :
    (M * hinfLambdaStep B R γ M).IsSymm := by
  rw [mul_hinfLambdaStep_eq]
  have hMM : (M * M).IsSymm := by rw [IsSymm, transpose_mul, hM.eq]
  refine (hM.sub (hMM.smul _)).add ?_
  have htr : M * B * R⁻¹ * Bᵀ * M = (Bᵀ * M)ᵀ * R⁻¹ * (Bᵀ * M) := by
    rw [transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [htr]
  exact isSymm_transpose_mul_mul (Bᵀ * M) hR.inv

end PrivateHelpers

/-! ### Invertibility of $\Lambda(\gamma, M)$ and symmetry / PSD of Riccati iterates -/

section RiccatiWellPosedness

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Under $\gamma > 0$, $R \succ 0$, $M \succeq 0$, and $\gamma^2 I - M \succ 0$, the coupling
matrix $\Lambda(\gamma, M) = I + (B R^{-1} B^\top - \gamma^{-2} I) M$ is invertible
(`main.tex:209`). -/
theorem isUnit_hinfLambdaStep (B : Matrix n m ℝ) {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ}
    (hγ : 0 < γ) (hR : R.PosDef) (hM : M.PosSemidef)
    (hXi : (γ ^ 2 • (1 : Matrix n n ℝ) - M).PosDef) :
    IsUnit (hinfLambdaStep B R γ M) := by
  set L := hinfLambdaStep B R γ M
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  have hQpsd : (M - (γ⁻¹ ^ 2) • (M * M)).PosSemidef :=
    posSemidef_sub_inv_sq_mul_self hγ hM hXi
  have hker : ∀ v : n → ℝ, L *ᵥ v = 0 → v = 0 := by
    intro v hv
    set z := M *ᵥ v
    have hz_dot : z ⬝ᵥ (L *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    have hMLv : (M * L) *ᵥ v =
        (M - (γ⁻¹ ^ 2) • (M * M)) *ᵥ v + (M * B * R⁻¹ * Bᵀ * M) *ᵥ v := by
      rw [mul_hinfLambdaStep_eq, add_mulVec]
    have hquad_eq : z ⬝ᵥ (L *ᵥ v) =
        v ⬝ᵥ ((M - (γ⁻¹ ^ 2) • (M * M)) *ᵥ v) + (Bᵀ *ᵥ z) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ z)) := by
      have h1 : z ⬝ᵥ (L *ᵥ v) = v ⬝ᵥ ((M * L) *ᵥ v) := by
        dsimp only [z]
        rw [dotProduct_mulVec_left M v (L *ᵥ v), hMsymm.eq, ← mulVec_mulVec]
      have h2 : v ⬝ᵥ ((M * B * R⁻¹ * Bᵀ * M) *ᵥ v) = (Bᵀ *ᵥ z) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ z)) := by
        have hfac : M * B * R⁻¹ * Bᵀ * M = (Bᵀ * M)ᵀ * R⁻¹ * (Bᵀ * M) := by
          rw [transpose_mul, transpose_transpose, hMsymm.eq, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_assoc]
        rw [hfac, dotProduct_transpose_mul_mul_mulVec, ← mulVec_mulVec]
      rw [h1, hMLv, dotProduct_add, h2]
    have hnonneg1 : 0 ≤ v ⬝ᵥ ((M - (γ⁻¹ ^ 2) • (M * M)) *ᵥ v) :=
      posSemidef_quad_nonneg hQpsd v
    have hnonneg2 : 0 ≤ (Bᵀ *ᵥ z) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ z)) :=
      posSemidef_quad_nonneg hR.inv.posSemidef (Bᵀ *ᵥ z)
    have hterm2 : (Bᵀ *ᵥ z) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ z)) = 0 := by linarith
    have hBTz : Bᵀ *ᵥ z = 0 := (posDef_quad_eq_zero_iff hR.inv (Bᵀ *ᵥ z)).mp hterm2
    have hv_eq : v - (γ⁻¹ ^ 2) • z = 0 := by
      have hLv : L *ᵥ v = v + B *ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ z)) - (γ⁻¹ ^ 2) • z := by
        dsimp only [L, z]
        rw [hinfLambdaStep_def, add_mulVec, one_mulVec, ← mulVec_mulVec, sub_mulVec,
          smul_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        abel
      rw [hv, hBTz, mulVec_zero, mulVec_zero, add_zero] at hLv
      exact hLv.symm
    have hXiv : (γ ^ 2 • (1 : Matrix n n ℝ) - M) *ᵥ v = 0 := by
      have hsc := congrArg (fun w : n → ℝ ↦ γ ^ 2 • w) hv_eq
      simp only [smul_zero, smul_sub, smul_smul] at hsc
      have h1 : γ ^ 2 * γ⁻¹ ^ 2 = 1 := by field_simp [hγ.ne']
      rw [h1, one_smul] at hsc
      rw [sub_mulVec, smul_mulVec, one_mulVec]
      exact hsc
    exact hXi.mulVec_injective (by simpa using hXiv)
  rw [← mulVec_injective_iff_isUnit]
  intro v w hvw
  have hsub0 : L *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  exact sub_eq_zero.mp (hker (v - w) hsub0)

/-- Symmetry of $M \Lambda(\gamma, M)^{-1}$ whenever $R$ and $M$ are symmetric and
$\Lambda(\gamma, M)$ is invertible. -/
theorem isSymm_mul_inv_hinfLambdaStep (B : Matrix n m ℝ) {R : Matrix m m ℝ} {γ : ℝ}
    {M : Matrix n n ℝ} (hR : R.IsSymm) (hM : M.IsSymm)
    (hL : IsUnit (hinfLambdaStep B R γ M)) :
    (M * (hinfLambdaStep B R γ M)⁻¹).IsSymm := by
  set L := hinfLambdaStep B R γ M
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hLTdet : IsUnit Lᵀ.det := by rwa [det_transpose]
  have hLTunit : IsUnit Lᵀ := (isUnit_iff_isUnit_det Lᵀ).mpr hLTdet
  have hMLsymm : (M * L).IsSymm := isSymm_mul_hinfLambdaStep B hR hM
  rw [IsSymm]
  apply hLTunit.mul_left_cancel
  have h1 : Lᵀ * (M * L⁻¹)ᵀ = M := by
    rw [transpose_mul, ← Matrix.mul_assoc, transpose_nonsing_inv,
      Matrix.mul_nonsing_inv Lᵀ hLTdet, Matrix.one_mul, hM.eq]
  have h2 : Lᵀ * (M * L⁻¹) = M := by
    have hLTM : Lᵀ * M = M * L := by
      calc
        Lᵀ * M = Lᵀ * Mᵀ := by rw [hM.eq]
        _ = (M * L)ᵀ := (transpose_mul M L).symm
        _ = M * L := hMLsymm.eq
    rw [← Matrix.mul_assoc, hLTM, Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet,
      Matrix.mul_one]
  rw [h1, h2]

/-- Positive semidefiniteness of $M \Lambda(\gamma, M)^{-1}$ under $\gamma > 0$, $R \succ 0$,
$M \succeq 0$, and $\gamma^2 I - M \succ 0$. -/
theorem posSemidef_mul_inv_hinfLambdaStep (B : Matrix n m ℝ) {R : Matrix m m ℝ} {γ : ℝ}
    {M : Matrix n n ℝ} (hγ : 0 < γ) (hR : R.PosDef) (hM : M.PosSemidef)
    (hXi : (γ ^ 2 • (1 : Matrix n n ℝ) - M).PosDef) :
    (M * (hinfLambdaStep B R γ M)⁻¹).PosSemidef := by
  set L := hinfLambdaStep B R γ M
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hL : IsUnit L := isUnit_hinfLambdaStep B hγ hR hM hXi
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hQpsd : (M - (γ⁻¹ ^ 2) • (M * M)).PosSemidef :=
    posSemidef_sub_inv_sq_mul_self hγ hM hXi
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (isSymm_mul_inv_hinfLambdaStep B hRsymm hMsymm hL) fun x ↦ ?_
  set v := L⁻¹ *ᵥ x
  have hLv : L *ᵥ v = x := by
    dsimp only [v]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv L hLdet, one_mulVec]
  have hquad : x ⬝ᵥ ((M * L⁻¹) *ᵥ x) =
      v ⬝ᵥ ((M - (γ⁻¹ ^ 2) • (M * M)) *ᵥ v) +
        ((Bᵀ * M) *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ ((Bᵀ * M) *ᵥ v)) := by
    have h1 : x ⬝ᵥ ((M * L⁻¹) *ᵥ x) = v ⬝ᵥ ((M * L) *ᵥ v) := by
      have hMLsymm : (M * L).IsSymm := isSymm_mul_hinfLambdaStep B hRsymm hMsymm
      have hLTM : Lᵀ * M = M * L := by
        calc
          Lᵀ * M = Lᵀ * Mᵀ := by rw [hMsymm.eq]
          _ = (M * L)ᵀ := (transpose_mul M L).symm
          _ = M * L := hMLsymm.eq
      have hMLinv_x : (M * L⁻¹) *ᵥ x = M *ᵥ v := by
        dsimp only [v]
        rw [mulVec_mulVec]
      rw [hMLinv_x]
      nth_rw 1 [← hLv]
      rw [dotProduct_mulVec_left L v (M *ᵥ v), mulVec_mulVec, hLTM, ← mulVec_mulVec]
    have h2 : v ⬝ᵥ ((M * B * R⁻¹ * Bᵀ * M) *ᵥ v) =
        ((Bᵀ * M) *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ ((Bᵀ * M) *ᵥ v)) := by
      have hfac : M * B * R⁻¹ * Bᵀ * M = (Bᵀ * M)ᵀ * R⁻¹ * (Bᵀ * M) := by
        rw [transpose_mul, transpose_transpose, hMsymm.eq, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc]
      rw [hfac, dotProduct_transpose_mul_mul_mulVec]
    rw [h1, mul_hinfLambdaStep_eq, add_mulVec, dotProduct_add, h2]
  rw [hquad]
  exact add_nonneg (posSemidef_quad_nonneg hQpsd v)
    (posSemidef_quad_nonneg hR.inv.posSemidef ((Bᵀ * M) *ᵥ v))

/-- Single-step $\mathcal{H}_\infty$ Riccati operator preserves symmetry. -/
theorem isSymm_hinfRiccatiStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hM : M.IsSymm)
    (hL : IsUnit (hinfLambdaStep B R γ M)) :
    (hinfRiccatiStep A B Q R γ M).IsSymm := by
  rw [hinfRiccatiStep_def, Matrix.mul_assoc Aᵀ]
  exact hQ.add (isSymm_transpose_mul_mul A (isSymm_mul_inv_hinfLambdaStep B hR hM hL))

/-- Single-step $\mathcal{H}_\infty$ Riccati operator preserves positive semidefiniteness when
$\gamma > 0$, $Q \succeq 0$, $R \succ 0$, $M \succeq 0$, and $\gamma^2 I - M \succ 0$. -/
theorem posSemidef_hinfRiccatiStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ}
    (hγ : 0 < γ) (hQ : Q.PosSemidef) (hR : R.PosDef) (hM : M.PosSemidef)
    (hXi : (γ ^ 2 • (1 : Matrix n n ℝ) - M).PosDef) :
    (hinfRiccatiStep A B Q R γ M).PosSemidef := by
  rw [hinfRiccatiStep_def, Matrix.mul_assoc Aᵀ]
  exact hQ.add (posSemidef_transpose_mul_mul A
    (posSemidef_mul_inv_hinfLambdaStep B hγ hR hM hXi))

/-- Every backward iterate `hinfRiccatiIter A B Q R QT γ k` for $k \le T$ is positive semidefinite
under finite-horizon $\gamma$-admissibility when $Q \succeq 0$, $R \succ 0$, and $Q_T \succeq 0$. -/
theorem posSemidef_hinfRiccatiIter {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QT : Matrix n n ℝ} {γ : ℝ} {T : ℕ}
    (hadm : IsHInfAdmissibleFinite A B Q R QT γ T)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef) {k : ℕ} (hk : k ≤ T) :
    (hinfRiccatiIter A B Q R QT γ k).PosSemidef := by
  induction k with
  | zero => exact hQT
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_le hk
    rw [hinfRiccatiIter_succ]
    exact posSemidef_hinfRiccatiStep A B hadm.1 hQ hR (ih (Nat.le_of_lt hkT)) (hadm.2 k hkT)

/-- Every backward iterate `hinfRiccatiIter A B Q R QT γ k` for $k \le T$ is symmetric under
finite-horizon $\gamma$-admissibility when $Q \succeq 0$, $R \succ 0$, and $Q_T \succeq 0$. -/
theorem isSymm_hinfRiccatiIter {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QT : Matrix n n ℝ} {γ : ℝ} {T : ℕ}
    (hadm : IsHInfAdmissibleFinite A B Q R QT γ T)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef) {k : ℕ} (hk : k ≤ T) :
    (hinfRiccatiIter A B Q R QT γ k).IsSymm :=
  (posSemidef_hinfRiccatiIter hadm hQ hR hQT hk).isHermitian.isSymm

end RiccatiWellPosedness

/-! ### Closed-loop saddle identities and Lyapunov relation for $F^\infty$ -/

section ClosedLoopLyapunov

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Closed-loop transition identity $A - B K^\infty + \gamma^{-2} M \Lambda(\gamma, M)^{-1} A =
\Lambda(\gamma, M)^{-1} A$ (`main.tex:219`). -/
theorem hinfClosedLoop_add_worstDisturbance (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ)
    (hL : IsUnit (hinfLambdaStep B R γ M)) :
    A - B * hinfFeedbackGain A B R γ M + (γ⁻¹ ^ 2) • (M * hinfSaddleStep A B R γ M) =
      hinfSaddleStep A B R γ M := by
  let L := hinfLambdaStep B R γ M
  let S := hinfSaddleStep A B R γ M
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hLS : L * S = A := by
    dsimp only [S]
    rw [hinfSaddleStep_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet, Matrix.one_mul]
  have hLS_expand : L * S = S + B * hinfFeedbackGain A B R γ M - (γ⁻¹ ^ 2) • (M * S) := by
    dsimp only [L, S]
    rw [hinfLambdaStep_def, hinfFeedbackGain_def, hinfSaddleStep_def, Matrix.add_mul,
      Matrix.one_mul, sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    abel
  change A - B * hinfFeedbackGain A B R γ M + (γ⁻¹ ^ 2) • (M * S) = S
  nth_rw 1 [← hLS, hLS_expand]
  abel

/-- Generalized Lyapunov identity for $F^\infty = A - B K^\infty$ (`main.tex:301`):
$\mathcal{T}_\gamma(M) = (F^\infty)^\top M F^\infty + Q + (K^\infty)^\top R K^\infty +
\gamma^{-2} S^\top M (I - \gamma^{-2} M) M S$ where $S = \Lambda(\gamma, M)^{-1} A$. -/
theorem hinfRiccatiStep_eq_lyapunov (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hR : R.IsSymm) (hL : IsUnit (hinfLambdaStep B R γ M)) :
    hinfRiccatiStep A B Q R γ M =
      (A - B * hinfFeedbackGain A B R γ M)ᵀ * M * (A - B * hinfFeedbackGain A B R γ M) +
        Q + (hinfFeedbackGain A B R γ M)ᵀ * R * hinfFeedbackGain A B R γ M +
        (γ⁻¹ ^ 2) • ((hinfSaddleStep A B R γ M)ᵀ * M *
          (1 - (γ⁻¹ ^ 2) • M) * M * hinfSaddleStep A B R γ M) := by
  let L := hinfLambdaStep B R γ M
  let S := hinfSaddleStep A B R γ M
  let KInf := hinfFeedbackGain A B R γ M
  let FInf := A - B * KInf
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hLS : L * S = A := by
    dsimp only [S]
    rw [hinfSaddleStep_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet, Matrix.one_mul]
  have hFInf : FInf = (1 - (γ⁻¹ ^ 2) • M) * S := by
    have hcl := hinfClosedLoop_add_worstDisturbance A B R γ M hL
    have hsub : FInf = S - (γ⁻¹ ^ 2) • (M * S) := eq_sub_of_add_eq hcl
    rw [hsub, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have hFInf_quad : FInfᵀ * M * FInf +
      (γ⁻¹ ^ 2) • (Sᵀ * M * (1 - (γ⁻¹ ^ 2) • M) * M * S) =
      Sᵀ * (M - (γ⁻¹ ^ 2) • (M * M)) * S := by
    have h1m_symm : (1 - (γ⁻¹ ^ 2) • M).IsSymm := (isSymm_one).sub (hM.smul _)
    rw [hFInf, transpose_mul, h1m_symm.eq]
    have hmid : (1 - (γ⁻¹ ^ 2) • M) * M * (1 - (γ⁻¹ ^ 2) • M) +
        (γ⁻¹ ^ 2) • (M * (1 - (γ⁻¹ ^ 2) • M) * M) = M - (γ⁻¹ ^ 2) • (M * M) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, smul_smul, smul_sub]
      abel
    calc
      Sᵀ * (1 - (γ⁻¹ ^ 2) • M) * M * ((1 - (γ⁻¹ ^ 2) • M) * S) +
          (γ⁻¹ ^ 2) • (Sᵀ * M * (1 - (γ⁻¹ ^ 2) • M) * M * S)
          = Sᵀ * ((1 - (γ⁻¹ ^ 2) • M) * M * (1 - (γ⁻¹ ^ 2) • M) +
              (γ⁻¹ ^ 2) • (M * (1 - (γ⁻¹ ^ 2) • M) * M)) * S := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
      _ = Sᵀ * (M - (γ⁻¹ ^ 2) • (M * M)) * S := by rw [hmid]
  have hKInf_quad : KInfᵀ * R * KInf = Sᵀ * (M * B * R⁻¹ * Bᵀ * M) * S := by
    have hKInf_eq : KInf = R⁻¹ * Bᵀ * M * S := by
      dsimp only [KInf, S]
      rw [hinfFeedbackGain_def, hinfSaddleStep_def, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc]
    rw [hKInf_eq, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hM.eq,
      transpose_nonsing_inv, hR.eq]
    simp only [Matrix.mul_assoc]
    calc
      Sᵀ * (M * (B * (R⁻¹ * (R * (R⁻¹ * (Bᵀ * (M * S)))))))
          = Sᵀ * (M * (B * ((R⁻¹ * R * R⁻¹) * (Bᵀ * (M * S))))) := by
            simp only [Matrix.mul_assoc]
      _ = Sᵀ * (M * (B * (R⁻¹ * (Bᵀ * (M * S))))) := by rw [inv_mul_self_mul_inv R]
  have hSTM : Sᵀ * M = Aᵀ * M * L⁻¹ := by
    have hMLinv_symm := isSymm_mul_inv_hinfLambdaStep B hR hM hL
    dsimp only [S]
    calc
      (L⁻¹ * A)ᵀ * M = Aᵀ * (L⁻¹)ᵀ * Mᵀ := by rw [transpose_mul, hM.eq]
      _ = Aᵀ * (M * L⁻¹)ᵀ := by rw [transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ * (M * L⁻¹) := by rw [hMLinv_symm.eq]
      _ = Aᵀ * M * L⁻¹ := by rw [Matrix.mul_assoc]
  have hSTMLS : Sᵀ * (M * L) * S = Aᵀ * M * L⁻¹ * A := by
    calc
      Sᵀ * (M * L) * S = (Sᵀ * M) * (L * S) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * M * L⁻¹ * A := by rw [hSTM, hLS]
  change Q + Aᵀ * M * L⁻¹ * A =
    FInfᵀ * M * FInf + Q + KInfᵀ * R * KInf + (γ⁻¹ ^ 2) • (Sᵀ * M * (1 - (γ⁻¹ ^ 2) • M) * M * S)
  calc
    Q + Aᵀ * M * L⁻¹ * A = Q + Sᵀ * (M * L) * S := by rw [hSTMLS]
    _ = Q + Sᵀ * ((M - (γ⁻¹ ^ 2) • (M * M)) + M * B * R⁻¹ * Bᵀ * M) * S := by
          rw [mul_hinfLambdaStep_eq]
    _ = Q + (Sᵀ * (M - (γ⁻¹ ^ 2) • (M * M)) * S + Sᵀ * (M * B * R⁻¹ * Bᵀ * M) * S) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = FInfᵀ * M * FInf + Q + KInfᵀ * R * KInf +
          (γ⁻¹ ^ 2) • (Sᵀ * M * (1 - (γ⁻¹ ^ 2) • M) * M * S) := by
          rw [← hFInf_quad, ← hKInf_quad]
          abel

/-- Along any stationary $\mathcal{H}_\infty$ ARE solution $M$, the closed-loop Stein operator
$M - (F^\infty)^\top M F^\infty$ dominates $Q + (K^\infty)^\top R K^\infty$ in the Loewner
order. -/
theorem steinLinearMap_hinfClosedLoop_sub_posSemidef {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ}
    (hARE : IsHInfARE A B Q R γ M) (hR : R.PosDef) :
    (Matrix.steinLinearMap (A - B * hinfFeedbackGain A B R γ M) M -
      (Q + (hinfFeedbackGain A B R γ M)ᵀ * R * hinfFeedbackGain A B R γ M)).PosSemidef := by
  rcases hARE with ⟨hγ, hM, hXi, hRicc⟩
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hL : IsUnit (hinfLambdaStep B R γ M) := isUnit_hinfLambdaStep B hγ hR hM hXi
  let KInf := hinfFeedbackGain A B R γ M
  let FInf := A - B * KInf
  let S := hinfSaddleStep A B R γ M
  have hlyap : M = FInfᵀ * M * FInf + Q + KInfᵀ * R * KInf +
      (γ⁻¹ ^ 2) • (Sᵀ * M * (1 - (γ⁻¹ ^ 2) • M) * M * S) :=
    hRicc.symm.trans (hinfRiccatiStep_eq_lyapunov A B Q hMsymm hRsymm hL)
  have hdiff : Matrix.steinLinearMap FInf M - (Q + KInfᵀ * R * KInf) =
      (γ⁻¹ ^ 2) • ((M * S)ᵀ * (1 - (γ⁻¹ ^ 2) • M) * (M * S)) := by
    rw [Matrix.steinLinearMap_apply]
    have htr : Sᵀ * M * (1 - (γ⁻¹ ^ 2) • M) * M * S =
        (M * S)ᵀ * (1 - (γ⁻¹ ^ 2) • M) * (M * S) := by
      rw [transpose_mul, hMsymm.eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [← htr]
    calc
      M - FInfᵀ * M * FInf - (Q + KInfᵀ * R * KInf)
          = (FInfᵀ * M * FInf + Q + KInfᵀ * R * KInf +
              (γ⁻¹ ^ 2) • (Sᵀ * M * (1 - (γ⁻¹ ^ 2) • M) * M * S)) -
              FInfᵀ * M * FInf - (Q + KInfᵀ * R * KInf) := by
            nth_rw 1 [hlyap]
      _ = (γ⁻¹ ^ 2) • (Sᵀ * M * (1 - (γ⁻¹ ^ 2) • M) * M * S) := by abel
  rw [hdiff]
  have h1m_pos : (1 - (γ⁻¹ ^ 2) • M).PosSemidef := by
    have hscale : 1 - (γ⁻¹ ^ 2) • M = (γ⁻¹ ^ 2) • (γ ^ 2 • (1 : Matrix n n ℝ) - M) := by
      rw [smul_sub, smul_smul]
      have h1 : γ⁻¹ ^ 2 * γ ^ 2 = 1 := by field_simp [hγ.ne']
      rw [h1, one_smul]
    rw [hscale]
    exact hXi.posSemidef.smul (by positivity)
  exact (posSemidef_transpose_mul_mul (M * S) h1m_pos).smul (by positivity)

/-- Under a stabilizing $\mathcal{H}_\infty$ ARE solution with $Q = C^\top C$, $R \succ 0$, and
$(A, C)$ detectable, the closed-loop state matrix $F^\infty = A - B K^\infty$ is Schur stable
(`main.tex:310`). -/
theorem isSchurStable_hinfClosedLoop_of_isDetectable {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ} {p : Type*}
    [Fintype p] {C : Matrix p n ℝ}
    (hARE : IsHInfStabilizingARE A B Q R γ M)
    (hQ : Q = Cᵀ * C) (hR : R.PosDef)
    (hdet : Matrix.IsDetectable A C) :
    (A - B * hinfFeedbackGain A B R γ M).IsSchurStable := by
  let KInf := hinfFeedbackGain A B R γ M
  let FInf := A - B * KInf
  obtain ⟨L, hL⟩ := Matrix.isDetectable_iff.mp hdet
  obtain ⟨G, hG⟩ := hR.exists_generalLinearGroup_mul_transpose_eq
  let Gm : Matrix m m ℝ := (G : Matrix m m ℝ)
  let Ginv : Matrix m m ℝ := ((G⁻¹ : Matrix.GeneralLinearGroup m ℝ) : Matrix m m ℝ)
  let Caug : Matrix (p ⊕ m) n ℝ := Matrix.fromRows C (Gmᵀ * KInf)
  let Laug : Matrix n (p ⊕ m) ℝ := Matrix.fromCols L (-B * Ginvᵀ)
  have hCaug : Caugᵀ * Caug = Q + KInfᵀ * R * KInf := by
    have hGm : Gm * Gmᵀ = R := hG
    dsimp only [Caug]
    rw [hQ, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, transpose_mul,
      transpose_transpose, Matrix.mul_assoc KInfᵀ Gm, ← Matrix.mul_assoc Gm Gmᵀ KInf, hGm,
      Matrix.mul_assoc KInfᵀ R KInf]
  have hLCaug : Laug * Caug = L * C - B * KInf := by
    dsimp only [Laug, Caug]
    have hGGinv : Gm * Ginv = 1 :=
      congrArg (fun g : Matrix.GeneralLinearGroup m ℝ ↦ (g : Matrix m m ℝ)) (mul_inv_cancel G)
    have hGinvTG : Ginvᵀ * Gmᵀ = 1 := by
      rw [← transpose_mul, hGGinv, transpose_one]
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_assoc (-B) Ginvᵀ,
      ← Matrix.mul_assoc Ginvᵀ Gmᵀ KInf, hGinvTG, Matrix.one_mul]
    abel_nf
    rw [Matrix.smul_mul]
  have hdetFInf : Matrix.IsDetectable FInf Caug := by
    rw [Matrix.isDetectable_iff]
    refine ⟨Laug, ?_⟩
    have heq : FInf - Laug * Caug = A - L * C := by
      dsimp only [FInf]
      rw [hLCaug]
      abel
    rwa [heq]
  have hstein : (Matrix.steinLinearMap FInf M - Caugᵀ * Caug).PosSemidef := by
    rw [hCaug]
    exact steinLinearMap_hinfClosedLoop_sub_posSemidef hARE.1 hR
  exact Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
    hARE.1.2.1 hstein hdetFInf

end ClosedLoopLyapunov

end Papers.arxiv_2203_16237
