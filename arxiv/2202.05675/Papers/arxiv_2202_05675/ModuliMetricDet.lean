module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v1),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2202_05675.ModuliMetric

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Moduli-Space Metric Determinant, Flat Decoupling, and Exponential Coordinates

This module formalizes the determinant formula, singularity structure, flat-segment block
decoupling, and exponential spacing coordinates for the collective-coordinate moduli-space metric
from Section II.E of Filip Blaschke and Ondřej Nicolas Karpíšek,
*Mechanization of scalar field theory in 1+1 dimensions* (`arXiv:2202.05675v1`):

* **Exact general determinant formula for all `N ≥ 1` (`moduliMetricMatrix_det`)**:
  exact closed-form determinant of `g^{XX}` in slope (`moduliMetricMatrix_det_slope`) and
  jump-width (`moduliMetricMatrix_det`) coordinates, together with `N = 1` and `N = 2`
  specializations (`moduliMetricMatrix_det_N1`, `moduliMetricMatrix_det_N2`).
* **Flat-segment block decoupling & singularity classification**: vanishing of off-diagonal blocks
  `g^{xx}` and `g^{xφ}` across any flat segment `Δφ_{a₀} = 0`, vanishing of `det(g^{XX})` on
  flat boundary segments, and strict positivity of `det(g^{XX})` on the nonsingular locus
  (even when interior segments are flat, provided adjacent slopes differ).
* **Exponential spacing coordinates (`expSpacing`)**: `x_i = x_0 + ∑_{c < i} exp(b_c)` enforcing
  `Δx_a = exp(b_a) > 0` and strict joint ordering `x_0 < x_1 < ... < x_N`.

## Main declarations

* `moduliMetricMatrix_det_slope`, `moduliMetricMatrix_det`, `moduliMetricMatrix_det_N1`,
  `moduliMetricMatrix_det_N2`
* `moduliMetricXX_eq_zero_of_flat_crossing`, `moduliMetricXPhiExt_eq_zero_of_flat_crossing`,
  `moduliMetricMatrix_det_eq_zero_of_flat_left`, `moduliMetricMatrix_det_eq_zero_of_flat_right`,
  `moduliMetricMatrix_det_pos`
* `expSpacing`, `expSpacing_def`, `expSpacing_zero`, `segWidth_expSpacing`, `expSpacing_strictMono`

## Source correspondence

* `master2.tex` (`arXiv:2202.05675v1`), Section II.E,
  Eqs. (39) and (40) (lines 420–429).

## Formalization Notes

* In `master2.tex` (`arXiv:2202.05675v1`), Section II.E, Eq. (40)
  (lines 427–429) displays the determinant formula with $(\Delta\phi_a)^4$ inside the product over
  $a = 0, \dots, N - 1$ (and with out-of-range $\Delta x_N, \Delta\phi_N$ in the $a = N - 1$
  factor), and concludes that the determinant vanishes whenever *any* $\Delta\phi_a = 0$.
  The true determinant of the $2N \times 2N$ matrix $\mathbf{g}^{\mathbf{X}\mathbf{X}}$ has
  boundary factors $(\Delta\phi_0)^2 (\Delta\phi_{N-1})^2$ and $N - 1$ interior slope-difference
  factors $(\Delta\phi_{a+1}\Delta x_a - \Delta\phi_a\Delta x_{a+1})^2$ (see
  `moduliMetricMatrix_det` and `Errata.lean`), and remains strictly positive when an interior
  segment is flat provided adjacent slopes are distinct (`moduliMetricMatrix_det_pos`).
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Matrix

/-! ### 1. Exact General Determinant Formula for `g^{XX}` -/

section DeterminantFormula

private def equivFinTwoAdd (m : ℕ) : Fin (2 * (m + 1)) ≃ Fin 2 ⊕ Fin (2 * m) where
  toFun j :=
    if hj : j.1 < 2 then Sum.inl ⟨j.1, hj⟩
    else Sum.inr ⟨j.1 - 2, by omega⟩
  invFun s := match s with
    | Sum.inl k => ⟨k.1, by omega⟩
    | Sum.inr k => ⟨k.1 + 2, by omega⟩
  left_inv j := by
    by_cases hj : j.1 < 2
    · ext; dsimp; simp [hj]
    · ext; dsimp; simp [hj]; omega
  right_inv s := by
    rcases s with k | k
    · dsimp; simp [k.isLt]
    · dsimp; simp

private lemma det_blockDiag2x2 : ∀ (m : ℕ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ),
    (∀ p q : Fin (2 * m), p.1 / 2 ≠ q.1 / 2 → M p q = 0) →
    M.det = ∏ k : Fin m,
      (M ⟨2 * k.1, by omega⟩ ⟨2 * k.1, by omega⟩ *
        M ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ -
      M ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ *
        M ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩)
  | 0, M, _ => by
      have : Subsingleton (Fin (2 * 0)) := ⟨fun a b ↦ absurd a.isLt (by omega)⟩
      simp
  | m + 1, M, hM => by
      let e := equivFinTwoAdd m
      let B := M.reindex e e
      have hB21 : B.toBlocks₂₁ = 0 := by
        ext p q
        simp only [B, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.reindex_apply,
          Matrix.zero_apply]
        apply hM
        have hp : (e.symm (Sum.inr p)).1 = p.1 + 2 := rfl
        have hq : (e.symm (Sum.inl q)).1 = q.1 := rfl
        have hq2 : q.1 < 2 := q.isLt
        omega
      have hdet_B : B.det = B.toBlocks₁₁.det * B.toBlocks₂₂.det := by
        have hsplit : B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ 0 B.toBlocks₂₂ := by
          rw [← hB21]
          exact (Matrix.fromBlocks_toBlocks B).symm
        rw [hsplit]
        exact Matrix.det_fromBlocks_zero₂₁ B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₂
      have hdet11 : B.toBlocks₁₁.det =
          M ⟨2 * (0 : Fin (m + 1)).1, by omega⟩ ⟨2 * (0 : Fin (m + 1)).1, by omega⟩ *
            M ⟨2 * (0 : Fin (m + 1)).1 + 1, by omega⟩ ⟨2 * (0 : Fin (m + 1)).1 + 1, by omega⟩ -
          M ⟨2 * (0 : Fin (m + 1)).1, by omega⟩ ⟨2 * (0 : Fin (m + 1)).1 + 1, by omega⟩ *
            M ⟨2 * (0 : Fin (m + 1)).1 + 1, by omega⟩ ⟨2 * (0 : Fin (m + 1)).1, by omega⟩ := by
        rw [Matrix.det_fin_two]
        have hb : ∀ p q : Fin 2,
            B.toBlocks₁₁ p q = M ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ := fun p q ↦ rfl
        rw [hb 0 0, hb 1 1, hb 0 1, hb 1 0]
        rfl
      have hdet22 : B.toBlocks₂₂.det = ∏ k : Fin m,
          (M ⟨2 * k.succ.1, by omega⟩ ⟨2 * k.succ.1, by omega⟩ *
            M ⟨2 * k.succ.1 + 1, by omega⟩ ⟨2 * k.succ.1 + 1, by omega⟩ -
          M ⟨2 * k.succ.1, by omega⟩ ⟨2 * k.succ.1 + 1, by omega⟩ *
            M ⟨2 * k.succ.1 + 1, by omega⟩ ⟨2 * k.succ.1, by omega⟩) := by
        have hb : ∀ p q : Fin (2 * m),
            B.toBlocks₂₂ p q = M ⟨p.1 + 2, by omega⟩ ⟨q.1 + 2, by omega⟩ := fun p q ↦ rfl
        have hrec := det_blockDiag2x2 m B.toBlocks₂₂ (fun p q hpq ↦ by
          rw [hb]
          apply hM
          dsimp
          omega)
        rw [hrec]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have h0 : (⟨(⟨2 * k.1, by omega⟩ : Fin (2 * m)).1 + 2, by omega⟩ : Fin (2 * (m + 1))) =
            ⟨2 * k.succ.1, by omega⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
        have h1 : (⟨(⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m)).1 + 2, by omega⟩ : Fin (2 * (m + 1))) =
            ⟨2 * k.succ.1 + 1, by omega⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
        rw [hb, hb, hb, hb, h0, h1]
      rw [← Matrix.det_reindex_self e M]
      change B.det = _
      rw [hdet_B, hdet11, hdet22, Fin.prod_univ_succ]

private def equivSegFin (N : ℕ) : Fin N × Fin 2 ≃ Fin (2 * N) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun j := (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, Nat.mod_lt j.1 zero_lt_two⟩)
  left_inv p := by
    ext
    · have hp : p.2.1 < 2 := p.2.isLt
      simp [Nat.mul_add_div zero_lt_two, Nat.div_eq_of_lt hp]
    · have hp : p.2.1 < 2 := p.2.isLt
      simp [Nat.mod_eq_of_lt hp]
  right_inv j := by
    ext
    simp [Nat.div_add_mod]

private def equivModFin (N : ℕ) (hN : 0 < N) :
    Fin (N + 1) ⊕ Fin (N - 1) ≃ Fin (2 * N) where
  toFun s := match s with
    | Sum.inl i =>
        if hi0 : i.1 = 0 then ⟨0, by omega⟩
        else if hiN : i.1 = N then ⟨2 * N - 1, by omega⟩
        else ⟨2 * i.1 - 1, by omega⟩
    | Sum.inr b => ⟨2 * b.1 + 2, by omega⟩
  invFun j :=
    if hj0 : j.1 = 0 then Sum.inl ⟨0, by omega⟩
    else if hjN : j.1 = 2 * N - 1 then Sum.inl ⟨N, by omega⟩
    else if hjodd : j.1 % 2 = 1 then Sum.inl ⟨(j.1 + 1) / 2, by omega⟩
    else Sum.inr ⟨(j.1 - 2) / 2, by omega⟩
  left_inv s := by
    rcases s with i | b
    · by_cases hi0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi]; simp only [↓reduceDIte]
      · by_cases hiN : i.1 = N
        · have hi : i = ⟨N, by omega⟩ := Fin.ext hiN
          have hN0 : N ≠ 0 := hN.ne'
          have h2N0 : 2 * N - 1 ≠ 0 := by omega
          rw [hi]; simp only [hN0, ↓reduceDIte, h2N0]
        · have hilt : i.1 < N := by have := i.isLt; omega
          have h1 : 2 * i.1 - 1 ≠ 0 := by omega
          have h2 : 2 * i.1 - 1 ≠ 2 * N - 1 := by omega
          have h3 : (2 * i.1 - 1) % 2 = 1 := by omega
          simp only [hi0, ↓reduceDIte, hiN, h1, h2, h3, Sum.inl.injEq]
          exact Fin.ext (by dsimp; omega)
    · have h1 : 2 * b.1 + 2 ≠ 0 := by omega
      have h2 : 2 * b.1 + 2 ≠ 2 * N - 1 := by omega
      have h3 : (2 * b.1 + 2) % 2 ≠ 1 := by omega
      simp only [h1, ↓reduceDIte, h2, h3, Sum.inr.injEq]
      exact Fin.ext (by dsimp; omega)
  right_inv j := by
    by_cases hj0 : j.1 = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj]; simp only [↓reduceDIte]
    · by_cases hjN : j.1 = 2 * N - 1
      · have hj : j = ⟨2 * N - 1, by omega⟩ := Fin.ext hjN
        have h2N0 : 2 * N - 1 ≠ 0 := by omega
        have hN0 : N ≠ 0 := hN.ne'
        rw [hj]; simp only [h2N0, ↓reduceDIte, hN0]
      · by_cases hjodd : j.1 % 2 = 1
        · have h1 : (j.1 + 1) / 2 ≠ 0 := by omega
          have h2 : (j.1 + 1) / 2 ≠ N := by omega
          simp only [hj0, ↓reduceDIte, hjN, hjodd, h1, h2]
          exact Fin.ext (by dsimp; omega)
        · simp only [hj0, ↓reduceDIte, hjN, hjodd]
          exact Fin.ext (by dsimp; omega)

private lemma equivModFin_inl_last {N : ℕ} (hN : 0 < N) {i : Fin (N + 1)} (hiN : i.1 = N) :
    (equivModFin N hN (Sum.inl i)).1 = 2 * N - 1 := by
  have hN0 : N ≠ 0 := hN.ne'
  change (if hi0' : i.1 = 0 then (⟨0, by omega⟩ : Fin (2 * N))
    else if hiN' : i.1 = N then ⟨2 * N - 1, by omega⟩
    else ⟨2 * i.1 - 1, by omega⟩).1 = 2 * N - 1
  simp only [hiN, hN0, ↓reduceDIte]

private lemma equivModFin_inl_of_ne {N : ℕ} (hN : 0 < N) {i : Fin (N + 1)}
    (hi0 : i.1 ≠ 0) (hiN : i.1 ≠ N) :
    (equivModFin N hN (Sum.inl i)).1 = 2 * i.1 - 1 := by
  change (if hi0' : i.1 = 0 then (⟨0, by omega⟩ : Fin (2 * N))
    else if hiN' : i.1 = N then ⟨2 * N - 1, by omega⟩
    else ⟨2 * i.1 - 1, by omega⟩).1 = 2 * i.1 - 1
  simp only [hi0, ↓reduceDIte, hiN]

private lemma equivModFin_inr {N : ℕ} (hN : 0 < N) (b : Fin (N - 1)) :
    (equivModFin N hN (Sum.inr b)).1 = 2 * b.1 + 2 := rfl

private def equivFirstFin (M : ℕ) : Fin (M + 1) ≃ Fin 1 ⊕ Fin M where
  toFun j := if hj : j.1 = 0 then Sum.inl 0 else Sum.inr ⟨j.1 - 1, by omega⟩
  invFun s := match s with
    | Sum.inl _ => 0
    | Sum.inr k => ⟨k.1 + 1, by omega⟩
  left_inv j := by
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte]
      exact Fin.ext hj.symm
    · simp only [hj, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
  right_inv s := by
    rcases s with k | k
    · simp only [Fin.val_zero, ↓reduceDIte, Sum.inl.injEq]
      exact (Fin.eq_zero k).symm
    · have h1 : (⟨k.1 + 1, by omega⟩ : Fin (M + 1)).1 ≠ 0 := by dsimp; omega
      simp only [h1, ↓reduceDIte, Sum.inr.injEq]
      exact Fin.ext rfl

private def equivLastFin (M : ℕ) : Fin (M + 1) ≃ Fin M ⊕ Fin 1 where
  toFun j := if hj : j.1 < M then Sum.inl ⟨j.1, hj⟩ else Sum.inr 0
  invFun s := match s with
    | Sum.inl k => ⟨k.1, by omega⟩
    | Sum.inr _ => ⟨M, by omega⟩
  left_inv j := by
    by_cases hj : j.1 < M
    · simp only [hj, ↓reduceDIte]
    · simp only [hj, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
  right_inv s := by
    rcases s with k | k
    · simp only [k.isLt, ↓reduceDIte]
    · simp only [lt_self_iff_false, ↓reduceDIte, Fin.isValue, Sum.inr.injEq]
      exact (Fin.eq_zero k).symm

/-- **Exact general determinant of `g^{XX}` in slope coordinates for all `N ≥ 1`**:
`det(g^{XX}) = (1 / 12^N) * (∏ a, Δx_a^2) * k_0^2 * k_{N-1}^2 * ∏ b, (k_{b+1} - k_b)^2`. -/
theorem moduliMetricMatrix_det_slope {N : ℕ} (hN : 0 < N) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    (moduliMetricMatrix vL vR x φ).det =
      (1 / 12 ^ N : ℝ) * (∏ a : Fin N, segWidth x a ^ 2) *
        segSlope vL vR x φ ⟨0, hN⟩ ^ 2 *
        segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 *
        ∏ b : Fin (N - 1),
          (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
            segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2 := by
  let eS := equivSegFin N
  let eM := equivModFin N hN
  let Q' := (segTraceQuadMatrix x).reindex eS eS
  let J' := (traceVelJacobian vL vR x φ).reindex eS eM
  have hQ_entry : ∀ p q : Fin (2 * N),
      Q' p q = segTraceQuadMatrix x (eS.symm p) (eS.symm q) := fun _ _ ↦ rfl
  have hJ_entry : ∀ p q : Fin (2 * N),
      J' p q = traceVelJacobian vL vR x φ (eS.symm p) (eM.symm q) := fun _ _ ↦ rfl
  have hfac : moduliMetricMatrix vL vR x φ = (J'ᵀ * Q' * J').reindex eM.symm eM.symm := by
    rw [moduliMetricMatrix_eq_transpose_mul]
    ext c₁ c₂
    simp only [Matrix.reindex_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Equiv.symm_symm]
    symm
    calc
      ∑ p : Fin (2 * N), (∑ q : Fin (2 * N), J' q (eM c₁) * Q' q p) * J' p (eM c₂)
        = ∑ r : Fin N × Fin 2,
            (∑ q : Fin (2 * N), J' q (eM c₁) * Q' q (eS r)) * J' (eS r) (eM c₂) :=
          (Fintype.sum_equiv eS
            (fun r ↦ (∑ q : Fin (2 * N), J' q (eM c₁) * Q' q (eS r)) * J' (eS r) (eM c₂))
            (fun p ↦ (∑ q : Fin (2 * N), J' q (eM c₁) * Q' q p) * J' p (eM c₂))
            (fun _ ↦ rfl)).symm
      _ = ∑ r : Fin N × Fin 2,
            (∑ x_1 : Fin N × Fin 2,
              traceVelJacobian vL vR x φ x_1 c₁ * segTraceQuadMatrix x x_1 r) *
              traceVelJacobian vL vR x φ r c₂ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hJ_entry, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          congr 1
          exact (Fintype.sum_equiv eS
            (fun x_1 ↦ traceVelJacobian vL vR x φ x_1 c₁ * segTraceQuadMatrix x x_1 r)
            (fun q ↦ J' q (eM c₁) * Q' q (eS r))
            (fun x_1 ↦ by
              rw [hJ_entry, hQ_entry, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
                Equiv.symm_apply_apply])).symm
  have hdet_mul : (moduliMetricMatrix vL vR x φ).det = J'.det ^ 2 * Q'.det := by
    rw [hfac, Matrix.det_reindex_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hdet_Q : Q'.det = ∏ a : Fin N, (segWidth x a ^ 2 / 12) := by
    rw [det_blockDiag2x2 N Q' (fun p q hpq ↦ by
      rw [hQ_entry]
      simp only [segTraceQuadMatrix_def, Matrix.of_apply]
      have hfst : (eS.symm p).1 ≠ (eS.symm q).1 := fun h ↦ hpq (congrArg Fin.val h)
      exact ite_eq_right hfst)]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have h0 : (⟨2 * a.1, by omega⟩ : Fin (2 * N)) = eS (a, ⟨0, by omega⟩) := by
      ext; simp [eS, equivSegFin]
    have h1 : (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * N)) = eS (a, ⟨1, by omega⟩) := by
      ext; simp [eS, equivSegFin]
    rw [hQ_entry, hQ_entry, hQ_entry, hQ_entry, h0, h1]
    simp only [Equiv.symm_apply_apply, segTraceQuadMatrix_def, Matrix.of_apply]
    simp
    ring
  have hdet_J : J'.det =
      (-segSlope vL vR x φ ⟨0, hN⟩) *
        (∏ b : Fin (N - 1),
          (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
            segSlope vL vR x φ ⟨b.1, by omega⟩)) *
        (-segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) := by
    obtain ⟨M, hNM⟩ : ∃ M, 2 * N = M + 1 := ⟨2 * N - 1, by omega⟩
    let eCongr : Fin (2 * N) ≃ Fin (M + 1) := finCongr hNM
    let J1 := (J'.reindex eCongr eCongr).reindex (equivFirstFin M) (equivFirstFin M)
    have hJ1_entry : ∀ u v : Fin 1 ⊕ Fin M,
        J1 u v = traceVelJacobian vL vR x φ
          (eS.symm (eCongr.symm ((equivFirstFin M).symm u)))
          (eM.symm (eCongr.symm ((equivFirstFin M).symm v))) := fun _ _ ↦ rfl
    have hJ1_12 : J1.toBlocks₁₂ = 0 := by
      ext p q
      change J1 (Sum.inl p) (Sum.inr q) = 0
      rw [hJ1_entry]
      have hp0 : p = 0 := Fin.eq_zero p
      subst hp0
      have hrow : eCongr.symm ((equivFirstFin M).symm (Sum.inl 0)) =
          eS (⟨0, hN⟩, ⟨0, by omega⟩) := by
        ext; rfl
      have hcol_ne : eM.symm (eCongr.symm ((equivFirstFin M).symm (Sum.inr q))) ≠
          Sum.inl (⟨0, hN⟩ : Fin N).castSucc := by
        intro h
        have h1 := congrArg eM h
        rw [Equiv.apply_symm_apply] at h1
        have hv := congrArg Fin.val h1
        have hlhs : (eCongr.symm ((equivFirstFin M).symm (Sum.inr q))).1 = q.1 + 1 := rfl
        have hrhs : (eM (Sum.inl (⟨0, hN⟩ : Fin N).castSucc)).1 = 0 := rfl
        rw [hlhs, hrhs] at hv
        omega
      rw [hrow, Equiv.symm_apply_apply]
      rcases hcol : eM.symm (eCongr.symm ((equivFirstFin M).symm (Sum.inr q))) with i | b
      · have hi : (⟨0, hN⟩ : Fin N).castSucc ≠ i := fun heq ↦ hcol_ne (by rw [hcol, heq])
        change (if (⟨0, hN⟩ : Fin N).castSucc = i then _ else 0) = 0
        exact ite_eq_right hi
      · have hb : (⟨0, hN⟩ : Fin N).castSucc ≠ interiorJointIdx b := fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp at hv
        change (if (⟨0, hN⟩ : Fin N).castSucc = interiorJointIdx b then 1 else 0) = 0
        exact ite_eq_right hb
    have hdet_J1 : J'.det = J1.toBlocks₁₁.det * J1.toBlocks₂₂.det := by
      rw [← Matrix.det_reindex_self eCongr J', ← Matrix.det_reindex_self (equivFirstFin M)]
      change J1.det = _
      have hsplit : J1 = Matrix.fromBlocks J1.toBlocks₁₁ 0 J1.toBlocks₂₁ J1.toBlocks₂₂ := by
        rw [← hJ1_12]
        exact (Matrix.fromBlocks_toBlocks J1).symm
      rw [hsplit]
      exact Matrix.det_fromBlocks_zero₁₂ J1.toBlocks₁₁ J1.toBlocks₂₁ J1.toBlocks₂₂
    have hdet_J1_11 : J1.toBlocks₁₁.det = -segSlope vL vR x φ ⟨0, hN⟩ := by
      rw [Matrix.det_unique]
      change J1 (Sum.inl 0) (Sum.inl 0) = -segSlope vL vR x φ ⟨0, hN⟩
      rw [hJ1_entry]
      have hrow : eCongr.symm ((equivFirstFin M).symm (Sum.inl 0)) =
          eS (⟨0, hN⟩, ⟨0, by omega⟩) := by
        ext; rfl
      have hcol : eCongr.symm ((equivFirstFin M).symm (Sum.inl 0)) =
          eM (Sum.inl (⟨0, hN⟩ : Fin N).castSucc) := by
        ext; rfl
      have harg1 : eS.symm (eCongr.symm ((equivFirstFin M).symm (Sum.inl 0))) =
          (⟨0, hN⟩, ⟨0, by omega⟩) := by rw [hrow, Equiv.symm_apply_apply]
      have harg2 : eM.symm (eCongr.symm ((equivFirstFin M).symm (Sum.inl 0))) =
          Sum.inl (⟨0, hN⟩ : Fin N).castSucc := by rw [hcol, Equiv.symm_apply_apply]
      rw [harg1, harg2]
      change (if (⟨0, hN⟩ : Fin N).castSucc = (⟨0, hN⟩ : Fin N).castSucc then
        -segSlope vL vR x φ ⟨0, hN⟩ else 0) = -segSlope vL vR x φ ⟨0, hN⟩
      exact ite_eq_left rfl
    have hM_eq : M = 2 * (N - 1) + 1 := by omega
    let eCongr2 : Fin M ≃ Fin (2 * (N - 1) + 1) := finCongr hM_eq
    let J2 := (J1.toBlocks₂₂.reindex eCongr2 eCongr2).reindex
      (equivLastFin (2 * (N - 1))) (equivLastFin (2 * (N - 1)))
    have hJ2_entry : ∀ u v : Fin (2 * (N - 1)) ⊕ Fin 1,
        J2 u v = traceVelJacobian vL vR x φ
          (eS.symm ⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm u)).1 + 1, by omega⟩)
          (eM.symm ⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm v)).1 + 1, by omega⟩) :=
      fun _ _ ↦ rfl
    have hJ2_21 : J2.toBlocks₂₁ = 0 := by
      ext p q
      change J2 (Sum.inr p) (Sum.inl q) = 0
      rw [hJ2_entry]
      have hp0 : p = 0 := Fin.eq_zero p
      subst hp0
      have hidx1 : (⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inr 0))).1 + 1,
          by omega⟩ : Fin (2 * N)) = eS (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ⟨1, by omega⟩) := by
        ext; dsimp [eCongr2, equivLastFin, eS, equivSegFin]
      have hidx2 : (⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inl q))).1 + 1,
          by omega⟩ : Fin (2 * N)) = ⟨q.1 + 1, by omega⟩ := rfl
      have hcol_ne : eM.symm ⟨q.1 + 1, by omega⟩ ≠
          Sum.inl (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ := by
        intro h
        have h1 := congrArg eM h
        rw [Equiv.apply_symm_apply] at h1
        have hv := congrArg Fin.val h1
        have hq : q.1 < 2 * (N - 1) := q.isLt
        have hlhs : (⟨q.1 + 1, by omega⟩ : Fin (2 * N)).1 = q.1 + 1 := rfl
        have hrhs : (eM (Sum.inl (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ)).1 =
            2 * N - 1 := by
          have h2' : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ.1 = N := by
            simp; omega
          exact equivModFin_inl_last hN h2'
        rw [hlhs, hrhs] at hv
        omega
      rw [hidx1, hidx2, Equiv.symm_apply_apply]
      rcases hcol : eM.symm ⟨q.1 + 1, by omega⟩ with i | b
      · have hi : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ ≠ i :=
          fun heq ↦ hcol_ne (by rw [hcol, heq])
        change (if (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ = i then _ else 0) = 0
        exact ite_eq_right hi
      · have hb : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ ≠ interiorJointIdx b := by
          intro heq
          have hv := congrArg Fin.val heq
          have hb_lt : b.1 < N - 1 := b.isLt
          simp at hv
          omega
        change (if (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ = interiorJointIdx b
          then 1 else 0) = 0
        exact ite_eq_right hb
    have hdet_J2 : J1.toBlocks₂₂.det = J2.toBlocks₁₁.det * J2.toBlocks₂₂.det := by
      rw [← Matrix.det_reindex_self eCongr2 J1.toBlocks₂₂,
        ← Matrix.det_reindex_self (equivLastFin (2 * (N - 1)))]
      change J2.det = _
      have hsplit : J2 = Matrix.fromBlocks J2.toBlocks₁₁ J2.toBlocks₁₂ 0 J2.toBlocks₂₂ := by
        rw [← hJ2_21]
        exact (Matrix.fromBlocks_toBlocks J2).symm
      rw [hsplit]
      exact Matrix.det_fromBlocks_zero₂₁ J2.toBlocks₁₁ J2.toBlocks₁₂ J2.toBlocks₂₂
    have hdet_J2_22 : J2.toBlocks₂₂.det =
        -segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
      rw [Matrix.det_unique]
      change J2 (Sum.inr 0) (Sum.inr 0) = -segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      rw [hJ2_entry]
      have hrow : (⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inr 0))).1 + 1,
          by omega⟩ : Fin (2 * N)) = eS (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ⟨1, by omega⟩) := by
        ext; dsimp [eCongr2, equivLastFin, eS, equivSegFin]
      have hcol : (⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inr 0))).1 + 1,
          by omega⟩ : Fin (2 * N)) =
          eM (Sum.inl (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ) := by
        have h2' : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ.1 = N := by
          simp; omega
        ext
        change (eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inr 0))).1 + 1 =
          (equivModFin N hN (Sum.inl (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ)).1
        rw [equivModFin_inl_last hN h2']
        dsimp [eCongr2, equivLastFin]
        omega
      have harg1 : eS.symm ⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inr 0))).1 + 1,
          by omega⟩ = (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ⟨1, by omega⟩) := by
        rw [hrow, Equiv.symm_apply_apply]
      have harg2 : eM.symm ⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inr 0))).1 + 1,
          by omega⟩ = Sum.inl (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ := by
        rw [hcol, Equiv.symm_apply_apply]
      rw [harg1, harg2]
      change (if (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ =
          (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ then
        -segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ else 0) =
        -segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      exact ite_eq_left rfl
    have hdet_J2_11 : J2.toBlocks₁₁.det = ∏ b : Fin (N - 1),
        (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
          segSlope vL vR x φ ⟨b.1, by omega⟩) := by
      rw [det_blockDiag2x2 (N - 1) J2.toBlocks₁₁ (fun p q hpq ↦ by
        change J2 (Sum.inl p) (Sum.inl q) = 0
        rw [hJ2_entry]
        have hp_lt : p.1 < 2 * (N - 1) := p.isLt
        have hq_lt : q.1 < 2 * (N - 1) := q.isLt
        let bR : Fin (N - 1) := ⟨p.1 / 2, by omega⟩
        let bRSeg : Fin N := ⟨bR.1, by omega⟩
        let qSeg : Fin (N - 1) := ⟨q.1 / 2, by omega⟩
        let qJoint : Fin (N + 1) := ⟨qSeg.1 + 1, by omega⟩
        have hrow : (⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inl p))).1 + 1,
            by omega⟩ : Fin (2 * N)) =
            eS (if p.1 % 2 = 0 then (bRSeg, ⟨1, by omega⟩)
                else (⟨bR.1 + 1, by omega⟩, ⟨0, by omega⟩)) := by
          ext
          split_ifs <;> dsimp [eCongr2, equivLastFin, eS, equivSegFin, bR, bRSeg] <;> omega
        have hcol : (⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inl q))).1 + 1,
            by omega⟩ : Fin (2 * N)) =
            eM (if q.1 % 2 = 0 then Sum.inl qJoint else Sum.inr qSeg) := by
          ext
          split_ifs with hq0
          · have h1 : qJoint.1 ≠ 0 := by simp [qJoint]
            have h2 : qJoint.1 ≠ N := by simp [qJoint, qSeg]; omega
            change (eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inl q))).1 + 1 =
              (equivModFin N hN (Sum.inl qJoint)).1
            rw [equivModFin_inl_of_ne hN h1 h2]
            dsimp [eCongr2, equivLastFin, qJoint, qSeg]
            omega
          · change (eCongr2.symm ((equivLastFin (2 * (N - 1))).symm (Sum.inl q))).1 + 1 =
              (equivModFin N hN (Sum.inr qSeg)).1
            rw [equivModFin_inr]
            dsimp [eCongr2, equivLastFin, qSeg]
            omega
        have harg1 : eS.symm ⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
            (Sum.inl p))).1 + 1, by omega⟩ =
            (if p.1 % 2 = 0 then (bRSeg, ⟨1, by omega⟩)
             else (⟨bR.1 + 1, by omega⟩, ⟨0, by omega⟩)) := by
          rw [hrow, Equiv.symm_apply_apply]
        have harg2 : eM.symm ⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
            (Sum.inl q))).1 + 1, by omega⟩ =
            (if q.1 % 2 = 0 then Sum.inl qJoint else Sum.inr qSeg) := by
          rw [hcol, Equiv.symm_apply_apply]
        rw [harg1, harg2]
        split_ifs with hp0 hq0'
        · have hne : bRSeg.succ ≠ qJoint := fun h ↦ by
            have hv := congrArg Fin.val h
            simp [bRSeg, bR, qJoint, qSeg] at hv
            omega
          change (if bRSeg.succ = qJoint then _ else 0) = 0
          exact ite_eq_right hne
        · have hne : bRSeg.succ ≠ interiorJointIdx qSeg := fun h ↦ by
            have hv := congrArg Fin.val h
            simp [bRSeg, bR, qSeg] at hv
            omega
          change (if bRSeg.succ = interiorJointIdx qSeg then 1 else 0) = 0
          exact ite_eq_right hne
        · have hne : (⟨bR.1 + 1, by omega⟩ : Fin N).castSucc ≠ qJoint := fun h ↦ by
            have hv := congrArg Fin.val h
            simp [bR, qJoint, qSeg] at hv
            omega
          change (if (⟨bR.1 + 1, by omega⟩ : Fin N).castSucc = qJoint then _ else 0) = 0
          exact ite_eq_right hne
        · have hne : (⟨bR.1 + 1, by omega⟩ : Fin N).castSucc ≠ interiorJointIdx qSeg := fun h ↦ by
            have hv := congrArg Fin.val h
            simp [bR, qSeg] at hv
            omega
          change (if (⟨bR.1 + 1, by omega⟩ : Fin N).castSucc = interiorJointIdx qSeg
            then 1 else 0) = 0
          exact ite_eq_right hne)]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      have hb_lt : b.1 < N - 1 := b.isLt
      let bSeg : Fin N := ⟨b.1, by omega⟩
      let bJoint : Fin (N + 1) := ⟨b.1 + 1, by omega⟩
      have h00_r : eS.symm ⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
          (Sum.inl ⟨2 * b.1, by omega⟩))).1 + 1, by omega⟩ =
          (bSeg, ⟨1, by omega⟩) := by
        have h : (⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
            (Sum.inl ⟨2 * b.1, by omega⟩))).1 + 1, by omega⟩ : Fin (2 * N)) =
            eS (bSeg, ⟨1, by omega⟩) := by
          ext; dsimp [eCongr2, equivLastFin, eS, equivSegFin, bSeg]
        rw [h, Equiv.symm_apply_apply]
      have h00_c : eM.symm ⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
          (Sum.inl ⟨2 * b.1, by omega⟩))).1 + 1, by omega⟩ =
          Sum.inl bJoint := by
        have h : (⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
            (Sum.inl ⟨2 * b.1, by omega⟩))).1 + 1, by omega⟩ : Fin (2 * N)) =
            eM (Sum.inl bJoint) := by
          have h1 : bJoint.1 ≠ 0 := by simp [bJoint]
          have h2 : bJoint.1 ≠ N := by simp [bJoint]; omega
          ext
          change (eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
            (Sum.inl ⟨2 * b.1, by omega⟩))).1 + 1 = (equivModFin N hN (Sum.inl bJoint)).1
          rw [equivModFin_inl_of_ne hN h1 h2]
          dsimp [eCongr2, equivLastFin, bJoint]
          omega
        rw [h, Equiv.symm_apply_apply]
      have h11_r : eS.symm ⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
          (Sum.inl ⟨2 * b.1 + 1, by omega⟩))).1 + 1, by omega⟩ =
          (⟨b.1 + 1, by omega⟩, ⟨0, by omega⟩) := by
        have h : (⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
            (Sum.inl ⟨2 * b.1 + 1, by omega⟩))).1 + 1, by omega⟩ : Fin (2 * N)) =
            eS (⟨b.1 + 1, by omega⟩, ⟨0, by omega⟩) := by
          ext; dsimp [eCongr2, equivLastFin, eS, equivSegFin]; omega
        rw [h, Equiv.symm_apply_apply]
      have h11_c : eM.symm ⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
          (Sum.inl ⟨2 * b.1 + 1, by omega⟩))).1 + 1, by omega⟩ =
          Sum.inr b := by
        have h : (⟨(eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
            (Sum.inl ⟨2 * b.1 + 1, by omega⟩))).1 + 1, by omega⟩ : Fin (2 * N)) =
            eM (Sum.inr b) := by
          ext
          change (eCongr2.symm ((equivLastFin (2 * (N - 1))).symm
            (Sum.inl ⟨2 * b.1 + 1, by omega⟩))).1 + 1 = (equivModFin N hN (Sum.inr b)).1
          rw [equivModFin_inr]
          dsimp [eCongr2, equivLastFin]
        rw [h, Equiv.symm_apply_apply]
      have h00 : J2.toBlocks₁₁ ⟨2 * b.1, by omega⟩ ⟨2 * b.1, by omega⟩ =
          -segSlope vL vR x φ bSeg := by
        change J2 (Sum.inl ⟨2 * b.1, by omega⟩) (Sum.inl ⟨2 * b.1, by omega⟩) = _
        rw [hJ2_entry, h00_r, h00_c]
        have hidx : bSeg.succ = bJoint := by ext; simp [bSeg, bJoint]
        change (if bSeg.succ = bJoint then -segSlope vL vR x φ bSeg else 0) = _
        exact ite_eq_left hidx
      have h11 : J2.toBlocks₁₁ ⟨2 * b.1 + 1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩ = 1 := by
        change J2 (Sum.inl ⟨2 * b.1 + 1, by omega⟩) (Sum.inl ⟨2 * b.1 + 1, by omega⟩) = 1
        rw [hJ2_entry, h11_r, h11_c]
        have hidx : (⟨b.1 + 1, by omega⟩ : Fin N).castSucc = interiorJointIdx b := by
          ext; simp
        change (if (⟨b.1 + 1, by omega⟩ : Fin N).castSucc = interiorJointIdx b then 1 else 0) = 1
        exact ite_eq_left hidx
      have h01 : J2.toBlocks₁₁ ⟨2 * b.1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩ = 1 := by
        change J2 (Sum.inl ⟨2 * b.1, by omega⟩) (Sum.inl ⟨2 * b.1 + 1, by omega⟩) = 1
        rw [hJ2_entry, h00_r, h11_c]
        have hidx : bSeg.succ = interiorJointIdx b := by ext; simp [bSeg]
        change (if bSeg.succ = interiorJointIdx b then 1 else 0) = 1
        exact ite_eq_left hidx
      have h10 : J2.toBlocks₁₁ ⟨2 * b.1 + 1, by omega⟩ ⟨2 * b.1, by omega⟩ =
          -segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ := by
        change J2 (Sum.inl ⟨2 * b.1 + 1, by omega⟩) (Sum.inl ⟨2 * b.1, by omega⟩) = _
        rw [hJ2_entry, h11_r, h00_c]
        have hidx : (⟨b.1 + 1, by omega⟩ : Fin N).castSucc = bJoint := by
          ext; simp [bJoint]
        change (if (⟨b.1 + 1, by omega⟩ : Fin N).castSucc = bJoint then
          -segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ else 0) = _
        exact ite_eq_left hidx
      rw [h00, h11, h01, h10]
      ring
    rw [hdet_J1, hdet_J1_11, hdet_J2, hdet_J2_11, hdet_J2_22]
    ring
  rw [hdet_mul, hdet_J, hdet_Q]
  have hprod_div : (∏ a : Fin N, (segWidth x a ^ 2 / 12)) =
      (1 / 12 ^ N : ℝ) * ∏ a : Fin N, segWidth x a ^ 2 := by
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← inv_pow, ← one_div]
    ring
  have hsq_prod :
      (∏ b : Fin (N - 1),
        (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
          segSlope vL vR x φ ⟨b.1, by omega⟩)) ^ 2 =
      ∏ b : Fin (N - 1),
        (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
          segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2 := by
    rw [Finset.prod_pow]
  rw [hprod_div, mul_pow, mul_pow, hsq_prod]
  ring

private lemma prod_fin_adj_mul :
    ∀ (N : ℕ) (hN : 0 < N) (f : Fin N → ℝ),
      f ⟨0, hN⟩ * f ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ *
        (∏ b : Fin (N - 1), f ⟨b.1, by omega⟩ * f ⟨b.1 + 1, by omega⟩) =
      (∏ a : Fin N, f a) ^ 2
  | 0, hN, _ => absurd hN (Nat.lt_irrefl 0)
  | 1, _, f => by
      simp
      ring
  | m + 2, _, f => by
      have hm : 0 < m + 1 := Nat.succ_pos m
      have ih := prod_fin_adj_mul (m + 1) hm (fun i : Fin (m + 1) ↦ f i.castSucc)
      rw [Fin.prod_univ_castSucc (n := m + 1) (f := f)]
      have hsplit : (∏ b : Fin (m + 2 - 1), f ⟨b.1, by omega⟩ * f ⟨b.1 + 1, by omega⟩) =
          (∏ b : Fin m, f ⟨b.1, by omega⟩ * f ⟨b.1 + 1, by omega⟩) *
            (f ⟨m, by omega⟩ * f ⟨m + 1, by omega⟩) := by
        simpa using Fin.prod_univ_castSucc (n := m)
          (f := fun b : Fin (m + 1) ↦ f ⟨b.1, by omega⟩ * f ⟨b.1 + 1, by omega⟩)
      rw [hsplit]
      have h0 : (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) = (⟨0, hm⟩ : Fin (m + 1)).castSucc :=
        rfl
      have hlast1 : (⟨m + 2 - 1, Nat.sub_lt (Nat.succ_pos (m + 1)) Nat.one_pos⟩ : Fin (m + 2)) =
          Fin.last (m + 1) := by
        ext; simp
      have hlast0 : (⟨m + 1 - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin (m + 1)) =
          Fin.last m := by
        ext; simp
      have hlast0' : (Fin.last m : Fin (m + 1)).castSucc = (⟨m, by omega⟩ : Fin (m + 2)) := rfl
      have hlast1' : Fin.last (m + 1) = (⟨m + 1, by omega⟩ : Fin (m + 2)) := by
        ext; simp
      have hsub :
          (∏ b : Fin m, f ⟨b.1, by omega⟩ * f ⟨b.1 + 1, by omega⟩) =
          ∏ b : Fin (m + 1 - 1),
            f (⟨b.1, by omega⟩ : Fin (m + 1)).castSucc *
              f (⟨b.1 + 1, by omega⟩ : Fin (m + 1)).castSucc := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rfl
      rw [h0, hlast1, hsub]
      rw [hlast0] at ih
      calc
        f (⟨0, hm⟩ : Fin (m + 1)).castSucc * f (Fin.last (m + 1)) *
            ((∏ b : Fin (m + 1 - 1),
              f (⟨b.1, by omega⟩ : Fin (m + 1)).castSucc *
                f (⟨b.1 + 1, by omega⟩ : Fin (m + 1)).castSucc) *
              (f ⟨m, by omega⟩ * f ⟨m + 1, by omega⟩))
          = (f (⟨0, hm⟩ : Fin (m + 1)).castSucc * f (Fin.last m).castSucc *
              (∏ b : Fin (m + 1 - 1),
                f (⟨b.1, by omega⟩ : Fin (m + 1)).castSucc *
                  f (⟨b.1 + 1, by omega⟩ : Fin (m + 1)).castSucc)) *
              f (Fin.last (m + 1)) ^ 2 := by
            rw [← hlast0', ← hlast1']
            ring
        _ = (∏ i : Fin (m + 1), f i.castSucc) ^ 2 * f (Fin.last (m + 1)) ^ 2 := by rw [ih]
        _ = ((∏ i : Fin (m + 1), f i.castSucc) * f (Fin.last (m + 1))) ^ 2 := by ring

/-- **Exact general determinant of `g^{XX}` in jump-width coordinates for all `N ≥ 1`**:
`det(g^{XX}) = (1 / 12^N) (Δφ_0)^2 (Δφ_{N-1})^2`
`  * (∏ a, 1 / Δx_a^2) * ∏ b, (Δφ_{b+1} Δx_b - Δφ_b Δx_{b+1})^2`. -/
theorem moduliMetricMatrix_det {N : ℕ} (hN : 0 < N) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0) (φ : Fin (N - 1) → ℝ) :
    (moduliMetricMatrix vL vR x φ).det =
      (1 / 12 ^ N : ℝ) *
        segJump vL vR φ ⟨0, hN⟩ ^ 2 *
        segJump vL vR φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 *
        (∏ a : Fin N, (1 / segWidth x a ^ 2)) *
        ∏ b : Fin (N - 1),
          (segJump vL vR φ ⟨b.1 + 1, by omega⟩ * segWidth x ⟨b.1, by omega⟩ -
            segJump vL vR φ ⟨b.1, by omega⟩ * segWidth x ⟨b.1 + 1, by omega⟩) ^ 2 := by
  rw [moduliMetricMatrix_det_slope hN]
  have hk0 : segSlope vL vR x φ ⟨0, hN⟩ ^ 2 =
      segJump vL vR φ ⟨0, hN⟩ ^ 2 * (segWidth x ⟨0, hN⟩ ^ 2)⁻¹ := by
    rw [segSlope_def, div_pow, div_eq_mul_inv]
  have hkN : segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 =
      segJump vL vR φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 *
        (segWidth x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2)⁻¹ := by
    rw [segSlope_def, div_pow, div_eq_mul_inv]
  have hkb : ∀ b : Fin (N - 1),
      (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
        segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2 =
      (segJump vL vR φ ⟨b.1 + 1, by omega⟩ * segWidth x ⟨b.1, by omega⟩ -
        segJump vL vR φ ⟨b.1, by omega⟩ * segWidth x ⟨b.1 + 1, by omega⟩) ^ 2 /
        (segWidth x ⟨b.1, by omega⟩ ^ 2 * segWidth x ⟨b.1 + 1, by omega⟩ ^ 2) := fun b ↦ by
    have hw1 : segWidth x ⟨b.1, by omega⟩ ≠ 0 := hx ⟨b.1, by omega⟩
    have hw2 : segWidth x ⟨b.1 + 1, by omega⟩ ≠ 0 := hx ⟨b.1 + 1, by omega⟩
    rw [segSlope_def, segSlope_def]
    field_simp [hw1, hw2]
  have hprod_kb :
      (∏ b : Fin (N - 1),
        (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ -
          segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2) =
      (∏ b : Fin (N - 1),
        (segJump vL vR φ ⟨b.1 + 1, by omega⟩ * segWidth x ⟨b.1, by omega⟩ -
          segJump vL vR φ ⟨b.1, by omega⟩ * segWidth x ⟨b.1 + 1, by omega⟩) ^ 2) *
      ∏ b : Fin (N - 1),
        (segWidth x ⟨b.1, by omega⟩ ^ 2 * segWidth x ⟨b.1 + 1, by omega⟩ ^ 2)⁻¹ := by
    simp_rw [hkb, div_eq_mul_inv, Finset.prod_mul_distrib]
  rw [hk0, hkN, hprod_kb]
  have hadj := prod_fin_adj_mul N hN (fun a : Fin N ↦ segWidth x a ^ 2)
  have hP_ne : (∏ a : Fin N, segWidth x a ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero 2 (hx a)
  have hinv_prod : (∏ a : Fin N, (segWidth x a ^ 2)⁻¹) =
      (∏ a : Fin N, segWidth x a ^ 2)⁻¹ :=
    Finset.prod_inv_distrib (fun a : Fin N ↦ segWidth x a ^ 2)
  have hden :
      (segWidth x ⟨0, hN⟩ ^ 2)⁻¹ *
        (segWidth x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2)⁻¹ *
        ∏ b : Fin (N - 1), (segWidth x ⟨b.1, by omega⟩ ^ 2 * segWidth x ⟨b.1 + 1, by omega⟩ ^ 2)⁻¹ =
      ((∏ a : Fin N, segWidth x a ^ 2) ^ 2)⁻¹ := by
    rw [← hadj, mul_inv, mul_inv, Finset.prod_inv_distrib]
  calc
    (1 / 12 ^ N : ℝ) * (∏ a : Fin N, segWidth x a ^ 2) *
        (segJump vL vR φ ⟨0, hN⟩ ^ 2 * (segWidth x ⟨0, hN⟩ ^ 2)⁻¹) *
        (segJump vL vR φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 *
          (segWidth x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2)⁻¹) *
        ((∏ b : Fin (N - 1),
          (segJump vL vR φ ⟨b.1 + 1, by omega⟩ * segWidth x ⟨b.1, by omega⟩ -
            segJump vL vR φ ⟨b.1, by omega⟩ * segWidth x ⟨b.1 + 1, by omega⟩) ^ 2) *
          ∏ b : Fin (N - 1),
            (segWidth x ⟨b.1, by omega⟩ ^ 2 * segWidth x ⟨b.1 + 1, by omega⟩ ^ 2)⁻¹)
      = (1 / 12 ^ N : ℝ) *
          segJump vL vR φ ⟨0, hN⟩ ^ 2 *
          segJump vL vR φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 *
          ((∏ a : Fin N, segWidth x a ^ 2) *
            ((segWidth x ⟨0, hN⟩ ^ 2)⁻¹ *
              (segWidth x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2)⁻¹ *
              ∏ b : Fin (N - 1),
                (segWidth x ⟨b.1, by omega⟩ ^ 2 * segWidth x ⟨b.1 + 1, by omega⟩ ^ 2)⁻¹)) *
          ∏ b : Fin (N - 1),
            (segJump vL vR φ ⟨b.1 + 1, by omega⟩ * segWidth x ⟨b.1, by omega⟩ -
              segJump vL vR φ ⟨b.1, by omega⟩ * segWidth x ⟨b.1 + 1, by omega⟩) ^ 2 := by ring
    _ = (1 / 12 ^ N : ℝ) *
          segJump vL vR φ ⟨0, hN⟩ ^ 2 *
          segJump vL vR φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 *
          ((∏ a : Fin N, segWidth x a ^ 2) * ((∏ a : Fin N, segWidth x a ^ 2) ^ 2)⁻¹) *
          ∏ b : Fin (N - 1),
            (segJump vL vR φ ⟨b.1 + 1, by omega⟩ * segWidth x ⟨b.1, by omega⟩ -
              segJump vL vR φ ⟨b.1, by omega⟩ * segWidth x ⟨b.1 + 1, by omega⟩) ^ 2 := by
        rw [hden]
    _ = (1 / 12 ^ N : ℝ) *
          segJump vL vR φ ⟨0, hN⟩ ^ 2 *
          segJump vL vR φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 *
          (∏ a : Fin N, (1 / segWidth x a ^ 2)) *
          ∏ b : Fin (N - 1),
            (segJump vL vR φ ⟨b.1 + 1, by omega⟩ * segWidth x ⟨b.1, by omega⟩ -
              segJump vL vR φ ⟨b.1, by omega⟩ * segWidth x ⟨b.1 + 1, by omega⟩) ^ 2 := by
        have hprod_one_div : (∏ a : Fin N, (1 / segWidth x a ^ 2)) =
            (∏ a : Fin N, segWidth x a ^ 2)⁻¹ := by
          trans ∏ a : Fin N, (segWidth x a ^ 2)⁻¹
          · exact Finset.prod_congr rfl fun _ _ ↦ one_div _
          · exact hinv_prod
        rw [hprod_one_div]
        field_simp [hP_ne]

/-- **Exact determinant of `g^{XX}` for `N = 1`**:
`det(g^{XX}) = (1 / 12) * (Δφ_0)^4 / (Δx_0)^2`. -/
theorem moduliMetricMatrix_det_N1 (vL vR : ℝ)
    {x : Fin 2 → ℝ} (hx : segWidth x 0 ≠ 0) (φ : Fin 0 → ℝ) :
    (moduliMetricMatrix vL vR x φ).det =
      (1 / 12 : ℝ) * (vR - vL) ^ 4 / (x 1 - x 0) ^ 2 := by
  rw [moduliMetricMatrix_det_slope (N := 1) zero_lt_one]
  have hj : segJump (N := 1) vL vR φ 0 = vR - vL := by
    simp [jointPhi_def]
  have hw : segWidth (N := 1) x 0 = x 1 - x 0 := rfl
  have h0 : (⟨0, zero_lt_one⟩ : Fin 1) = 0 := rfl
  simp only [Fin.prod_univ_one]
  rw [h0, segSlope_def, hj, hw]
  have hzero :
      (∏ b : Fin (1 - 1),
        (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ - segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2) =
      1 := Fin.prod_univ_zero _
  rw [hzero, mul_one]
  have hw0 : x 1 - x 0 ≠ 0 := hx
  field_simp [hw0]

/-- **Exact determinant of `g^{XX}` for `N = 2`**:
`det(g^{XX}) = (1 / 144) (Δφ_0)^2 (Δφ_1)^2 (Δφ_1 Δx_0 - Δφ_0 Δx_1)^2 / ((Δx_0)^2 (Δx_1)^2)`. -/
theorem moduliMetricMatrix_det_N2 (vL vR : ℝ)
    {x : Fin 3 → ℝ} (hx0 : segWidth x 0 ≠ 0) (hx1 : segWidth x 1 ≠ 0) (φ : Fin 1 → ℝ) :
    (moduliMetricMatrix vL vR x φ).det =
      (1 / 144 : ℝ) * (φ 0 - vL) ^ 2 * (vR - φ 0) ^ 2 *
        ((vR - φ 0) * (x 1 - x 0) - (φ 0 - vL) * (x 2 - x 1)) ^ 2 /
        ((x 1 - x 0) ^ 2 * (x 2 - x 1) ^ 2) := by
  rw [moduliMetricMatrix_det_slope (N := 2) (by omega : 0 < 2)]
  have hj0 : segJump (N := 2) vL vR φ 0 = φ 0 - vL := by
    rw [segJump_def, jointPhi_def, jointPhi_def]
    rfl
  have hj1 : segJump (N := 2) vL vR φ 1 = vR - φ 0 := by
    rw [segJump_def, jointPhi_def, jointPhi_def]
    rfl
  have hw0 : segWidth (N := 2) x 0 = x 1 - x 0 := rfl
  have hw1 : segWidth (N := 2) x 1 = x 2 - x 1 := rfl
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
  have hprod1 :
      (∏ b : Fin (2 - 1),
        (segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ - segSlope vL vR x φ ⟨b.1, by omega⟩) ^ 2) =
      (segSlope vL vR x φ 1 - segSlope vL vR x φ 0) ^ 2 := by
    exact Fin.prod_univ_one _
  rw [Fin.prod_univ_two, hprod1, h0, h1, segSlope_def, segSlope_def, hj0, hj1, hw0, hw1]
  have hx0' : x 1 - x 0 ≠ 0 := hx0
  have hx1' : x 2 - x 1 ≠ 0 := hx1
  field_simp [hx0', hx1']
  ring

end DeterminantFormula

/-! ### 2. Flat-Segment Block Decoupling & Exponential Spacing Coordinates -/

section FlatDecouplingAndExponential

/-- **Flat-segment block decoupling of `g^{xx}`**: if segment `a₀` is flat (`Δφ_{a₀} = 0`), then
`g^{xx}_{ij} = 0` for all `i ≤ a₀` and `j ≥ a₀ + 1`. -/
theorem moduliMetricXX_eq_zero_of_flat_crossing {N : ℕ} (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (a₀ : Fin N)
    (hflat : segJump vL vR φ a₀ = 0) {i j : Fin (N + 1)}
    (hi : i ≤ a₀.castSucc) (hj : a₀.succ ≤ j) :
    moduliMetricXX vL vR x φ i j = 0 := by
  rw [moduliMetricXX_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : a = a₀
  · subst ha
    have hk : segSlope vL vR x φ a = 0 := by rw [segSlope_def, hflat, zero_div]
    rw [hk]
    ring
  · have hne : a.1 ≠ a₀.1 := fun h ↦ ha (Fin.ext h)
    have hcases : a.1 < a₀.1 ∨ a₀.1 < a.1 := lt_or_gt_of_ne hne
    have hi' : i.1 ≤ a₀.1 := by simpa [Fin.val_castSucc] using Fin.le_def.mp hi
    have hj' : a₀.1 + 1 ≤ j.1 := by simpa [Fin.val_succ] using Fin.le_def.mp hj
    rcases hcases with hlt | hgt
    · have h1 : a.castSucc ≠ j := fun h ↦ by
        have hv : a.1 = j.1 := by simpa [Fin.val_castSucc] using congrArg Fin.val h
        omega
      have h2 : a.succ ≠ j := fun h ↦ by
        have hv : a.1 + 1 = j.1 := by simpa [Fin.val_succ] using congrArg Fin.val h
        omega
      simp [h1, h2]
    · have h2 : a.castSucc ≠ i := fun h ↦ by
        have hv : a.1 = i.1 := by simpa [Fin.val_castSucc] using congrArg Fin.val h
        omega
      have h3 : a.succ ≠ i := fun h ↦ by
        have hv : a.1 + 1 = i.1 := by simpa [Fin.val_succ] using congrArg Fin.val h
        omega
      simp [h2, h3]

/-- **Flat-segment block decoupling of `g^{xφ}`**: if segment `a₀` is flat (`Δφ_{a₀} = 0`), then
`g^{xφ}_{ij} = 0` whenever `(i ≤ a₀ ∧ a₀ + 1 ≤ j)` or `(a₀ + 1 ≤ i ∧ j ≤ a₀)`. -/
theorem moduliMetricXPhiExt_eq_zero_of_flat_crossing {N : ℕ} (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (a₀ : Fin N)
    (hflat : segJump vL vR φ a₀ = 0) {i j : Fin (N + 1)}
    (hcross : (i ≤ a₀.castSucc ∧ a₀.succ ≤ j) ∨ (a₀.succ ≤ i ∧ j ≤ a₀.castSucc)) :
    moduliMetricXPhiExt vL vR x φ i j = 0 := by
  rw [moduliMetricXPhiExt_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : a = a₀
  · subst ha
    have hk : segSlope vL vR x φ a = 0 := by rw [segSlope_def, hflat, zero_div]
    rw [hk]
    ring
  · have hne : a.1 ≠ a₀.1 := fun h ↦ ha (Fin.ext h)
    have hcases : a.1 < a₀.1 ∨ a₀.1 < a.1 := lt_or_gt_of_ne hne
    rcases hcross with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : i.1 ≤ a₀.1 := by simpa [Fin.val_castSucc] using Fin.le_def.mp hi
      have hj' : a₀.1 + 1 ≤ j.1 := by simpa [Fin.val_succ] using Fin.le_def.mp hj
      rcases hcases with hlt | hgt
      · have h1 : a.castSucc ≠ j := fun h ↦ by
          have hv : a.1 = j.1 := by simpa [Fin.val_castSucc] using congrArg Fin.val h
          omega
        have h2 : a.succ ≠ j := fun h ↦ by
          have hv : a.1 + 1 = j.1 := by simpa [Fin.val_succ] using congrArg Fin.val h
          omega
        simp [h1, h2]
      · have h1 : a.castSucc ≠ i := fun h ↦ by
          have hv : a.1 = i.1 := by simpa [Fin.val_castSucc] using congrArg Fin.val h
          omega
        have h2 : a.succ ≠ i := fun h ↦ by
          have hv : a.1 + 1 = i.1 := by simpa [Fin.val_succ] using congrArg Fin.val h
          omega
        simp [h1, h2]
    · have hi' : a₀.1 + 1 ≤ i.1 := by simpa [Fin.val_succ] using Fin.le_def.mp hi
      have hj' : j.1 ≤ a₀.1 := by simpa [Fin.val_castSucc] using Fin.le_def.mp hj
      rcases hcases with hlt | hgt
      · have h1 : a.castSucc ≠ i := fun h ↦ by
          have hv : a.1 = i.1 := by simpa [Fin.val_castSucc] using congrArg Fin.val h
          omega
        have h2 : a.succ ≠ i := fun h ↦ by
          have hv : a.1 + 1 = i.1 := by simpa [Fin.val_succ] using congrArg Fin.val h
          omega
        simp [h1, h2]
      · have h1 : a.castSucc ≠ j := fun h ↦ by
          have hv : a.1 = j.1 := by simpa [Fin.val_castSucc] using congrArg Fin.val h
          omega
        have h2 : a.succ ≠ j := fun h ↦ by
          have hv : a.1 + 1 = j.1 := by simpa [Fin.val_succ] using congrArg Fin.val h
          omega
        simp [h1, h2]

/-- **Vanishing of `det(g^{XX})` on a flat left boundary segment**: if `Δφ_0 = 0`, then
`(moduliMetricMatrix vL vR x φ).det = 0` (edge-joint uncoupling). -/
theorem moduliMetricMatrix_det_eq_zero_of_flat_left {N : ℕ} (hN : 0 < N) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hflat : segJump vL vR φ ⟨0, hN⟩ = 0) :
    (moduliMetricMatrix vL vR x φ).det = 0 := by
  rw [moduliMetricMatrix_det_slope hN]
  have hk : segSlope vL vR x φ ⟨0, hN⟩ = 0 := by rw [segSlope_def, hflat, zero_div]
  rw [hk]
  ring

/-- **Vanishing of `det(g^{XX})` on a flat right boundary segment**: if `Δφ_{N-1} = 0`, then
`(moduliMetricMatrix vL vR x φ).det = 0` (edge-joint uncoupling). -/
theorem moduliMetricMatrix_det_eq_zero_of_flat_right {N : ℕ} (hN : 0 < N) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hflat : segJump vL vR φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) :
    (moduliMetricMatrix vL vR x φ).det = 0 := by
  rw [moduliMetricMatrix_det_slope hN]
  have hk : segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 := by
    rw [segSlope_def, hflat, zero_div]
  rw [hk]
  ring

/-- **Strict positivity of `det(g^{XX})` on the nondegenerate moduli locus** (including
configurations with flat interior segments `Δφ_a = 0` for `0 < a < N - 1` when adjacent slopes
are distinct): `0 < (moduliMetricMatrix vL vR x φ).det`. -/
theorem moduliMetricMatrix_det_pos {N : ℕ} (hN : 0 < N) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, 0 < segWidth x a)
    {φ : Fin (N - 1) → ℝ}
    (hL : segJump vL vR φ ⟨0, hN⟩ ≠ 0)
    (hR : segJump vL vR φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ≠ 0)
    (hk : ∀ b : Fin (N - 1),
      segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ ≠ segSlope vL vR x φ ⟨b.1, by omega⟩) :
    0 < (moduliMetricMatrix vL vR x φ).det := by
  rw [moduliMetricMatrix_det hN vL vR (fun a ↦ (hx a).ne') φ]
  have h1 : (0 : ℝ) < (1 / 12 ^ N : ℝ) := by positivity
  have h2 : 0 < segJump vL vR φ ⟨0, hN⟩ ^ 2 := sq_pos_of_ne_zero hL
  have h3 : 0 < segJump vL vR φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 := sq_pos_of_ne_zero hR
  have h4 : 0 < ∏ a : Fin N, (1 / segWidth x a ^ 2) :=
    Finset.prod_pos fun a _ ↦ by have ha := hx a; positivity
  have h5 : 0 < ∏ b : Fin (N - 1),
      (segJump vL vR φ ⟨b.1 + 1, by omega⟩ * segWidth x ⟨b.1, by omega⟩ -
        segJump vL vR φ ⟨b.1, by omega⟩ * segWidth x ⟨b.1 + 1, by omega⟩) ^ 2 := by
    refine Finset.prod_pos fun b _ ↦ sq_pos_of_ne_zero ?_
    have hw1 : segWidth x ⟨b.1, by omega⟩ ≠ 0 := (hx ⟨b.1, by omega⟩).ne'
    have hw2 : segWidth x ⟨b.1 + 1, by omega⟩ ≠ 0 := (hx ⟨b.1 + 1, by omega⟩).ne'
    intro hzero
    apply hk b
    rw [segSlope_def, segSlope_def]
    field_simp [hw1, hw2]
    linarith
  positivity

/-- **Exponential spacing coordinates**:
`expSpacing x0 b i = x_0 + ∑_{c < i} exp(b_c)` guarantees `Δx_a = exp(b_a) > 0` and strict
spatial ordering `x_0 < x_1 < ... < x_N`, sending contact singularities `Δx_a = 0` to infinity. -/
def expSpacing {N : ℕ} (x0 : ℝ) (b : Fin N → ℝ) (i : Fin (N + 1)) : ℝ :=
  x0 + ∑ c : Fin N, if c.1 < i.1 then Real.exp (b c) else 0

theorem expSpacing_def {N : ℕ} (x0 : ℝ) (b : Fin N → ℝ) (i : Fin (N + 1)) :
    expSpacing x0 b i = x0 + ∑ c : Fin N, if c.1 < i.1 then Real.exp (b c) else 0 := rfl

@[simp]
theorem expSpacing_zero {N : ℕ} (x0 : ℝ) (b : Fin N → ℝ) :
    expSpacing x0 b 0 = x0 := by
  simp [expSpacing]

theorem segWidth_expSpacing {N : ℕ} (x0 : ℝ) (b : Fin N → ℝ) (a : Fin N) :
    segWidth (expSpacing x0 b) a = Real.exp (b a) := by
  rw [segWidth_def, expSpacing_def, expSpacing_def]
  have hsplit : ∀ c : Fin N,
      (if c.1 < a.succ.1 then Real.exp (b c) else 0) =
        (if c.1 < a.castSucc.1 then Real.exp (b c) else 0) +
          if c = a then Real.exp (b c) else 0 := fun c ↦ by
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : c.1 < a.1
    · have h2 : c.1 < a.1 + 1 := by omega
      have hne : c ≠ a := fun h ↦ by subst h; exact Nat.lt_irrefl _ h1
      simp only [h1, ↓reduceIte, h2, hne, add_zero]
    · by_cases hc : c = a
      · subst hc
        simp only [lt_self_iff_false, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, zero_add]
      · have h2 : ¬ (c.1 < a.1 + 1) := by
          have hne : c.1 ≠ a.1 := fun h ↦ hc (Fin.ext h)
          omega
        simp only [h1, ↓reduceIte, h2, hc, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem expSpacing_strictMono {N : ℕ} (x0 : ℝ) (b : Fin N → ℝ) :
    StrictMono (expSpacing x0 b) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  have hpos : 0 < segWidth (expSpacing x0 b) i := by
    rw [segWidth_expSpacing]
    exact Real.exp_pos (b i)
  rw [segWidth_def] at hpos
  linarith

end FlatDecouplingAndExponential

end
end Papers.arxiv_2202_05675
