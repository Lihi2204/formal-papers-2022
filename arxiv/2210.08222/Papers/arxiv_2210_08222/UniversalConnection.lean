/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Papers.arxiv_2210_08222.MonopoleDarboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Symplectic.Darboux.Basic
import TauCeti.Geometry.Symplectic.Darboux.Basis

/-!
# Local Universal-Connection Frame Existence for $U(n)$ and Symplectic Darboux $U(1)$ Frames

This module formalizes the local existence results underlying Eq. (3) (`\label{Vequation}`,
Section 1) and Appendix A of Zatloukal and Vedl
(`arXiv:2210.08222`), proved completely under standard Lean axioms:

* **Section 1, Eq. (3) (Algebraic Narasimhan–Ramanan local frame construction for $U(n)$)**:
  Every $n \times n$ Hermitian matrix $H$ ($H^\dagger = H$) decomposes as a real linear
  combination of $4 n^2$ constant rank-1 orthogonal projections $P_{a,b,k} = w_{a,b,k}^\dagger
  w_{a,b,k}$ whose sum is $4 n\, I_n$. Combining this algebraic projection identity with the
  two-component building block `emFrame` along each spacetime coordinate $x^\mu$ proves
  `exists_local_frame_of_hermitian_pot`: for any open neighborhood $W \subseteq \mathbb{R}^d$,
  basepoint $x_0 \in W$, and differentiable Hermitian $U(n)$ gauge potential $A_\mu$ on $W$,
  there exist $N \ge n$, an open neighborhood $U \subseteq W$ of $x_0$, and a differentiable
  isometric frame $V : \mathbb{R}^d \to \mathbb{C}^{N \times n}$ satisfying $V^\dagger V = I_n$
  everywhere and $V^\dagger \partial_\mu V = i A_\mu$ (`potOfFrame V μ x = A μ x`) on $U$.
* **Appendix A (Differential Darboux + Poincaré $N = 2(r + 1)$ frame for electromagnetism)**:
  Using `TauCeti`'s symplectic Darboux theorem, linear Darboux basis theorem, and Poincaré
  homotopy operator, we prove `exists_local_darboux_frame_of_nondegenerate` and its 4D spacetime
  specialization `exists_local_four_frame_on_spacetime`: for any $C^3$ electromagnetic $1$-form
  $A$ on an open $W \subseteq \mathbb{R}^{2(r+1)}$ with nondegenerate Faraday curvature $dA(x_0)$,
  there exist an open neighborhood $U \subseteq W$ of $x_0$ and a differentiable normalized
  $2(r + 1)$-component frame $V$ ($N = 4$ on $\mathbb{R}^4$, built via `darbouxStackedFrame`)
  solving $V^\dagger V = 1$ and `potOfFrame V μ x 0 0 = A_μ(x)` on $U$, together with the closed
  ($dA = 0$) $N = 2$ case `exists_local_two_frame_of_closed`.

## Main declarations

* `Papers.arxiv_2210_08222.UniversalConnection.hermBasisRow`,
  `Papers.arxiv_2210_08222.UniversalConnection.hermBasisProj`,
  `Papers.arxiv_2210_08222.UniversalConnection.hermBasisProj_sum`,
  `Papers.arxiv_2210_08222.UniversalConnection.hermCoeff`,
  `Papers.arxiv_2210_08222.UniversalConnection.hermitian_eq_sum_hermBasisProj`:
  rank-1 projection resolution of identity and Hermitian matrix expansion.
* `Papers.arxiv_2210_08222.UniversalConnection.exists_local_frame_of_hermitian_pot`:
  Section 1, Eq. (3) local existence of an $N \times n$ ($N \ge n$) isometric frame for any
  differentiable $U(n)$ Hermitian potential.
* `Papers.arxiv_2210_08222.UniversalConnection.realPotForm`,
  `Papers.arxiv_2210_08222.UniversalConnection.exists_local_darboux_coords_of_nondegenerate`,
  `Papers.arxiv_2210_08222.UniversalConnection.exists_local_darboux_frame_of_nondegenerate`,
  `Papers.arxiv_2210_08222.UniversalConnection.exists_local_four_frame_on_spacetime`,
  `Papers.arxiv_2210_08222.UniversalConnection.exists_local_two_frame_of_closed`:
  Appendix A local Darboux coordinates and $N = 2(r + 1)$ ($N = 4$ in 4D) normalized frames.

## Source correspondence

* `ShapeOp.tex` (Section 1, Eq. `\label{Vequation}`, L102–109;
  Appendix A `\label{sec:RotBladeExistence}`, Eqs. `\label{Acan}`–`\label{eq:TwoCompBuildBlock}`,
  L550–595).

## Formalization Notes

* Appendix A, Eqs. (A3)–(A6): stacking $r + 1$ unit blocks with prefactor $1 / \sqrt{r + 1}$
  requires rescaling $\alpha_k, \beta_k$ by $(r + 1)$ (plus any exact gauge primitive $\chi$
  from Poincaré's lemma). See `README.md#formalization-notes`.
-/

public section

open Matrix Complex Real
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold Topology

namespace Papers.arxiv_2210_08222.UniversalConnection

open Papers.arxiv_2210_08222.YangMills Papers.arxiv_2210_08222.Examples

/-! ### Part 1: Rank-1 Hermitian projection decomposition and algebraic $U(n)$ frame existence -/

/-- Four unit complex phases `1, -1, i, -i` used to symmetrize rank-1 off-diagonal projections. -/
def hermBasisPhase (k : Fin 4) : ℂ :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => I
  | ⟨3, _⟩ => -I

private theorem star_hermBasisPhase_mul_self (k : Fin 4) :
    star (hermBasisPhase k) * hermBasisPhase k = 1 := by
  fin_cases k <;> simp [hermBasisPhase]

private theorem sum_hermBasisPhase : ∑ k : Fin 4, hermBasisPhase k = 0 := by
  simp [Fin.sum_univ_four, hermBasisPhase]

private theorem sum_star_hermBasisPhase : ∑ k : Fin 4, star (hermBasisPhase k) = 0 := by
  simp [Fin.sum_univ_four, hermBasisPhase]

/-- Constant `1 × n` unit row vector `w_{a,b,k}` whose rank-1 projection `w† w` spans `E_{aa}` on
the diagonal (`a = b`) and `(e_a + ζ_k e_b)/√2` off the diagonal (`a ≠ b`). -/
noncomputable def hermBasisRow {n : ℕ} (a b : Fin n) (k : Fin 4) : Matrix (Fin 1) (Fin n) ℂ :=
  if a = b then
    Matrix.of fun _ s ↦ if s = a then 1 else 0
  else
    Matrix.of fun _ s ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if s = a then (1 : ℂ) else 0) + hermBasisPhase k * (if s = b then (1 : ℂ) else 0))

/-- Rank-1 Hermitian matrix `P_{a,b,k} = w_{a,b,k}† w_{a,b,k}`. -/
noncomputable def hermBasisProj {n : ℕ} (a b : Fin n) (k : Fin 4) : Matrix (Fin n) (Fin n) ℂ :=
  (hermBasisRow a b k)ᴴ * hermBasisRow a b k

/-- Explicit entry formula for `hermBasisProj a b k`. -/
theorem hermBasisProj_apply {n : ℕ} (a b : Fin n) (k : Fin 4) (r s : Fin n) :
    hermBasisProj a b k r s =
      if a = b then
        (if r = a ∧ s = a then 1 else 0)
      else
        (1 / 2 : ℂ) *
          ((if r = a then (1 : ℂ) else 0) + star (hermBasisPhase k) * (if r = b then 1 else 0)) *
          ((if s = a then (1 : ℂ) else 0) + hermBasisPhase k * (if s = b then 1 else 0)) := by
  have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have h : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [h]; push_cast; rfl
  by_cases hab : a = b
  · subst hab
    simp only [hermBasisProj, hermBasisRow, ite_true, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_unique, Matrix.of_apply]
    by_cases hr : r = a <;> by_cases hs : s = a <;> simp [hr, hs]
  · simp only [hermBasisProj, hermBasisRow, ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique, Matrix.of_apply]
    have h1 : star (if r = a then (1 : ℂ) else 0) = if r = a then 1 else 0 := by
      by_cases h : r = a <;> simp [h]
    have h2 : star (if r = b then (1 : ℂ) else 0) = if r = b then 1 else 0 := by
      by_cases h : r = b <;> simp [h]
    have hst : star (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if r = a then (1 : ℂ) else 0) + hermBasisPhase k * (if r = b then (1 : ℂ) else 0))) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((if r = a then (1 : ℂ) else 0) +
            star (hermBasisPhase k) * (if r = b then (1 : ℂ) else 0)) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, star_add, h1, h2]
      simp only [← Complex.star_def]; ring
    rw [hst]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((if r = a then (1 : ℂ) else 0) + star (hermBasisPhase k) * (if r = b then 1 else 0)) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((if s = a then (1 : ℂ) else 0) + hermBasisPhase k * (if s = b then 1 else 0)))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((if r = a then (1 : ℂ) else 0) + star (hermBasisPhase k) * (if r = b then 1 else 0)) *
            ((if s = a then (1 : ℂ) else 0) + hermBasisPhase k * (if s = b then 1 else 0)) := by
          ring
      _ = _ := by rw [hsq2]

private theorem sum_hermBasisProj_k {n : ℕ} (a b : Fin n) (r s : Fin n) :
    ∑ k : Fin 4, hermBasisProj a b k r s =
      if a = b then
        (if r = a ∧ s = a then 4 else 0)
      else
        (if r = a ∧ s = a then 2 else 0) + (if r = b ∧ s = b then 2 else 0) := by
  by_cases hab : a = b
  · subst hab
    simp only [hermBasisProj_apply, ite_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases h : r = a ∧ s = a
    · simp [h]
    · simp [h]
  · simp only [hermBasisProj_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    have hexp : ∀ k : Fin 4,
        (1 / 2 : ℂ) *
          ((if r = a then (1 : ℂ) else 0) + star (hermBasisPhase k) * (if r = b then 1 else 0)) *
          ((if s = a then (1 : ℂ) else 0) + hermBasisPhase k * (if s = b then 1 else 0)) =
        (1 / 2 : ℂ) * ((if r = a then 1 else 0) * (if s = a then 1 else 0)) +
        (1 / 2 : ℂ) * ((if r = b then 1 else 0) * (if s = b then 1 else 0)) +
        (1 / 2 : ℂ) * ((if r = a then 1 else 0) * (if s = b then 1 else 0)) * hermBasisPhase k +
        (1 / 2 : ℂ) * ((if r = b then 1 else 0) * (if s = a then 1 else 0)) *
          star (hermBasisPhase k) := fun k ↦ by
      have hk := star_hermBasisPhase_mul_self k
      linear_combination (1 / 2 : ℂ) * (if r = b then (1 : ℂ) else 0) *
        (if s = b then (1 : ℂ) else 0) * hk
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_hermBasisPhase,
      sum_star_hermBasisPhase, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    by_cases hra : r = a <;> by_cases hrb : r = b <;>
      by_cases hsa : s = a <;> by_cases hsb : s = b
    all_goals try (exfalso; exact hab (hra.symm.trans hrb))
    all_goals try (exfalso; exact hab (hsa.symm.trans hsb))
    all_goals simp [hra, hrb, hsa, hsb]
    all_goals norm_num

/-- Resolution of the identity: summing all `4 n^2` rank-1 projections `hermBasisProj a b k`
yields `(4 n) I_n`. -/
theorem hermBasisProj_sum (n : ℕ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin 4, hermBasisProj a b k) =
      ((4 * n : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext r s
  simp only [Matrix.sum_apply, sum_hermBasisProj_k, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs
    have hinner : ∀ a : Fin n,
        (∑ b : Fin n,
          if a = b then (if r = a ∧ r = a then (4 : ℂ) else 0)
          else (if r = a ∧ r = a then 2 else 0) + (if r = b ∧ r = b then 2 else 0)) =
        if a = r then (2 * n + 2 : ℂ) else 2 := fun a ↦ by
      by_cases hra : a = r
      · subst hra
        have hfun : ∀ b : Fin n,
            (if a = b then (4 : ℂ) else (2 : ℂ) + if a = b then 2 else 0) =
            (2 : ℂ) + if b = a then 2 else 0 := fun b ↦ by
          by_cases hba : b = a
          · subst hba; simp; norm_num
          · simp [hba, Ne.symm hba]
        simp only [and_self, ite_true, hfun, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ]
        ring
      · have hfun : ∀ b : Fin n,
            (if a = b then (0 : ℂ) else 0 + if r = b then 2 else 0) =
            if b = r then (2 : ℂ) else 0 := fun b ↦ by
          by_cases hbr : b = r
          · subst hbr; simp [hra]
          · simp [hbr, Ne.symm hbr]
        simp only [Ne.symm hra, and_self, ite_false, hfun, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, hra]
    simp_rw [hinner]
    cases n with
    | zero => exact Fin.elim0 r
    | succ m =>
      have hrewrite : ∀ a : Fin (m + 1),
          (if a = r then (2 * ↑(m + 1) + 2 : ℂ) else 2) =
          (2 : ℂ) + if a = r then (2 * ↑(m + 1) : ℂ) else 0 := fun a ↦ by
        by_cases har : a = r <;> simp [har]; ring
      simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [Nat.cast_succ]
      push_cast; ring
  · have hzero : ∀ a b : Fin n,
        (if a = b then (if r = a ∧ s = a then (4 : ℂ) else 0)
         else (if r = a ∧ s = a then 2 else 0) + (if r = b ∧ s = b then 2 else 0)) = 0 := by
      intro a b
      have hna : ¬ (r = a ∧ s = a) := fun ⟨h1, h2⟩ ↦ hrs (h1.trans h2.symm)
      have hnb : ¬ (r = b ∧ s = b) := fun ⟨h1, h2⟩ ↦ hrs (h1.trans h2.symm)
      simp [hna, hnb]
    simp [hrs, hzero]

/-- Real expansion coefficients of an `n × n` matrix `H` in the overcomplete rank-1 frame
`hermBasisProj`. -/
noncomputable def hermCoeff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) (k : Fin 4) :
    ℝ :=
  if a = b then
    (H a a).re / 4
  else
    match k with
    | ⟨0, _⟩ => (H a b).re / 2
    | ⟨1, _⟩ => -(H a b).re / 2
    | ⟨2, _⟩ => (H a b).im / 2
    | ⟨3, _⟩ => -(H a b).im / 2

private theorem sum_hermCoeff_proj_k {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (a b r s : Fin n) :
    (∑ k : Fin 4, (hermCoeff H a b k : ℂ) * hermBasisProj a b k r s) =
      if a = b then
        (if r = a ∧ s = a then ((H a a).re : ℂ) else 0)
      else
        (if r = a ∧ s = b then (1 / 2 : ℂ) * H a b else 0) +
        (if r = b ∧ s = a then (1 / 2 : ℂ) * star (H a b) else 0) := by
  by_cases hab : a = b
  · subst hab
    simp only [hermCoeff, hermBasisProj_apply, ite_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases h : r = a ∧ s = a <;> simp [h]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    simp only [Fin.sum_univ_four, hermCoeff, hermBasisProj_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hab), hermBasisPhase, Complex.star_def,
      Complex.conj_I]
    by_cases hra : r = a <;> by_cases hrb : r = b <;>
      by_cases hsa : s = a <;> by_cases hsb : s = b
    all_goals try (exfalso; exact hab (hra.symm.trans hrb))
    all_goals try (exfalso; exact hab (hsa.symm.trans hsb))
    all_goals simp only [hra, hrb, hsa, hsb, hab, Ne.symm hab, ite_true, ite_false,
      and_self, and_true, and_false, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, neg_zero, neg_mul, mul_neg,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
    all_goals (apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;> ring)

/-- Every `n × n` Hermitian matrix `H` (`Hᴴ = H`) equals
`∑_{a, b, k} hermCoeff H a b k • hermBasisProj a b k`. -/
theorem hermitian_eq_sum_hermBasisProj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : Hᴴ = H) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin 4,
      (hermCoeff H a b k : ℂ) • hermBasisProj a b k) = H := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_hermCoeff_proj_k]
  have hHrs : star (H s r) = H r s := by
    have := congrArg (fun M ↦ M r s) hH
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
  by_cases hrs : r = s
  · subst hrs
    have hterm : ∀ a b : Fin n,
        (if a = b then (if r = a ∧ r = a then ((H a a).re : ℂ) else 0)
         else (if r = a ∧ r = b then (1 / 2 : ℂ) * H a b else 0) +
              (if r = b ∧ r = a then (1 / 2 : ℂ) * star (H a b) else 0)) =
        if (a, b) = (r, r) then ((H r r).re : ℂ) else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        by_cases hra : a = r
        · subst hra; simp
        · simp [hra, Ne.symm hra]
      · have h1 : ¬ (r = a ∧ r = b) := fun ⟨ha, hb⟩ ↦ hab (ha.symm.trans hb)
        have h2 : ¬ (r = b ∧ r = a) := fun ⟨hb, ha⟩ ↦ hab (ha.symm.trans hb)
        have h3 : (a, b) ≠ (r, r) := fun h ↦ hab ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
        simp [hab, h1, h2, h3]
    simp_rw [hterm, ← Finset.sum_product']
    have hsum_rr :
        (∑ x ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)),
          if x = (r, r) then ((H r r).re : ℂ) else 0) = ((H r r).re : ℂ) := by
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum_rr]
    have him0 : (H r r).im = 0 := by
      have := congrArg Complex.im hHrs
      simp at this
      linarith
    rw [← Complex.re_add_im (H r r), him0]
    simp
  · have hterm : ∀ a b : Fin n,
        (if a = b then (if r = a ∧ s = a then ((H a a).re : ℂ) else 0)
         else (if r = a ∧ s = b then (1 / 2 : ℂ) * H a b else 0) +
              (if r = b ∧ s = a then (1 / 2 : ℂ) * star (H a b) else 0)) =
        (if (a, b) = (r, s) then (1 / 2 : ℂ) * H r s else 0) +
        (if (a, b) = (s, r) then (1 / 2 : ℂ) * star (H s r) else 0) := by
      intro a b
      by_cases hab : a = b
      · subst hab
        have h1 : ¬ (r = a ∧ s = a) := fun ⟨hr, hs⟩ ↦ hrs (hr.trans hs.symm)
        have h2 : (a, a) ≠ (r, s) := fun h ↦ hrs ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
        have h3 : (a, a) ≠ (s, r) := fun h ↦ hrs ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
        simp [h1, h2, h3]
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), Prod.mk.injEq]
        have h1 : (if r = a ∧ s = b then (1 / 2 : ℂ) * H a b else 0) =
            if a = r ∧ b = s then (1 / 2 : ℂ) * H r s else 0 := by
          by_cases h : r = a ∧ s = b
          · rcases h with ⟨rfl, rfl⟩; simp
          · have h' : ¬ (a = r ∧ b = s) := fun ⟨ha, hb⟩ ↦ h ⟨ha.symm, hb.symm⟩
            simp [h, h']
        have h2 : (if r = b ∧ s = a then (1 / 2 : ℂ) * star (H a b) else 0) =
            if a = s ∧ b = r then (1 / 2 : ℂ) * star (H s r) else 0 := by
          by_cases h : r = b ∧ s = a
          · rcases h with ⟨rfl, rfl⟩; simp
          · have h' : ¬ (a = s ∧ b = r) := fun ⟨ha, hb⟩ ↦ h ⟨hb.symm, ha.symm⟩
            simp [h, h']
        rw [h1, h2]
    simp_rw [hterm, ← Finset.sum_product', Finset.sum_add_distrib]
    have hsum1 :
        (∑ x ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)),
          if x = (r, s) then (1 / 2 : ℂ) * H r s else 0) = (1 / 2 : ℂ) * H r s := by
      rw [Finset.sum_ite_eq']; simp
    have hsum2 :
        (∑ x ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)),
          if x = (s, r) then (1 / 2 : ℂ) * star (H s r) else 0) = (1 / 2 : ℂ) * star (H s r) := by
      rw [Finset.sum_ite_eq']; simp
    rw [hsum1, hsum2, hHrs]
    ring

private theorem differentiableAt_hermCoeff {d n : ℕ}
    {M : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hM : DifferentiableAt ℝ M x) (a b : Fin n) (k : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ hermCoeff (M y) a b k) x := by
  have hentry : ∀ i j : Fin n, DifferentiableAt ℝ (fun y ↦ M y i j) x :=
    differentiableAt_matrix_iff.mp hM
  have hre : ∀ i j : Fin n, DifferentiableAt ℝ (fun y ↦ (M y i j).re) x := fun i j ↦
    Complex.reCLM.differentiableAt.comp x (hentry i j)
  have him : ∀ i j : Fin n, DifferentiableAt ℝ (fun y ↦ (M y i j).im) x := fun i j ↦
    Complex.imCLM.differentiableAt.comp x (hentry i j)
  by_cases hab : a = b
  · subst hab
    have hfun : (fun y ↦ hermCoeff (M y) a a k) = fun y ↦ (M y a a).re / 4 := by
      funext y; simp [hermCoeff]
    rw [hfun]
    have hg : DifferentiableAt ℝ (fun t : ℝ ↦ t / 4) ((M x a a).re) :=
      differentiableAt_id.div_const (4 : ℝ)
    exact hg.comp x (hre a a)
  · fin_cases k
    · change DifferentiableAt ℝ (fun y ↦ hermCoeff (M y) a b 0) x
      have hfun : (fun y ↦ hermCoeff (M y) a b 0) = fun y ↦ (M y a b).re / 2 := by
        funext y; simp [hermCoeff, hab]
      rw [hfun]
      exact (differentiableAt_id (x := (M x a b).re).div_const (2 : ℝ)).comp x (hre a b)
    · change DifferentiableAt ℝ (fun y ↦ hermCoeff (M y) a b 1) x
      have hfun : (fun y ↦ hermCoeff (M y) a b 1) = fun y ↦ -(M y a b).re / 2 := by
        funext y; simp [hermCoeff, hab]
      rw [hfun]
      exact (differentiableAt_id (x := -(M x a b).re).div_const (2 : ℝ)).comp x (hre a b).neg
    · change DifferentiableAt ℝ (fun y ↦ hermCoeff (M y) a b 2) x
      have hfun : (fun y ↦ hermCoeff (M y) a b 2) = fun y ↦ (M y a b).im / 2 := by
        funext y; simp [hermCoeff, hab]
      rw [hfun]
      exact (differentiableAt_id (x := (M x a b).im).div_const (2 : ℝ)).comp x (him a b)
    · change DifferentiableAt ℝ (fun y ↦ hermCoeff (M y) a b 3) x
      have hfun : (fun y ↦ hermCoeff (M y) a b 3) = fun y ↦ -(M y a b).im / 2 := by
        funext y; simp [hermCoeff, hab]
      rw [hfun]
      exact (differentiableAt_id (x := -(M x a b).im).div_const (2 : ℝ)).comp x (him a b).neg

/-- **Section 1, Eq. (3) — Local Universal-Connection Frame Existence**:
For any open neighborhood `W ⊆ ℝ^d`, basepoint `x₀ ∈ W`, and differentiable Hermitian `U(n)`
gauge potential `A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ` on `W`, there exist an
ambient dimension `N ≥ n`, an open neighborhood `U ⊆ W` of `x₀`, and an isometric frame
`V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ` such that `(V x)ᴴ * V x = I_n` everywhere, `V` is
differentiable on `U`, and `(V x)ᴴ * ∂_ν V(x) = i A_ν(x)` (`potOfFrame V ν x = A ν x`) on `U`. -/
theorem exists_local_frame_of_hermitian_pot {d n : ℕ} {W : Set (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ μ, ∀ x ∈ W, DifferentiableAt ℝ (A μ) x)
    (hHerm : ∀ μ, ∀ x ∈ W, (A μ x)ᴴ = A μ x) :
    ∃ (N : ℕ) (U : Set (Fin d → ℝ)) (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ),
      n ≤ N ∧ IsOpen U ∧ x₀ ∈ U ∧ U ⊆ W ∧
      (∀ x : Fin d → ℝ, (V x)ᴴ * V x = 1) ∧
      (∀ x ∈ U, DifferentiableAt ℝ V x) ∧
      (∀ x ∈ U, ∀ ν : Fin d, (V x)ᴴ * partialDeriv ν V x = (I : ℂ) • A ν x) ∧
      (∀ x ∈ U, ∀ ν : Fin d, potOfFrame V ν x = A ν x) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨n, W, fun _ ↦ 1, le_rfl, hW, hx₀, le_rfl, ?_, ?_, ?_, ?_⟩
    · intro _; simp
    · intro x _; exact differentiableAt_const _
    · intro _ _ ν; exact Fin.elim0 ν
    · intro _ _ ν; exact Fin.elim0 ν
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, W, fun _ ↦ 0, le_rfl, hW, hx₀, le_rfl, ?_, ?_, ?_, ?_⟩
    · intro _; exact Subsingleton.elim _ _
    · intro x _; exact differentiableAt_const _
    · intro _ _ _; exact Subsingleton.elim _ _
    · intro _ _ _; exact Subsingleton.elim _ _
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let Idx := Fin d × Fin n × Fin n × Fin 4 × Fin 2
  let N : ℕ := 8 * d * n ^ 2
  have hcard : Fintype.card Idx = Fintype.card (Fin N) := by
    simp only [Idx, N, Fintype.card_prod, Fintype.card_fin]
    ring
  let eIdx : Idx ≃ Fin N := Fintype.equivOfCardEq hcard
  have hn_le_N : n ≤ N := by
    have h1 : 1 ≤ d := hd_pos
    have h2 : n ≤ n ^ 2 := by nlinarith
    dsimp [N]; nlinarith
  let M : ℝ := 2 + ∑ μ : Fin d, ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin 4,
    |hermCoeff (A μ x₀) a b k|
  have hsum_nn : 0 ≤ ∑ μ : Fin d, ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin 4,
      |hermCoeff (A μ x₀) a b k| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_pos : 0 < M := by linarith
  let c : ℝ := M⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hM_pos
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hnhds : (W ∩ ⋂ (μ : Fin d) (a : Fin n) (b : Fin n) (k : Fin 4),
      {y | |hermCoeff (A μ y) a b k| < M}) ∈ 𝓝 x₀ := by
    refine Filter.inter_mem (hW.mem_nhds hx₀) ?_
    rw [Filter.iInter_mem]; intro μ
    rw [Filter.iInter_mem]; intro a
    rw [Filter.iInter_mem]; intro b
    rw [Filter.iInter_mem]; intro k
    have hcont : ContinuousAt (fun y ↦ |hermCoeff (A μ y) a b k|) x₀ :=
      (differentiableAt_hermCoeff (hA μ x₀ hx₀) a b k).continuousAt.abs
    have hlt0 : |hermCoeff (A μ x₀) a b k| < M := by
      have h1 : |hermCoeff (A μ x₀) a b k| ≤ ∑ k' : Fin 4, |hermCoeff (A μ x₀) a b k'| :=
        Finset.single_le_sum (f := fun k' : Fin 4 ↦ |hermCoeff (A μ x₀) a b k'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
      have h2 : (∑ k', |hermCoeff (A μ x₀) a b k'|) ≤
          ∑ b', ∑ k', |hermCoeff (A μ x₀) a b' k'| :=
        Finset.single_le_sum (f := fun b' : Fin n ↦ ∑ k' : Fin 4, |hermCoeff (A μ x₀) a b' k'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
      have h3 : (∑ b', ∑ k', |hermCoeff (A μ x₀) a b' k'|) ≤
          ∑ a', ∑ b', ∑ k', |hermCoeff (A μ x₀) a' b' k'| :=
        Finset.single_le_sum (f := fun a' : Fin n ↦ ∑ b' : Fin n, ∑ k' : Fin 4,
            |hermCoeff (A μ x₀) a' b' k'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ a)
      have h4 : (∑ a', ∑ b', ∑ k', |hermCoeff (A μ x₀) a' b' k'|) ≤
          ∑ μ', ∑ a', ∑ b', ∑ k', |hermCoeff (A μ' x₀) a' b' k'| :=
        Finset.single_le_sum (f := fun μ' : Fin d ↦ ∑ a' : Fin n, ∑ b' : Fin n, ∑ k' : Fin 4,
            |hermCoeff (A μ' x₀) a' b' k'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ μ)
      dsimp [M]; linarith
    exact hcont.eventually (isOpen_gt' M |>.mem_nhds hlt0)
  obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := _root_.mem_nhds_iff.mp hnhds
  have hU_W : U ⊆ W := fun y hy ↦ (hU_sub hy).1
  have hU_lt : ∀ y ∈ U, ∀ μ a b k, |c * hermCoeff (A μ y) a b k| < 1 := by
    intro y hy μ a b k
    have hyM : |hermCoeff (A μ y) a b k| < M := by
      have h := (hU_sub hy).2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h
      exact h μ a b k
    rw [abs_mul, abs_of_pos hc_pos]
    calc M⁻¹ * |hermCoeff (A μ y) a b k| < M⁻¹ * M := mul_lt_mul_of_pos_left hyM hc_pos
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  let S : ℝ := 4 * (d : ℝ) * (n : ℝ)
  have hS_pos : 0 < S := by positivity
  have hS_ne : S ≠ 0 := hS_pos.ne'
  let αf : Fin d → (Fin d → ℝ) → ℝ := fun μ y ↦ (S * c⁻¹) * y μ
  let βf : Fin d → (Fin d → ℝ) → ℝ := fun μ y ↦ -((S * c⁻¹) * y μ)
  let ρf : Fin d → Fin n → Fin n → Fin 4 → (Fin d → ℝ) → ℝ :=
    fun μ a b k y ↦ Real.arccos (c * hermCoeff (A μ y) a b k) / 2
  let Vraw : (Fin d → ℝ) → Matrix Idx (Fin n) ℂ := fun y ↦
    Matrix.of fun idx s ↦
      ((1 / Real.sqrt S : ℝ) : ℂ) *
        emFrame (αf idx.1) (βf idx.1) (ρf idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) y idx.2.2.2.2 0 *
        hermBasisRow idx.2.1 idx.2.2.1 idx.2.2.2.1 0 s
  let V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ := fun y ↦
    Matrix.of fun i s ↦ Vraw y (eIdx.symm i) s
  have hsqS : ((1 / Real.sqrt S : ℝ) : ℂ) * ((1 / Real.sqrt S : ℝ) : ℂ) = ((1 / S : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hS_pos.le]
  have hViso : ∀ x : Fin d → ℝ, (V x)ᴴ * V x = 1 := by
    intro x
    have hsum_idx : (V x)ᴴ * V x = (Vraw x)ᴴ * Vraw x := by
      ext r s
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      exact Equiv.sum_comp eIdx.symm
        (fun idx ↦ (starRingEnd ℂ) (Vraw x idx r) * Vraw x idx s)
    rw [hsum_idx]
    ext r s
    simp only [Vraw, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have hj_sum : ∀ (μ : Fin d) (a b : Fin n) (k : Fin 4),
        (∑ j : Fin 2,
          (starRingEnd ℂ) (((1 / Real.sqrt S : ℝ) : ℂ) *
              emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0 * hermBasisRow a b k 0 r) *
            (((1 / Real.sqrt S : ℝ) : ℂ) *
              emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0 * hermBasisRow a b k 0 s)) =
        ((1 / S : ℝ) : ℂ) * hermBasisProj a b k r s := by
      intro μ a b k
      have hem := congrArg (fun M ↦ M 0 0) (emFrame_iso (αf μ) (βf μ) (ρf μ a b k) x)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hem
      have hproj : (starRingEnd ℂ) (hermBasisRow a b k 0 r) * hermBasisRow a b k 0 s =
          hermBasisProj a b k r s := by
        simp [hermBasisProj, Matrix.mul_apply, Matrix.conjTranspose_apply]
      calc _ = (((1 / Real.sqrt S : ℝ) : ℂ) * ((1 / Real.sqrt S : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (hermBasisRow a b k 0 r) * hermBasisRow a b k 0 s) *
            ∑ j : Fin 2,
              star (emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0) *
                emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by
                simp only [map_mul, Complex.conj_ofReal, Complex.star_def]; ring
        _ = ((1 / S : ℝ) : ℂ) * hermBasisProj a b k r s := by
              rw [hsqS, hproj, hem, mul_one]
    have hsum_k : ∀ (μ : Fin d) (a b : Fin n),
        (∑ k : Fin 4, ∑ j : Fin 2,
          (starRingEnd ℂ) (((1 / Real.sqrt S : ℝ) : ℂ) *
              emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0 * hermBasisRow a b k 0 r) *
            (((1 / Real.sqrt S : ℝ) : ℂ) *
              emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0 * hermBasisRow a b k 0 s)) =
        ((1 / S : ℝ) : ℂ) * ∑ k : Fin 4, hermBasisProj a b k r s := by
      intro μ a b
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hj_sum μ a b k
    have hPsum := congrArg (fun M ↦ M r s) (hermBasisProj_sum n)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hPsum
    have hsum_ab : (∑ a : Fin n, ∑ b : Fin n, ((1 / S : ℝ) : ℂ) *
        ∑ k : Fin 4, hermBasisProj a b k r s) =
        ((1 / S : ℝ) : ℂ) * (((4 * n : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) r s) := by
      simp_rw [← Finset.mul_sum]
      rw [hPsum]
    have hsum_d : (∑ μ : Fin d, ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin 4, ∑ j : Fin 2,
        (starRingEnd ℂ) (((1 / Real.sqrt S : ℝ) : ℂ) *
            emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0 * hermBasisRow a b k 0 r) *
          (((1 / Real.sqrt S : ℝ) : ℂ) *
            emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0 * hermBasisRow a b k 0 s)) =
        (d : ℂ) * (((1 / S : ℝ) : ℂ) *
          (((4 * n : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) r s)) := by
      simp_rw [hsum_k, hsum_ab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Complex.star_def] at ⊢
    rw [hsum_d]
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS_ne
    simp only [S, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [ite_true, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_ofNat]
      field_simp [hSc]
    · simp [hrs]
  have hα_diff : ∀ (μ : Fin d) (x : Fin d → ℝ), DifferentiableAt ℝ (αf μ) x := fun μ x ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) μ).differentiableAt).const_mul _
  have hβ_diff : ∀ (μ : Fin d) (x : Fin d → ℝ), DifferentiableAt ℝ (βf μ) x := fun μ x ↦
    (hα_diff μ x).neg
  have hρ_diff : ∀ {x : Fin d → ℝ}, x ∈ U → ∀ μ a b k,
      DifferentiableAt ℝ (ρf μ a b k) x := by
    intro x hx μ a b k
    have hlt := abs_lt.mp (hU_lt x hx μ a b k)
    have harc : DifferentiableAt ℝ Real.arccos (c * hermCoeff (A μ x) a b k) :=
      Real.differentiableAt_arccos.mpr ⟨ne_of_gt hlt.1, ne_of_lt hlt.2⟩
    have hc_diff : DifferentiableAt ℝ (fun y ↦ c * hermCoeff (A μ y) a b k) x :=
      (differentiableAt_hermCoeff (hA μ x (hU_W hx)) a b k).const_mul c
    have hcomp := harc.comp x hc_diff
    have hg : DifferentiableAt ℝ (fun t : ℝ ↦ t / 2)
        (Real.arccos (c * hermCoeff (A μ x) a b k)) :=
      differentiableAt_id.div_const (2 : ℝ)
    exact hg.comp x hcomp
  have hV_diff : ∀ x ∈ U, DifferentiableAt ℝ V x := by
    intro x hx
    rw [differentiableAt_matrix_iff]
    intro i s
    let idx := eIdx.symm i
    have hρk := hρ_diff hx idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1
    have hem := emFrame_differentiableAt (hα_diff idx.1 x) (hβ_diff idx.1 x) hρk
    have hej : DifferentiableAt ℝ
        (fun y ↦ emFrame (αf idx.1) (βf idx.1)
          (ρf idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) y idx.2.2.2.2 0) x :=
      (differentiableAt_matrix_iff.mp hem) idx.2.2.2.2 0
    have hfun : (fun y ↦ V y i s) = (fun y ↦
        ((1 / Real.sqrt S : ℝ) : ℂ) *
          emFrame (αf idx.1) (βf idx.1) (ρf idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) y idx.2.2.2.2 0 *
          hermBasisRow idx.2.1 idx.2.2.1 idx.2.2.2.1 0 s) := rfl
    rw [hfun]
    exact (hej.const_mul _).mul_const _
  have hV_eq : ∀ x ∈ U, ∀ ν : Fin d, (V x)ᴴ * partialDeriv ν V x = (I : ℂ) • A ν x := by
    intro x hx ν
    have hVd := hV_diff x hx
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hpd_entry : ∀ (i : Fin N),
        partialDeriv ν V x i s =
          let idx := eIdx.symm i
          ((1 / Real.sqrt S : ℝ) : ℂ) *
            partialDeriv ν (emFrame (αf idx.1) (βf idx.1)
              (ρf idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)) x idx.2.2.2.2 0 *
            hermBasisRow idx.2.1 idx.2.2.1 idx.2.2.2.1 0 s := by
      intro i
      let idx := eIdx.symm i
      have hρk := hρ_diff hx idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1
      have hem := emFrame_differentiableAt (hα_diff idx.1 x) (hβ_diff idx.1 x) hρk
      have hej : DifferentiableAt ℝ
          (fun y ↦ emFrame (αf idx.1) (βf idx.1)
            (ρf idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) y idx.2.2.2.2 0) x :=
        (differentiableAt_matrix_iff.mp hem) idx.2.2.2.2 0
      rw [partialDeriv_matrix_apply hVd ν i s]
      have hfun : (fun y ↦ V y i s) = (fun y ↦
          (((1 / Real.sqrt S : ℝ) : ℂ) * hermBasisRow idx.2.1 idx.2.2.1 idx.2.2.2.1 0 s) *
            emFrame (αf idx.1) (βf idx.1)
              (ρf idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1) y idx.2.2.2.2 0) := by
        funext y; simp [V, Vraw, idx]; ring
      change partialDeriv ν (fun y ↦ V y i s) x = _
      rw [hfun]
      have hsm := partialDeriv_const_smul
        (((1 / Real.sqrt S : ℝ) : ℂ) * hermBasisRow idx.2.1 idx.2.2.1 idx.2.2.2.1 0 s) hej ν
      simp only [smul_eq_mul] at hsm
      rw [hsm, ← partialDeriv_matrix_apply hem ν idx.2.2.2.2 0]
      ring
    simp_rw [hpd_entry]
    have hVentry : ∀ i : Fin N, V x i r = Vraw x (eIdx.symm i) r := fun _ ↦ rfl
    simp_rw [hVentry]
    have hsum_idx :
        (∑ i : Fin N,
          star (Vraw x (eIdx.symm i) r) *
            (((1 / Real.sqrt S : ℝ) : ℂ) *
              partialDeriv ν (emFrame (αf (eIdx.symm i).1) (βf (eIdx.symm i).1)
                (ρf (eIdx.symm i).1 (eIdx.symm i).2.1 (eIdx.symm i).2.2.1
                  (eIdx.symm i).2.2.2.1)) x (eIdx.symm i).2.2.2.2 0 *
              hermBasisRow (eIdx.symm i).2.1 (eIdx.symm i).2.2.1
                (eIdx.symm i).2.2.2.1 0 s)) =
        ∑ idx : Idx,
          star (Vraw x idx r) *
            (((1 / Real.sqrt S : ℝ) : ℂ) *
              partialDeriv ν (emFrame (αf idx.1) (βf idx.1)
                (ρf idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)) x idx.2.2.2.2 0 *
              hermBasisRow idx.2.1 idx.2.2.1 idx.2.2.2.1 0 s) :=
      Equiv.sum_comp eIdx.symm
        (fun idx : Idx ↦ star (Vraw x idx r) *
          (((1 / Real.sqrt S : ℝ) : ℂ) *
            partialDeriv ν (emFrame (αf idx.1) (βf idx.1)
              (ρf idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1)) x idx.2.2.2.2 0 *
            hermBasisRow idx.2.1 idx.2.2.1 idx.2.2.2.1 0 s))
    rw [hsum_idx]
    simp only [Idx, Fintype.sum_prod_type, Vraw, Matrix.of_apply, Complex.star_def]
    have hj_deriv : ∀ (μ : Fin d) (a b : Fin n) (k : Fin 4),
        (∑ j : Fin 2,
          (starRingEnd ℂ) (((1 / Real.sqrt S : ℝ) : ℂ) *
              emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0 * hermBasisRow a b k 0 r) *
            (((1 / Real.sqrt S : ℝ) : ℂ) *
              partialDeriv ν (emFrame (αf μ) (βf μ) (ρf μ a b k)) x j 0 *
              hermBasisRow a b k 0 s)) =
        (I : ℂ) *
          (if μ = ν then (hermCoeff (A μ x) a b k : ℂ) * hermBasisProj a b k r s else 0) := by
      intro μ a b k
      have hρk := hρ_diff hx μ a b k
      have hpot := emFrame_potOfFrame (hα_diff μ x) (hβ_diff μ x) hρk ν
      simp only [potOfFrame_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        smul_eq_mul] at hpot
      have hv_sum : (∑ j : Fin 2,
          (starRingEnd ℂ) (emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0) *
            partialDeriv ν (emFrame (αf μ) (βf μ) (ρf μ a b k)) x j 0) =
          (I : ℂ) * ((Real.cos (ρf μ a b k x) ^ 2 * partialDeriv ν (αf μ) x +
            Real.sin (ρf μ a b k x) ^ 2 * partialDeriv ν (βf μ) x : ℝ) : ℂ) := by
        have hI2 : (I : ℂ) * (-I : ℂ) = 1 := by simp
        calc _ = (1 : ℂ) * ∑ j : Fin 2,
              star (emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0) *
                partialDeriv ν (emFrame (αf μ) (βf μ) (ρf μ a b k)) x j 0 := by
              rw [one_mul]; refine Finset.sum_congr rfl fun j _ ↦ by rw [Complex.star_def]
          _ = ((I : ℂ) * (-I : ℂ)) * _ := by rw [hI2]
          _ = (I : ℂ) * ((-I : ℂ) * _) := mul_assoc _ _ _
          _ = _ := by rw [hpot]
      have hpμ : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ y μ) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) μ).differentiableAt
      have hdα : partialDeriv ν (αf μ) x = if μ = ν then S * c⁻¹ else 0 := by
        have h := partialDeriv_const_smul (S * c⁻¹) hpμ ν
        dsimp only [αf]
        rw [show (fun y : Fin d → ℝ ↦ S * c⁻¹ * y μ) = fun y ↦ (S * c⁻¹) • y μ from rfl,
          h, partialDeriv_coord, smul_eq_mul]
        by_cases hμν : μ = ν <;> simp [hμν]
      have hdβ : partialDeriv ν (βf μ) x = if μ = ν then -(S * c⁻¹) else 0 := by
        change partialDeriv ν (fun y ↦ -(αf μ y)) x = _
        rw [partialDeriv_neg, hdα]
        by_cases hμν : μ = ν <;> simp [hμν]
      have hlt := abs_lt.mp (hU_lt x hx μ a b k)
      have htrig := cos_sq_sub_sin_sq_half_arccos (le_of_lt hlt.1) (le_of_lt hlt.2)
      have hcomb : Real.cos (ρf μ a b k x) ^ 2 * partialDeriv ν (αf μ) x +
          Real.sin (ρf μ a b k x) ^ 2 * partialDeriv ν (βf μ) x =
          if μ = ν then S * hermCoeff (A μ x) a b k else 0 := by
        rw [hdα, hdβ]
        by_cases hμν : μ = ν
        · subst hμν
          simp only [ite_true, ρf]
          have h1 : Real.cos (Real.arccos (c * hermCoeff (A μ x) a b k) / 2) ^ 2 * (S * c⁻¹) +
              Real.sin (Real.arccos (c * hermCoeff (A μ x) a b k) / 2) ^ 2 * -(S * c⁻¹) =
              (S * c⁻¹) * (c * hermCoeff (A μ x) a b k) := by
            linear_combination (S * c⁻¹) * htrig
          rw [h1]; field_simp [hc_ne]
        · simp [hμν]
      have hproj : (starRingEnd ℂ) (hermBasisRow a b k 0 r) * hermBasisRow a b k 0 s =
          hermBasisProj a b k r s := by
        simp [hermBasisProj, Matrix.mul_apply, Matrix.conjTranspose_apply]
      calc _ = (((1 / Real.sqrt S : ℝ) : ℂ) * ((1 / Real.sqrt S : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (hermBasisRow a b k 0 r) * hermBasisRow a b k 0 s) *
            ∑ j : Fin 2,
              (starRingEnd ℂ) (emFrame (αf μ) (βf μ) (ρf μ a b k) x j 0) *
                partialDeriv ν (emFrame (αf μ) (βf μ) (ρf μ a b k)) x j 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by
                simp only [map_mul, Complex.conj_ofReal]; ring
        _ = ((1 / S : ℝ) : ℂ) * hermBasisProj a b k r s *
              ((I : ℂ) * ((if μ = ν then S * hermCoeff (A μ x) a b k else 0 : ℝ) : ℂ)) := by
              rw [hsqS, hproj, hv_sum, hcomb]
        _ = _ := by
              have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS_ne
              by_cases hμν : μ = ν
              · subst hμν
                simp only [ite_true, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
                field_simp [hSc]
              · simp [hμν]
    simp_rw [hj_deriv]
    have hswap : (∑ x_1 : Fin d, ∑ x_2 : Fin n, ∑ x_3 : Fin n, ∑ x_4 : Fin 4,
        (I : ℂ) * (if x_1 = ν then (hermCoeff (A x_1 x) x_2 x_3 x_4 : ℂ) *
          hermBasisProj x_2 x_3 x_4 r s else 0)) =
        (I : ℂ) * ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin 4,
          (hermCoeff (A ν x) a b k : ℂ) * hermBasisProj a b k r s := by
      have hμ_ite : ∀ μ : Fin d,
          (∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin 4,
            (I : ℂ) * (if μ = ν then (hermCoeff (A μ x) a b k : ℂ) *
              hermBasisProj a b k r s else 0)) =
          if μ = ν then (I : ℂ) * ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin 4,
            (hermCoeff (A ν x) a b k : ℂ) * hermBasisProj a b k r s else 0 := by
        intro μ
        by_cases hμν : μ = ν
        · subst hμν
          simp only [ite_true, ← Finset.mul_sum]
        · simp [hμν]
      simp_rw [hμ_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hswap]
    have hrec := congrArg (fun M ↦ M r s) (hermitian_eq_sum_hermBasisProj (hHerm ν x (hU_W hx)))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hrec
    rw [hrec, Matrix.smul_apply, smul_eq_mul]
  refine ⟨N, U, V, hn_le_N, hU_open, hx₀U, hU_W, hViso, hV_diff, hV_eq, ?_⟩
  intro x hx ν
  rw [potOfFrame_def, hV_eq x hx ν, smul_smul]
  have hI : (-I : ℂ) * (I : ℂ) = 1 := by simp
  rw [hI, one_smul]

/-! ### Part 2: Appendix A Symplectic Darboux + Poincaré $N = 2(r + 1)$ Frame Existence -/

/-- Canonical differential `1`-form `∑_μ A_μ(x) dx^μ` associated with real coordinate components
`A : Fin d → (Fin d → ℝ) → ℝ`. -/
noncomputable def realPotForm {d : ℕ} (A : Fin d → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    (Fin d → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℝ) ℝ (0 : Fin 1)
    (∑ μ : Fin d, A μ x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) μ)

/-- Evaluating `realPotForm A x` on the `μ`-th standard basis vector yields `A μ x`. -/
@[simp]
theorem realPotForm_basis {d : ℕ} (A : Fin d → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (μ : Fin d) :
    realPotForm A x ![Pi.single μ 1] = A μ x := by
  simp [realPotForm, Pi.single_apply]

/-- `C^k` regularity of `realPotForm A` from componentwise `C^k` regularity of `A μ`. -/
theorem contDiffOn_realPotForm {d : ℕ} {k : ℕ∞ω} {W : Set (Fin d → ℝ)}
    {A : Fin d → (Fin d → ℝ) → ℝ} (hA : ∀ μ, ContDiffOn ℝ k (A μ) W) :
    ContDiffOn ℝ k (realPotForm A) W := by
  let clm : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin d → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin d → ℝ) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hsum : ContDiffOn ℝ k
      (fun x ↦ ∑ μ : Fin d,
        A μ x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) μ) W :=
    ContDiffOn.sum fun μ _ ↦ (hA μ).smul contDiffOn_const
  exact clm.contDiff.comp_contDiffOn hsum

private noncomputable def linMapToCLM {d : ℕ} (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ μ : Fin d, ℓ (Pi.single μ 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) μ

private theorem linMapToCLM_apply {d : ℕ} (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (v : Fin d → ℝ) :
    linMapToCLM ℓ v = ℓ v := by
  simp only [linMapToCLM, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hv : v = ∑ μ : Fin d, v μ • Pi.single μ (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private noncomputable def symplecticFormOfAlt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω₀ : E [⋀^Fin 2]→L[ℝ] ℝ) (hnd : ∀ v, (∀ w, ω₀ ![v, w] = 0) → v = 0) :
    TauCeti.SymplecticForm E where
  toBilinForm := (ContinuousLinearMap.coeLM ℝ).comp
    (ContinuousAlternatingMap.flatL ℝ E ℝ ω₀).toLinearMap
  isAlt v := by
    change ContinuousAlternatingMap.flatL ℝ E ℝ ω₀ v v = 0
    rw [ContinuousAlternatingMap.flatL_apply_apply]
    exact ω₀.map_eq_zero_of_eq ![v, v] (by simp) Fin.zero_ne_one
  nondegenerate := by
    refine ⟨?_, ?_⟩
    · intro v hv
      exact hnd v fun w ↦ by
        have hw := hv w
        change ContinuousAlternatingMap.flatL ℝ E ℝ ω₀ v w = 0 at hw
        rwa [ContinuousAlternatingMap.flatL_apply_apply] at hw
    · intro w hw
      exact hnd w fun v ↦ by
        have hv := hw v
        change ContinuousAlternatingMap.flatL ℝ E ℝ ω₀ v w = 0 at hv
        rw [ContinuousAlternatingMap.flatL_apply_apply] at hv
        have hswap := ω₀.toAlternatingMap.map_swap ![v, w] Fin.zero_ne_one
        have hsw : ![v, w] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![w, v] := by
          ext i; fin_cases i <;> rfl
        rw [hsw] at hswap
        change ω₀ ![w, v] = -ω₀ ![v, w] at hswap
        rw [hswap, hv, neg_zero]

/-- **Local Darboux–Poincaré decomposition for nondegenerate `1`-forms on `ℝ^{2(r+1)}`**:
Given an open set `W ⊆ ℝ^{2(r+1)}`, `x₀ ∈ W`, and a `C^3` differential `1`-form `αForm` on `W`
whose exterior derivative `extDeriv αForm x₀` is nondegenerate, there exist an open neighborhood
`U ⊆ W` of `x₀` and `C^1` functions `q_k, p_k : ℝ^{2(r+1)} → ℝ` (`k : Fin (r + 1)`) and
`χ : ℝ^{2(r+1)} → ℝ` on `U` such that `q_k(x₀) = 0`, `|q_k(y)| < 1` on `U`, and
`αForm y ![e_μ] = ∑_k q_k(y) ∂_μ p_k(y) + ∂_μ χ(y)` for all `y ∈ U` and `μ`. -/
theorem exists_local_darboux_coords_of_nondegenerate (r : ℕ)
    {W : Set (Fin (2 * (r + 1)) → ℝ)} {x₀ : Fin (2 * (r + 1)) → ℝ}
    (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    {αForm : (Fin (2 * (r + 1)) → ℝ) → (Fin (2 * (r + 1)) → ℝ) [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContDiffOn ℝ 3 αForm W)
    (hnd : ∀ v, (∀ w, extDeriv αForm x₀ ![v, w] = 0) → v = 0) :
    ∃ (U : Set (Fin (2 * (r + 1)) → ℝ))
      (q p : Fin (r + 1) → (Fin (2 * (r + 1)) → ℝ) → ℝ)
      (χ : (Fin (2 * (r + 1)) → ℝ) → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ W ∧
      (∀ k, q k x₀ = 0) ∧
      (∀ y ∈ U, ∀ k, |q k y| < 1) ∧
      (∀ y ∈ U, ∀ k, DifferentiableAt ℝ (q k) y ∧ DifferentiableAt ℝ (p k) y) ∧
      (∀ y ∈ U, DifferentiableAt ℝ χ y) ∧
      (∀ y ∈ U, ∀ μ : Fin (2 * (r + 1)),
        αForm y ![Pi.single μ 1] =
          (∑ k : Fin (r + 1), q k y * partialDeriv μ (p k) y) + partialDeriv μ χ y) := by
  let E := Fin (2 * (r + 1)) → ℝ
  have hdα_reg : ContDiffOn ℝ ((2 : ℕ∞) : ℕ∞ω) (extDeriv αForm) W :=
    TauCeti.contDiffOn_extDeriv hα hW (by norm_num)
  have hdα_closed : ∀ x ∈ W, extDeriv (extDeriv αForm) x = 0 := fun x hx ↦
    extDeriv_extDeriv_apply (hα.contDiffAt (hW.mem_nhds hx)) (by norm_num)
  obtain ⟨Φ, V₀, hΦ0, hV₀_open, hx₀V₀, hV₀_W, hΦ_pb⟩ :=
    TauCeti.exists_diffeomorph_centered_forall_mem_eq_compContinuousLinearMap_fderiv
      (r := (2 : ℕ∞)) (by decide : (1 : ℕ∞) ≤ 2) hW hx₀ hdα_reg hdα_closed hnd
  have hΦ_cd2 : ContDiff ℝ 2 ⇑Φ := Φ.contMDiff.contDiff
  have hΦ_diff : Differentiable ℝ ⇑Φ := Φ.differentiable (by simp)
  let ω₀ := extDeriv αForm x₀
  let ωSymp := symplecticFormOfAlt ω₀ hnd
  have hfinrank : Module.finrank ℝ E = (r + 1) * 2 := by
    simp [E, mul_comm]
  obtain ⟨b, hb⟩ := ωSymp.exists_isDarbouxBasis_of_finrank_eq hfinrank
  let qL : Fin (r + 1) → E →L[ℝ] ℝ := fun k ↦ linMapToCLM (b.coord (k, 0))
  let pL : Fin (r + 1) → E →L[ℝ] ℝ := fun k ↦ linMapToCLM (b.coord (k, 1))
  have hω₀_eq : ∀ u w : E,
      ω₀ ![u, w] = ∑ k : Fin (r + 1), (qL k u * pL k w - qL k w * pL k u) := by
    intro u w
    have hu : u = ∑ idx : Fin (r + 1) × Fin 2, b.repr u idx • b idx := (b.sum_repr u).symm
    have hbilin : ω₀ ![u, w] = ωSymp.toBilinForm u w :=
      (ContinuousAlternatingMap.flatL_apply_apply ω₀ u w).symm
    rw [hbilin]
    conv_lhs => rw [hu]
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : ωSymp.toBilinForm (b (k, 0)) w = b.repr w (k, 1) := hb.apply_fst k w
    have h1 : ωSymp.toBilinForm (b (k, 1)) w = -b.repr w (k, 0) := hb.apply_snd k w
    rw [h0, h1]
    dsimp only [qL, pL]
    rw [linMapToCLM_apply, linMapToCLM_apply, linMapToCLM_apply, linMapToCLM_apply]
    simp only [Module.Basis.coord_apply]
    ring
  let ofSub := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
  let lam0 : E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    ∑ k : Fin (r + 1), (qL k).smulRight (ofSub (pL k))
  have hofSub : ∀ (ℓ : E →L[ℝ] ℝ) (u : Fin 1 → E), ofSub ℓ u = ℓ (u 0) := fun _ _ ↦ rfl
  have hdlam0 : ∀ z : E, extDeriv lam0 z = ω₀ := by
    intro z
    rw [ContinuousLinearMap.extDeriv_eq]
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair, hω₀_eq]
    simp only [lam0, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      hofSub, smul_eq_mul]
    simp only [Finset.sum_sub_distrib]
  let lForm : E → E [⋀^Fin 1]→L[ℝ] ℝ :=
    fun y ↦ (lam0 (Φ y)).compContinuousLinearMap (fderiv ℝ ⇑Φ y)
  have hl_cd1 : ∀ y : E, ContDiffAt ℝ 1 lForm y := fun y ↦ by
    have h2 : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) ⇑Φ y := hΦ_cd2.contDiffAt
    exact h2.differentialForm_pullback lam0.contDiff.contDiffAt
  have hl_on : ContDiffOn ℝ ((1 : ℕ∞) : ℕ∞ω) lForm V₀ := fun y _ ↦
    (hl_cd1 y).contDiffWithinAt
  have hdl_eq : ∀ y ∈ V₀, extDeriv lForm y = extDeriv αForm y := by
    intro y hy
    have hpb : extDeriv lForm y =
        (extDeriv lam0 (Φ y)).compContinuousLinearMap (fderiv ℝ ⇑Φ y) :=
      extDeriv_pullback (r := 2) lam0.differentiableAt hΦ_cd2.contDiffAt (by simp)
    rw [hpb, hdlam0 (Φ y), ← hΦ_pb y hy]
  let q : Fin (r + 1) → E → ℝ := fun k y ↦ qL k (Φ y)
  let p : Fin (r + 1) → E → ℝ := fun k y ↦ pL k (Φ y)
  have hq0 : ∀ k, q k x₀ = 0 := fun k ↦ by simp [q, hΦ0]
  let V₁ : Set E := V₀ ∩ ⋂ k : Fin (r + 1), {y | |q k y| < 1}
  have hV₁_open : IsOpen V₁ :=
    hV₀_open.inter (isOpen_iInter_of_finite fun k ↦
      isOpen_lt ((qL k).continuous.comp Φ.continuous).abs continuous_const)
  have hx₀V₁ : x₀ ∈ V₁ := by
    refine ⟨hx₀V₀, Set.mem_iInter.mpr fun k ↦ ?_⟩
    simp [hq0 k]
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV₁_open x₀ hx₀V₁
  let U : Set E := Metric.ball x₀ ε
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := Metric.mem_ball_self hε_pos
  have hU_V₁ : U ⊆ V₁ := hball_sub
  have hU_V₀ : U ⊆ V₀ := fun y hy ↦ (hU_V₁ hy).1
  have hU_W : U ⊆ W := fun y hy ↦ hV₀_W (hU_V₀ hy)
  have hU_star : StarConvex ℝ x₀ U := (convex_ball x₀ ε).starConvex hx₀U
  let ηForm : E → E [⋀^Fin 1]→L[ℝ] ℝ := αForm - lForm
  have hη_cd1 : ContDiffOn ℝ ((1 : ℕ∞) : ℕ∞ω) ηForm U :=
    ((hα.mono hU_W).of_le (by norm_num)).sub (hl_on.mono hU_V₀)
  have hη_closed : ∀ y ∈ U, extDeriv ηForm y = 0 := by
    intro y hy
    have hαd : DifferentiableAt ℝ αForm y :=
      (hα.contDiffAt (hW.mem_nhds (hU_W hy))).differentiableAt (by simp)
    have hld : DifferentiableAt ℝ lForm y := (hl_cd1 y).differentiableAt (by simp)
    rw [TauCeti.extDeriv_sub hαd hld, hdl_eq y (hU_V₀ hy), sub_self]
  obtain ⟨χ₀, hχ₀_cd1, -, hdχ₀⟩ :=
    hU_star.exists_contDiffOn_forall_extDeriv_eq hU_open le_rfl hη_cd1 hη_closed
  let eval0 : (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ E ℝ ![]
  let χ : E → ℝ := fun y ↦ eval0 (χ₀ y)
  have hχ_diff : ∀ y ∈ U, DifferentiableAt ℝ χ y := fun y hy ↦ by
    have h0 : DifferentiableAt ℝ χ₀ y :=
      (hχ₀_cd1.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by simp)
    exact eval0.differentiableAt.comp y h0
  refine ⟨U, q, p, χ, hU_open, hx₀U, hU_W, hq0, ?_, ?_, hχ_diff, ?_⟩
  · intro y hy k
    have := (hU_V₁ hy).2
    exact Set.mem_iInter.mp this k
  · intro y _ k
    exact ⟨(qL k).differentiableAt.comp y (hΦ_diff y),
      (pL k).differentiableAt.comp y (hΦ_diff y)⟩
  · intro y hy μ
    have hχ₀_diff : DifferentiableAt ℝ χ₀ y :=
      (hχ₀_cd1.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by simp)
    have hdχ_val : extDeriv χ₀ y ![Pi.single μ 1] = partialDeriv μ χ y := by
      rw [TauCeti.extDeriv_apply_fin_one]
      have hfd : fderiv ℝ χ y = eval0.comp (fderiv ℝ χ₀ y) :=
        (eval0.hasFDerivAt.comp y hχ₀_diff.hasFDerivAt).fderiv
      rw [partialDeriv_def, hfd, ContinuousLinearMap.comp_apply]
      rfl
    have hl_val : lForm y ![Pi.single μ 1] =
        ∑ k : Fin (r + 1), q k y * partialDeriv μ (p k) y := by
      have hdp : ∀ k : Fin (r + 1),
          partialDeriv μ (p k) y = pL k (fderiv ℝ ⇑Φ y (Pi.single μ 1)) := fun k ↦ by
        have hfd : fderiv ℝ (p k) y = (pL k).comp (fderiv ℝ ⇑Φ y) :=
          ((pL k).hasFDerivAt.comp y (hΦ_diff y).hasFDerivAt).fderiv
        rw [partialDeriv_def, hfd, ContinuousLinearMap.comp_apply]
      simp only [lForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, lam0,
        sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        hofSub, Function.comp_apply, Matrix.cons_val_zero, smul_eq_mul, q, hdp]
    have heq := congrArg (fun ω1 ↦ ω1 ![Pi.single μ 1]) (hdχ₀ y hy)
    simp only [ηForm, Pi.sub_apply, ContinuousAlternatingMap.sub_apply] at heq
    linarith [heq, hdχ_val, hl_val]

/-- **Appendix A — Local `N = 2(r + 1)` Frame via Symplectic
Darboux + Poincaré**:
For any `C^3` differential `1`-form `αForm` on an open `W ⊆ ℝ^{2(r+1)}` with nondegenerate
exterior derivative `extDeriv αForm x₀`, there exist an open neighborhood `U ⊆ W` of `x₀` and a
normalized `2(r + 1)`-component frame `V : (Fin (2 * (r + 1)) → ℝ) → Matrix (Fin (2 * (r + 1)))
(Fin 1) ℂ` (reindexed from `darbouxStackedFrame`) such that `(V x)ᴴ * V x = 1` everywhere, `V`
is differentiable on `U`, and `potOfFrame V μ x 0 0 = αForm x ![e_μ]` on `U`. -/
theorem exists_local_darboux_frame_of_nondegenerate (r : ℕ)
    {W : Set (Fin (2 * (r + 1)) → ℝ)} {x₀ : Fin (2 * (r + 1)) → ℝ}
    (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    {αForm : (Fin (2 * (r + 1)) → ℝ) → (Fin (2 * (r + 1)) → ℝ) [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContDiffOn ℝ 3 αForm W)
    (hnd : ∀ v, (∀ w, extDeriv αForm x₀ ![v, w] = 0) → v = 0) :
    ∃ (U : Set (Fin (2 * (r + 1)) → ℝ))
      (V : (Fin (2 * (r + 1)) → ℝ) → Matrix (Fin (2 * (r + 1))) (Fin 1) ℂ),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ W ∧
      (∀ x, (V x)ᴴ * V x = 1) ∧
      (∀ x ∈ U, DifferentiableAt ℝ V x) ∧
      (∀ x ∈ U, ∀ μ : Fin (2 * (r + 1)),
        potOfFrame V μ x 0 0 = ((αForm x ![Pi.single μ 1] : ℝ) : ℂ)) := by
  obtain ⟨U, q, p, χ, hU_open, hx₀U, hU_W, -, hq_lt, hqp_diff, hχ_diff, hdecomp⟩ :=
    exists_local_darboux_coords_of_nondegenerate r hW hx₀ hα hnd
  let αk : Fin (r + 1) → (Fin (2 * (r + 1)) → ℝ) → ℝ :=
    fun k y ↦ (r + 1 : ℝ) * p k y + χ y
  let βk : Fin (r + 1) → (Fin (2 * (r + 1)) → ℝ) → ℝ :=
    fun k y ↦ -((r + 1 : ℝ) * p k y) + χ y
  let ρk : Fin (r + 1) → (Fin (2 * (r + 1)) → ℝ) → ℝ :=
    fun k y ↦ Real.arccos (q k y) / 2
  let Vst := darbouxStackedFrame r αk βk ρk
  have hcard : Fintype.card (Fin (r + 1) × Fin 2) = Fintype.card (Fin (2 * (r + 1))) := by
    simp [mul_comm]
  let eFin : (Fin (r + 1) × Fin 2) ≃ Fin (2 * (r + 1)) := Fintype.equivOfCardEq hcard
  let V : (Fin (2 * (r + 1)) → ℝ) → Matrix (Fin (2 * (r + 1))) (Fin 1) ℂ :=
    fun y ↦ Matrix.of fun i j ↦ Vst y (eFin.symm i) j
  have hα_diff : ∀ {x}, x ∈ U → ∀ k, DifferentiableAt ℝ (αk k) x := fun hx k ↦
    ((hqp_diff _ hx k).2.const_mul (r + 1 : ℝ)).add (hχ_diff _ hx)
  have hβ_diff : ∀ {x}, x ∈ U → ∀ k, DifferentiableAt ℝ (βk k) x := fun hx k ↦
    ((hqp_diff _ hx k).2.const_mul (r + 1 : ℝ)).neg.add (hχ_diff _ hx)
  have hρ_diff : ∀ {x}, x ∈ U → ∀ k, DifferentiableAt ℝ (ρk k) x := by
    intro x hx k
    have hlt := abs_lt.mp (hq_lt x hx k)
    have harc : DifferentiableAt ℝ Real.arccos (q k x) :=
      Real.differentiableAt_arccos.mpr ⟨ne_of_gt hlt.1, ne_of_lt hlt.2⟩
    have hcomp : DifferentiableAt ℝ (fun y ↦ Real.arccos (q k y)) x :=
      harc.comp x (hqp_diff x hx k).1
    have hg : DifferentiableAt ℝ (fun t : ℝ ↦ t / 2) (Real.arccos (q k x)) :=
      differentiableAt_id.div_const (2 : ℝ)
    exact hg.comp x hcomp
  have hVst_diff : ∀ x ∈ U, DifferentiableAt ℝ Vst x := by
    intro x hx
    rw [differentiableAt_matrix_iff]
    intro ij j
    fin_cases j
    have hρx := hρ_diff hx ij.1
    change DifferentiableAt ℝ (fun y ↦ Vst y ij 0) x
    have hfun : (fun y ↦ Vst y ij 0) = (fun y ↦
        ((1 / Real.sqrt (r + 1 : ℝ) : ℝ) : ℂ) *
          emFrame (αk ij.1) (βk ij.1) (ρk ij.1) y ij.2 0) := rfl
    rw [hfun]
    exact ((differentiableAt_matrix_iff.mp
      (emFrame_differentiableAt (hα_diff hx ij.1) (hβ_diff hx ij.1) hρx)) ij.2 0).const_mul _
  have hV_diff : ∀ x ∈ U, DifferentiableAt ℝ V x := by
    intro x hx
    rw [differentiableAt_matrix_iff]
    intro i j
    have hfun : (fun y ↦ V y i j) = fun y ↦ Vst y (eFin.symm i) j := rfl
    rw [hfun]
    exact (differentiableAt_matrix_iff.mp (hVst_diff x hx)) (eFin.symm i) j
  refine ⟨U, V, hU_open, hx₀U, hU_W, ?_, hV_diff, ?_⟩
  · intro x
    have hsum : (V x)ᴴ * V x = (Vst x)ᴴ * Vst x := by
      ext i j
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      exact Equiv.sum_comp eFin.symm (fun idx ↦ (starRingEnd ℂ) (Vst x idx i) * Vst x idx j)
    rw [hsum]
    exact darbouxStackedFrame_iso r αk βk ρk x
  · intro x hx μ
    have hVd := hV_diff x hx
    have hVstd := hVst_diff x hx
    have hpot_eq : potOfFrame V μ x 0 0 =
        ((-I : ℂ) • ((Vst x)ᴴ * partialDeriv μ Vst x)) 0 0 := by
      simp only [potOfFrame_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      congr 1
      have hpd : ∀ i : Fin (2 * (r + 1)),
          partialDeriv μ V x i 0 = partialDeriv μ Vst x (eFin.symm i) 0 := fun i ↦ by
        rw [partialDeriv_matrix_apply hVd μ i 0,
          partialDeriv_matrix_apply hVstd μ (eFin.symm i) 0]
        rfl
      have hVentry : ∀ i : Fin (2 * (r + 1)), V x i 0 = Vst x (eFin.symm i) 0 := fun _ ↦ rfl
      simp_rw [hpd, hVentry]
      exact Equiv.sum_comp eFin.symm
        (fun idx : Fin (r + 1) × Fin 2 ↦ star (Vst x idx 0) * partialDeriv μ Vst x idx 0)
    have hρx : ∀ k, DifferentiableAt ℝ (ρk k) x := fun k ↦ hρ_diff hx k
    rw [hpot_eq, darbouxStackedFrame_potOfFrame r (hα_diff hx) (hβ_diff hx) hρx μ,
      hdecomp x hx μ]
    congr 1
    have hterm : ∀ k : Fin (r + 1),
        Real.cos (ρk k x) ^ 2 * partialDeriv μ (αk k) x +
          Real.sin (ρk k x) ^ 2 * partialDeriv μ (βk k) x =
        (r + 1 : ℝ) * (q k x * partialDeriv μ (p k) x) + partialDeriv μ χ x := by
      intro k
      have hdp : DifferentiableAt ℝ (fun y ↦ (r + 1 : ℝ) * p k y) x :=
        (hqp_diff x hx k).2.const_mul (r + 1 : ℝ)
      have hp_sm : partialDeriv μ (fun y ↦ (r + 1 : ℝ) * p k y) x =
          (r + 1 : ℝ) * partialDeriv μ (p k) x :=
        partialDeriv_const_smul (r + 1 : ℝ) (hqp_diff x hx k).2 μ
      have hdα : partialDeriv μ (αk k) x =
          (r + 1 : ℝ) * partialDeriv μ (p k) x + partialDeriv μ χ x := by
        change partialDeriv μ (fun y ↦ (r + 1 : ℝ) * p k y + χ y) x = _
        rw [partialDeriv_add hdp (hχ_diff x hx) μ, hp_sm]
      have hdβ : partialDeriv μ (βk k) x =
          -((r + 1 : ℝ) * partialDeriv μ (p k) x) + partialDeriv μ χ x := by
        have hdp_neg : DifferentiableAt ℝ (fun y ↦ -((r + 1 : ℝ) * p k y)) x := hdp.neg
        change partialDeriv μ (fun y ↦ -((r + 1 : ℝ) * p k y) + χ y) x = _
        rw [partialDeriv_add hdp_neg (hχ_diff x hx) μ,
          show partialDeriv μ (fun y ↦ -((r + 1 : ℝ) * p k y)) x =
            -partialDeriv μ (fun y ↦ (r + 1 : ℝ) * p k y) x from
              partialDeriv_neg (fun y ↦ (r + 1 : ℝ) * p k y) x μ,
          hp_sm]
      have hlt := abs_lt.mp (hq_lt x hx k)
      have htrig := cos_sq_sub_sin_sq_half_arccos (le_of_lt hlt.1) (le_of_lt hlt.2)
      have hcs := Real.cos_sq_add_sin_sq (ρk k x)
      rw [hdα, hdβ]
      change Real.cos (Real.arccos (q k x) / 2) ^ 2 *
          ((r + 1 : ℝ) * partialDeriv μ (p k) x + partialDeriv μ χ x) +
        Real.sin (Real.arccos (q k x) / 2) ^ 2 *
          (-((r + 1 : ℝ) * partialDeriv μ (p k) x) + partialDeriv μ χ x) = _
      change Real.cos (Real.arccos (q k x) / 2) ^ 2 +
          Real.sin (Real.arccos (q k x) / 2) ^ 2 = 1 at hcs
      linear_combination (r + 1 : ℝ) * partialDeriv μ (p k) x * htrig +
        partialDeriv μ χ x * hcs
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : (r + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne]

/-- **4D Spacetime Specialization (`N = 4`, Section 1 L109 & Appendix A L594)**:
For any `C^3` electromagnetic four-potential `A : Fin 4 → (Fin 4 → ℝ) → ℝ` on an open
`W ⊆ ℝ^4` whose Faraday `2`-form `extDeriv (realPotForm A) x₀` is nondegenerate at `x₀ ∈ W`,
there exist an open neighborhood `U ⊆ W` of `x₀` and a differentiable normalized `4`-component
frame `V : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 1) ℂ` solving `(V x)ᴴ * V x = 1` and
`potOfFrame V μ x 0 0 = A μ x` on `U`. -/
theorem exists_local_four_frame_on_spacetime
    {W : Set (Fin 4 → ℝ)} {x₀ : Fin 4 → ℝ} (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ} (hA : ∀ μ, ContDiffOn ℝ 3 (A μ) W)
    (hnd : ∀ v, (∀ w, extDeriv (realPotForm A) x₀ ![v, w] = 0) → v = 0) :
    ∃ (U : Set (Fin 4 → ℝ)) (V : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 1) ℂ),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ W ∧
      (∀ x, (V x)ᴴ * V x = 1) ∧
      (∀ x ∈ U, DifferentiableAt ℝ V x) ∧
      (∀ x ∈ U, ∀ μ : Fin 4, potOfFrame V μ x 0 0 = ((A μ x : ℝ) : ℂ)) := by
  obtain ⟨U, V, hUo, hx₀U, hUW, hViso, hVd, hVpot⟩ :=
    exists_local_darboux_frame_of_nondegenerate 1 hW hx₀ (contDiffOn_realPotForm hA) hnd
  refine ⟨U, V, hUo, hx₀U, hUW, hViso, hVd, fun x hx μ ↦ ?_⟩
  rw [hVpot x hx μ, realPotForm_basis]

/-- **Closed / Pure-Gauge Case (`dA = 0`, `N = 2`)**:
If a `C^1` electromagnetic `1`-form `αForm` on an open `W ⊆ ℝ^d` satisfies `extDeriv αForm = 0`
on `W`, then on an open ball `U ⊆ W` around any `x₀ ∈ W` a `2`-component `emFrame` (`N = 2`)
already solves `(V x)ᴴ * V x = 1` and `potOfFrame V μ x 0 0 = αForm x ![e_μ]`. -/
theorem exists_local_two_frame_of_closed {d : ℕ}
    {W : Set (Fin d → ℝ)} {x₀ : Fin d → ℝ} (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    {αForm : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContDiffOn ℝ ((1 : ℕ∞) : ℕ∞ω) αForm W)
    (hclosed : ∀ y ∈ W, extDeriv αForm y = 0) :
    ∃ (U : Set (Fin d → ℝ)) (V : (Fin d → ℝ) → Matrix (Fin 2) (Fin 1) ℂ),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ W ∧
      (∀ x, (V x)ᴴ * V x = 1) ∧
      (∀ x ∈ U, DifferentiableAt ℝ V x) ∧
      (∀ x ∈ U, ∀ μ : Fin d,
        potOfFrame V μ x 0 0 = ((αForm x ![Pi.single μ 1] : ℝ) : ℂ)) := by
  obtain ⟨ε, hε_pos, hU_W⟩ := Metric.isOpen_iff.mp hW x₀ hx₀
  let U : Set (Fin d → ℝ) := Metric.ball x₀ ε
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := Metric.mem_ball_self hε_pos
  have hU_star : StarConvex ℝ x₀ U := (convex_ball x₀ ε).starConvex hx₀U
  obtain ⟨χ₀, hχ₀_cd1, -, hdχ₀⟩ :=
    hU_star.exists_contDiffOn_forall_extDeriv_eq hU_open le_rfl (hα.mono hU_W)
      (fun y hy ↦ hclosed y (hU_W hy))
  let eval0 : ((Fin d → ℝ) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ (Fin d → ℝ) ℝ ![]
  let χ : (Fin d → ℝ) → ℝ := fun y ↦ eval0 (χ₀ y)
  have hχ_diff : ∀ y ∈ U, DifferentiableAt ℝ χ y := fun y hy ↦
    eval0.differentiableAt.comp y
      ((hχ₀_cd1.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by simp))
  let V := emFrame χ χ (fun _ ↦ 0)
  refine ⟨U, V, hU_open, hx₀U, hU_W, fun x ↦ emFrame_iso χ χ (fun _ ↦ 0) x, ?_, ?_⟩
  · intro x hx
    exact emFrame_differentiableAt (hχ_diff x hx) (hχ_diff x hx) (differentiableAt_const 0)
  · intro x hx μ
    have hχ₀_diff : DifferentiableAt ℝ χ₀ x :=
      (hχ₀_cd1.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
    have hdχ_val : αForm x ![Pi.single μ 1] = partialDeriv μ χ x := by
      rw [← hdχ₀ x hx, TauCeti.extDeriv_apply_fin_one]
      have hfd : fderiv ℝ χ x = eval0.comp (fderiv ℝ χ₀ x) :=
        (eval0.hasFDerivAt.comp x hχ₀_diff.hasFDerivAt).fderiv
      rw [partialDeriv_def, hfd, ContinuousLinearMap.comp_apply]
      rfl
    rw [emFrame_potOfFrame (hχ_diff x hx) (hχ_diff x hx) (differentiableAt_const 0) μ,
      hdχ_val, Real.cos_zero, Real.sin_zero]
    push_cast; ring

end Papers.arxiv_2210_08222.UniversalConnection
