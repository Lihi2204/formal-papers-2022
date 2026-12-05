module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Reshma Sanjhira, "On the
   matrix function $_pR_q(A, B; z)$ and its fractional calculus properties", arXiv:2210.12354,
   https://arxiv.org/abs/2210.12354, DOI: https://doi.org/10.46298/cm.10205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12354.Convergence

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Contiguous Matrix Relations and Matrix Differential Formulas (Section 4)

This module formalizes every contiguous relation, differential identity, Case-1 repair, and
counterexample in Section 4 (`CiM-573-Dwivedi_Sanjhira.tex` L161–L284) of Dwivedi–Sanjhira
(`arXiv:2210.12354`):

1. **Contiguous relations (Eqs. (3.6)–(3.10), unnumbered L211, (4.8), (4.9))**:
   - Eq. (3.6): `pRqCoeff_shiftParam_add_one`, `pRqTerm_shiftParam_add_one`,
     `pRq_shiftParam_add_one`, `pRq_shiftParam_add_one_of_le`.
   - Eq. (3.7) (Case-1 erratum): `refuted_eq_3_7_ge_one` refuting the literal $n \ge 1$ lower
     summation index at $z = 0$, and sharp repaired formulas `theta_add_mul_pRq_eq_tsum`,
     `theta_add_mul_pRq_eq_tsum_of_le` starting at $n = 0$.
   - Eqs. (3.8), (3.9), (4.8): `theta_add_mul_pRq_eq_shift`, `theta_add_mul_pRq_zero_eq_shift`,
     `sub_mul_pRq_eq_contiguous` (and `_of_le` unconditional `p ≤ q + 1` corollaries).
   - Eqs. (3.10), L211, (4.9): `refuted_eq_3_10_without_denom_invertible` showing invertibility of
     $D_j - I$ is genuinely required, plus `pRqCoeff_shiftParam_sub_one_mul`,
     `theta_add_pRq_mul_sub_one_eq_shift`, `contiguous_mixed_eq`, `contiguous_mixed_zero_eq`.
2. **Theorem 4.1 (`\label{et1}`, Eqs. (4.10), (4.11), (4.12))**:
   - Eq. (4.10): `theorem_4_1_eq_4_10_of_summable`, `theorem_4_1_eq_4_10`.
   - Eq. (4.11): `refuted_eq_4_11_without_shifted_invertibility`,
     `theorem_4_1_eq_4_11_of_summable`, `theorem_4_1_eq_4_11`.
   - Eq. (4.12) (Case-1 erratum): `xSqDerivOp`, `refuted_eq_4_12` disproving the literal
     $z^{C_i - (r-1)I}$ prefactor at $r = 2, C_0 = 2I, z = 1$, and sharp repaired identities
     `theorem_4_1_eq_4_12_repaired_of_summable`, `theorem_4_1_eq_4_12_repaired` with $z^{C_i}$.
3. **Theorem 4.2**:
   - `theorem_4_2_of_summable`, `theorem_4_2` proved cleanly via
     `Matrix.invGamma_eq_mul_invGamma_add_one`.

## Main declarations

* `Papers.arxiv_2210_12354.pRq_shiftParam_add_one`,
  `Papers.arxiv_2210_12354.refuted_eq_3_7_ge_one`
* `Papers.arxiv_2210_12354.theta_add_mul_pRq_eq_tsum`,
  `Papers.arxiv_2210_12354.theta_add_mul_pRq_eq_shift`,
  `Papers.arxiv_2210_12354.sub_mul_pRq_eq_contiguous`,
  `Papers.arxiv_2210_12354.theta_add_pRq_mul_sub_one_eq_shift`,
  `Papers.arxiv_2210_12354.contiguous_mixed_eq`,
  `Papers.arxiv_2210_12354.contiguous_mixed_zero_eq`
* `Papers.arxiv_2210_12354.theorem_4_1_eq_4_10`, `Papers.arxiv_2210_12354.theorem_4_1_eq_4_11`,
  `Papers.arxiv_2210_12354.xSqDerivOp`, `Papers.arxiv_2210_12354.refuted_eq_4_12`,
  `Papers.arxiv_2210_12354.theorem_4_1_eq_4_12_repaired`
* `Papers.arxiv_2210_12354.theorem_4_2`

## Source correspondence

* `CiM-573-Dwivedi_Sanjhira.tex` (Section 4, Eqs. (3.6)–(3.10),
  (4.8)–(4.12), Theorem 4.1 `\label{et1}`, Theorem 4.2 `\label{3.23}`, L161–L284).

## Formalization Notes

Eq. (3.7) (`L195`) omits the $n = 0$ term and Eq. (4.12) (`L247`) has $z^{C_i - (r-1)I}$ instead
of $z^{C_i}$; Eqs. (3.10) and (4.11) require shifted denominator invertibility. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12354

open Complex Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Algebraic, Summability, and Smoothness Helpers -/

section ShiftHelpers

variable {ι : Type*}

private lemma shiftParam_zero {k : ℕ} (V : Fin k → Matrix ι ι ℂ) (i : Fin k) :
    shiftParam V i 0 = V := by
  rw [shiftParam_def, add_zero, Function.update_eq_self]

private lemma shiftParam_shiftParam {k : ℕ} (V : Fin k → Matrix ι ι ℂ) (i : Fin k)
    (δ₁ δ₂ : Matrix ι ι ℂ) :
    shiftParam (shiftParam V i δ₁) i δ₂ = shiftParam V i (δ₁ + δ₂) := by
  classical
  ext1 m
  by_cases hm : m = i
  · subst hm; simp [add_assoc]
  · simp [hm]

end ShiftHelpers

section MulTsumHelpers

variable {ι : Type*} [Fintype ι]

private lemma mul_tsum_of_summable (X : Matrix ι ι ℂ) {f : ℕ → Matrix ι ι ℂ}
    (hf : Summable f) : X * (∑' n : ℕ, f n) = ∑' n : ℕ, X * f n := by
  classical
  exact (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) X).map_tsum hf

private lemma tsum_mul_of_summable {f : ℕ → Matrix ι ι ℂ} (Y : Matrix ι ι ℂ)
    (hf : Summable f) : (∑' n : ℕ, f n) * Y = ∑' n : ℕ, f n * Y := by
  classical
  exact ((ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ)).flip Y).map_tsum hf

end MulTsumHelpers

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma commute_nonsing_inv_left {X Y : Matrix ι ι ℂ} (hX : IsUnit X.det)
    (hXY : Commute X Y) : Commute X⁻¹ Y := by
  rw [Commute, SemiconjBy]
  calc X⁻¹ * Y = X⁻¹ * Y * (X * X⁻¹) := by rw [Matrix.mul_nonsing_inv X hX, Matrix.mul_one]
    _ = X⁻¹ * (Y * X) * X⁻¹ := by simp only [Matrix.mul_assoc]
    _ = X⁻¹ * (X * Y) * X⁻¹ := by rw [hXY.eq]
    _ = (X⁻¹ * X) * Y * X⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Y * X⁻¹ := by rw [Matrix.nonsing_inv_mul X hX, Matrix.one_mul]

private lemma commute_nonsing_inv_right {X Y : Matrix ι ι ℂ} (hY : IsUnit Y.det)
    (hXY : Commute X Y) : Commute X Y⁻¹ :=
  (commute_nonsing_inv_left hY hXY.symm).symm

private lemma summable_norm_nsmul_pRqTerm_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Summable fun n : ℕ ↦ ‖(n : ℂ) • pRqTerm A B C D z n‖ := by
  rw [← summable_nat_add_iff 1]
  have hsh : Summable fun n : ℕ ↦ ‖(z ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + 1)‖ :=
    summable_norm_shift_pow_div_factorial (M := pRqCoeff A B C D)
      (fun w hw ↦ by simpa only [pRqTerm_def] using hsum w hw) 1 hz
  refine (hsh.mul_left ‖z‖).congr fun n ↦ ?_
  have hterm : ((n + 1 : ℕ) : ℂ) • pRqTerm A B C D z (n + 1) =
      z • ((z ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + 1)) := by
    rw [pRqTerm_def, smul_smul, smul_smul]
    refine congrArg (· • pRqCoeff A B C D (n + 1)) ?_
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    field_simp [hn1]
  simp only [hterm, norm_smul]

private lemma summable_nsmul_pRqTerm_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Summable fun n : ℕ ↦ (n : ℂ) • pRqTerm A B C D z n :=
  (summable_norm_nsmul_pRqTerm_of_summable hsum hz).of_norm

private lemma isDenomInvertible_add_natCast {q : ℕ} {D : Fin q → Matrix ι ι ℂ}
    (hD : IsDenomInvertible D) (r : ℕ) :
    IsDenomInvertible fun j : Fin q ↦ D j + (r : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [isDenomInvertible_iff]
  intro j k
  have heq : D j + (r : ℂ) • (1 : Matrix ι ι ℂ) + (k : ℂ) • (1 : Matrix ι ι ℂ) =
      D j + ((r + k : ℕ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [Nat.cast_add, add_smul, add_assoc]
  rw [heq]
  exact (isDenomInvertible_iff.mp hD) j (r + k)

private lemma isDenomInvertible_shiftParam_sub_one {q : ℕ} {D : Fin q → Matrix ι ι ℂ}
    (hD : IsDenomInvertible D) (j : Fin q) (hDj1 : IsUnit (D j - 1).det) :
    IsDenomInvertible (shiftParam D j (-1)) := by
  rw [isDenomInvertible_iff]
  intro k m
  by_cases hk : k = j
  · subst hk
    rw [shiftParam_self]
    cases m with
    | zero =>
      simpa only [Nat.cast_zero, zero_smul, add_zero, ← sub_eq_add_neg] using hDj1
    | succ m =>
      have heq : D k + (-1 : Matrix ι ι ℂ) + ((m + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ) =
          D k + (m : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
      rw [heq]
      exact (isDenomInvertible_iff.mp hD) k m
  · rw [shiftParam_of_ne D hk]
    exact (isDenomInvertible_iff.mp hD) k m

private lemma isUnit_det_shiftParam_sub_natCast_sub_one {q : ℕ} {D : Fin q → Matrix ι ι ℂ}
    {j : Fin q} {r : ℕ} (hDr : IsDenomInvertible (shiftParam D j (-(r : ℂ) • 1)))
    {k : ℕ} (hk : k < r) :
    IsUnit (shiftParam D j (-(k : ℂ) • 1) j - 1).det := by
  rw [shiftParam_self]
  have hshift : D j + (-(k : ℂ) • (1 : Matrix ι ι ℂ)) - 1 =
      shiftParam D j (-(r : ℂ) • 1) j + ((r - (k + 1) : ℕ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [shiftParam_self, Nat.cast_sub (by omega : k + 1 ≤ r), Nat.cast_add, Nat.cast_one]
    simp only [sub_smul, add_smul, one_smul, neg_smul]; abel
  rw [hshift]
  exact (isDenomInvertible_iff.mp hDr) j (r - (k + 1))

private lemma contDiffOn_cpow (M : Matrix ι ι ℂ) :
    ContDiffOn ℝ ⊤ (fun t : ℝ ↦ Matrix.cpow t M) (Set.Ioi 0) := by
  have hexpC : ContDiff ℂ ⊤ (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ (NormedSpace.exp_analytic x).contDiffAt
  have hexp : ContDiff ℝ ⊤ (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
    hexpC.restrict_scalars ℝ
  have hlog : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ (Real.log t : ℂ) • M) (Set.Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht)).smul contDiffOn_const
  exact (hexp.comp_contDiffOn hlog).congr fun t ht ↦ Matrix.cpow_of_pos ht M

private lemma contDiffOn_pRq_ofReal {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖) :
    ContDiffOn ℝ ⊤ (fun t : ℝ ↦ pRq A B C D (t : ℂ))
      {t : ℝ | (t : ℂ) ∈ Metric.ball (0 : ℂ) R} := by
  have hdiffC : ContDiffOn ℂ ⊤ (pRq A B C D) (Metric.ball (0 : ℂ) R) :=
    (differentiableOn_pRq_of_summable hsum).contDiffOn Metric.isOpen_ball
  exact (hdiffC.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn fun _ ht ↦ ht

private lemma iteratedDeriv_mul_const_of_contDiffOn {S : Set ℝ} (hS : IsOpen S)
    {g : ℝ → Matrix ι ι ℂ} (hg : ContDiffOn ℝ ⊤ g S) (M : Matrix ι ι ℂ) (n : ℕ)
    {x : ℝ} (hx : x ∈ S) :
    iteratedDeriv n (fun t : ℝ ↦ g t * M) x = iteratedDeriv n g x * M := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip M
  have hL : (fun t : ℝ ↦ g t * M) = L ∘ g := rfl
  have hgAt : ContDiffAt ℝ ⊤ g x := hg.contDiffAt (hS.mem_nhds hx)
  rw [hL, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hgAt le_top]
  rfl

end Helpers

/-! ### 2. Contiguous Shift Eq. (3.6) and Euler-Operator Eq. (3.7) (with Case-1 Repair) -/

section Eq36And37

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left multiplication of `pRqCoeff A B (shiftParam C i 1) D n` by `C i`, valid without
invertibility of `C i`. -/
theorem mul_pRqCoeff_shiftParam_add_one {p q : ℕ} (A B : Matrix ι ι ℂ)
    (C : Fin p → Matrix ι ι ℂ) (D : Fin q → Matrix ι ι ℂ) (i : Fin p)
    (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B) (n : ℕ) :
    C i * pRqCoeff A B (shiftParam C i 1) D n =
      (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) * pRqCoeff A B C D n := by
  let M : Fin p → Matrix ι ι ℂ := fun l ↦ Matrix.pochhammer (C l) n
  let M_D : Matrix ι ι ℂ := orderedMatProd fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹
  have hupd : (fun l : Fin p ↦ Matrix.pochhammer (shiftParam C i 1 l) n) =
      Function.update M i (Matrix.pochhammer (C i + 1) n) := by
    ext1 l; by_cases hl : l = i <;> simp [M, hl]
  have hC_invGam : Commute (C i) (Matrix.invGamma (n • A + B)) :=
    (Matrix.invGamma_comm ((hCA.smul_right n).add_right hCB).symm).symm
  have hC_pref : Commute (C i) (orderedPrefix M i) :=
    commute_orderedPrefix fun m hm ↦ (Matrix.pochhammer_comm (hCm m hm).symm n).symm
  have hCn_invGam : Commute (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) (Matrix.invGamma (n • A + B)) :=
    hC_invGam.add_left ((Commute.one_left _).smul_left _)
  have hCn_pref : Commute (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) (orderedPrefix M i) :=
    hC_pref.add_left ((Commute.one_left _).smul_left _)
  have hpoch : C i * Matrix.pochhammer (C i + 1) n =
      (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) * Matrix.pochhammer (C i) n := by
    rw [← Matrix.pochhammer_succ_left, Matrix.pochhammer_succ_right]
    exact (Matrix.pochhammer_comm
      ((Commute.refl (C i)).add_left ((Commute.one_left (C i)).smul_left _)).symm n).eq
  rw [pRqCoeff_def, pRqCoeff_def, hupd, orderedMatProd_update]
  calc C i * (Matrix.invGamma (n • A + B) *
          (orderedPrefix M i * Matrix.pochhammer (C i + 1) n * orderedSuffix M i) * M_D)
      = Matrix.invGamma (n • A + B) * (orderedPrefix M i *
          (C i * Matrix.pochhammer (C i + 1) n) * orderedSuffix M i) * M_D := by
        simp only [← Matrix.mul_assoc]
        rw [hC_invGam.eq, Matrix.mul_assoc (Matrix.invGamma _), hC_pref.eq]
        simp only [Matrix.mul_assoc]
    _ = Matrix.invGamma (n • A + B) *
          (orderedPrefix M i * ((C i + (n : ℂ) • 1) * M i) * orderedSuffix M i) * M_D := by
        rw [hpoch]
    _ = (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) *
          (Matrix.invGamma (n • A + B) * orderedMatProd M * M_D) := by
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (Matrix.invGamma _) (orderedPrefix M i), ← hCn_pref.eq,
          ← Matrix.mul_assoc (Matrix.invGamma _), ← hCn_invGam.eq,
          orderedMatProd_eq_prefix_mul_suffix M i]
        simp only [← Matrix.mul_assoc]

/-- Left multiplication of `pRqTerm A B (shiftParam C i 1) D z n` by `C i`. -/
theorem mul_pRqTerm_shiftParam_add_one {p q : ℕ} (A B : Matrix ι ι ℂ)
    (C : Fin p → Matrix ι ι ℂ) (D : Fin q → Matrix ι ι ℂ) (i : Fin p)
    (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B) (z : ℂ) (n : ℕ) :
    C i * pRqTerm A B (shiftParam C i 1) D z n =
      (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) * pRqTerm A B C D z n := by
  rw [pRqTerm_def, pRqTerm_def, Matrix.mul_smul, Matrix.mul_smul,
    mul_pRqCoeff_shiftParam_add_one A B C D i hCm hCA hCB n]

/-- **Eq. (3.6) coefficient identity**: for invertible `C i` commuting with `C m (m < i)`, `A`,
and `B`, `pRqCoeff A B (shiftParam C i 1) D n = (C i)⁻¹ * (C i + n • 1) * pRqCoeff A B C D n`.
-/
theorem pRqCoeff_shiftParam_add_one {p q : ℕ} (A B : Matrix ι ι ℂ)
    (C : Fin p → Matrix ι ι ℂ) (D : Fin q → Matrix ι ι ℂ) (i : Fin p)
    (hCi : IsUnit (C i).det) (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B) (n : ℕ) :
    pRqCoeff A B (shiftParam C i 1) D n =
      (C i)⁻¹ * (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) * pRqCoeff A B C D n := by
  have h1 : ((C i)⁻¹ * C i) * pRqCoeff A B (shiftParam C i 1) D n =
      pRqCoeff A B (shiftParam C i 1) D n := by
    rw [Matrix.nonsing_inv_mul (C i) hCi, Matrix.one_mul]
  rw [← h1, Matrix.mul_assoc, mul_pRqCoeff_shiftParam_add_one A B C D i hCm hCA hCB n,
    Matrix.mul_assoc]

/-- **Eq. (3.6) term identity**:
`pRqTerm A B (shiftParam C i 1) D z n = (C i)⁻¹ * (C i + n • 1) * pRqTerm A B C D z n`. -/
theorem pRqTerm_shiftParam_add_one {p q : ℕ} (A B : Matrix ι ι ℂ)
    (C : Fin p → Matrix ι ι ℂ) (D : Fin q → Matrix ι ι ℂ) (i : Fin p)
    (hCi : IsUnit (C i).det) (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B) (z : ℂ) (n : ℕ) :
    pRqTerm A B (shiftParam C i 1) D z n =
      (C i)⁻¹ * (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) * pRqTerm A B C D z n := by
  rw [pRqTerm_def, pRqTerm_def, Matrix.mul_smul,
    pRqCoeff_shiftParam_add_one A B C D i hCi hCm hCA hCB n]

/-- Absolute norm-summability is preserved under shifting `C i` to `C i + 1` when `C i` is
invertible and commutes with `C m (m < i)`, `A`, and `B`. -/
theorem summable_norm_pRqTerm_shiftParam_add_one {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {i : Fin p} (hCi : IsUnit (C i).det) (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Summable fun n : ℕ ↦ ‖pRqTerm A B (shiftParam C i 1) D z n‖ := by
  have hmaj : Summable fun n : ℕ ↦
      ‖(C i)⁻¹‖ * (‖C i‖ * ‖pRqTerm A B C D z n‖ + ‖(n : ℂ) • pRqTerm A B C D z n‖) :=
    (((hsum z hz).mul_left ‖C i‖).add
      (summable_norm_nsmul_pRqTerm_of_summable hsum hz)).mul_left ‖(C i)⁻¹‖
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [pRqTerm_shiftParam_add_one A B C D i hCi hCm hCA hCB z n, Matrix.mul_assoc,
    add_mul, Matrix.smul_mul, Matrix.one_mul]
  have hle1 : ‖C i * pRqTerm A B C D z n‖ ≤ ‖C i‖ * ‖pRqTerm A B C D z n‖ :=
    Matrix.l2_opNorm_mul _ _
  have hle2 : ‖C i * pRqTerm A B C D z n + (n : ℂ) • pRqTerm A B C D z n‖ ≤
      ‖C i‖ * ‖pRqTerm A B C D z n‖ + ‖(n : ℂ) • pRqTerm A B C D z n‖ :=
    (norm_add_le _ _).trans (add_le_add hle1 le_rfl)
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hle2 (norm_nonneg _))

/-- **Eq. (3.6)** (`CiM-573-Dwivedi_Sanjhira.tex` L191): series representation of
$R(C_i+)$ on any open convergence disk `Metric.ball 0 R` (together with `Summable` of the RHS). -/
theorem pRq_shiftParam_add_one {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {i : Fin p} (hCi : IsUnit (C i).det) (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Summable (fun n : ℕ ↦ (C i)⁻¹ * (C i + (n : ℂ) • 1) * pRqTerm A B C D z n) ∧
      pRq A B (shiftParam C i 1) D z =
        ∑' n : ℕ, (C i)⁻¹ * (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) * pRqTerm A B C D z n := by
  have hsh : Summable (pRqTerm A B (shiftParam C i 1) D z) :=
    (summable_norm_pRqTerm_shiftParam_add_one hsum hCi hCm hCA hCB hz).of_norm
  have hcongr : ∀ n : ℕ, pRqTerm A B (shiftParam C i 1) D z n =
      (C i)⁻¹ * (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) * pRqTerm A B C D z n :=
    pRqTerm_shiftParam_add_one A B C D i hCi hCm hCA hCB z
  exact ⟨hsh.congr hcongr, by rw [pRq_def]; exact tsum_congr hcongr⟩

/-- **Eq. (3.6)** for `p ≤ q + 1` under positive stability of `A` and `D j`. -/
theorem pRq_shiftParam_add_one_of_le {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable)
    (hpq : p ≤ q + 1) {i : Fin p} (hCi : IsUnit (C i).det)
    (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B) (z : ℂ) :
    Summable (fun n : ℕ ↦ (C i)⁻¹ * (C i + (n : ℂ) • 1) * pRqTerm A B C D z n) ∧
      pRq A B (shiftParam C i 1) D z =
        ∑' n : ℕ, (C i)⁻¹ * (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) * pRqTerm A B C D z n :=
  pRq_shiftParam_add_one (R := ‖z‖ + 1) (fun w _ ↦ summable_norm_pRqTerm_of_le hA hD hpq w)
    hCi hCm hCA hCB (by simp only [Metric.mem_ball, dist_zero_right]; linarith)

/-- **Case-1 Disproof of literal Eq. (3.7)** (`CiM-573-Dwivedi_Sanjhira.tex` L195):
the literal $n \ge 1$ summation on the RHS omits the $n = 0$ term $C_i \Gamma^{-1}(B)$ and fails
at $z = 0$ for `p = 1, q = 0, A = 1, B = 1, C = ![1]` (LHS equals `1` while literal RHS equals
`0`). -/
theorem refuted_eq_3_7_ge_one [Nonempty ι] :
    let A : Matrix ι ι ℂ := 1
    let B : Matrix ι ι ℂ := 1
    let C : Fin 1 → Matrix ι ι ℂ := ![1]
    let D : Fin 0 → Matrix ι ι ℂ := ![]
    (0 : ℂ) • deriv (pRq A B C D) 0 + C 0 * pRq A B C D 0 = (1 : Matrix ι ι ℂ) ∧
      (∑' n : ℕ, (C 0 + ((n + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ)) *
        pRqTerm A B C D 0 (n + 1)) = 0 ∧
      (0 : ℂ) • deriv (pRq A B C D) 0 + C 0 * pRq A B C D 0 ≠
        ∑' n : ℕ, (C 0 + ((n + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ)) *
          pRqTerm A B C D 0 (n + 1) := by
  intro A B C D
  have hlhs : (0 : ℂ) • deriv (pRq A B C D) 0 + C 0 * pRq A B C D 0 = (1 : Matrix ι ι ℂ) := by
    rw [zero_smul, zero_add, pRq_zero]
    simp [B, C]
  have hrhs : (∑' n : ℕ, (C 0 + ((n + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ)) *
      pRqTerm A B C D 0 (n + 1)) = 0 := by
    have hzero : ∀ n : ℕ, (C 0 + ((n + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ)) *
        pRqTerm A B C D 0 (n + 1) = 0 := fun n ↦ by
      rw [pRqTerm_zero_z_succ, Matrix.mul_zero]
    simp_rw [hzero, tsum_zero]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact one_ne_zero

/-- **Sharp repaired Eq. (3.7)**: starting the series at $n = 0$,
$z \frac{d}{dz} {}_pR_q(A, B; z) + C_i \, {}_pR_q(A, B; z) =
\sum_{n \ge 0} (C_i + n I) \, U_n(z)$ on any open convergence disk `Metric.ball 0 R`. -/
theorem theta_add_mul_pRq_eq_tsum {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    (i : Fin p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Summable (fun n : ℕ ↦ (C i + (n : ℂ) • 1) * pRqTerm A B C D z n) ∧
      z • deriv (pRq A B C D) z + C i * pRq A B C D z =
        ∑' n : ℕ, (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) * pRqTerm A B C D z n := by
  have h1 : Summable (pRqTerm A B C D z) := (hsum z hz).of_norm
  have h2 : Summable fun n : ℕ ↦ (n : ℂ) • pRqTerm A B C D z n :=
    summable_nsmul_pRqTerm_of_summable hsum hz
  have hC1 : Summable fun n : ℕ ↦ C i * pRqTerm A B C D z n :=
    ((ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) (C i)).summable h1)
  have hsum_add : Summable fun n : ℕ ↦ (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) *
      pRqTerm A B C D z n := by
    refine (hC1.add h2).congr fun n ↦ ?_
    rw [add_mul, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨hsum_add, ?_⟩
  rw [theta_pRq_of_summable hsum hz, pRq_def, mul_tsum_of_summable (C i) h1, add_comm,
    ← hC1.tsum_add h2]
  refine tsum_congr fun n ↦ ?_
  rw [add_mul, Matrix.smul_mul, Matrix.one_mul]

/-- **Sharp repaired Eq. (3.7)** for `p ≤ q + 1`. -/
theorem theta_add_mul_pRq_eq_tsum_of_le {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (hD : ∀ j, (D j).IsPositiveStable) (hpq : p ≤ q + 1) (i : Fin p) (z : ℂ) :
    Summable (fun n : ℕ ↦ (C i + (n : ℂ) • 1) * pRqTerm A B C D z n) ∧
      z • deriv (pRq A B C D) z + C i * pRq A B C D z =
        ∑' n : ℕ, (C i + (n : ℂ) • (1 : Matrix ι ι ℂ)) * pRqTerm A B C D z n :=
  theta_add_mul_pRq_eq_tsum (R := ‖z‖ + 1) (fun w _ ↦ summable_norm_pRqTerm_of_le hA hD hpq w)
    i (by simp only [Metric.mem_ball, dist_zero_right]; linarith)

end Eq36And37

/-! ### 3. Contiguous Relations: Eqs. (3.8), (3.9), (4.8), (3.10), L211, and (4.9) -/

section ContiguousRelations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma theta_add_mul_pRq_eq_shift_of_summable_shift {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {i : Fin p} (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R)
    (hsum_sh : Summable (pRqTerm A B (shiftParam C i 1) D z)) :
    z • deriv (pRq A B C D) z + C i * pRq A B C D z =
      C i * pRq A B (shiftParam C i 1) D z := by
  rw [(theta_add_mul_pRq_eq_tsum hsum i hz).2, pRq_def, mul_tsum_of_summable (C i) hsum_sh]
  refine tsum_congr fun n ↦ ?_
  exact (mul_pRqTerm_shiftParam_add_one A B C D i hCm hCA hCB z n).symm

/-- **Eq. (3.8)** (`CiM-573-Dwivedi_Sanjhira.tex` L199):
$(\theta + C_i) R = C_i \, R(C_i+)$ on any open convergence disk `Metric.ball 0 R` when `C i` is
invertible and commutes with `C m (m < i)`, `A`, and `B`. -/
theorem theta_add_mul_pRq_eq_shift {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {i : Fin p} (hCi : IsUnit (C i).det) (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    z • deriv (pRq A B C D) z + C i * pRq A B C D z =
      C i * pRq A B (shiftParam C i 1) D z :=
  theta_add_mul_pRq_eq_shift_of_summable_shift hsum hCm hCA hCB hz
    (summable_norm_pRqTerm_shiftParam_add_one hsum hCi hCm hCA hCB hz).of_norm

/-- **Eq. (3.8)** for `p ≤ q + 1` (unconditional without requiring invertibility of `C i`). -/
theorem theta_add_mul_pRq_eq_shift_of_le {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (hD : ∀ j, (D j).IsPositiveStable) (hpq : p ≤ q + 1) {i : Fin p}
    (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B) (z : ℂ) :
    z • deriv (pRq A B C D) z + C i * pRq A B C D z =
      C i * pRq A B (shiftParam C i 1) D z :=
  theta_add_mul_pRq_eq_shift_of_summable_shift (R := ‖z‖ + 1)
    (fun w _ ↦ summable_norm_pRqTerm_of_le hA hD hpq w) hCm hCA hCB
    (by simp only [Metric.mem_ball, dist_zero_right]; linarith)
    (summable_pRqTerm_of_le hA hD hpq z)

/-- **Eq. (3.9)** (`CiM-573-Dwivedi_Sanjhira.tex` L203): specialization of Eq. (3.8) to `i = 0`
(no `hCm` hypothesis needed). -/
theorem theta_add_mul_pRq_zero_eq_shift {p q : ℕ} [NeZero p] {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    (hC0 : IsUnit (C 0).det) (hC0A : Commute (C 0) A) (hC0B : Commute (C 0) B)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    z • deriv (pRq A B C D) z + C 0 * pRq A B C D z =
      C 0 * pRq A B (shiftParam C 0 1) D z :=
  theta_add_mul_pRq_eq_shift hsum hC0 (fun _ hm ↦ absurd hm (Fin.not_lt_zero _)) hC0A hC0B hz

/-- **Eq. (3.9)** for `p ≤ q + 1`. -/
theorem theta_add_mul_pRq_zero_eq_shift_of_le {p q : ℕ} [NeZero p] {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (hD : ∀ j, (D j).IsPositiveStable) (hpq : p ≤ q + 1)
    (hC0A : Commute (C 0) A) (hC0B : Commute (C 0) B) (z : ℂ) :
    z • deriv (pRq A B C D) z + C 0 * pRq A B C D z =
      C 0 * pRq A B (shiftParam C 0 1) D z :=
  theta_add_mul_pRq_eq_shift_of_le hA hD hpq (fun _ hm ↦ absurd hm (Fin.not_lt_zero _))
    hC0A hC0B z

/-- **Eq. (4.8)** (`CiM-573-Dwivedi_Sanjhira.tex` L215):
$(C_1 - C_i) R = C_1 R(C_1+) - C_i R(C_i+)$ on any open convergence disk `Metric.ball 0 R`. -/
theorem sub_mul_pRq_eq_contiguous {p q : ℕ} [NeZero p] {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    (hC0 : IsUnit (C 0).det) (hC0A : Commute (C 0) A) (hC0B : Commute (C 0) B)
    {i : Fin p} (hCi : IsUnit (C i).det) (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    (C 0 - C i) * pRq A B C D z =
      C 0 * pRq A B (shiftParam C 0 1) D z - C i * pRq A B (shiftParam C i 1) D z := by
  have h0 := theta_add_mul_pRq_zero_eq_shift hsum hC0 hC0A hC0B hz
  have hi := theta_add_mul_pRq_eq_shift hsum hCi hCm hCA hCB hz
  rw [← h0, ← hi, sub_mul]; abel

/-- **Eq. (4.8)** for `p ≤ q + 1`. -/
theorem sub_mul_pRq_eq_contiguous_of_le {p q : ℕ} [NeZero p] {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (hD : ∀ j, (D j).IsPositiveStable) (hpq : p ≤ q + 1)
    (hC0A : Commute (C 0) A) (hC0B : Commute (C 0) B)
    {i : Fin p} (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B) (z : ℂ) :
    (C 0 - C i) * pRq A B C D z =
      C 0 * pRq A B (shiftParam C 0 1) D z - C i * pRq A B (shiftParam C i 1) D z := by
  have h0 := theta_add_mul_pRq_zero_eq_shift_of_le hA hD hpq hC0A hC0B z
  have hi := theta_add_mul_pRq_eq_shift_of_le hA hD hpq hCm hCA hCB z
  rw [← h0, ← hi, sub_mul]; abel

/-- **Sharpness counterexample for Eq. (3.10)**: without invertibility of $D_j - I$, Eq. (3.10)
fails at `p = 0, q = 1, A = 1, B = 1, D = ![1], z = 1`, where `LHS = deriv (pRq 1 1 ![] ![1]) 1 ≠ 0`
while `RHS = 0`. -/
theorem refuted_eq_3_10_without_denom_invertible [Nonempty ι] :
    let A : Matrix ι ι ℂ := 1
    let B : Matrix ι ι ℂ := 1
    let C : Fin 0 → Matrix ι ι ℂ := ![]
    let D : Fin 1 → Matrix ι ι ℂ := ![1]
    (1 : ℂ) • deriv (pRq A B C D) 1 + pRq A B C D 1 * (D 0 - 1) ≠
      pRq A B C (shiftParam D 0 (-1)) 1 * (D 0 - 1) := by
  intro A B C D
  have hD0 : D 0 - 1 = 0 := sub_self (1 : Matrix ι ι ℂ)
  rw [hD0, Matrix.mul_zero, Matrix.mul_zero, add_zero, one_smul]
  have h1pos : (1 : Matrix ι ι ℂ).IsPositiveStable := by
    rw [← Matrix.diagonal_one, Matrix.isPositiveStable_diagonal_iff]; intro _; norm_num
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 2, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖ :=
    fun w _ ↦ summable_norm_pRqTerm_of_le h1pos (fun j ↦ by fin_cases j; exact h1pos) (by omega) w
  have hd := hasDerivAt_pRq_of_summable hsum (z := (1 : ℂ))
    (by simp only [Metric.mem_ball, dist_zero_right]; norm_num)
  rw [hd.deriv]
  have hterm : ∀ n : ℕ, ((1 : ℂ) ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + 1) =
      (((n.factorial : ℂ) * ((n + 1).factorial : ℂ) ^ 2)⁻¹) • (1 : Matrix ι ι ℂ) := fun n ↦ by
    rw [pRqCoeff_def, one_pow, one_div]
    have hAB : (n + 1) • (1 : Matrix ι ι ℂ) + 1 =
        (((n + 1 : ℕ) : ℂ) + 1) • (1 : Matrix ι ι ℂ) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, ← one_smul ℂ (1 : Matrix ι ι ℂ), smul_smul, mul_one,
        ← add_smul, one_smul]
    have hgam : Matrix.invGamma ((n + 1) • (1 : Matrix ι ι ℂ) + 1) =
        (((n + 1).factorial : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := by
      rw [hAB, Matrix.invGamma_scalar, Complex.Gamma_nat_eq_factorial]
    have hD1 : (orderedMatProd fun j : Fin 1 ↦ (Matrix.pochhammer (D j) (n + 1))⁻¹) =
        (((n + 1).factorial : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := by
      rw [orderedMatProd_one]
      have hpoch : Matrix.pochhammer (D 0) (n + 1) = (((n + 1).factorial : ℂ) • 1) := by
        rw [show D 0 = (1 : ℂ) • (1 : Matrix ι ι ℂ) from (one_smul ℂ 1).symm,
          Matrix.pochhammer_scalar]; simp
      rw [hpoch]
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, Matrix.mul_one,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
    rw [hgam, orderedMatProd_zero, Matrix.mul_one, hD1, smul_mul_smul_comm, Matrix.mul_one,
      smul_smul]
    congr 1
    have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1_ne : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hn_ne, hn1_ne]
  have hsh : Summable fun n : ℕ ↦ ((1 : ℂ) ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + 1) :=
    (summable_norm_shift_pow_div_factorial (M := pRqCoeff A B C D)
      (fun w hw ↦ by simpa only [pRqTerm_def] using hsum w hw) 1
      (by simp only [Metric.mem_ball, dist_zero_right]; norm_num)).of_norm
  let i₀ : ι := Classical.arbitrary ι
  let evalRe : Matrix ι ι ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    { toLinearMap := (Matrix.entryLinearMap ℂ ℂ i₀ i₀).restrictScalars ℝ
      cont := continuous_apply_apply i₀ i₀ }
  have heval_term : ∀ n : ℕ,
      evalRe (((1 : ℂ) ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + 1)) =
        ((n.factorial : ℝ) * ((n + 1).factorial : ℝ) ^ 2)⁻¹ := fun n ↦ by
    rw [hterm n]
    have hcast : (((n.factorial : ℂ) * ((n + 1).factorial : ℂ) ^ 2)⁻¹) =
        ((((n.factorial : ℝ) * ((n + 1).factorial : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    change (((((n.factorial : ℝ) * ((n + 1).factorial : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) •
      (1 : Matrix ι ι ℂ) i₀ i₀).re = _
    simp only [Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hreal_sum : Summable fun n : ℕ ↦ ((n.factorial : ℝ) * ((n + 1).factorial : ℝ) ^ 2)⁻¹ :=
    (evalRe.summable hsh).congr heval_term
  have hge1 : (1 : ℝ) ≤ evalRe (∑' n : ℕ,
      ((1 : ℂ) ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + 1)) := by
    rw [evalRe.map_tsum hsh, tsum_congr heval_term]
    simpa using hreal_sum.le_tsum 0 (fun _ _ ↦ by positivity)
  intro hzero
  rw [hzero, map_zero] at hge1
  linarith

/-- **Eq. (3.10) coefficient identity**: for `hD : IsDenomInvertible D`,
`hDj1 : IsUnit (D j - 1).det`, and `hDk : ∀ k : Fin q, j < k → Commute (D j) (D k)`,
`pRqCoeff A B C (shiftParam D j (-1)) n * (D j - 1) = pRqCoeff A B C D n * (D j + (n - 1) • 1)`.
-/
theorem pRqCoeff_shiftParam_sub_one_mul {p q : ℕ} (A B : Matrix ι ι ℂ)
    (C : Fin p → Matrix ι ι ℂ) (D : Fin q → Matrix ι ι ℂ) (j : Fin q)
    (hD : IsDenomInvertible D) (hDj1 : IsUnit (D j - 1).det)
    (hDk : ∀ k : Fin q, j < k → Commute (D j) (D k)) (n : ℕ) :
    pRqCoeff A B C (shiftParam D j (-1)) n * (D j - 1) =
      pRqCoeff A B C D n * (D j + ((n : ℂ) - 1) • (1 : Matrix ι ι ℂ)) := by
  let M : Fin q → Matrix ι ι ℂ := fun k ↦ (Matrix.pochhammer (D k) n)⁻¹
  have hupd : (fun k : Fin q ↦ (Matrix.pochhammer (shiftParam D j (-1) k) n)⁻¹) =
      Function.update M j (Matrix.pochhammer (D j - 1) n)⁻¹ := by
    ext1 k; by_cases hk : k = j <;> simp [M, hk, sub_eq_add_neg]
  have hD_unit : IsUnit (Matrix.pochhammer (D j) n).det := hD.pochhammer_isUnit_det j n
  have hDm1_unit : IsUnit (Matrix.pochhammer (D j - 1) n).det := by
    simpa only [shiftParam_self, ← sub_eq_add_neg] using
      (isDenomInvertible_shiftParam_sub_one hD j hDj1).pochhammer_isUnit_det j n
  have hcomm_poch : Commute (Matrix.pochhammer (D j) n) (D j + ((n : ℂ) - 1) • 1) :=
    Matrix.pochhammer_comm
      ((Commute.refl (D j)).add_right ((Commute.one_right (D j)).smul_right _)) n
  have hpoch_inv : (Matrix.pochhammer (D j - 1) n)⁻¹ * (D j - 1) =
      (Matrix.pochhammer (D j) n)⁻¹ * (D j + ((n : ℂ) - 1) • (1 : Matrix ι ι ℂ)) := by
    have hmul : (D j - 1) * Matrix.pochhammer (D j) n =
        Matrix.pochhammer (D j - 1) n * (D j + ((n : ℂ) - 1) • (1 : Matrix ι ι ℂ)) := by
      have hsucc := Matrix.pochhammer_succ_left (D j - 1) n
      rw [sub_add_cancel] at hsucc
      rw [← hsucc, Matrix.pochhammer_succ_right]; congr 1; rw [sub_smul, one_smul]; abel
    have h1 : ((Matrix.pochhammer (D j - 1) n)⁻¹ * (D j - 1)) *
        (Matrix.pochhammer (D j) n * (Matrix.pochhammer (D j) n)⁻¹) =
        (Matrix.pochhammer (D j - 1) n)⁻¹ * (D j - 1) := by
      rw [Matrix.mul_nonsing_inv _ hD_unit, Matrix.mul_one]
    rw [← h1, ← Matrix.mul_assoc, Matrix.mul_assoc (Matrix.pochhammer (D j - 1) n)⁻¹, hmul,
      ← Matrix.mul_assoc (Matrix.pochhammer (D j - 1) n)⁻¹,
      Matrix.nonsing_inv_mul _ hDm1_unit, Matrix.one_mul,
      (commute_nonsing_inv_left hD_unit hcomm_poch).symm.eq]
  have hcomm_suf1 : Commute (D j - 1) (orderedSuffix M j) :=
    commute_orderedSuffix fun k hk ↦ commute_nonsing_inv_right (hD.pochhammer_isUnit_det k n)
      (Matrix.pochhammer_comm ((hDk k hk).sub_left (Commute.one_left (D k))).symm n).symm
  have hcomm_suf2 : Commute (D j + ((n : ℂ) - 1) • (1 : Matrix ι ι ℂ)) (orderedSuffix M j) :=
    commute_orderedSuffix fun k hk ↦ commute_nonsing_inv_right (hD.pochhammer_isUnit_det k n)
      (Matrix.pochhammer_comm
        (((hDk k hk).add_left ((Commute.one_left (D k)).smul_left _))).symm n).symm
  let L : Matrix ι ι ℂ :=
    Matrix.invGamma (n • A + B) * orderedMatProd fun i : Fin p ↦ Matrix.pochhammer (C i) n
  rw [pRqCoeff_def, pRqCoeff_def, hupd, orderedMatProd_update]
  calc L * (orderedPrefix M j * (Matrix.pochhammer (D j - 1) n)⁻¹ * orderedSuffix M j) * (D j - 1)
      = L * (orderedPrefix M j * ((Matrix.pochhammer (D j - 1) n)⁻¹ * (D j - 1)) *
          orderedSuffix M j) := by
        simp only [Matrix.mul_assoc]; rw [← hcomm_suf1.eq]
    _ = L * (orderedPrefix M j * (M j * (D j + ((n : ℂ) - 1) • 1)) * orderedSuffix M j) := by
        rw [hpoch_inv]
    _ = L * (orderedPrefix M j * M j * orderedSuffix M j) *
          (D j + ((n : ℂ) - 1) • (1 : Matrix ι ι ℂ)) := by
        simp only [Matrix.mul_assoc]; rw [hcomm_suf2.eq]
    _ = L * orderedMatProd M * (D j + ((n : ℂ) - 1) • (1 : Matrix ι ι ℂ)) := by
        rw [← orderedMatProd_eq_prefix_mul_suffix M j]

/-- **Eq. (3.10) term identity**:
`pRqTerm A B C (shiftParam D j (-1)) z n * (D j - 1) = pRqTerm A B C D z n * (D j + (n - 1) • 1)`.
-/
theorem pRqTerm_shiftParam_sub_one_mul {p q : ℕ} (A B : Matrix ι ι ℂ)
    (C : Fin p → Matrix ι ι ℂ) (D : Fin q → Matrix ι ι ℂ) (j : Fin q)
    (hD : IsDenomInvertible D) (hDj1 : IsUnit (D j - 1).det)
    (hDk : ∀ k : Fin q, j < k → Commute (D j) (D k)) (z : ℂ) (n : ℕ) :
    pRqTerm A B C (shiftParam D j (-1)) z n * (D j - 1) =
      pRqTerm A B C D z n * (D j + ((n : ℂ) - 1) • (1 : Matrix ι ι ℂ)) := by
  rw [pRqTerm_def, pRqTerm_def, Matrix.smul_mul, Matrix.smul_mul,
    pRqCoeff_shiftParam_sub_one_mul A B C D j hD hDj1 hDk n]

/-- Absolute norm-summability is preserved under shifting `D j` to `D j - 1` when
`IsDenomInvertible D`, `IsUnit (D j - 1).det`, and `D j` commutes with `D k` for `j < k`. -/
theorem summable_norm_pRqTerm_shiftParam_sub_one {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {j : Fin q} (hD : IsDenomInvertible D) (hDj1 : IsUnit (D j - 1).det)
    (hDk : ∀ k : Fin q, j < k → Commute (D j) (D k))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Summable fun n : ℕ ↦ ‖pRqTerm A B C (shiftParam D j (-1)) z n‖ := by
  have hmaj : Summable fun n : ℕ ↦
      (‖pRqTerm A B C D z n‖ * ‖D j - 1‖ + ‖(n : ℂ) • pRqTerm A B C D z n‖) * ‖(D j - 1)⁻¹‖ :=
    (((hsum z hz).mul_right ‖D j - 1‖).add
      (summable_norm_nsmul_pRqTerm_of_summable hsum hz)).mul_right ‖(D j - 1)⁻¹‖
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have heq : pRqTerm A B C (shiftParam D j (-1)) z n =
      (pRqTerm A B C D z n * (D j - 1) + (n : ℂ) • pRqTerm A B C D z n) * (D j - 1)⁻¹ := by
    have h1 : pRqTerm A B C (shiftParam D j (-1)) z n * ((D j - 1) * (D j - 1)⁻¹) =
        pRqTerm A B C (shiftParam D j (-1)) z n := by
      rw [Matrix.mul_nonsing_inv _ hDj1, Matrix.mul_one]
    rw [← h1, ← Matrix.mul_assoc, pRqTerm_shiftParam_sub_one_mul A B C D j hD hDj1 hDk z n]
    congr 1
    have hsp : D j + ((n : ℂ) - 1) • (1 : Matrix ι ι ℂ) =
        (D j - 1) + (n : ℂ) • (1 : Matrix ι ι ℂ) := by rw [sub_smul, one_smul]; abel
    rw [hsp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [heq]
  have hle1 : ‖pRqTerm A B C D z n * (D j - 1)‖ ≤ ‖pRqTerm A B C D z n‖ * ‖D j - 1‖ :=
    Matrix.l2_opNorm_mul _ _
  have hle2 : ‖pRqTerm A B C D z n * (D j - 1) + (n : ℂ) • pRqTerm A B C D z n‖ ≤
      ‖pRqTerm A B C D z n‖ * ‖D j - 1‖ + ‖(n : ℂ) • pRqTerm A B C D z n‖ :=
    (norm_add_le _ _).trans (add_le_add hle1 le_rfl)
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hle2 (norm_nonneg _))

/-- **Eq. (3.10)** (`CiM-573-Dwivedi_Sanjhira.tex` L207):
$\theta R + R (D_j - I) = R(D_j -) (D_j - I)$ on any open convergence disk `Metric.ball 0 R`. -/
theorem theta_add_pRq_mul_sub_one_eq_shift {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {j : Fin q} (hD : IsDenomInvertible D) (hDj1 : IsUnit (D j - 1).det)
    (hDk : ∀ k : Fin q, j < k → Commute (D j) (D k))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    z • deriv (pRq A B C D) z + pRq A B C D z * (D j - 1) =
      pRq A B C (shiftParam D j (-1)) z * (D j - 1) := by
  have h1 : Summable (pRqTerm A B C D z) := (hsum z hz).of_norm
  have h2 : Summable fun n : ℕ ↦ (n : ℂ) • pRqTerm A B C D z n :=
    summable_nsmul_pRqTerm_of_summable hsum hz
  have h1R : Summable fun n : ℕ ↦ pRqTerm A B C D z n * (D j - 1) :=
    ((ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ)).flip (D j - 1)).summable h1
  have hsh : Summable (pRqTerm A B C (shiftParam D j (-1)) z) :=
    (summable_norm_pRqTerm_shiftParam_sub_one hsum hD hDj1 hDk hz).of_norm
  rw [theta_pRq_of_summable hsum hz, pRq_def, pRq_def, tsum_mul_of_summable (D j - 1) h1,
    tsum_mul_of_summable (D j - 1) hsh, add_comm, ← h1R.tsum_add h2]
  refine tsum_congr fun n ↦ ?_
  rw [pRqTerm_shiftParam_sub_one_mul A B C D j hD hDj1 hDk z n]
  have hsp : D j + ((n : ℂ) - 1) • (1 : Matrix ι ι ℂ) =
      (D j - 1) + (n : ℂ) • (1 : Matrix ι ι ℂ) := by rw [sub_smul, one_smul]; abel
  rw [hsp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]

/-- **Eq. (3.10)** for `p ≤ q + 1`. -/
theorem theta_add_pRq_mul_sub_one_eq_shift_of_le {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (hD : ∀ k, (D k).IsPositiveStable) (hpq : p ≤ q + 1) {j : Fin q}
    (hDj1 : IsUnit (D j - 1).det) (hDk : ∀ k : Fin q, j < k → Commute (D j) (D k)) (z : ℂ) :
    z • deriv (pRq A B C D) z + pRq A B C D z * (D j - 1) =
      pRq A B C (shiftParam D j (-1)) z * (D j - 1) :=
  theta_add_pRq_mul_sub_one_eq_shift (R := ‖z‖ + 1)
    (fun w _ ↦ summable_norm_pRqTerm_of_le hA hD hpq w)
    (IsDenomInvertible.of_isPositiveStable hD) hDj1 hDk
    (by simp only [Metric.mem_ball, dist_zero_right]; linarith)

/-- **Unnumbered bilateral contiguous relation** (`CiM-573-Dwivedi_Sanjhira.tex` L211):
$C_i R - R (D_j - I) = C_i R(C_i+) - R(D_j -) (D_j - I)$ on any open convergence disk
`Metric.ball 0 R`. -/
theorem contiguous_mixed_eq {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {i : Fin p} (hCi : IsUnit (C i).det) (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B)
    {j : Fin q} (hD : IsDenomInvertible D) (hDj1 : IsUnit (D j - 1).det)
    (hDk : ∀ k : Fin q, j < k → Commute (D j) (D k))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    C i * pRq A B C D z - pRq A B C D z * (D j - 1) =
      C i * pRq A B (shiftParam C i 1) D z - pRq A B C (shiftParam D j (-1)) z * (D j - 1) := by
  have hi := theta_add_mul_pRq_eq_shift hsum hCi hCm hCA hCB hz
  have hj := theta_add_pRq_mul_sub_one_eq_shift hsum hD hDj1 hDk hz
  rw [← hi, ← hj]; abel

/-- **Unnumbered bilateral contiguous relation** (`L211`) for `p ≤ q + 1`. -/
theorem contiguous_mixed_eq_of_le {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable) (hD : ∀ k, (D k).IsPositiveStable)
    (hpq : p ≤ q + 1) {i : Fin p} (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B)
    {j : Fin q} (hDj1 : IsUnit (D j - 1).det) (hDk : ∀ k : Fin q, j < k → Commute (D j) (D k))
    (z : ℂ) :
    C i * pRq A B C D z - pRq A B C D z * (D j - 1) =
      C i * pRq A B (shiftParam C i 1) D z - pRq A B C (shiftParam D j (-1)) z * (D j - 1) := by
  have hi := theta_add_mul_pRq_eq_shift_of_le hA hD hpq hCm hCA hCB z
  have hj := theta_add_pRq_mul_sub_one_eq_shift_of_le (B := B) (C := C) hA hD hpq hDj1 hDk z
  rw [← hi, ← hj]; abel

/-- **Eq. (4.9)** (`CiM-573-Dwivedi_Sanjhira.tex` L219): specialization of `contiguous_mixed_eq` to
`i = 0` (`C_1`). -/
theorem contiguous_mixed_zero_eq {p q : ℕ} [NeZero p] {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    (hC0 : IsUnit (C 0).det) (hC0A : Commute (C 0) A) (hC0B : Commute (C 0) B)
    {j : Fin q} (hD : IsDenomInvertible D) (hDj1 : IsUnit (D j - 1).det)
    (hDk : ∀ k : Fin q, j < k → Commute (D j) (D k))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    C 0 * pRq A B C D z - pRq A B C D z * (D j - 1) =
      C 0 * pRq A B (shiftParam C 0 1) D z - pRq A B C (shiftParam D j (-1)) z * (D j - 1) :=
  contiguous_mixed_eq hsum hC0 (fun _ hm ↦ absurd hm (Fin.not_lt_zero _)) hC0A hC0B hD hDj1 hDk hz

/-- **Eq. (4.9)** for `p ≤ q + 1`. -/
theorem contiguous_mixed_zero_eq_of_le {p q : ℕ} [NeZero p] {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (hD : ∀ k, (D k).IsPositiveStable) (hpq : p ≤ q + 1)
    (hC0A : Commute (C 0) A) (hC0B : Commute (C 0) B)
    {j : Fin q} (hDj1 : IsUnit (D j - 1).det) (hDk : ∀ k : Fin q, j < k → Commute (D j) (D k))
    (z : ℂ) :
    C 0 * pRq A B C D z - pRq A B C D z * (D j - 1) =
      C 0 * pRq A B (shiftParam C 0 1) D z - pRq A B C (shiftParam D j (-1)) z * (D j - 1) :=
  contiguous_mixed_eq_of_le hA hD hpq (fun _ hm ↦ absurd hm (Fin.not_lt_zero _)) hC0A hC0B
    hDj1 hDk z

end ContiguousRelations

/-! ### 4. Theorem 4.1: Matrix Differential Formulas (Eqs. (4.10)–(4.12)) -/

section XSqDerivOp

variable {ι : Type*}

/-- Iterated operator $(x^2 \frac{d}{dx})^r$ appearing in Theorem 4.1, Eq. (4.12). -/
def xSqDerivOp (r : ℕ) (f : ℝ → Matrix ι ι ℂ) : ℝ → Matrix ι ι ℂ :=
  (fun g (t : ℝ) ↦ ((t : ℂ) ^ 2) • deriv g t)^[r] f

/-- Definitional unfolding of `xSqDerivOp`. -/
theorem xSqDerivOp_def (r : ℕ) (f : ℝ → Matrix ι ι ℂ) :
    xSqDerivOp r f = (fun g (t : ℝ) ↦ ((t : ℂ) ^ 2) • deriv g t)^[r] f := by
  rw [xSqDerivOp]

/-- Base case `r = 0` for `xSqDerivOp`. -/
@[simp]
theorem xSqDerivOp_zero (f : ℝ → Matrix ι ι ℂ) (x : ℝ) :
    xSqDerivOp 0 f x = f x := by
  rw [xSqDerivOp_def, Function.iterate_zero, id_eq]

/-- Inductive step `r + 1` for `xSqDerivOp`. -/
theorem xSqDerivOp_succ (r : ℕ) (f : ℝ → Matrix ι ι ℂ) (x : ℝ) :
    xSqDerivOp (r + 1) f x = ((x : ℂ) ^ 2) • deriv (xSqDerivOp r f) x := by
  rw [xSqDerivOp_def, Function.iterate_succ_apply', ← xSqDerivOp_def]

end XSqDerivOp

section Theorem41

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pRqCoeff_add_eq_mul {p q : ℕ} (A B : Matrix ι ι ℂ)
    (C : Fin p → Matrix ι ι ℂ) (D : Fin q → Matrix ι ι ℂ)
    (hD : IsDenomInvertible D) (hCC : ∀ l m : Fin p, Commute (C l) (C m))
    (hCA : ∀ l : Fin p, Commute (C l) A) (hCB : ∀ l : Fin p, Commute (C l) B)
    (hDD : ∀ i j : Fin q, Commute (D i) (D j)) (n r : ℕ) :
    pRqCoeff A B C D (n + r) =
      orderedMatProd (fun l : Fin p ↦ Matrix.pochhammer (C l) r) *
        pRqCoeff A (r • A + B) (fun l : Fin p ↦ C l + (r : ℂ) • 1)
          (fun j : Fin q ↦ D j + (r : ℂ) • 1) n *
        orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) r)⁻¹) := by
  let M_L : Matrix ι ι ℂ := orderedMatProd fun l : Fin p ↦ Matrix.pochhammer (C l) r
  let M_R : Matrix ι ι ℂ := orderedMatProd fun j : Fin q ↦ (Matrix.pochhammer (D j) r)⁻¹
  have hgam_eq : Matrix.invGamma ((n + r) • A + B) = Matrix.invGamma (n • A + (r • A + B)) := by
    rw [add_smul, add_assoc]
  have hcomm_L_gam : Commute M_L (Matrix.invGamma (n • A + (r • A + B))) := by
    dsimp only [M_L]
    refine (commute_orderedMatProd fun l ↦ ?_).symm
    have hl_AB : Commute (n • A + (r • A + B)) (C l) :=
      (((hCA l).smul_right n).add_right (((hCA l).smul_right r).add_right (hCB l))).symm
    exact (Matrix.pochhammer_comm (Matrix.invGamma_comm hl_AB).symm r).symm
  have hprodC : orderedMatProd (fun l : Fin p ↦ Matrix.pochhammer (C l) (n + r)) =
      M_L * orderedMatProd (fun l : Fin p ↦ Matrix.pochhammer (C l + (r : ℂ) • 1) n) := by
    have hpt : (fun l : Fin p ↦ Matrix.pochhammer (C l) (n + r)) =
        fun l : Fin p ↦ Matrix.pochhammer (C l) r * Matrix.pochhammer (C l + (r : ℂ) • 1) n := by
      ext1 l; rw [Nat.add_comm n r, Matrix.pochhammer_add]
    rw [hpt]
    refine orderedMatProd_mul fun l m ↦ ?_
    exact Matrix.pochhammer_comm (Matrix.pochhammer_comm
      ((hCC m l).add_right ((Commute.one_right _).smul_right _)).symm n).symm r
  have hprodD : orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) (n + r))⁻¹) =
      orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j + (r : ℂ) • 1) n)⁻¹) * M_R := by
    have hpt : (fun j : Fin q ↦ (Matrix.pochhammer (D j) (n + r))⁻¹) =
        fun j : Fin q ↦ (Matrix.pochhammer (D j + (r : ℂ) • 1) n)⁻¹ *
          (Matrix.pochhammer (D j) r)⁻¹ := by
      ext1 j; rw [Nat.add_comm n r, Matrix.pochhammer_add, Matrix.mul_inv_rev]
    rw [hpt]
    refine orderedMatProd_mul fun i k ↦ ?_
    have hDk_u : IsUnit (Matrix.pochhammer (D k + (r : ℂ) • 1) n).det :=
      (isDenomInvertible_add_natCast hD r).pochhammer_isUnit_det k n
    have hDi_u : IsUnit (Matrix.pochhammer (D i) r).det := hD.pochhammer_isUnit_det i r
    have hc1 : Commute (Matrix.pochhammer (D k + (r : ℂ) • 1) n) (Matrix.pochhammer (D i) r) :=
      Matrix.pochhammer_comm (Matrix.pochhammer_comm
        ((hDD k i).add_left ((Commute.one_left _).smul_left _)).symm r).symm n
    exact commute_nonsing_inv_left hDk_u (commute_nonsing_inv_right hDi_u hc1)
  rw [pRqCoeff_def, pRqCoeff_def, hgam_eq, hprodC, hprodD]
  change Matrix.invGamma (n • A + (r • A + B)) *
      (M_L * orderedMatProd (fun l : Fin p ↦ Matrix.pochhammer (C l + (r : ℂ) • 1) n)) *
      (orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j + (r : ℂ) • 1) n)⁻¹) * M_R) =
    M_L * (Matrix.invGamma (n • A + (r • A + B)) *
      orderedMatProd (fun l : Fin p ↦ Matrix.pochhammer (C l + (r : ℂ) • 1) n) *
      orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j + (r : ℂ) • 1) n)⁻¹)) * M_R
  simp only [← Matrix.mul_assoc]
  rw [hcomm_L_gam.eq]

/-- **Theorem 4.1, Eq. (4.10)** (`CiM-573-Dwivedi_Sanjhira.tex` L231–L236) on any open
convergence disk `Metric.ball 0 R` when the shifted RHS series converges at `z`. -/
theorem theorem_4_1_eq_4_10_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    (hD : IsDenomInvertible D) (hCC : ∀ l m : Fin p, Commute (C l) (C m))
    (hCA : ∀ l : Fin p, Commute (C l) A) (hCB : ∀ l : Fin p, Commute (C l) B)
    (hDD : ∀ i j : Fin q, Commute (D i) (D j)) (r : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R)
    (hsum_shift : Summable (pRqTerm A (r • A + B)
      (fun l : Fin p ↦ C l + (r : ℂ) • 1) (fun j : Fin q ↦ D j + (r : ℂ) • 1) z)) :
    iteratedDeriv r (pRq A B C D) z =
      orderedMatProd (fun l : Fin p ↦ Matrix.pochhammer (C l) r) *
        pRq A (r • A + B) (fun l : Fin p ↦ C l + (r : ℂ) • 1)
          (fun j : Fin q ↦ D j + (r : ℂ) • 1) z *
        orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) r)⁻¹) := by
  let M_L : Matrix ι ι ℂ := orderedMatProd fun l : Fin p ↦ Matrix.pochhammer (C l) r
  let M_R : Matrix ι ι ℂ := orderedMatProd fun j : Fin q ↦ (Matrix.pochhammer (D j) r)⁻¹
  have hLsum : Summable (fun n : ℕ ↦ M_L * pRqTerm A (r • A + B)
      (fun l : Fin p ↦ C l + (r : ℂ) • 1) (fun j : Fin q ↦ D j + (r : ℂ) • 1) z n) :=
    (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) M_L).summable hsum_shift
  rw [iteratedDeriv_pRq_of_summable hsum r hz, pRq_def, mul_tsum_of_summable M_L hsum_shift,
    tsum_mul_of_summable M_R hLsum]
  refine tsum_congr fun n ↦ ?_
  rw [pRqTerm_def, pRqCoeff_add_eq_mul A B C D hD hCC hCA hCB hDD n r,
    Matrix.mul_smul, Matrix.smul_mul]

/-- **Theorem 4.1, Eq. (4.10)** for `p ≤ q + 1` under positive stability of `A` and `D j`. -/
theorem theorem_4_1_eq_4_10 {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ}
    (hA : A.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable) (hpq : p ≤ q + 1)
    (hCC : ∀ l m : Fin p, Commute (C l) (C m)) (hCA : ∀ l : Fin p, Commute (C l) A)
    (hCB : ∀ l : Fin p, Commute (C l) B) (hDD : ∀ i j : Fin q, Commute (D i) (D j))
    (r : ℕ) (z : ℂ) :
    iteratedDeriv r (pRq A B C D) z =
      orderedMatProd (fun l : Fin p ↦ Matrix.pochhammer (C l) r) *
        pRq A (r • A + B) (fun l : Fin p ↦ C l + (r : ℂ) • 1)
          (fun j : Fin q ↦ D j + (r : ℂ) • 1) z *
        orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) r)⁻¹) :=
  theorem_4_1_eq_4_10_of_summable (R := ‖z‖ + 1)
    (fun w _ ↦ summable_norm_pRqTerm_of_le hA hD hpq w)
    (IsDenomInvertible.of_isPositiveStable hD) hCC hCA hCB hDD r
    (by simp only [Metric.mem_ball, dist_zero_right]; linarith)
    (summable_pRqTerm_of_le hA (fun j ↦ (hD j).add_natCast r) hpq z)

/-- **Sharpness counterexample for Eq. (4.11)**: without invertibility of the shifted denominator
`D_j - k I`, Eq. (4.11) fails at `r = 1, p = 0, q = 1, A = 1, B = 1, D = ![1], x = 1`, where
`LHS = deriv (pRq 1 1 ![] ![1]) 1 ≠ 0` while `RHS = 0`. -/
theorem refuted_eq_4_11_without_shifted_invertibility [Nonempty ι] :
    let A : Matrix ι ι ℂ := 1
    let B : Matrix ι ι ℂ := 1
    let C : Fin 0 → Matrix ι ι ℂ := ![]
    let D : Fin 1 → Matrix ι ι ℂ := ![1]
    iteratedDeriv 1 (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D 0 - 1)) 1 ≠
      pRq A B C (shiftParam D 0 (-(1 : ℂ) • 1)) (1 : ℂ) *
        (((-1 : ℂ) ^ 1) •
          (Matrix.cpow 1 (D 0 - ((1 + 1 : ℕ) : ℂ) • 1) * Matrix.pochhammer (1 - D 0) 1)) := by
  intro A B C D
  have hD0 : D 0 = 1 := rfl
  have hrhs : pRq A B C (shiftParam D 0 (-(1 : ℂ) • 1)) (1 : ℂ) *
      (((-1 : ℂ) ^ 1) •
        (Matrix.cpow 1 (D 0 - ((1 + 1 : ℕ) : ℂ) • 1) * Matrix.pochhammer (1 - D 0) 1)) = 0 := by
    simp [hD0]
  have hev : (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D 0 - 1)) =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ pRq A B C D (t : ℂ) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    rw [hD0, sub_self, Matrix.cpow_zero_mat (Set.mem_Ioi.mp ht), Matrix.mul_one]
  have h1pos : (1 : Matrix ι ι ℂ).IsPositiveStable := by
    rw [← Matrix.diagonal_one, Matrix.isPositiveStable_diagonal_iff]; intro _; norm_num
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 2, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖ :=
    fun w _ ↦ summable_norm_pRqTerm_of_le h1pos (fun j ↦ by fin_cases j; exact h1pos)
      (by omega) w
  have hdC := hasDerivAt_pRq_of_summable hsum (z := (1 : ℂ))
    (by simp only [Metric.mem_ball, dist_zero_right]; norm_num)
  have hdR : HasDerivAt (fun t : ℝ ↦ pRq A B C D (t : ℂ)) (deriv (pRq A B C D) 1) 1 :=
    ((hdC.hasFDerivAt.restrictScalars ℝ).comp (1 : ℝ)
      (Complex.ofRealCLM.hasFDerivAt (x := (1 : ℝ)))).hasDerivAt.congr_deriv (by simp [hdC.deriv])
  rw [iteratedDeriv_one, hev.deriv_eq, hdR.deriv, hrhs]
  simpa [A, B, C, D, hD0] using refuted_eq_3_10_without_denom_invertible (ι := ι)

private lemma eq_4_11_step_one {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {j : Fin q} (hD : IsDenomInvertible D) (hDj1 : IsUnit (D j - 1).det)
    (hDk : ∀ k : Fin q, j < k → Commute (D j) (D k))
    {x : ℝ} (hx0 : 0 < x) (hxR : (x : ℂ) ∈ Metric.ball (0 : ℂ) R) :
    deriv (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      (pRq A B C (shiftParam D j (-1)) (x : ℂ) * Matrix.cpow x (D j - 1 - 1)) *
        (-(1 - D j)) := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hdC := hasDerivAt_pRq_of_summable hsum hxR
  have hd_pRq : HasDerivAt (fun t : ℝ ↦ pRq A B C D (t : ℂ))
      (deriv (pRq A B C D) (x : ℂ)) x :=
    ((hdC.hasFDerivAt.restrictScalars ℝ).comp x
      (Complex.ofRealCLM.hasFDerivAt (x := x))).hasDerivAt.congr_deriv (by simp [hdC.deriv])
  have hmul := hd_pRq.mul (Matrix.hasDerivAt_cpow (D j - 1) hx0)
  have hcp_shift : Matrix.cpow x (D j - 1) = (x : ℂ) • Matrix.cpow x (D j - 1 - 1) := by
    have hsplit : D j - 1 = (D j - 1 - 1) + (1 : ℂ) • (1 : Matrix ι ι ℂ) := by rw [one_smul]; abel
    conv_lhs => rw [hsplit]
    rw [Matrix.cpow_add_scalar hx0, Complex.cpow_one]
  have h310 := theta_add_pRq_mul_sub_one_eq_shift hsum hD hDj1 hDk hxR
  have hcomm_cp : Commute (D j - 1) (Matrix.cpow x (D j - 1 - 1)) :=
    (Matrix.cpow_comm_right ((Commute.refl (D j - 1)).sub_left (Commute.one_left _)) x).symm
  rw [show (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) =
      (fun t : ℝ ↦ pRq A B C D (t : ℂ)) * (fun t : ℝ ↦ Matrix.cpow t (D j - 1)) from rfl,
    hmul.deriv]
  have ht1 : deriv (pRq A B C D) (x : ℂ) * Matrix.cpow x (D j - 1) =
      ((x : ℂ) • deriv (pRq A B C D) (x : ℂ)) * Matrix.cpow x (D j - 1 - 1) := by
    rw [hcp_shift, Matrix.mul_smul, Matrix.smul_mul]
  have ht2 : pRq A B C D (x : ℂ) * (x⁻¹ • ((D j - 1) * Matrix.cpow x (D j - 1))) =
      (pRq A B C D (x : ℂ) * (D j - 1)) * Matrix.cpow x (D j - 1 - 1) := by
    rw [hcp_shift]
    simp only [Matrix.mul_smul]
    rw [← Complex.coe_smul x⁻¹, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx0.ne'), one_smul, Matrix.mul_assoc]
  rw [ht1, ht2, ← add_mul, h310, Matrix.mul_assoc, hcomm_cp.eq, ← Matrix.mul_assoc]
  simp [neg_sub]

/-- **Theorem 4.1, Eq. (4.11)** (`CiM-573-Dwivedi_Sanjhira.tex` L239–L244) on any open
convergence disk `Metric.ball 0 R` under shifted denominator invertibility
`IsDenomInvertible (shiftParam D j (-(r : ℂ) • 1))`. -/
theorem theorem_4_1_eq_4_11_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    (hD : IsDenomInvertible D) (j : Fin q) (r : ℕ)
    (hDr : IsDenomInvertible (shiftParam D j (-(r : ℂ) • 1)))
    (hDk : ∀ k : Fin q, Commute (D j) (D k))
    {x : ℝ} (hx0 : 0 < x) (hxR : (x : ℂ) ∈ Metric.ball (0 : ℂ) R) :
    iteratedDeriv r (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      pRq A B C (shiftParam D j (-(r : ℂ) • 1)) (x : ℂ) *
        (((-1 : ℂ) ^ r) •
          (Matrix.cpow x (D j - ((r + 1 : ℕ) : ℂ) • 1) * Matrix.pochhammer (1 - D j) r)) := by
  induction r generalizing D with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_smul, neg_zero, shiftParam_zero,
      pow_zero, one_smul, zero_add, Nat.cast_one, Matrix.pochhammer_zero, Matrix.mul_one]
  | succ r ih =>
    rw [iteratedDeriv_succ']
    let D' : Fin q → Matrix ι ι ℂ := shiftParam D j (-1)
    have hDj1 : IsUnit (D j - 1).det := by
      have h0 := isUnit_det_shiftParam_sub_natCast_sub_one hDr (k := 0) (Nat.succ_pos r)
      simpa only [Nat.cast_zero, zero_smul, neg_zero, shiftParam_zero] using h0
    have hD' : IsDenomInvertible D' := isDenomInvertible_shiftParam_sub_one hD j hDj1
    have hD'_eq : ∀ k : ℕ, shiftParam D' j (-(k : ℂ) • 1) =
        shiftParam D j (-((k + 1 : ℕ) : ℂ) • 1) := fun k ↦ by
      dsimp only [D']
      rw [shiftParam_shiftParam]
      congr 1
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, neg_smul]
      abel
    have hD'r : IsDenomInvertible (shiftParam D' j (-(r : ℂ) • 1)) := by
      rw [hD'_eq r]; exact hDr
    have hD'k : ∀ k : Fin q, Commute (D' j) (D' k) := fun k ↦ by
      by_cases hk : k = j
      · subst hk; exact Commute.refl _
      · simp only [D', shiftParam_self, shiftParam_of_ne D hk]
        exact (hDk k).add_left (Commute.neg_left (Commute.one_left _))
    have hsum' : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D' w n‖ :=
      fun w hw ↦ summable_norm_pRqTerm_shiftParam_sub_one hsum hD hDj1 (fun k _ ↦ hDk k) hw
    let S : Set ℝ := Set.Ioi 0 ∩ Complex.ofReal ⁻¹' Metric.ball (0 : ℂ) R
    have hS_open : IsOpen S :=
      isOpen_Ioi.inter (Metric.isOpen_ball.preimage Complex.continuous_ofReal)
    have hxS : x ∈ S := ⟨hx0, hxR⟩
    have hev : deriv (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (pRq A B C D' (t : ℂ) * Matrix.cpow t (D' j - 1)) * (-(1 - D j)) := by
      filter_upwards [hS_open.mem_nhds hxS] with t ht
      simpa only [D', shiftParam_self, ← sub_eq_add_neg] using
        eq_4_11_step_one hsum hD hDj1 (fun k _ ↦ hDk k) ht.1 ht.2
    have hcontDiff : ContDiffOn ℝ ⊤
        (fun t : ℝ ↦ pRq A B C D' (t : ℂ) * Matrix.cpow t (D' j - 1)) S := by
      let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
      exact ((contDiffOn_pRq_ofReal hsum').mono Set.inter_subset_right).mul
        ((contDiffOn_cpow (D' j - 1)).mono Set.inter_subset_left)
    rw [hev.iteratedDeriv_eq,
      iteratedDeriv_mul_const_of_contDiffOn hS_open hcontDiff (-(1 - D j)) r hxS,
      ih hsum' hD' hD'r hD'k, hD'_eq r]
    have hcp_exp : D' j - ((r + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ) =
        D j - (((r + 1) + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      simp only [D', shiftParam_self, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
    have hpoch_eq : Matrix.pochhammer (1 - D' j) r * (-(1 - D j)) =
        (-1 : ℂ) • Matrix.pochhammer (1 - D j) (r + 1) := by
      have h1D' : 1 - D' j = (1 - D j) + 1 := by simp only [D', shiftParam_self]; abel
      have hcomm : Commute (Matrix.pochhammer ((1 - D j) + 1) r) (1 - D j) :=
        Matrix.pochhammer_comm ((Commute.refl (1 - D j)).add_left (Commute.one_left _)) r
      rw [h1D', Matrix.mul_neg, hcomm.eq, ← Matrix.pochhammer_succ_left, neg_one_smul]
    simp only [hcp_exp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hpoch_eq, smul_smul,
      pow_succ]

/-- **Theorem 4.1, Eq. (4.11)** for `p ≤ q + 1`. -/
theorem theorem_4_1_eq_4_11 {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ}
    (hA : A.IsPositiveStable) (hD : ∀ k, (D k).IsPositiveStable) (hpq : p ≤ q + 1)
    (j : Fin q) (r : ℕ) (hDr : IsDenomInvertible (shiftParam D j (-(r : ℂ) • 1)))
    (hDk : ∀ k : Fin q, Commute (D j) (D k)) {x : ℝ} (hx0 : 0 < x) :
    iteratedDeriv r (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      pRq A B C (shiftParam D j (-(r : ℂ) • 1)) (x : ℂ) *
        (((-1 : ℂ) ^ r) •
          (Matrix.cpow x (D j - ((r + 1 : ℕ) : ℂ) • 1) * Matrix.pochhammer (1 - D j) r)) :=
  theorem_4_1_eq_4_11_of_summable (R := |x| + 1)
    (fun w _ ↦ summable_norm_pRqTerm_of_le hA hD hpq w)
    (IsDenomInvertible.of_isPositiveStable hD) j r hDr hDk hx0
    (by simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith)

private lemma ascPochhammer_eval_two (n : ℕ) :
    (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1).factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, show (2 : ℂ) + (n : ℂ) = ((n + 2 : ℕ) : ℂ) by
      push_cast; ring, mul_comm, ← Nat.cast_mul, ← Nat.factorial_succ]

private lemma ascPochhammer_eval_four (n : ℕ) :
    6 * (ascPochhammer ℂ n).eval (4 : ℂ) = ((n + 3).factorial : ℂ) := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ n ih =>
    have hn4 : (4 : ℂ) + (n : ℂ) = (((n + 3) + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, hn4, mul_comm ((n + 3).factorial : ℂ),
      ← Nat.cast_mul, ← Nat.factorial_succ, show (n + 3) + 1 = n + 1 + 3 by omega]

/-- **Case-1 Disproof of literal Eq. (4.12)** (`CiM-573-Dwivedi_Sanjhira.tex` L247–L252):
with the paper's prefactor $z^{C_i - (r-1)I}$, Eq. (4.12) fails at `r = 2, p = 1, q = 0, A = 1,
B = 1, C = ![2 • 1], D = ![], i = 0, x = 1`: the LHS `(i₀, i₀)` real entry equals `20 * exp 1 < 60`
while the RHS `(i₀, i₀)` real entry exceeds `80`. -/
theorem refuted_eq_4_12 [Nonempty ι] :
    let A : Matrix ι ι ℂ := 1
    let B : Matrix ι ι ℂ := 1
    let C : Fin 1 → Matrix ι ι ℂ := ![(2 : ℂ) • 1]
    let D : Fin 0 → Matrix ι ι ℂ := ![]
    xSqDerivOp 2 (fun t : ℝ ↦ Matrix.cpow t (C 0 - ((2 - 1 : ℕ) : ℂ) • 1) *
        pRq A B C D (t : ℂ)) 1 ≠
      Matrix.pochhammer (C 0) 2 * Matrix.cpow 1 (C 0 + (2 : ℂ) • 1) *
        pRq A B (shiftParam C 0 ((2 : ℂ) • 1)) D (1 : ℂ) := by
  intro A B C D
  let φ : ℝ →L[ℝ] Matrix ι ι ℂ := Complex.ofRealCLM.smulRight (1 : Matrix ι ι ℂ)
  have h1pos : (1 : Matrix ι ι ℂ).IsPositiveStable := by
    rw [← Matrix.diagonal_one, Matrix.isPositiveStable_diagonal_iff]; intro _; norm_num
  have hinvGam : ∀ n : ℕ, Matrix.invGamma (n • (1 : Matrix ι ι ℂ) + 1) =
      ((n.factorial : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := fun n ↦ by
    have hAB : n • (1 : Matrix ι ι ℂ) + 1 = ((n : ℂ) + 1) • (1 : Matrix ι ι ℂ) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, ← one_smul ℂ (1 : Matrix ι ι ℂ), smul_smul, mul_one,
        ← add_smul, one_smul]
    rw [hAB, Matrix.invGamma_scalar, Complex.Gamma_nat_eq_factorial]
  have hpRq_val : ∀ t : ℝ, pRq A B C D (t : ℂ) = φ ((t + 1) * Real.exp t) := fun t ↦ by
    have hE : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
      simpa only [smul_eq_mul, div_eq_inv_mul, ← Real.exp_eq_exp_ℝ] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t
    have hnE : HasSum (fun n : ℕ ↦ (n : ℝ) * (t ^ n / (n.factorial : ℝ))) (t * Real.exp t) := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      refine (hE.mul_left t).congr_fun fun n ↦ ?_
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]; field_simp [hn1]
    have htot := (hnE.add hE).map φ.toLinearMap.toAddMonoidHom φ.continuous
    have heq : ∀ n : ℕ, pRqTerm A B C D (t : ℂ) n =
        φ ((n : ℝ) * (t ^ n / (n.factorial : ℝ)) + t ^ n / (n.factorial : ℝ)) := fun n ↦ by
      rw [pRqTerm_def, pRqCoeff_def, orderedMatProd_one, orderedMatProd_zero, Matrix.mul_one,
        hinvGam n]
      have hC0 : C 0 = (2 : ℂ) • 1 := rfl
      rw [hC0, Matrix.pochhammer_scalar, ascPochhammer_eval_two, smul_mul_smul_comm,
        Matrix.mul_one, smul_smul]
      have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hsc : ((t : ℂ) ^ n / (n.factorial : ℂ)) *
            ((n.factorial : ℂ)⁻¹ * ((n + 1).factorial : ℂ)) =
          (((n : ℝ) * (t ^ n / (n.factorial : ℝ)) + t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℂ),
          inv_mul_cancel_left₀ hn_ne]
        push_cast; ring
      rw [hsc]; rfl
    rw [pRq_def, (htot.congr_fun heq).tsum_eq]
    change φ (t * Real.exp t + Real.exp t) = φ ((t + 1) * Real.exp t)
    congr 1; ring
  have hhasDeriv_phi : ∀ (f : ℝ → ℝ) (f' u : ℝ),
      HasDerivAt f f' u → HasDerivAt (fun t : ℝ ↦ φ (f t)) (φ f') u := fun f f' u hf ↦ by
    simpa [φ] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hf).smul_const
      (1 : Matrix ι ι ℂ)
  have hd_step1 : ∀ u : ℝ, 0 < u →
      xSqDerivOp 1 (fun t : ℝ ↦ Matrix.cpow t (C 0 - ((2 - 1 : ℕ) : ℂ) • 1) *
          pRq A B C D (t : ℂ)) u =
        φ ((u ^ 4 + 3 * u ^ 3 + u ^ 2) * Real.exp u) := fun u hu ↦ by
    rw [xSqDerivOp_succ, xSqDerivOp_def, Function.iterate_zero, id_eq]
    have hev : (fun t : ℝ ↦ Matrix.cpow t (C 0 - ((2 - 1 : ℕ) : ℂ) • 1) *
          pRq A B C D (t : ℂ)) =ᶠ[𝓝 u] fun t : ℝ ↦ φ ((t ^ 2 + t) * Real.exp t) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      have hCsub : C 0 - ((2 - 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ) = (1 : ℂ) • 1 := by
        simp [C, two_smul]
      rw [hCsub, Matrix.cpow_scalar (Set.mem_Ioi.mp ht) 1, Complex.cpow_one, hpRq_val t]
      change ((t : ℂ) • (1 : Matrix ι ι ℂ)) * (((((t + 1) * Real.exp t : ℝ) : ℂ)) • 1) =
        (((((t ^ 2 + t) * Real.exp t : ℝ) : ℂ)) • 1)
      rw [smul_mul_smul_comm, Matrix.mul_one]; congr 1; push_cast; ring
    have hdR : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + t) * Real.exp t)
        ((u ^ 2 + 3 * u + 1) * Real.exp u) u :=
      (((hasDerivAt_pow 2 u).add (hasDerivAt_id u)).mul (Real.hasDerivAt_exp u)).congr_deriv
        (by simp only [Pi.add_apply, id_eq]; ring)
    rw [hev.deriv_eq, (hhasDeriv_phi _ _ u hdR).deriv]
    dsimp only [φ, ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply]
    rw [smul_smul]; congr 1; push_cast; ring
  have hLHS_val : xSqDerivOp 2 (fun t : ℝ ↦ Matrix.cpow t (C 0 - ((2 - 1 : ℕ) : ℂ) • 1) *
      pRq A B C D (t : ℂ)) 1 = φ (20 * Real.exp 1) := by
    rw [xSqDerivOp_succ]
    have hev : xSqDerivOp 1 (fun t : ℝ ↦ Matrix.cpow t (C 0 - ((2 - 1 : ℕ) : ℂ) • 1) *
          pRq A B C D (t : ℂ)) =ᶠ[𝓝 (1 : ℝ)]
        fun t : ℝ ↦ φ ((t ^ 4 + 3 * t ^ 3 + t ^ 2) * Real.exp t) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      exact hd_step1 t (Set.mem_Ioi.mp ht)
    have hdR : HasDerivAt (fun t : ℝ ↦ (t ^ 4 + 3 * t ^ 3 + t ^ 2) * Real.exp t)
        (20 * Real.exp 1) 1 :=
      ((((hasDerivAt_pow 4 (1 : ℝ)).add ((hasDerivAt_pow 3 (1 : ℝ)).const_mul 3)).add
        (hasDerivAt_pow 2 (1 : ℝ))).mul (Real.hasDerivAt_exp 1)).congr_deriv (by
          simp only [Pi.add_apply, one_pow, mul_one]; ring)
    rw [hev.deriv_eq, (hhasDeriv_phi _ _ 1 hdR).deriv, Complex.ofReal_one, one_pow, one_smul]
  let i₀ : ι := Classical.arbitrary ι
  let evalRe : Matrix ι ι ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    { toLinearMap := (Matrix.entryLinearMap ℂ ℂ i₀ i₀).restrictScalars ℝ
      cont := continuous_apply_apply i₀ i₀ }
  have hLHS : evalRe (xSqDerivOp 2 (fun t : ℝ ↦
      Matrix.cpow t (C 0 - ((2 - 1 : ℕ) : ℂ) • 1) * pRq A B C D (t : ℂ)) 1) =
      20 * Real.exp 1 := by
    rw [hLHS_val]
    change (((20 * Real.exp 1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) i₀ i₀).re = _
    simp only [Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hsum4 : Summable (pRqTerm A B (shiftParam C 0 ((2 : ℂ) • 1)) D 1) :=
    summable_pRqTerm_of_le h1pos (fun j ↦ Fin.elim0 j) (by omega) 1
  have hRHS_ge : (80 : ℝ) ≤ evalRe (Matrix.pochhammer (C 0) 2 * Matrix.cpow 1 (C 0 + (2 : ℂ) • 1) *
      pRq A B (shiftParam C 0 ((2 : ℂ) • 1)) D (1 : ℂ)) := by
    have hpoch2 : Matrix.pochhammer (C 0) 2 = (6 : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [Matrix.pochhammer_succ_right, Matrix.pochhammer_one]
      have h21 : (2 : ℂ) • (1 : Matrix ι ι ℂ) * ((2 : ℂ) • 1 + (1 : ℂ) • 1) =
          (6 : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [← add_smul, smul_mul_smul_comm, Matrix.mul_one]; norm_num
      simpa [C] using h21
    have h6mul_sum : Summable fun n : ℕ ↦
        ((6 : ℂ) • 1) * pRqTerm A B (shiftParam C 0 ((2 : ℂ) • 1)) D 1 n :=
      (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) ((6 : ℂ) • 1)).summable hsum4
    have h6term : ∀ n : ℕ, evalRe (((6 : ℂ) • 1) *
        pRqTerm A B (shiftParam C 0 ((2 : ℂ) • 1)) D 1 n) =
        ((n + 1 : ℝ) * (n + 2) * (n + 3)) / (n.factorial : ℝ) := fun n ↦ by
      rw [pRqTerm_def, pRqCoeff_def, orderedMatProd_one, orderedMatProd_zero, Matrix.mul_one,
        hinvGam n]
      have hC'0 : shiftParam C 0 ((2 : ℂ) • 1) 0 = (4 : ℂ) • (1 : Matrix ι ι ℂ) := by
        simp only [shiftParam_self, C, Matrix.cons_val_zero, ← add_smul]; norm_num
      rw [hC'0, Matrix.pochhammer_scalar]
      have hcoeff : ((6 : ℂ) • (1 : Matrix ι ι ℂ)) * (((1 : ℂ) ^ n / (n.factorial : ℂ)) •
          ((n.factorial : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) *
            ((ascPochhammer ℂ n).eval 4 • (1 : Matrix ι ι ℂ)))) =
          ((((n + 1 : ℝ) * (n + 2) * (n + 3) / (n.factorial : ℝ) : ℝ) : ℂ) •
            (1 : Matrix ι ι ℂ)) := by
        simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, one_pow, one_div]
        congr 1
        have hfac : ((n + 3).factorial : ℂ) =
            ((n : ℂ) + 1) * ((n : ℂ) + 2) * ((n : ℂ) + 3) * (n.factorial : ℂ) := by
          rw [show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ,
            show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        calc _ = (n.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ *
                (6 * (ascPochhammer ℂ n).eval 4) := by ring
          _ = (n.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ *
                (((n : ℂ) + 1) * ((n : ℂ) + 2) * ((n : ℂ) + 3) * (n.factorial : ℂ)) := by
              rw [ascPochhammer_eval_four n, hfac]
          _ = (((n + 1 : ℝ) * (n + 2) * (n + 3) / (n.factorial : ℝ) : ℝ) : ℂ) := by
              push_cast; field_simp [hn_ne]
      rw [hcoeff]
      change (((((n + 1 : ℝ) * (n + 2) * (n + 3) / (n.factorial : ℝ) : ℝ) : ℂ) •
        (1 : Matrix ι ι ℂ)) i₀ i₀).re = _
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [hpoch2, Matrix.cpow_one, Matrix.mul_one, pRq_def, mul_tsum_of_summable ((6 : ℂ) • 1) hsum4,
      evalRe.map_tsum h6mul_sum]
    simp_rw [h6term]
    have h4le := ((evalRe.summable h6mul_sum).congr h6term).sum_le_tsum (Finset.range 4)
      (fun n _ ↦ by positivity)
    have hsum80 : ∑ n ∈ Finset.range 4,
        ((n + 1 : ℝ) * (n + 2) * (n + 3)) / (n.factorial : ℝ) = 80 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp_lt : Real.exp 1 < 3 := by
    have h := Real.exp_bound (x := 1) (by norm_num) (n := 2) (by norm_num)
    rw [abs_le] at h; norm_num [Finset.sum_range_succ] at h; linarith
  intro heq
  have := congrArg evalRe heq
  linarith

private lemma eq_4_12_repaired_of_all_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ} {i : Fin p} {r : ℕ}
    (hsum_all : ∀ k : ℕ, k ≤ r → ∀ w ∈ Metric.ball (0 : ℂ) R,
      Summable fun n : ℕ ↦ ‖pRqTerm A B (shiftParam C i ((k : ℂ) • 1)) D w n‖)
    (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B)
    {x : ℝ} (hx0 : 0 < x) (hxR : (x : ℂ) ∈ Metric.ball (0 : ℂ) R) :
    xSqDerivOp r (fun t : ℝ ↦ Matrix.cpow t (C i) * pRq A B C D (t : ℂ)) x =
      Matrix.pochhammer (C i) r * Matrix.cpow x (C i + (r : ℂ) • 1) *
        pRq A B (shiftParam C i ((r : ℂ) • 1)) D (x : ℂ) := by
  induction r generalizing x with
  | zero =>
    simp only [xSqDerivOp_zero, Matrix.pochhammer_zero, Nat.cast_zero, zero_smul, add_zero,
      shiftParam_zero, Matrix.one_mul]
  | succ r ih =>
    rw [xSqDerivOp_succ]
    let C' : Fin p → Matrix ι ι ℂ := shiftParam C i ((r : ℂ) • 1)
    have hC'i : C' i = C i + (r : ℂ) • 1 := shiftParam_self C i ((r : ℂ) • 1)
    have hsum_r : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C' D w n‖ :=
      hsum_all r (Nat.le_succ r)
    have hshift_eq : shiftParam C' i 1 = shiftParam C i (((r + 1 : ℕ) : ℂ) • 1) := by
      dsimp only [C']; rw [shiftParam_shiftParam, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have hsum_r1 : Summable (pRqTerm A B (shiftParam C' i 1) D (x : ℂ)) := by
      rw [hshift_eq]; exact (hsum_all (r + 1) le_rfl (x : ℂ) hxR).of_norm
    let S : Set ℝ := Set.Ioi 0 ∩ Complex.ofReal ⁻¹' Metric.ball (0 : ℂ) R
    have hS_open : IsOpen S :=
      isOpen_Ioi.inter (Metric.isOpen_ball.preimage Complex.continuous_ofReal)
    have hev : xSqDerivOp r (fun t : ℝ ↦ Matrix.cpow t (C i) * pRq A B C D (t : ℂ)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ Matrix.pochhammer (C i) r * (Matrix.cpow t (C' i) * pRq A B C' D (t : ℂ)) := by
      filter_upwards [hS_open.mem_nhds ⟨hx0, hxR⟩] with t ht
      rw [ih (fun k hk ↦ hsum_all k (hk.trans (Nat.le_succ r))) ht.1 ht.2, hC'i, Matrix.mul_assoc]
    let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
    have hd_pRq : HasDerivAt (fun t : ℝ ↦ pRq A B C' D (t : ℂ))
        (deriv (pRq A B C' D) (x : ℂ)) x := by
      have hdC := hasDerivAt_pRq_of_summable hsum_r hxR
      exact ((hdC.hasFDerivAt.restrictScalars ℝ).comp x
        (Complex.ofRealCLM.hasFDerivAt (x := x))).hasDerivAt.congr_deriv (by simp [hdC.deriv])
    have hd_tot : HasDerivAt
        (fun t : ℝ ↦ Matrix.pochhammer (C i) r * (Matrix.cpow t (C' i) * pRq A B C' D (t : ℂ)))
        (Matrix.pochhammer (C i) r * (x⁻¹ • (C' i * Matrix.cpow x (C' i)) * pRq A B C' D (x : ℂ) +
          Matrix.cpow x (C' i) * deriv (pRq A B C' D) (x : ℂ))) x :=
      ((Matrix.hasDerivAt_cpow (C' i) hx0).mul hd_pRq).const_mul (Matrix.pochhammer (C i) r)
    have hCm' : ∀ m : Fin p, m < i → Commute (C' i) (C' m) := fun m hm ↦ by
      dsimp only [C']
      rw [shiftParam_self, shiftParam_of_ne C (Fin.ne_of_lt hm)]
      exact (hCm m hm).add_left ((Commute.one_left _).smul_left _)
    have h38 := theta_add_mul_pRq_eq_shift_of_summable_shift hsum_r hCm'
      (by rw [hC'i]; exact hCA.add_left ((Commute.one_left _).smul_left _))
      (by rw [hC'i]; exact hCB.add_left ((Commute.one_left _).smul_left _)) hxR hsum_r1
    have hcp_shift : (x : ℂ) • Matrix.cpow x (C' i) = Matrix.cpow x (C' i + 1) := by
      have hadd : C' i + (1 : ℂ) • (1 : Matrix ι ι ℂ) = C' i + 1 := by rw [one_smul]
      rw [← hadd, Matrix.cpow_add_scalar hx0, Complex.cpow_one]
    have hcomm_cp : Commute (Matrix.cpow x (C' i + 1)) (C' i) :=
      Matrix.cpow_comm_right ((Commute.refl (C' i)).add_left (Commute.one_left _)) x
    have hinner : ((x : ℂ) ^ 2) • (x⁻¹ • (C' i * Matrix.cpow x (C' i)) * pRq A B C' D (x : ℂ) +
        Matrix.cpow x (C' i) * deriv (pRq A B C' D) (x : ℂ)) =
        C' i * Matrix.cpow x (C' i + 1) * pRq A B (shiftParam C' i 1) D (x : ℂ) := by
      have hx2inv : (x : ℂ) ^ 2 * ((x⁻¹ : ℝ) : ℂ) = (x : ℂ) := by
        rw [Complex.ofReal_inv, sq, mul_assoc,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx0.ne'), mul_one]
      have ht1 : ((x : ℂ) ^ 2) • (x⁻¹ • (C' i * Matrix.cpow x (C' i)) * pRq A B C' D (x : ℂ)) =
          (Matrix.cpow x (C' i + 1) * C' i) * pRq A B C' D (x : ℂ) := by
        rw [Matrix.smul_mul, ← Complex.coe_smul x⁻¹, smul_smul, hx2inv, ← Matrix.smul_mul,
          ← Matrix.mul_smul, hcp_shift, ← hcomm_cp.eq]
      have ht2 : ((x : ℂ) ^ 2) • (Matrix.cpow x (C' i) * deriv (pRq A B C' D) (x : ℂ)) =
          Matrix.cpow x (C' i + 1) * ((x : ℂ) • deriv (pRq A B C' D) (x : ℂ)) := by
        rw [← hcp_shift, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      rw [smul_add, ht1, ht2, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add,
        add_comm (C' i * pRq A B C' D (x : ℂ)), h38, ← Matrix.mul_assoc, hcomm_cp.eq,
        Matrix.mul_assoc]
    have hcp_exp : C' i + 1 = C i + ((r + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [hC'i, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
    rw [hev.deriv_eq, hd_tot.deriv, ← Matrix.mul_smul, hinner,
      ← Matrix.mul_assoc (Matrix.pochhammer (C i) r),
      ← Matrix.mul_assoc (Matrix.pochhammer (C i) r), hC'i, ← Matrix.pochhammer_succ_right,
      ← hC'i, hcp_exp, hshift_eq]

/-- **Theorem 4.1, sharp repaired Eq. (4.12)** (`CiM-573-Dwivedi_Sanjhira.tex` L247–L252) on any
open convergence disk `Metric.ball 0 R`: replacing the erroneous prefactor $z^{C_i - (r-1)I}$ with
$z^{C_i}$ gives $(x^2 \frac{d}{dx})^r (x^{C_i} {}_pR_q(A, B; x)) = (C_i)_r x^{C_i + rI}
{}_pR_q(C_i + rI; A, B; x)$ for all $x > 0$ with $|x| < R$. -/
theorem theorem_4_1_eq_4_12_repaired_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    (i : Fin p) (r : ℕ)
    (hCi : ∀ k : ℕ, k < r → IsUnit (C i + (k : ℂ) • (1 : Matrix ι ι ℂ)).det)
    (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B)
    {x : ℝ} (hx0 : 0 < x) (hxR : (x : ℂ) ∈ Metric.ball (0 : ℂ) R) :
    xSqDerivOp r (fun t : ℝ ↦ Matrix.cpow t (C i) * pRq A B C D (t : ℂ)) x =
      Matrix.pochhammer (C i) r * Matrix.cpow x (C i + (r : ℂ) • 1) *
        pRq A B (shiftParam C i ((r : ℂ) • 1)) D (x : ℂ) := by
  have hsum_all : ∀ k : ℕ, k ≤ r → ∀ w ∈ Metric.ball (0 : ℂ) R,
      Summable fun n : ℕ ↦ ‖pRqTerm A B (shiftParam C i ((k : ℂ) • 1)) D w n‖ := by
    intro k hk
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_smul, shiftParam_zero] using hsum
    | succ k ih =>
      intro w hw
      have hsh : shiftParam C i (((k + 1 : ℕ) : ℂ) • 1) =
          shiftParam (shiftParam C i ((k : ℂ) • 1)) i 1 := by
        rw [shiftParam_shiftParam, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [hsh]
      exact summable_norm_pRqTerm_shiftParam_add_one (ih (Nat.le_of_succ_le hk))
        (by rw [shiftParam_self]; exact hCi k hk)
        (fun m hm ↦ by
          rw [shiftParam_self, shiftParam_of_ne C (Fin.ne_of_lt hm)]
          exact (hCm m hm).add_left ((Commute.one_left _).smul_left _))
        (by rw [shiftParam_self]; exact hCA.add_left ((Commute.one_left _).smul_left _))
        (by rw [shiftParam_self]; exact hCB.add_left ((Commute.one_left _).smul_left _)) hw
  exact eq_4_12_repaired_of_all_summable hsum_all hCm hCA hCB hx0 hxR

/-- **Theorem 4.1, sharp repaired Eq. (4.12)** for `p ≤ q + 1` under positive stability of `A` and
`D j` (no invertibility of `C_i + k I` required). -/
theorem theorem_4_1_eq_4_12_repaired {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ}
    (hA : A.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable) (hpq : p ≤ q + 1)
    (i : Fin p) (r : ℕ) (hCm : ∀ m : Fin p, m < i → Commute (C i) (C m))
    (hCA : Commute (C i) A) (hCB : Commute (C i) B) {x : ℝ} (hx0 : 0 < x) :
    xSqDerivOp r (fun t : ℝ ↦ Matrix.cpow t (C i) * pRq A B C D (t : ℂ)) x =
      Matrix.pochhammer (C i) r * Matrix.cpow x (C i + (r : ℂ) • 1) *
        pRq A B (shiftParam C i ((r : ℂ) • 1)) D (x : ℂ) :=
  eq_4_12_repaired_of_all_summable (R := |x| + 1)
    (fun _ _ w _ ↦ summable_norm_pRqTerm_of_le hA hD hpq w) hCm hCA hCB hx0
    (by simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith)

end Theorem41

/-! ### 5. Theorem 4.2: Differential Shift in `B` -/

section Theorem42

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pRqCoeff_sub_one_eq {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (n : ℕ) :
    pRqCoeff A (B - 1) C D n =
      (n : ℂ) • (A * pRqCoeff A B C D n) + (B - 1) * pRqCoeff A B C D n := by
  let P_C : Matrix ι ι ℂ := orderedMatProd fun i : Fin p ↦ Matrix.pochhammer (C i) n
  let P_D : Matrix ι ι ℂ := orderedMatProd fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹
  have hgam : Matrix.invGamma (n • A + (B - 1)) =
      (n • A + (B - 1)) * Matrix.invGamma (n • A + B) := by
    have h0 := Matrix.invGamma_eq_mul_invGamma_add_one (n • A + (B - 1))
    rwa [show (n • A + (B - 1)) + 1 = n • A + B by abel] at h0
  rw [pRqCoeff_def, pRqCoeff_def, hgam, add_mul, add_mul, add_mul]
  congr 1
  · change ((n • A) * Matrix.invGamma (n • A + B)) * P_C * P_D =
      (n : ℂ) • (A * (Matrix.invGamma (n • A + B) * P_C * P_D))
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]

/-- **Theorem 4.2** (`CiM-573-Dwivedi_Sanjhira.tex` L268–L271, Eq. (3.23)) on any open
convergence disk `Metric.ball 0 R`: $z A \frac{d}{dz} {}_pR_q(A, B; z) =
{}_pR_q(A, B - I; z) - (B - I) {}_pR_q(A, B; z)$ (note `Matrix.invGamma_eq_mul_invGamma_add_one`
holds unconditionally without requiring `AB = BA` or positive stability of `B - I`). -/
theorem theorem_4_2_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    z • (A * deriv (pRq A B C D) z) =
      pRq A (B - 1) C D z - (B - 1) * pRq A B C D z := by
  have h1 : Summable (pRqTerm A B C D z) := (hsum z hz).of_norm
  have h2 : Summable fun n : ℕ ↦ (n : ℂ) • pRqTerm A B C D z n :=
    summable_nsmul_pRqTerm_of_summable hsum hz
  have hA2 : Summable fun n : ℕ ↦ A * ((n : ℂ) • pRqTerm A B C D z n) :=
    (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) A).summable h2
  have hB1 : Summable fun n : ℕ ↦ (B - 1) * pRqTerm A B C D z n :=
    (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) (B - 1)).summable h1
  have hterm_eq : ∀ n : ℕ, pRqTerm A (B - 1) C D z n =
      A * ((n : ℂ) • pRqTerm A B C D z n) + (B - 1) * pRqTerm A B C D z n := fun n ↦ by
    rw [pRqTerm_def, pRqTerm_def, pRqCoeff_sub_one_eq, smul_add, Matrix.mul_smul,
      smul_comm (z ^ n / (n.factorial : ℂ)) (n : ℂ), mul_smul_comm, mul_smul_comm]
  rw [eq_sub_iff_add_eq, ← Matrix.mul_smul, theta_pRq_of_summable hsum hz,
    pRq_def, pRq_def, mul_tsum_of_summable A h2, mul_tsum_of_summable (B - 1) h1,
    ← hA2.tsum_add hB1]
  exact (tsum_congr hterm_eq).symm

/-- **Theorem 4.2** (`CiM-573-Dwivedi_Sanjhira.tex` L268–L271, Eq. (3.23)) for `p ≤ q + 1` under
positive stability of `A` and `D j`. -/
theorem theorem_4_2 {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ}
    (hA : A.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable) (hpq : p ≤ q + 1) (z : ℂ) :
    z • (A * deriv (pRq A B C D) z) =
      pRq A (B - 1) C D z - (B - 1) * pRq A B C D z :=
  theorem_4_2_of_summable (R := ‖z‖ + 1)
    (fun w _ ↦ summable_norm_pRqTerm_of_le hA hD hpq w)
    (by simp only [Metric.mem_ball, dist_zero_right]; linarith)

end Theorem42

end Papers.arxiv_2210_12354
