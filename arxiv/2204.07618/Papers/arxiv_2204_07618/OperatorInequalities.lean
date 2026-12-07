module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Halil Gümüş, Hamid Reza Moradi, and
   Mohammad Sababheh, "Operator inequalities via accretive transforms", arXiv:2204.07618 (v2),
   https://arxiv.org/abs/2204.07618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Papers.arxiv_2204_07618.Basic

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Operator Inequalities via Accretive Transforms (Part 1)

This module formalizes the first half of Section 2 of Gümüş, Moradi, and Sababheh,
*Operator inequalities via accretive transforms* (`arXiv:2204.07618v2`):
inequalities bounding $|A|$ and $|A^*|$ in terms of $\mathfrak{R}A$ and $\mathfrak{I}A$
under accretivity of $C_{M,m}$, including Theorems 2.1–2.4 and the repaired Corollary 2.1.
The anticommutator bounds, Bhatia–Kittaneh inequality, Remark on Corollary 2.2/Theorem 2.4,
and reverse inequalities (Lemmas 2.1–2.2, Theorem 2.5, repaired Corollary 2.3) are in
`Papers.arxiv_2204_07618.ReverseOperatorInequalities`.

## Main declarations

- `Papers.arxiv_2204_07618.modulus_le_kantorovich_realPart`,
  `Papers.arxiv_2204_07618.adjoint_modulus_le_kantorovich_imaginaryPart`,
  `Papers.arxiv_2204_07618.modulus_inv_le_kantorovich_realPart_inv`: Theorem 2.1(i)–(iii).
- `Papers.arxiv_2204_07618.norm_add_norm_add_abs_sub_le`: Theorem 2.2 (reverse triangle
  inequality via $2 \times 2$ off-diagonal block operators).
- `Papers.arxiv_2204_07618.modulus_sub_realPart_le`,
  `Papers.arxiv_2204_07618.adjoint_modulus_sub_imaginaryPart_le`,
  `Papers.arxiv_2204_07618.modulus_inv_sub_realPart_inv_le`: repaired upper bounds of
  Corollary 2.1(i)–(iii).
- `Papers.arxiv_2204_07618.convex_comb_adjoint_modulus_modulus_le`: Theorem 2.3.
- `Papers.arxiv_2204_07618.modulus_sq_le_kantorovich_realPart_sq`,
  `Papers.arxiv_2204_07618.adjoint_modulus_sq_le_kantorovich_imaginaryPart_sq`,
  `Papers.arxiv_2204_07618.modulus_inv_sq_le_kantorovich_realPart_inv_sq`: Theorem 2.4(i)–(iii).

## Source correspondence

- `main.tex` (Section 2, lines 119–275):
  -  (Theorem 2.1): `modulus_le_kantorovich_realPart`,
    `adjoint_modulus_le_kantorovich_imaginaryPart`, `modulus_inv_le_kantorovich_realPart_inv`.
  -  (Theorem 2.2): `norm_add_norm_add_abs_sub_le`.
  - Corollary 2.1: `modulus_sub_realPart_le`, `adjoint_modulus_sub_imaginaryPart_le`,
    `modulus_inv_sub_realPart_inv_le`.
  - Theorem 2.3: `convex_comb_adjoint_modulus_modulus_le`.
  -  (Theorem 2.4): `modulus_sq_le_kantorovich_realPart_sq`,
    `adjoint_modulus_sq_le_kantorovich_imaginaryPart_sq`,
    `modulus_inv_sq_le_kantorovich_realPart_inv_sq`.

## Formalization Notes

- Corollary 2.1 states `0 ≤ |A| - ℜ A ≤ ...` (and similarly for `|A*| - ℑ A` and
  `|A⁻¹| - ℜ(A⁻¹)`), but the left-hand `0 ≤` bound fails for non-normal operators; the right-hand
  upper bounds hold and are formalized here (see `## Formalization Notes` in
  `Papers/arxiv_2204_07618/README.md` and `Papers/arxiv_2204_07618/Counterexamples.lean`).
- In Theorem 2.2, under the standing assumption `0 < m, M`, the accretivity hypothesis
  `IsAccretive (accretiveTransform M m (blockOp 0 S (T†) 0))` is unsatisfiable on any nontrivial
  Hilbert space (proved in `Papers/arxiv_2204_07618/Counterexamples.lean`); the implication itself
  holds universally and is formalized faithfully here.
-/

public section

open scoped InnerProduct InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2204_07618

open ContinuousLinearMap

section OperatorHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_real_smul_one (r : ℝ) :
    IsSelfAdjoint ((r : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]

/-- Operator AM-GM for a self-adjoint operator `S` and scalar `c ≥ 0`:
`2 * √c • S ≤ c • 1 + S ^ 2`. -/
private lemma two_mul_sqrt_smul_le_smul_one_add_sq {c : ℝ} (hc : 0 ≤ c)
    {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) :
    ((2 * √c : ℝ) : ℂ) • S ≤ (c : ℂ) • (1 : H →L[ℂ] H) + S ^ 2 := by
  set T : H →L[ℂ] H := S - (√c : ℂ) • (1 : H →L[ℂ] H)
  have hTsa : IsSelfAdjoint T := hS.sub (isSelfAdjoint_real_smul_one √c)
  have hTsq : 0 ≤ T ^ 2 := isSelfAdjoint_sq_nonneg hTsa
  have hexp : T ^ 2 = S ^ 2 - ((2 * √c : ℝ) : ℂ) • S + (c : ℂ) • (1 : H →L[ℂ] H) := by
    ext x
    simp only [T, sq, mul_def, comp_apply, add_apply, sub_apply, smul_apply, one_apply_eq_self,
      map_sub, map_smul, smul_sub, smul_smul]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_smul, two_smul ℂ]
    abel
  rw [hexp] at hTsq
  exact sub_nonneg.mp (by
    have heq : (c : ℂ) • (1 : H →L[ℂ] H) + S ^ 2 - ((2 * √c : ℝ) : ℂ) • S =
        S ^ 2 - ((2 * √c : ℝ) : ℂ) • S + (c : ℂ) • (1 : H →L[ℂ] H) := by abel
    rw [heq]
    exact hTsq)

/-- Completing-the-square inequality for self-adjoint `S`:
`(M + m) • S - (M * m) • 1 ≤ ((M + m) / (2 * √(M * m)))^2 • S ^ 2`. -/
private lemma smul_sub_smul_one_le_kantorovich_sq {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) :
    ((M + m : ℝ) : ℂ) • S - ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤
      ((((M + m) / (2 * √(M * m))) ^ 2 : ℝ) : ℂ) • S ^ 2 := by
  set α : ℝ := (M + m) / (2 * √(M * m))
  set β : ℝ := √(M * m)
  set T : H →L[ℂ] H := (α : ℂ) • S - (β : ℂ) • (1 : H →L[ℂ] H)
  have hTsa : IsSelfAdjoint T := by
    refine IsSelfAdjoint.sub ?_ (isSelfAdjoint_real_smul_one β)
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hS.star_eq]
  have hTsq : 0 ≤ T ^ 2 := isSelfAdjoint_sq_nonneg hTsa
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (mul_pos hM hm)
  have hcoeff1 : (2 : ℂ) * ((α : ℂ) * (β : ℂ)) = ((M + m : ℝ) : ℂ) := by
    dsimp only [α, β]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1
    have hne : √(M * m) ≠ 0 := hβ_pos.ne'
    field_simp
  have hcoeff2 : (β : ℂ) * (β : ℂ) = ((M * m : ℝ) : ℂ) := by
    dsimp only [β]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hM hm).le]
  have hexp : T ^ 2 = (((α ^ 2 : ℝ) : ℂ) • S ^ 2) -
      (((M + m : ℝ) : ℂ) • S - ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
    ext x
    simp only [T, sq, mul_def, comp_apply, sub_apply, smul_apply, one_apply_eq_self,
      map_sub, map_smul, smul_sub, smul_smul, ← hcoeff1, ← hcoeff2]
    rw [← Complex.ofReal_mul, mul_comm (β : ℂ) (α : ℂ), ← one_add_one_eq_two, add_mul, one_mul,
      add_smul]
    abel
  rw [hexp] at hTsq
  exact sub_nonneg.mp hTsq

/-- Operator convexity of `t ↦ t ^ 2` for self-adjoint operators `X, Y` and `t ∈ [0, 1]`. -/
private lemma convex_comb_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {X Y : H →L[ℂ] H} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    (((1 - t : ℝ) : ℂ) • X + (t : ℂ) • Y) ^ 2 ≤
      ((1 - t : ℝ) : ℂ) • X ^ 2 + (t : ℂ) • Y ^ 2 := by
  have hdiff_sa : IsSelfAdjoint (X - Y) := hX.sub hY
  have hsq_nn : 0 ≤ (X - Y) ^ 2 := isSelfAdjoint_sq_nonneg hdiff_sa
  have hwt_nn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have hrem_nn : 0 ≤ ((t * (1 - t) : ℝ) : ℂ) • (X - Y) ^ 2 := by
    change 0 ≤ (t * (1 - t)) • (X - Y) ^ 2
    exact smul_nonneg hwt_nn hsq_nn
  have hid : ((1 - t : ℝ) : ℂ) • X ^ 2 + (t : ℂ) • Y ^ 2 -
      (((1 - t : ℝ) : ℂ) • X + (t : ℂ) • Y) ^ 2 =
      ((t * (1 - t) : ℝ) : ℂ) • (X - Y) ^ 2 := by
    ext x
    simp only [sq, mul_def, comp_apply, add_apply, sub_apply, smul_apply, map_add, map_sub,
      map_smul, smul_add, smul_smul]
    set a : ℂ := ((1 - t : ℝ) : ℂ)
    set b : ℂ := (t : ℂ)
    have hab : a + b = 1 := by
      dsimp only [a, b]
      push_cast
      ring
    have ha1 : a - a * a = b * a := by
      calc a - a * a = a * (1 - a) := by ring
        _ = a * b := by
            rw [← hab]
            ring
        _ = b * a := mul_comm a b
    have hb1 : b - b * b = b * a := by
      calc b - b * b = b * (1 - b) := by ring
        _ = b * a := by
            rw [← hab]
            ring
    have hcoeff : ((t * (1 - t) : ℝ) : ℂ) = b * a := by
      dsimp only [a, b]
      push_cast
      ring
    rw [hcoeff, show a * a = a - b * a by linear_combination -ha1,
      show b * b = b - b * a by linear_combination -hb1, mul_comm a b]
    module
  exact sub_nonneg.mp (hid ▸ hrem_nn)

/-- Operator norm of an off-diagonal `2 × 2` block operator `[[0, X], [Y†, 0]]`. -/
private lemma opNorm_blockOp_offDiag (X Y : H →L[ℂ] H) :
    ‖blockOp (0 : H →L[ℂ] H) X (Y†) (0 : H →L[ℂ] H)‖ = max ‖X‖ ‖Y‖ := by
  set M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    blockOp (0 : H →L[ℂ] H) X (Y†) (0 : H →L[ℂ] H)
  have hX_le : ‖X‖ ≤ ‖M‖ := by
    refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have h1 := M.le_opNorm (WithLp.toLp 2 ((0 : H), y))
    have hn1 : ‖WithLp.toLp 2 ((0 : H), y)‖ = ‖y‖ := by simp
    have hn2 : ‖M (WithLp.toLp 2 ((0 : H), y))‖ = ‖X y‖ := by
      simp [M, blockOp_apply]
    rwa [hn1, hn2] at h1
  have hY_le : ‖Y‖ ≤ ‖M‖ := by
    rw [← adjoint.norm_map Y]
    refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h1 := M.le_opNorm (WithLp.toLp 2 (x, (0 : H)))
    have hn1 : ‖WithLp.toLp 2 (x, (0 : H))‖ = ‖x‖ := by simp
    have hn2 : ‖M (WithLp.toLp 2 (x, (0 : H)))‖ = ‖(Y†) x‖ := by
      simp [M, blockOp_apply]
    rwa [hn1, hn2] at h1
  have hle : ‖M‖ ≤ max ‖X‖ ‖Y‖ := by
    refine opNorm_le_bound _ (le_max_of_le_left (norm_nonneg X)) fun z ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_max_of_le_left (norm_nonneg X)) (norm_nonneg z))).mp ?_
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [M, blockOp_apply, zero_apply, zero_add, add_zero, WithLp.toLp_fst, WithLp.toLp_snd]
    have h1 : ‖X z.snd‖ ^ 2 ≤ max ‖X‖ ‖Y‖ ^ 2 * ‖z.snd‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((X.le_opNorm z.snd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        2
    have h2 : ‖(Y†) z.fst‖ ^ 2 ≤ max ‖X‖ ‖Y‖ ^ 2 * ‖z.fst‖ ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖(Y†) z.fst‖ ≤ ‖Y†‖ * ‖z.fst‖ := (Y†).le_opNorm z.fst
        _ = ‖Y‖ * ‖z.fst‖ := by rw [adjoint.norm_map]
        _ ≤ max ‖X‖ ‖Y‖ * ‖z.fst‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    nlinarith
  exact le_antisymm hle (max_le hX_le hY_le)

end OperatorHelpers

section Theorem2_1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 2.1(i)**: for `m, M > 0`, if `C_{M,m}(A)` is accretive, then
`|A| ≤ ((M + m) / (2 * √(M * m))) • ℜ A`. -/
theorem modulus_le_kantorovich_realPart {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) :
    A.modulus ≤ (((M + m) / (2 * √(M * m)) : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H) := by
  have hprod_nn : 0 ≤ M * m := (mul_pos hM hm).le
  have hden_pos : 0 < 2 * √(M * m) := by positivity
  have h1 : (2 * √(M * m)) • A.modulus ≤
      ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) + A.modulus ^ 2 :=
    two_mul_sqrt_smul_le_smul_one_add_sq hprod_nn A.isSelfAdjoint_modulus
  have h2 : ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) + A.modulus ^ 2 ≤
      (M + m) • (ℜ A : H →L[ℂ] H) := by
    change ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) + A.modulus ^ 2 ≤
      ((M + m : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H)
    rw [smul_realPart_eq_realPart_accretiveTransform_add M m A]
    have hle := add_le_add_right ((isAccretive_iff_realPart_nonneg _).mp hC)
      (((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) + A.modulus ^ 2)
    simpa [add_assoc] using hle
  have h3 := h1.trans h2
  have h4 := smul_le_smul_of_nonneg_left h3 (inv_nonneg.mpr hden_pos.le)
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul, ← div_eq_inv_mul,
    ← Complex.coe_smul] at h4
  exact h4

/-- **Theorem 2.1(ii)**: for `m, M > 0`, if `C_{M,m}(Complex.I • A†)` is accretive,
then `|A†| ≤ ((M + m) / (2 * √(M * m))) • ℑ A`. -/
theorem adjoint_modulus_le_kantorovich_imaginaryPart {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m (Complex.I • A†))) :
    (A†).modulus ≤ (((M + m) / (2 * √(M * m)) : ℝ) : ℂ) • (ℑ A : H →L[ℂ] H) := by
  have h := modulus_le_kantorovich_realPart hm hM hC
  simpa only [modulus_I_smul_adjoint, realPart_I_smul_adjoint] using h

/-- **Theorem 2.1(iii)**: for `m, M > 0`, if `A` is invertible (`IsUnit A`) and
`C_{M,m}(A⁻¹)` is accretive, then `|A⁻¹| ≤ ((M + m) / (2 * √(M * m))) • ℜ (A⁻¹)`. -/
theorem modulus_inv_le_kantorovich_realPart_inv {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hu : IsUnit A)
    (hC : IsAccretive (accretiveTransform M m (↑hu.unit⁻¹ : H →L[ℂ] H))) :
    (↑hu.unit⁻¹ : H →L[ℂ] H).modulus ≤
      (((M + m) / (2 * √(M * m)) : ℝ) : ℂ) • (ℜ (↑hu.unit⁻¹ : H →L[ℂ] H) : H →L[ℂ] H) :=
  modulus_le_kantorovich_realPart hm hM hC

end Theorem2_1

section Theorem2_2_And_Cor2_1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 2.2**: for `m, M > 0` and `S, T : H →L[ℂ] H`, if
`C_{M,m}([[0, S], [T†, 0]])` is accretive, then
`‖S‖ + ‖T‖ + |‖S‖ - ‖T‖| ≤ ((M + m) / (2 * √(M * m))) * ‖S + T‖`. -/
theorem norm_add_norm_add_abs_sub_le {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {S T : H →L[ℂ] H}
    (hC : IsAccretive (accretiveTransform M m (blockOp (0 : H →L[ℂ] H) S (T†) 0))) :
    ‖S‖ + ‖T‖ + |‖S‖ - ‖T‖| ≤ ((M + m) / (2 * √(M * m))) * ‖S + T‖ := by
  generalize hA_def : blockOp (0 : H →L[ℂ] H) S (T†) 0 = A at hC ⊢
  have h1 : A.modulus ≤ ((M + m) / (2 * √(M * m))) • (ℜ A : _) :=
    modulus_le_kantorovich_realPart hm hM hC
  have hc_nn : 0 ≤ (M + m) / (2 * √(M * m)) := by positivity
  have hnorm : ‖A‖ ≤ ((M + m) / (2 * √(M * m))) * ‖(ℜ A : _)‖ := by
    have hn := norm_le_norm_of_nonneg_le A.modulus_nonneg h1
    rwa [A.norm_modulus, norm_smul, Real.norm_of_nonneg hc_nn] at hn
  have hA_norm : ‖A‖ = max ‖S‖ ‖T‖ := by
    rw [← hA_def]
    exact opNorm_blockOp_offDiag S T
  have hA_adj : A† = blockOp (0 : H →L[ℂ] H) T (S†) 0 := by
    rw [← hA_def]
    simp [adjoint_blockOp]
  have hA_add : A + A† = blockOp (0 : H →L[ℂ] H) (S + T) ((S + T)†) 0 := by
    rw [hA_adj, ← hA_def, ← blockOp_add, add_zero, map_add, add_comm (T†) (S†)]
  have h2re : (2 : ℝ) • (ℜ A : _) = A + A† := by
    rw [realPart_apply_coe, star_eq_adjoint, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have hre_norm : 2 * ‖(ℜ A : _)‖ = ‖S + T‖ := by
    have hn1 : 2 * ‖(ℜ A : _)‖ = ‖A + A†‖ := by
      rw [← h2re, norm_smul, Real.norm_ofNat]
      rfl
    have hn2 : ‖A + A†‖ = ‖S + T‖ := by
      rw [hA_add, opNorm_blockOp_offDiag, max_self]
    rw [hn1, hn2]
  have hmax : ‖S‖ + ‖T‖ + |‖S‖ - ‖T‖| = 2 * max ‖S‖ ‖T‖ := by
    rcases le_total ‖S‖ ‖T‖ with hST | hTS
    · rw [max_eq_right hST, abs_of_nonpos (sub_nonpos.mpr hST)]
      linarith
    · rw [max_eq_left hTS, abs_of_nonneg (sub_nonneg.mpr hTS)]
      linarith
  rw [hmax, ← hA_norm]
  calc 2 * ‖A‖
      ≤ 2 * (((M + m) / (2 * √(M * m))) * ‖(ℜ A : _)‖) :=
        mul_le_mul_of_nonneg_left hnorm zero_le_two
    _ = ((M + m) / (2 * √(M * m))) * (2 * ‖(ℜ A : _)‖) := by ring
    _ = ((M + m) / (2 * √(M * m))) * ‖S + T‖ := by rw [hre_norm]

/-- **Corollary 2.1(i)** (repaired upper bound): for `m, M > 0`, if `C_{M,m}(A)` is accretive, then
`|A| - ℜ A ≤ ((√M - √m)^2 / (M + m) * ‖A‖) • 1`. -/
theorem modulus_sub_realPart_le {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) :
    A.modulus - (ℜ A : H →L[ℂ] H) ≤
      ((((√M - √m) ^ 2 / (M + m) * ‖A‖ : ℝ)) : ℂ) • (1 : H →L[ℂ] H) := by
  have h1 : A.modulus ≤ ((M + m) / (2 * √(M * m))) • (ℜ A : H →L[ℂ] H) :=
    modulus_le_kantorovich_realPart hm hM hC
  have hα_pos : 0 < (M + m) / (2 * √(M * m)) := by positivity
  have hre_ge : ((2 * √(M * m) / (M + m) : ℝ)) • A.modulus ≤ (ℜ A : H →L[ℂ] H) := by
    have hsmul := smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
    rw [smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul, inv_div] at hsmul
    exact hsmul
  have hcoeff_eq : 1 - 2 * √(M * m) / (M + m) = (√M - √m) ^ 2 / (M + m) := by
    have hne : M + m ≠ 0 := by positivity
    rw [Real.sqrt_mul hM.le]
    field_simp
    nlinarith [Real.sq_sqrt hM.le, Real.sq_sqrt hm.le]
  have hcoeff_nn : 0 ≤ (√M - √m) ^ 2 / (M + m) := by positivity
  have hmod_le : A.modulus ≤ ‖A‖ • (1 : H →L[ℂ] H) := by
    rw [← Complex.coe_smul]
    simpa only [norm_modulus] using le_opNorm_smul_one_of_nonneg A.modulus_nonneg
  calc A.modulus - (ℜ A : H →L[ℂ] H)
      ≤ A.modulus - ((2 * √(M * m) / (M + m) : ℝ)) • A.modulus := sub_le_sub_left hre_ge _
    _ = ((1 - 2 * √(M * m) / (M + m) : ℝ)) • A.modulus := by
        rw [sub_smul, one_smul]
    _ = (((√M - √m) ^ 2 / (M + m) : ℝ)) • A.modulus := by rw [hcoeff_eq]
    _ ≤ (((√M - √m) ^ 2 / (M + m) : ℝ)) • (‖A‖ • (1 : H →L[ℂ] H)) :=
        smul_le_smul_of_nonneg_left hmod_le hcoeff_nn
    _ = ((((√M - √m) ^ 2 / (M + m) * ‖A‖ : ℝ)) : ℂ) • (1 : H →L[ℂ] H) := by
        rw [smul_smul, Complex.coe_smul]

/-- **Corollary 2.1(ii)** (repaired upper bound): for `m, M > 0`, if `C_{M,m}(Complex.I • A†)` is
accretive, then `|A†| - ℑ A ≤ ((√M - √m)^2 / (M + m) * ‖A‖) • 1`. -/
theorem adjoint_modulus_sub_imaginaryPart_le {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m (Complex.I • A†))) :
    (A†).modulus - (ℑ A : H →L[ℂ] H) ≤
      ((((√M - √m) ^ 2 / (M + m) * ‖A‖ : ℝ)) : ℂ) • (1 : H →L[ℂ] H) := by
  have h := modulus_sub_realPart_le hm hM hC
  have hnorm : ‖Complex.I • A†‖ = ‖A‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, adjoint.norm_map]
  simpa only [modulus_I_smul_adjoint, realPart_I_smul_adjoint, hnorm] using h

/-- **Corollary 2.1(iii)** (repaired upper bound): for `m, M > 0`, if `A` is invertible and
`C_{M,m}(A⁻¹)` is accretive, then `|A⁻¹| - ℜ(A⁻¹) ≤ ((√M - √m)^2 / (M + m) * ‖A⁻¹‖) • 1`. -/
theorem modulus_inv_sub_realPart_inv_le {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hu : IsUnit A)
    (hC : IsAccretive (accretiveTransform M m (↑hu.unit⁻¹ : H →L[ℂ] H))) :
    (↑hu.unit⁻¹ : H →L[ℂ] H).modulus - (ℜ (↑hu.unit⁻¹ : H →L[ℂ] H) : H →L[ℂ] H) ≤
      ((((√M - √m) ^ 2 / (M + m) * ‖(↑hu.unit⁻¹ : H →L[ℂ] H)‖ : ℝ)) : ℂ) •
        (1 : H →L[ℂ] H) :=
  modulus_sub_realPart_le hm hM hC

end Theorem2_2_And_Cor2_1

section Theorem2_3_And_Theorem2_4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 2.3**: for `m, M > 0` and `0 ≤ t ≤ 1`, if `C_{M,m}(A)` and `C_{M,m}(Complex.I • A†)`
are accretive, then
`(1 - t) • |A†| + t • |A| ≤ ((M + m) / (2 * √(M * m))) • ((1 - t) • ℑ A + t • ℜ A)`. -/
theorem convex_comb_adjoint_modulus_modulus_le {M m t : ℝ} (hm : 0 < m) (hM : 0 < M)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {A : H →L[ℂ] H}
    (hC1 : IsAccretive (accretiveTransform M m A))
    (hC2 : IsAccretive (accretiveTransform M m (Complex.I • A†))) :
    ((1 - t : ℝ) : ℂ) • (A†).modulus + (t : ℂ) • A.modulus ≤
      (((M + m) / (2 * √(M * m)) : ℝ) : ℂ) •
        (((1 - t : ℝ) : ℂ) • (ℑ A : H →L[ℂ] H) + (t : ℂ) • (ℜ A : H →L[ℂ] H)) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hprod_nn : 0 ≤ M * m := (mul_pos hM hm).le
  have hden_pos : 0 < 2 * √(M * m) := by positivity
  have hA_bound : (M * m) • (1 : H →L[ℂ] H) + A.modulus ^ 2 ≤
      (M + m) • (ℜ A : H →L[ℂ] H) := by
    rw [← Complex.coe_smul (M * m), ← Complex.coe_smul (M + m),
      smul_realPart_eq_realPart_accretiveTransform_add M m A]
    have hle := add_le_add_right ((isAccretive_iff_realPart_nonneg _).mp hC1)
      (((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) + A.modulus ^ 2)
    simpa [add_assoc] using hle
  have hAadj_bound : (M * m) • (1 : H →L[ℂ] H) + (A†).modulus ^ 2 ≤
      (M + m) • (ℑ A : H →L[ℂ] H) := by
    rw [← Complex.coe_smul (M * m), ← Complex.coe_smul (M + m)]
    have h := smul_realPart_eq_realPart_accretiveTransform_add M m (Complex.I • A†)
    rw [modulus_I_smul_adjoint, realPart_I_smul_adjoint] at h
    rw [h]
    have hle := add_le_add_right ((isAccretive_iff_realPart_nonneg _).mp hC2)
      (((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) + (A†).modulus ^ 2)
    simpa [add_assoc] using hle
  have hs1 := smul_le_smul_of_nonneg_left hAadj_bound h1t
  have hs2 := smul_le_smul_of_nonneg_left hA_bound ht0
  have hcomb : ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
      (((1 - t : ℝ) : ℂ) • (A†).modulus ^ 2 + (t : ℂ) • A.modulus ^ 2) ≤
      (M + m) •
        (((1 - t : ℝ) : ℂ) • (ℑ A : H →L[ℂ] H) + (t : ℂ) • (ℜ A : H →L[ℂ] H)) := by
    have hsum := add_le_add hs1 hs2
    have hlhs : (1 - t) • ((M * m) • (1 : H →L[ℂ] H) + (A†).modulus ^ 2) +
        t • ((M * m) • (1 : H →L[ℂ] H) + A.modulus ^ 2) =
        ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
          (((1 - t : ℝ) : ℂ) • (A†).modulus ^ 2 + (t : ℂ) • A.modulus ^ 2) := by
      have hsc : ((1 - t) * (M * m)) • (1 : H →L[ℂ] H) + (t * (M * m)) • (1 : H →L[ℂ] H) =
          (M * m) • (1 : H →L[ℂ] H) := by
        rw [← add_smul]
        congr 1
        ring
      rw [smul_add, smul_add, smul_smul, smul_smul, ← add_assoc,
        add_assoc (((1 - t) * (M * m)) • (1 : H →L[ℂ] H)),
        add_comm ((1 - t) • (A†).modulus ^ 2), ← add_assoc, hsc,
        ← Complex.coe_smul (M * m), ← Complex.coe_smul (1 - t), ← Complex.coe_smul t,
        add_assoc]
    have hrhs : (1 - t) • ((M + m) • (ℑ A : H →L[ℂ] H)) +
        t • ((M + m) • (ℜ A : H →L[ℂ] H)) =
        (M + m) •
          (((1 - t : ℝ) : ℂ) • (ℑ A : H →L[ℂ] H) + (t : ℂ) • (ℜ A : H →L[ℂ] H)) := by
      rw [smul_comm (1 - t) (M + m), smul_comm t (M + m), ← smul_add,
        ← Complex.coe_smul (1 - t), ← Complex.coe_smul t]
    rwa [hlhs, hrhs] at hsum
  set Z : H →L[ℂ] H := ((1 - t : ℝ) : ℂ) • (A†).modulus + (t : ℂ) • A.modulus
  have hZsa : IsSelfAdjoint Z := by
    dsimp only [Z]
    refine IsSelfAdjoint.add ?_ ?_
    · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
        (A†).isSelfAdjoint_modulus.star_eq]
    · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
        A.isSelfAdjoint_modulus.star_eq]
  have hamgm : (2 * √(M * m)) • Z ≤
      ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) + Z ^ 2 :=
    two_mul_sqrt_smul_le_smul_one_add_sq hprod_nn hZsa
  have hconv : ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) + Z ^ 2 ≤
      ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
        (((1 - t : ℝ) : ℂ) • (A†).modulus ^ 2 + (t : ℂ) • A.modulus ^ 2) :=
    add_le_add le_rfl (convex_comb_sq_le ht0 ht1 (A†).isSelfAdjoint_modulus A.isSelfAdjoint_modulus)
  have hchain := (hamgm.trans hconv).trans hcomb
  have hfinal := smul_le_smul_of_nonneg_left hchain (inv_nonneg.mpr hden_pos.le)
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul, ← div_eq_inv_mul,
    ← Complex.coe_smul] at hfinal
  exact hfinal

/-- **Theorem 2.4(i)**: for `m, M > 0`, if `C_{M,m}(A)` is accretive, then
`|A|^2 ≤ ((M + m) / (2 * √(M * m)))^2 • (ℜ A)^2`. -/
theorem modulus_sq_le_kantorovich_realPart_sq {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) :
    A.modulus ^ 2 ≤
      ((((M + m) / (2 * √(M * m))) ^ 2 : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H) ^ 2 := by
  have h1 : A.modulus ^ 2 ≤
      ((M + m : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H) - ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have heq := smul_realPart_eq_realPart_accretiveTransform_add M m A
    refine sub_nonneg.mp ?_
    have hdiff : ((M + m : ℝ) : ℂ) • (ℜ A : H →L[ℂ] H) -
        ((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) - A.modulus ^ 2 =
        (ℜ (accretiveTransform M m A) : H →L[ℂ] H) := by
      rw [heq]
      abel
    rw [hdiff]
    exact (isAccretive_iff_realPart_nonneg _).mp hC
  exact h1.trans (smul_sub_smul_one_le_kantorovich_sq hm hM (ℜ A).2)

/-- **Theorem 2.4(ii)**: for `m, M > 0`, if `C_{M,m}(Complex.I • A†)` is accretive,
then `|A†|^2 ≤ ((M + m) / (2 * √(M * m)))^2 • (ℑ A)^2`. -/
theorem adjoint_modulus_sq_le_kantorovich_imaginaryPart_sq {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m (Complex.I • A†))) :
    (A†).modulus ^ 2 ≤
      ((((M + m) / (2 * √(M * m))) ^ 2 : ℝ) : ℂ) • (ℑ A : H →L[ℂ] H) ^ 2 := by
  have h := modulus_sq_le_kantorovich_realPart_sq hm hM hC
  simpa only [modulus_I_smul_adjoint, realPart_I_smul_adjoint] using h

/-- **Theorem 2.4(iii)**: for `m, M > 0`, if `A` is invertible and `C_{M,m}(A⁻¹)` is
accretive, then `|A⁻¹|^2 ≤ ((M + m) / (2 * √(M * m)))^2 • (ℜ (A⁻¹))^2`. -/
theorem modulus_inv_sq_le_kantorovich_realPart_inv_sq {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hu : IsUnit A)
    (hC : IsAccretive (accretiveTransform M m (↑hu.unit⁻¹ : H →L[ℂ] H))) :
    (↑hu.unit⁻¹ : H →L[ℂ] H).modulus ^ 2 ≤
      ((((M + m) / (2 * √(M * m))) ^ 2 : ℝ) : ℂ) •
        (ℜ (↑hu.unit⁻¹ : H →L[ℂ] H) : H →L[ℂ] H) ^ 2 :=
  modulus_sq_le_kantorovich_realPart_sq hm hM hC

end Theorem2_3_And_Theorem2_4

end Papers.arxiv_2204_07618
