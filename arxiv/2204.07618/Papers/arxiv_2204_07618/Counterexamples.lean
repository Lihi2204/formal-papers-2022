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
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Papers.arxiv_2204_07618.NumericalRadius
public import Papers.arxiv_2204_07618.ReverseOperatorInequalities

import PaperLib.Analysis.InnerProductSpace.BlockPositivity

/-!
# Source Discrepancy Counterexamples and Vacuity Checks for arXiv:2204.07618v2

This module provides explicit, machine-checked counterexamples on the two-dimensional complex
Hilbert space `WithLp 2 (ℂ × ℂ)` demonstrating why four printed inequalities in Gümüş, Moradi,
and Sababheh (*Operator inequalities via accretive transforms*, `arXiv:2204.07618v2`) require the
repairs documented under `## Formalization Notes` in `Papers/arxiv_2204_07618/README.md`, together
with a vacuity check for Theorem 2.2:

1. **Corollary 2.1(i)–(iii)** (`erratum_cor_2_1_part_i_counterexample`,
   `erratum_cor_2_1_part_ii_counterexample`, `erratum_cor_2_1_part_iii_counterexample`):
   the left-hand lower bound `0 ≤ |A| - ℜ A` (and analogously for `|A†| - ℑ A` and
   `|A⁻¹| - ℜ(A⁻¹)`) fails for non-normal operators satisfying all standing and local
   hypotheses (`0 < m < M`, invertibility, and strict accretivity of $C_{M,m}$).
2. **Remark ** (`erratum_remark_ned_bhakit_counterexample`):
   the middle inequalities comparing `4 * ‖|A| ∘L (ℜ A)⁻² ∘L |A|‖` with
   `‖|A| ∘L (ℜ A)⁻¹ + (ℜ A)⁻¹ ∘L |A|‖ ^ 2` (and their consequences for `(ℜ A)⁻²` and `(ℜ A)^2`)
   fail when `|A|` and `ℜ A` do not commute.
3. **Corollary 2.3(i)–(ii)** (`erratum_cor_2_3_part_i_counterexample`,
   `erratum_cor_2_3_part_ii_counterexample`):
   the printed numerator `(M - m)^2` in `ℜ A - |A| ≤ ((M - m)^2 / (2 * √(M * m))) * ‖A‖ • 1`
   (and analogously for `ℑ A - |A†|`) fails when `√M + √m < 1`; the repaired bound replaces
   `(M - m)^2` by `(√M - √m)^2`.
4. **Theorem 3.3(ii) and Corollary 3.2**
   (`erratum_thm_3_3_part_ii_and_cor_3_2_counterexample`):
   both statements print `B† ∘L A` instead of `B ∘L A†`; with `B† ∘L A` as printed, both
   inequalities fail even for scalar multiples of the identity with strictly accretive
   $C_{M,m}(A)$ and $C_{M,m}(\mathrm{i}A)$.
5. **Theorem 2.2 vacuity** (`not_isAccretive_accretiveTransform_offDiag`):
   for `0 < m, M` on any nontrivial Hilbert space, `C_{M,m}([[0, S], [T†, 0]])` is never
   accretive.

## Main declarations

- `Papers.arxiv_2204_07618.erratum_cor_2_1_part_i_counterexample`
- `Papers.arxiv_2204_07618.erratum_cor_2_1_part_ii_counterexample`
- `Papers.arxiv_2204_07618.erratum_cor_2_1_part_iii_counterexample`
- `Papers.arxiv_2204_07618.erratum_remark_ned_bhakit_counterexample`
- `Papers.arxiv_2204_07618.erratum_cor_2_3_part_i_counterexample`
- `Papers.arxiv_2204_07618.erratum_cor_2_3_part_ii_counterexample`
- `Papers.arxiv_2204_07618.erratum_thm_3_3_part_ii_and_cor_3_2_counterexample`
- `Papers.arxiv_2204_07618.not_isAccretive_accretiveTransform_offDiag`

## Source correspondence

- `main.tex`:
  - Theorem 2.2  (lines 155–162).
  - Corollary 2.1 (lines 187–199).
  - Remark  (lines 315–338).
  - Corollary 2.3 (lines 384–395).
  - Theorem 3.3(ii)  (lines 509–511) and Corollary 3.2 (lines 545–550).

## Formalization Notes

See `## Formalization Notes` in `Papers/arxiv_2204_07618/README.md` for full mathematical
discussion.
-/

public section

open scoped InnerProduct InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2204_07618

open ContinuousLinearMap

section CounterexampleHelpers

private abbrev H2 := WithLp 2 (ℂ × ℂ)

private noncomputable def mat2 (a b c d : ℂ) : H2 →L[ℂ] H2 :=
  blockOp (a • (1 : ℂ →L[ℂ] ℂ)) (b • (1 : ℂ →L[ℂ] ℂ))
    (c • (1 : ℂ →L[ℂ] ℂ)) (d • (1 : ℂ →L[ℂ] ℂ))

private lemma mat2_apply (a b c d : ℂ) (x : H2) :
    mat2 a b c d x = WithLp.toLp 2 (a * x.fst + b * x.snd, c * x.fst + d * x.snd) :=
  rfl

private lemma mat2_ext {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ := by
  rw [ha, hb, hc, hd]

private lemma mat2_one : (1 : H2 →L[ℂ] H2) = mat2 1 0 0 1 := by
  rw [mat2, one_smul, zero_smul, blockOp_one]

private lemma mat2_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  rw [mat2, mat2, mat2, ← blockOp_add, add_smul, add_smul, add_smul, add_smul]

private lemma mat2_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  rw [mat2, mat2, mat2, ← blockOp_sub, sub_smul, sub_smul, sub_smul, sub_smul]

private lemma mat2_smul (r a b c d : ℂ) :
    r • mat2 a b c d = mat2 (r * a) (r * b) (r * c) (r * d) := by
  rw [mat2, mat2, ← blockOp_smul, smul_smul, smul_smul, smul_smul, smul_smul]

private lemma smul_one_comp_smul_one (x y : ℂ) :
    (x • (1 : ℂ →L[ℂ] ℂ)) ∘L (y • (1 : ℂ →L[ℂ] ℂ)) = (x * y) • (1 : ℂ →L[ℂ] ℂ) := by
  ext
  simp only [comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul]
  ring

private lemma mat2_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ ∘L mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  rw [mat2, mat2, mat2, blockOp_comp_blockOp]
  simp only [smul_one_comp_smul_one, ← add_smul]

private lemma adjoint_mat2 (a b c d : ℂ) :
    (mat2 a b c d)† =
      mat2 (starRingEnd ℂ a) (starRingEnd ℂ c) (starRingEnd ℂ b) (starRingEnd ℂ d) := by
  dsimp only [mat2]
  rw [adjoint_blockOp]
  simp [← star_eq_adjoint, star_smul]

private lemma adjoint_mat2_real (a b c d : ℝ) :
    (mat2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ))† =
      mat2 (a : ℂ) (c : ℂ) (b : ℂ) (d : ℂ) := by
  rw [adjoint_mat2, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal]

private lemma isSelfAdjoint_mat2_symm (a b d : ℝ) :
    IsSelfAdjoint (mat2 (a : ℂ) (b : ℂ) (b : ℂ) (d : ℂ)) := by
  rw [IsSelfAdjoint, star_eq_adjoint, adjoint_mat2_real]

private lemma inner_mat2_apply (a b c d : ℂ) (y x : H2) :
    ⟪y, mat2 a b c d x⟫_ℂ =
      starRingEnd ℂ y.fst * (a * x.fst + b * x.snd) +
        starRingEnd ℂ y.snd * (c * x.fst + d * x.snd) := by
  dsimp only [mat2]
  rw [inner_blockOp_apply]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply]
  ring

private lemma re_inner_right_mat2_real (a b c d : ℝ) (x : H2) :
    RCLike.re ⟪x, mat2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) x⟫_ℂ =
      a * (x.fst.re ^ 2 + x.fst.im ^ 2) +
        (b + c) * (x.fst.re * x.snd.re + x.fst.im * x.snd.im) +
        d * (x.snd.re ^ 2 + x.snd.im ^ 2) := by
  rw [inner_mat2_apply]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.add_im,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma isPositive_mat2_symm {a b d : ℝ}
    (h : ∀ x : H2, 0 ≤ a * (x.fst.re ^ 2 + x.fst.im ^ 2) +
      (b + b) * (x.fst.re * x.snd.re + x.fst.im * x.snd.im) +
      d * (x.snd.re ^ 2 + x.snd.im ^ 2)) :
    IsPositive (mat2 (a : ℂ) (b : ℂ) (b : ℂ) (d : ℂ)) := by
  refine isPositive_def'.mpr ⟨isSelfAdjoint_mat2_symm a b d, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, inner_re_symm, re_inner_right_mat2_real]
  exact h x

private lemma accretiveTransform_mat2_real (M m a b c d : ℝ) :
    accretiveTransform M m (mat2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ)) =
      mat2 (((M - a) * (a - m) - c * c : ℝ) : ℂ) (((M - a) * b - c * (d - m) : ℝ) : ℂ)
        ((b * (m - a) + (M - d) * c : ℝ) : ℂ) (((M - d) * (d - m) - b * b : ℝ) : ℂ) := by
  rw [accretiveTransform_def, mat2_one, mat2_smul, mat2_smul, adjoint_mat2_real,
    mat2_sub, mat2_sub, mat2_comp]
  refine mat2_ext ?_ ?_ ?_ ?_
  · push_cast
    ring
  · push_cast
    ring
  · push_cast
    ring
  · push_cast
    ring

private lemma realPart_mat2_real (a b c d : ℝ) :
    (ℜ (mat2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ)) : H2 →L[ℂ] H2) =
      mat2 (a : ℂ) (((b + c) / 2 : ℝ) : ℂ) (((b + c) / 2 : ℝ) : ℂ) (d : ℂ) := by
  rw [realPart_apply_coe, ← Complex.coe_smul, star_eq_adjoint, adjoint_mat2_real,
    mat2_add, mat2_smul]
  refine mat2_ext ?_ ?_ ?_ ?_
  · push_cast
    ring
  · push_cast
    ring
  · push_cast
    ring
  · push_cast
    ring

private noncomputable def cor2_1Witness : H2 →L[ℂ] H2 :=
  mat2 ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ)

private noncomputable def cor2_1Modulus : H2 →L[ℂ] H2 :=
  mat2 ((2 / √5 : ℝ) : ℂ) ((1 / √5 : ℝ) : ℂ) ((1 / √5 : ℝ) : ℂ) ((3 / √5 : ℝ) : ℂ)

private lemma cor2_1Modulus_eq : cor2_1Witness.modulus = cor2_1Modulus := by
  symm
  refine eq_modulus_iff.mpr ⟨?_, ?_⟩
  · refine isPositive_mat2_symm fun x ↦ ?_
    have hid : (2 / √5 : ℝ) * (x.fst.re ^ 2 + x.fst.im ^ 2) +
        (1 / √5 + 1 / √5) * (x.fst.re * x.snd.re + x.fst.im * x.snd.im) +
        (3 / √5 : ℝ) * (x.snd.re ^ 2 + x.snd.im ^ 2) =
        (1 / √5 : ℝ) *
          (x.fst.re ^ 2 + x.fst.im ^ 2 +
            (x.fst.re + x.snd.re) ^ 2 + (x.fst.im + x.snd.im) ^ 2 +
            2 * (x.snd.re ^ 2 + x.snd.im ^ 2)) := by ring
    rw [hid]
    positivity
  · rw [cor2_1Modulus, cor2_1Witness, adjoint_mat2_real, mat2_comp, mat2_comp]
    have hsq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : (√5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine mat2_ext ?_ ?_ ?_ ?_
    · push_cast
      field_simp
      norm_cast
      rw [hsq5]
      norm_num
    · push_cast
      field_simp
      norm_cast
      rw [hsq5]
      norm_num
    · push_cast
      field_simp
      norm_cast
      rw [hsq5]
      norm_num
    · push_cast
      field_simp
      norm_cast
      rw [hsq5]
      norm_num

private lemma cor2_1Witness_accretiveTransform_isAccretive :
    IsAccretive (accretiveTransform 3 (1 / 5) cor2_1Witness) := by
  rw [PaperLib.ContinuousLinearMap.isAccretive_iff, cor2_1Witness, accretiveTransform_mat2_real]
  intro x
  rw [re_inner_right_mat2_real]
  have hsq : 0 ≤ (1 / 5 : ℝ) *
      (5 * (x.fst.re ^ 2 + x.fst.im ^ 2) +
        3 * ((x.fst.re + x.snd.re) ^ 2 + (x.fst.im + x.snd.im) ^ 2)) := by positivity
  linarith

private lemma not_nonneg_cor2_1Modulus_sub_realPart :
    ¬ (0 ≤ cor2_1Witness.modulus - (ℜ cor2_1Witness : H2 →L[ℂ] H2)) := by
  intro hle
  let e₀ : H2 := WithLp.toLp 2 ((1 : ℂ), 0)
  have h0 := re_inner_right_le_of_le (h := sub_nonneg.mp hle) e₀
  rw [cor2_1Modulus_eq, cor2_1Modulus, cor2_1Witness, realPart_mat2_real,
    re_inner_right_mat2_real, re_inner_right_mat2_real] at h0
  have he₀ : e₀.fst.re = 1 ∧ e₀.fst.im = 0 ∧ e₀.snd.re = 0 ∧ e₀.snd.im = 0 := by
    simp [e₀]
  rw [he₀.1, he₀.2.1, he₀.2.2.1, he₀.2.2.2] at h0
  have hlt : (2 / √5 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith

private lemma cor2_1Witness_isUnit : IsUnit cor2_1Witness := by
  refine isUnit_iff_exists.mpr ⟨mat2 ((1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ),
    ?_, ?_⟩
  · rw [cor2_1Witness, mul_def, mat2_comp, mat2_one]
    refine mat2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [cor2_1Witness, mul_def, mat2_comp, mat2_one]
    refine mat2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def nedBhakitWitness : H2 →L[ℂ] H2 :=
  mat2 ((1 : ℝ) : ℂ) ((-4 : ℝ) : ℂ) ((4 : ℝ) : ℂ) ((5 : ℝ) : ℂ)

private noncomputable def nedBhakitModulus : H2 →L[ℂ] H2 :=
  mat2 ((19 / 5 : ℝ) : ℂ) ((8 / 5 : ℝ) : ℂ) ((8 / 5 : ℝ) : ℂ) ((31 / 5 : ℝ) : ℂ)

private lemma nedBhakitModulus_eq : nedBhakitWitness.modulus = nedBhakitModulus := by
  symm
  refine eq_modulus_iff.mpr ⟨?_, ?_⟩
  · refine isPositive_mat2_symm fun x ↦ ?_
    have hsq : 0 ≤ (1 / 5 : ℝ) *
        (11 * (x.fst.re ^ 2 + x.fst.im ^ 2) +
          8 * ((x.fst.re + x.snd.re) ^ 2 + (x.fst.im + x.snd.im) ^ 2) +
          23 * (x.snd.re ^ 2 + x.snd.im ^ 2)) := by positivity
    linarith
  · rw [nedBhakitModulus, nedBhakitWitness, adjoint_mat2_real, mat2_comp, mat2_comp]
    refine mat2_ext ?_ ?_ ?_ ?_
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num

private lemma nedBhakitWitness_isUnit : IsUnit nedBhakitWitness := by
  refine isUnit_iff_exists.mpr ⟨mat2 ((5 / 21 : ℝ) : ℂ) ((4 / 21 : ℝ) : ℂ)
    ((-4 / 21 : ℝ) : ℂ) ((1 / 21 : ℝ) : ℂ), ?_, ?_⟩
  · rw [nedBhakitWitness, mul_def, mat2_comp, mat2_one]
    refine mat2_ext ?_ ?_ ?_ ?_
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
  · rw [nedBhakitWitness, mul_def, mat2_comp, mat2_one]
    refine mat2_ext ?_ ?_ ?_ ?_
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num

private lemma nedBhakitWitness_realPart_eq :
    (ℜ nedBhakitWitness : H2 →L[ℂ] H2) =
      mat2 ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((5 : ℝ) : ℂ) := by
  rw [nedBhakitWitness, realPart_mat2_real]
  refine mat2_ext rfl ?_ ?_ rfl
  · push_cast
    norm_num
  · push_cast
    norm_num

private lemma nedBhakitWitness_realPart_isUnit :
    IsUnit (ℜ nedBhakitWitness : H2 →L[ℂ] H2) := by
  rw [nedBhakitWitness_realPart_eq]
  refine isUnit_iff_exists.mpr ⟨mat2 ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ)
    ((0 : ℝ) : ℂ) ((1 / 5 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mul_def, mat2_comp, mat2_one]
    refine mat2_ext ?_ ?_ ?_ ?_
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
  · rw [mul_def, mat2_comp, mat2_one]
    refine mat2_ext ?_ ?_ ?_ ?_
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num

private lemma nedBhakitWitness_accretiveTransform_isAccretive :
    IsAccretive (accretiveTransform 100 (1 / 4) nedBhakitWitness) := by
  rw [PaperLib.ContinuousLinearMap.isAccretive_iff, nedBhakitWitness,
    accretiveTransform_mat2_real]
  intro x
  rw [re_inner_right_mat2_real]
  have hsq : 0 ≤ (169 / 4 : ℝ) * (x.fst.re ^ 2 + x.fst.im ^ 2) +
      16 * ((x.fst.re - x.snd.re) ^ 2 + (x.fst.im - x.snd.im) ^ 2) +
      (1677 / 4 : ℝ) * (x.snd.re ^ 2 + x.snd.im ^ 2) := by positivity
  linarith

end CounterexampleHelpers

section Counterexamples

/-- **Counterexample to Corollary 2.1(i)**: for `m = 1/5 < 3 = M` and `A = [[1, 1], [0, 1]]` on
`WithLp 2 (ℂ × ℂ)`, `C_{M,m}(A)` is accretive, yet `¬ (0 ≤ |A| - ℜ A)`. -/
theorem erratum_cor_2_1_part_i_counterexample :
    ∃ (m M : ℝ) (A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)),
      0 < m ∧ m < M ∧
      IsAccretive (accretiveTransform M m A) ∧
      ¬ (0 ≤ A.modulus - (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) :=
  ⟨1 / 5, 3, cor2_1Witness, by norm_num, by norm_num,
    cor2_1Witness_accretiveTransform_isAccretive, not_nonneg_cor2_1Modulus_sub_realPart⟩

/-- **Counterexample to Corollary 2.1(ii)**: for `m = 1/5 < 3 = M` and `B = Complex.I • A†` on
`WithLp 2 (ℂ × ℂ)`, `C_{M,m}(Complex.I • B†)` is accretive, yet `¬ (0 ≤ |B†| - ℑ B)`. -/
theorem erratum_cor_2_1_part_ii_counterexample :
    ∃ (m M : ℝ) (B : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)),
      0 < m ∧ m < M ∧
      IsAccretive (accretiveTransform M m (Complex.I • B†)) ∧
      ¬ (0 ≤ (B†).modulus - (ℑ B : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) := by
  refine ⟨1 / 5, 3, Complex.I • cor2_1Witness†, by norm_num, by norm_num, ?_, ?_⟩
  · have hid : Complex.I • (Complex.I • cor2_1Witness†)† = cor2_1Witness := by
      rw [← star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_I, star_eq_adjoint,
        adjoint_adjoint, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [hid]
    exact cor2_1Witness_accretiveTransform_isAccretive
  · have hadj : (Complex.I • cor2_1Witness†)† = (-Complex.I) • cor2_1Witness := by
      rw [← star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_I, star_eq_adjoint,
        adjoint_adjoint]
    have hmod : ((Complex.I • cor2_1Witness†)†).modulus = cor2_1Witness.modulus := by
      rw [hadj, neg_smul, modulus_neg, modulus_I_smul]
    have him : (ℑ (Complex.I • cor2_1Witness†) : H2 →L[ℂ] H2) =
        (ℜ cor2_1Witness : H2 →L[ℂ] H2) := by
      rw [imaginaryPart_I_smul, realPart_adjoint]
    rw [hmod, him]
    exact not_nonneg_cor2_1Modulus_sub_realPart

/-- **Counterexample to Corollary 2.1(iii)**: for `m = 1/5 < 3 = M` and `D = cor2_1Witness⁻¹` on
`WithLp 2 (ℂ × ℂ)`, `D` is invertible and `C_{M,m}(D⁻¹)` is accretive, yet
`¬ (0 ≤ |D⁻¹| - ℜ(D⁻¹))`. -/
theorem erratum_cor_2_1_part_iii_counterexample :
    ∃ (m M : ℝ) (D : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) (hu : IsUnit D),
      0 < m ∧ m < M ∧
      IsAccretive
        (accretiveTransform M m
          (↑(hu.unit⁻¹) : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) ∧
      ¬ (0 ≤ (↑(hu.unit⁻¹) : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).modulus -
        (ℜ (↑(hu.unit⁻¹) : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) :
          WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) := by
  let u := cor2_1Witness_isUnit.unit
  let hu : IsUnit (↑u⁻¹ : H2 →L[ℂ] H2) := ⟨u⁻¹, rfl⟩
  have hinv : (↑(hu.unit⁻¹) : H2 →L[ℂ] H2) = cor2_1Witness := by
    have hunit : hu.unit = u⁻¹ := Units.ext rfl
    rw [hunit, inv_inv]
    exact IsUnit.unit_spec cor2_1Witness_isUnit
  refine ⟨1 / 5, 3, (↑u⁻¹ : H2 →L[ℂ] H2), hu, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hinv]
    exact cor2_1Witness_accretiveTransform_isAccretive
  · rw [hinv]
    exact not_nonneg_cor2_1Modulus_sub_realPart

/-- **Counterexample to Remark **: for `m = 1/4 < 100 = M` and
`A = [[1, -4], [4, 5]]` on `WithLp 2 (ℂ × ℂ)`, `A` and `ℜ A` are invertible and `C_{M,m}(A)` is
accretive, yet all three middle inequalities comparing `‖|A| (ℜ A)⁻² |A|‖` with
`‖(|A| (ℜ A)⁻¹ + (ℜ A)⁻¹ |A|) / 2‖ ^ 2` fail. -/
theorem erratum_remark_ned_bhakit_counterexample :
    ∃ (m M : ℝ) (A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)),
      IsUnit A ∧
      IsUnit (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∧
      0 < m ∧ m < M ∧
      IsAccretive (accretiveTransform M m A) ∧
      ¬ (4 * ‖A.modulus ∘L
            ((Ring.inverse (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) ^ 2 :
              WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∘L A.modulus‖ ≤
          ‖A.modulus ∘L Ring.inverse (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) +
            Ring.inverse (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∘L A.modulus‖ ^ 2) ∧
      ¬ ((‖A.modulus ∘L
            ((Ring.inverse (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) ^ 2 :
              WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∘L A.modulus‖ : ℂ) •
          (Ring.inverse A.modulus) ^ 2 ≤
          (((‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) •
              (A.modulus ∘L Ring.inverse (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) +
                Ring.inverse (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∘L A.modulus)‖ ^ 2 :
              ℝ)) : ℂ) • (Ring.inverse A.modulus) ^ 2) ∧
      ¬ (((‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) •
              (A.modulus ∘L Ring.inverse (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) +
                Ring.inverse (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∘L A.modulus)‖ ^ 2)⁻¹ :
              ℂ) • A.modulus ^ 2 ≤
          (‖A.modulus ∘L
            ((Ring.inverse (ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) ^ 2 :
              WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∘L A.modulus‖⁻¹ : ℂ) •
            A.modulus ^ 2) := by
  let huR := nedBhakitWitness_realPart_isUnit
  set Rinv : H2 →L[ℂ] H2 := Ring.inverse (ℜ nedBhakitWitness : H2 →L[ℂ] H2)
  have hRinv_eq : Rinv =
      mat2 ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((1 / 5 : ℝ) : ℂ) := by
    have hmul : Rinv ∘L (ℜ nedBhakitWitness : H2 →L[ℂ] H2) = 1 :=
      Ring.inverse_mul_cancel _ huR
    have hright : (ℜ nedBhakitWitness : H2 →L[ℂ] H2) ∘L
        mat2 ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((1 / 5 : ℝ) : ℂ) = 1 := by
      rw [nedBhakitWitness_realPart_eq, mat2_comp, mat2_one]
      refine mat2_ext ?_ ?_ ?_ ?_
      · push_cast
        norm_num
      · push_cast
        norm_num
      · push_cast
        norm_num
      · push_cast
        norm_num
    calc Rinv = Rinv ∘L 1 := by rw [one_def, comp_id]
      _ = Rinv ∘L ((ℜ nedBhakitWitness : H2 →L[ℂ] H2) ∘L
            mat2 ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((1 / 5 : ℝ) : ℂ)) := by
            rw [← hright]
      _ = (Rinv ∘L (ℜ nedBhakitWitness : H2 →L[ℂ] H2)) ∘L
            mat2 ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((1 / 5 : ℝ) : ℂ) := by
            rw [comp_assoc]
      _ = mat2 ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((1 / 5 : ℝ) : ℂ) := by
            rw [hmul, one_def, id_comp]
  set P : H2 →L[ℂ] H2 := nedBhakitWitness.modulus ∘L (Rinv ^ 2) ∘L nedBhakitWitness.modulus
  set S : H2 →L[ℂ] H2 := nedBhakitWitness.modulus ∘L Rinv + Rinv ∘L nedBhakitWitness.modulus
  have hS_eq : S = mat2 ((38 / 5 : ℝ) : ℂ) ((48 / 25 : ℝ) : ℂ)
      ((48 / 25 : ℝ) : ℂ) ((62 / 25 : ℝ) : ℂ) := by
    dsimp only [S]
    rw [nedBhakitModulus_eq, hRinv_eq, nedBhakitModulus, mat2_comp, mat2_comp, mat2_add]
    refine mat2_ext ?_ ?_ ?_ ?_
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
  have hS_sa : IsSelfAdjoint S := by
    rw [hS_eq]
    exact isSelfAdjoint_mat2_symm (38 / 5) (48 / 25) (62 / 25)
  have hS_norm_le : ‖S‖ ≤ 206 / 25 := by
    refine hS_sa.opNorm_le_of_bounds (a := 0) (b := 206 / 25) le_rfl (by norm_num) ?_ ?_
    · rw [zero_smul, hS_eq]
      refine nonneg_iff_isPositive.mpr (isPositive_mat2_symm fun x ↦ ?_)
      have hsq : 0 ≤ (2 / 25 : ℝ) *
          (71 * (x.fst.re ^ 2 + x.fst.im ^ 2) +
            24 * ((x.fst.re + x.snd.re) ^ 2 + (x.fst.im + x.snd.im) ^ 2) +
            7 * (x.snd.re ^ 2 + x.snd.im ^ 2)) := by positivity
      linarith
    · rw [← Complex.coe_smul]
      refine sub_nonneg.mp ?_
      have hsub : ((206 / 25 : ℝ) : ℂ) • (1 : H2 →L[ℂ] H2) - S =
          mat2 ((16 / 25 : ℝ) : ℂ) ((-48 / 25 : ℝ) : ℂ)
            ((-48 / 25 : ℝ) : ℂ) ((144 / 25 : ℝ) : ℂ) := by
        rw [hS_eq, mat2_one, mat2_smul, mat2_sub]
        refine mat2_ext ?_ ?_ ?_ ?_
        · push_cast
          norm_num
        · push_cast
          norm_num
        · push_cast
          norm_num
        · push_cast
          norm_num
      rw [hsub]
      refine nonneg_iff_isPositive.mpr (isPositive_mat2_symm fun x ↦ ?_)
      have hsq : 0 ≤ (16 / 25 : ℝ) *
          ((x.fst.re - 3 * x.snd.re) ^ 2 + (x.fst.im - 3 * x.snd.im) ^ 2) := by positivity
      linarith
  have hP_ge : (441 / 25 : ℝ) ≤ ‖P‖ := by
    let v : H2 := WithLp.toLp 2 ((23 : ℂ), (11 : ℂ))
    have hv_ne : v ≠ 0 := by
      intro h0
      have hf := congrArg (fun z : H2 ↦ z.fst) h0
      simp [v] at hf
    have hPv : P v = ((441 / 25 : ℝ) : ℂ) • v := by
      dsimp only [P]
      rw [nedBhakitModulus_eq, hRinv_eq]
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · simp [nedBhakitModulus, sq, mul_def, mat2_apply, v]
        ring
      · simp [nedBhakitModulus, sq, mul_def, mat2_apply, v]
        ring
    have hle := P.le_opNorm v
    rw [hPv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv_ne)
  have hS_half_eq : ‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) • S‖ ^ 2 = (1 / 4 : ℝ) * ‖S‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring
  have hS_half_lt_P : ‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) • S‖ ^ 2 < ‖P‖ := by
    have hS2 : ‖S‖ ^ 2 ≤ (206 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg S) hS_norm_le 2
    rw [hS_half_eq]
    linarith
  refine ⟨1 / 4, 100, nedBhakitWitness, nedBhakitWitness_isUnit, huR,
    by norm_num, by norm_num, nedBhakitWitness_accretiveTransform_isAccretive, ?_, ?_, ?_⟩
  · intro hle
    have hS2 : ‖S‖ ^ 2 ≤ (206 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg S) hS_norm_le 2
    linarith
  · intro hle
    let e₀ : H2 := WithLp.toLp 2 ((1 : ℂ), 0)
    have hMinv_e₀ : Ring.inverse nedBhakitWitness.modulus e₀ =
        WithLp.toLp 2 (((31 / 105 : ℝ) : ℂ), ((-8 / 105 : ℝ) : ℂ)) := by
      have huM : IsUnit nedBhakitWitness.modulus := by
        rw [nedBhakitModulus_eq]
        refine isUnit_iff_exists.mpr ⟨mat2 ((31 / 105 : ℝ) : ℂ) ((-8 / 105 : ℝ) : ℂ)
          ((-8 / 105 : ℝ) : ℂ) ((19 / 105 : ℝ) : ℂ), ?_, ?_⟩
        · rw [nedBhakitModulus, mul_def, mat2_comp, mat2_one]
          refine mat2_ext ?_ ?_ ?_ ?_
          · push_cast
            norm_num
          · push_cast
            norm_num
          · push_cast
            norm_num
          · push_cast
            norm_num
        · rw [nedBhakitModulus, mul_def, mat2_comp, mat2_one]
          refine mat2_ext ?_ ?_ ?_ ?_
          · push_cast
            norm_num
          · push_cast
            norm_num
          · push_cast
            norm_num
          · push_cast
            norm_num
      have hmul : Ring.inverse nedBhakitWitness.modulus ∘L nedBhakitWitness.modulus = 1 :=
        Ring.inverse_mul_cancel _ huM
      have hMe₀ : nedBhakitWitness.modulus
          (WithLp.toLp 2 (((31 / 105 : ℝ) : ℂ), ((-8 / 105 : ℝ) : ℂ))) = e₀ := by
        rw [nedBhakitModulus_eq]
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · simp [nedBhakitModulus, mat2_apply, e₀]
          ring
        · simp [nedBhakitModulus, mat2_apply, e₀]
          ring
      calc Ring.inverse nedBhakitWitness.modulus e₀
          = (Ring.inverse nedBhakitWitness.modulus ∘L nedBhakitWitness.modulus)
              (WithLp.toLp 2 (((31 / 105 : ℝ) : ℂ), ((-8 / 105 : ℝ) : ℂ))) := by
            rw [← hMe₀]
            rfl
        _ = WithLp.toLp 2 (((31 / 105 : ℝ) : ℂ), ((-8 / 105 : ℝ) : ℂ)) := by
            rw [hmul]
            rfl
    have heval := re_inner_right_le_of_le hle e₀
    rw [smul_apply, smul_apply, inner_smul_right, inner_smul_right,
      RCLike.re_to_complex, RCLike.re_to_complex,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex] at heval
    change ‖P‖ * RCLike.re ⟪e₀, ((Ring.inverse nedBhakitWitness.modulus) ^ 2) e₀⟫_ℂ ≤
      ‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) • S‖ ^ 2 *
        RCLike.re ⟪e₀, ((Ring.inverse nedBhakitWitness.modulus) ^ 2) e₀⟫_ℂ at heval
    have hquad_pos : 0 < RCLike.re ⟪e₀, ((Ring.inverse nedBhakitWitness.modulus) ^ 2) e₀⟫_ℂ := by
      have hMinv_sa : IsSelfAdjoint (Ring.inverse nedBhakitWitness.modulus) :=
        nedBhakitWitness.isSelfAdjoint_modulus.ringInverse
      have hid : RCLike.re ⟪e₀, ((Ring.inverse nedBhakitWitness.modulus) ^ 2) e₀⟫_ℂ =
          ‖Ring.inverse nedBhakitWitness.modulus e₀‖ ^ 2 := by
        rw [sq, mul_def, comp_apply, ← hMinv_sa.adjoint_eq, adjoint_inner_right,
          hMinv_sa.adjoint_eq, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      rw [hid, hMinv_e₀, WithLp.prod_norm_sq_eq_of_L2]
      simp
      norm_num
    have hlt_mul := mul_lt_mul_of_pos_right hS_half_lt_P hquad_pos
    linarith
  · intro hle
    let e₀ : H2 := WithLp.toLp 2 ((1 : ℂ), 0)
    have heval := re_inner_right_le_of_le hle e₀
    rw [smul_apply, smul_apply, inner_smul_right, inner_smul_right,
      ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      RCLike.re_to_complex, RCLike.re_to_complex,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex] at heval
    change (‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) • S‖ ^ 2)⁻¹ *
        RCLike.re ⟪e₀, (nedBhakitWitness.modulus ^ 2) e₀⟫_ℂ ≤
      ‖P‖⁻¹ * RCLike.re ⟪e₀, (nedBhakitWitness.modulus ^ 2) e₀⟫_ℂ at heval
    have hM2_eq : nedBhakitWitness.modulus ^ 2 =
        mat2 ((17 : ℝ) : ℂ) ((16 : ℝ) : ℂ) ((16 : ℝ) : ℂ) ((41 : ℝ) : ℂ) := by
      rw [nedBhakitModulus_eq, sq, mul_def, nedBhakitModulus, mat2_comp]
      refine mat2_ext ?_ ?_ ?_ ?_
      · push_cast
        norm_num
      · push_cast
        norm_num
      · push_cast
        norm_num
      · push_cast
        norm_num
    have hM2_e₀ : RCLike.re ⟪e₀, (nedBhakitWitness.modulus ^ 2) e₀⟫_ℂ = 17 := by
      rw [hM2_eq, re_inner_right_mat2_real]
      simp [e₀]
    rw [hM2_e₀] at heval
    have hS_ne : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • S ≠ 0 := by
      intro h0
      have hv := DFunLike.congr_fun h0 e₀
      rw [hS_eq] at hv
      have hf := congrArg (fun z : H2 ↦ z.fst) hv
      simp [mat2_apply, e₀] at hf
    have hS_half_pos : 0 < ‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) • S‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hS_ne)
    have hinv_lt : ‖P‖⁻¹ < (‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) • S‖ ^ 2)⁻¹ :=
      inv_strictAnti₀ hS_half_pos hS_half_lt_P
    linarith

private noncomputable def cor2_3Witness : H2 →L[ℂ] H2 :=
  mat2 ((0 : ℝ) : ℂ) ((4 / 100 : ℝ) : ℂ) ((1 / 100 : ℝ) : ℂ) ((0 : ℝ) : ℂ)

private noncomputable def cor2_3Modulus : H2 →L[ℂ] H2 :=
  mat2 ((1 / 100 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((4 / 100 : ℝ) : ℂ)

private lemma cor2_3Modulus_eq : cor2_3Witness.modulus = cor2_3Modulus := by
  symm
  refine eq_modulus_iff.mpr ⟨?_, ?_⟩
  · refine isPositive_mat2_symm fun x ↦ ?_
    have hsq : 0 ≤ (1 / 100 : ℝ) * (x.fst.re ^ 2 + x.fst.im ^ 2) +
        (4 / 100 : ℝ) * (x.snd.re ^ 2 + x.snd.im ^ 2) := by positivity
    linarith
  · rw [cor2_3Modulus, cor2_3Witness, adjoint_mat2_real, mat2_comp, mat2_comp]
    refine mat2_ext ?_ ?_ ?_ ?_
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num

private lemma cor2_3Witness_modulus_accretive :
    IsAccretive (accretiveTransform (4 / 100) (1 / 100) cor2_3Witness.modulus) := by
  rw [isAccretive_accretiveTransform_modulus_iff (by norm_num), cor2_3Modulus_eq]
  constructor
  · refine sub_nonneg.mp ?_
    have hsub : cor2_3Modulus - ((1 / 100 : ℝ) : ℂ) • (1 : H2 →L[ℂ] H2) =
        mat2 ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((3 / 100 : ℝ) : ℂ) := by
      rw [cor2_3Modulus, mat2_one, mat2_smul, mat2_sub]
      refine mat2_ext ?_ ?_ ?_ ?_
      · push_cast
        norm_num
      · push_cast
        norm_num
      · push_cast
        norm_num
      · push_cast
        norm_num
    rw [hsub]
    refine nonneg_iff_isPositive.mpr (isPositive_mat2_symm fun x ↦ ?_)
    have hsq : 0 ≤ (3 / 100 : ℝ) * (x.snd.re ^ 2 + x.snd.im ^ 2) := by positivity
    linarith
  · refine sub_nonneg.mp ?_
    have hsub : ((4 / 100 : ℝ) : ℂ) • (1 : H2 →L[ℂ] H2) - cor2_3Modulus =
        mat2 ((3 / 100 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) := by
      rw [cor2_3Modulus, mat2_one, mat2_smul, mat2_sub]
      refine mat2_ext ?_ ?_ ?_ ?_
      · push_cast
        norm_num
      · push_cast
        norm_num
      · push_cast
        norm_num
      · push_cast
        norm_num
    rw [hsub]
    refine nonneg_iff_isPositive.mpr (isPositive_mat2_symm fun x ↦ ?_)
    have hsq : 0 ≤ (3 / 100 : ℝ) * (x.fst.re ^ 2 + x.fst.im ^ 2) := by positivity
    linarith

private lemma not_cor2_3_bound :
    ¬ ((ℜ cor2_3Witness : H2 →L[ℂ] H2) - cor2_3Witness.modulus ≤
        ((((4 / 100 - 1 / 100) ^ 2 / (2 * √((4 / 100) * (1 / 100))) * ‖cor2_3Witness‖ : ℝ)) : ℂ) •
          (1 : H2 →L[ℂ] H2)) := by
  intro hle
  let x : H2 := WithLp.toLp 2 ((2 : ℂ), (1 : ℂ))
  have hx := re_inner_right_le_of_le (h := hle) x
  have hsqrt : √((4 / 100 : ℝ) * (1 / 100)) = 2 / 100 := by
    rw [show (4 / 100 : ℝ) * (1 / 100) = (2 / 100) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlhs_eq : (ℜ cor2_3Witness : H2 →L[ℂ] H2) - cor2_3Witness.modulus =
      mat2 ((-1 / 100 : ℝ) : ℂ) ((5 / 200 : ℝ) : ℂ)
        ((5 / 200 : ℝ) : ℂ) ((-4 / 100 : ℝ) : ℂ) := by
    rw [cor2_3Modulus_eq, cor2_3Modulus, cor2_3Witness, realPart_mat2_real, mat2_sub]
    refine mat2_ext ?_ ?_ ?_ ?_
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
    · push_cast
      norm_num
  have hlhs_val : RCLike.re ⟪x, ((ℜ cor2_3Witness : H2 →L[ℂ] H2) - cor2_3Witness.modulus) x⟫_ℂ =
      2 / 100 := by
    rw [hlhs_eq, re_inner_right_mat2_real]
    have hx_coords : x.fst.re = 2 ∧ x.fst.im = 0 ∧ x.snd.re = 1 ∧ x.snd.im = 0 := by
      simp [x]
    rw [hx_coords.1, hx_coords.2.1, hx_coords.2.2.1, hx_coords.2.2.2]
    norm_num
  have hrhs_val : RCLike.re ⟪x, (((((4 / 100 - 1 / 100) ^ 2 / (2 * √((4 / 100) * (1 / 100))) *
      ‖cor2_3Witness‖ : ℝ)) : ℂ) • (1 : H2 →L[ℂ] H2)) x⟫_ℂ =
      (9 / 80 : ℝ) * ‖cor2_3Witness‖ := by
    rw [hsqrt, smul_apply, one_apply_eq_self, inner_smul_right,
      RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), WithLp.prod_norm_sq_eq_of_L2]
    simp [x]
    ring
  rw [hlhs_val, hrhs_val] at hx
  have hnorm_le : ‖cor2_3Witness‖ ≤ 5 / 100 := by
    dsimp only [cor2_3Witness, mat2]
    refine (opNorm_blockOp_le _ _ _ _).trans ?_
    simp [norm_smul]
    norm_num
  linarith

/-- **Counterexample to Corollary 2.3(i)**: for `m = 1/100 < 4/100 = M` and
`A = [[0, 4/100], [1/100, 0]]` on `WithLp 2 (ℂ × ℂ)`, `C_{M,m}(|A|)` is accretive, yet the
printed inequality with `(M - m)^2` fails. -/
theorem erratum_cor_2_3_part_i_counterexample :
    ∃ (m M : ℝ) (A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)),
      0 < m ∧ m < M ∧
      IsAccretive (accretiveTransform M m A.modulus) ∧
      ¬ ((ℜ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - A.modulus ≤
        ((((M - m) ^ 2 / (2 * √(M * m)) * ‖A‖ : ℝ)) : ℂ) •
          (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) :=
  ⟨1 / 100, 4 / 100, cor2_3Witness, by norm_num, by norm_num,
    cor2_3Witness_modulus_accretive, not_cor2_3_bound⟩

/-- **Counterexample to Corollary 2.3(ii)**: for `m = 1/100 < 4/100 = M` and
`B = Complex.I • cor2_3Witness†` on `WithLp 2 (ℂ × ℂ)`, `C_{M,m}(|Complex.I • B†|)` is
accretive, yet the printed inequality with `(M - m)^2` fails. -/
theorem erratum_cor_2_3_part_ii_counterexample :
    ∃ (m M : ℝ) (B : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)),
      0 < m ∧ m < M ∧
      IsAccretive (accretiveTransform M m (Complex.I • B†).modulus) ∧
      ¬ ((ℑ B : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - (B†).modulus ≤
        ((((M - m) ^ 2 / (2 * √(M * m)) * ‖B‖ : ℝ)) : ℂ) •
          (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) := by
  refine ⟨1 / 100, 4 / 100, Complex.I • cor2_3Witness†, by norm_num, by norm_num, ?_, ?_⟩
  · have hid : Complex.I • (Complex.I • cor2_3Witness†)† = cor2_3Witness := by
      rw [← star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_I, star_eq_adjoint,
        adjoint_adjoint, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [hid]
    exact cor2_3Witness_modulus_accretive
  · have hadj : (Complex.I • cor2_3Witness†)† = (-Complex.I) • cor2_3Witness := by
      rw [← star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_I, star_eq_adjoint,
        adjoint_adjoint]
    have hmod : ((Complex.I • cor2_3Witness†)†).modulus = cor2_3Witness.modulus := by
      rw [hadj, neg_smul, modulus_neg, modulus_I_smul]
    have him :
        (ℑ (Complex.I • cor2_3Witness†) : H2 →L[ℂ] H2) = (ℜ cor2_3Witness : H2 →L[ℂ] H2) := by
      rw [imaginaryPart_I_smul, realPart_adjoint]
    have hnorm : ‖Complex.I • cor2_3Witness†‖ = ‖cor2_3Witness‖ := by
      rw [norm_smul, Complex.norm_I, one_mul, adjoint.norm_map]
    rw [hmod, him, hnorm]
    exact not_cor2_3_bound

/-- **Counterexample to Theorem 3.3(ii) and Corollary 3.2**: for `m = 3/2 < 25/2 = M`,
`A = (5 - 5 * Complex.I) • 1`, and `B = 1` on `WithLp 2 (ℂ × ℂ)`, both `C_{M,m}(A)` and
`C_{M,m}(Complex.I • A)` are accretive, yet both printed inequalities with `B† ∘L A` fail. -/
theorem erratum_thm_3_3_part_ii_and_cor_3_2_counterexample :
    ∃ (m M : ℝ) (A B : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)),
      0 < m ∧ m < M ∧
      IsAccretive (accretiveTransform M m A) ∧
      IsAccretive (accretiveTransform M m (Complex.I • A)) ∧
      (M - m) * B.numericalRadius < (A ∘L B + B† ∘L A).numericalRadius ∧
      (M - m) * B.numericalRadius <
        (A ∘L B).numericalRadius +
          (1 / 2 : ℝ) *
            |(A ∘L B + B† ∘L A).numericalRadius - (A ∘L B - B† ∘L A).numericalRadius| := by
  let A : H2 →L[ℂ] H2 := (5 - 5 * Complex.I) • (1 : H2 →L[ℂ] H2)
  let B : H2 →L[ℂ] H2 := (1 : H2 →L[ℂ] H2)
  have h1_nr : (1 : H2 →L[ℂ] H2).numericalRadius = 1 := by
    have h := (IsSelfAdjoint.one (R := H2 →L[ℂ] H2)).numericalRadius_eq_opNorm
    rwa [norm_one] at h
  have him1 : ℑ (1 : H2 →L[ℂ] H2) = 0 := by
    refine Subtype.ext ?_
    ext x
    simp [imaginaryPart_apply_coe]
  have hCA : IsAccretive (accretiveTransform (25 / 2) (3 / 2) A) := by
    have hC_eq :
        accretiveTransform (25 / 2) (3 / 2) A = (5 / 4 - 55 * Complex.I) • (1 : H2 →L[ℂ] H2) := by
      dsimp only [A]
      rw [accretiveTransform_eq_sub_add, map_smulₛₗ, adjoint_one, ← mul_def,
        smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, smul_smul, smul_smul,
        ← sub_smul, ← sub_smul, ← add_smul]
      congr 1
      simp [Complex.ext_iff]
      norm_num
    rw [isAccretive_iff_realPart_nonneg, hC_eq, realPart_smul, realPart_one, him1,
      smul_zero, sub_zero, Complex.sub_re, Complex.div_ofNat_re,
      Complex.re_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im]
    norm_num
    change 0 ≤ (5 / 4 : ℝ) • (1 : H2 →L[ℂ] H2)
    exact smul_nonneg (by norm_num) zero_le_one
  have hCIA : IsAccretive (accretiveTransform (25 / 2) (3 / 2) (Complex.I • A)) := by
    have hIA : Complex.I • A = (5 + 5 * Complex.I) • (1 : H2 →L[ℂ] H2) := by
      dsimp only [A]
      rw [smul_smul]
      congr 1
      calc Complex.I * (5 - 5 * Complex.I) = 5 * Complex.I - 5 * (Complex.I * Complex.I) := by ring
        _ = 5 + 5 * Complex.I := by
            rw [Complex.I_mul_I]
            ring
    have hC_eq : accretiveTransform (25 / 2) (3 / 2) (Complex.I • A) =
        (5 / 4 + 55 * Complex.I) • (1 : H2 →L[ℂ] H2) := by
      rw [hIA, accretiveTransform_eq_sub_add, map_smulₛₗ, adjoint_one, ← mul_def,
        smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, smul_smul, smul_smul,
        ← sub_smul, ← sub_smul, ← add_smul]
      congr 1
      simp [Complex.ext_iff]
      norm_num
    rw [isAccretive_iff_realPart_nonneg, hC_eq, realPart_smul, realPart_one, him1,
      smul_zero, sub_zero, Complex.add_re, Complex.div_ofNat_re,
      Complex.re_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im]
    norm_num
    change 0 ≤ (5 / 4 : ℝ) • (1 : H2 →L[ℂ] H2)
    exact smul_nonneg (by norm_num) zero_le_one
  have hsum : A ∘L B + B† ∘L A = (10 - 10 * Complex.I) • (1 : H2 →L[ℂ] H2) := by
    dsimp only [A, B]
    rw [adjoint_one, ← mul_def, ← mul_def, mul_one, one_mul, ← two_smul ℂ, smul_smul]
    congr 1
    ring
  have hdiff : A ∘L B - B† ∘L A = 0 := by
    dsimp only [A, B]
    rw [adjoint_one, ← mul_def, ← mul_def, mul_one, one_mul, sub_self]
  have hprod : A ∘L B = (5 - 5 * Complex.I) • (1 : H2 →L[ℂ] H2) := by
    dsimp only [A, B]
    rw [← mul_def, mul_one]
  have hnorm_sum : ‖(10 : ℂ) - 10 * Complex.I‖ = 10 * √2 := by
    have hsq : ‖(10 : ℂ) - 10 * Complex.I‖ ^ 2 = (10 * √2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hnorm_prod : ‖(5 : ℂ) - 5 * Complex.I‖ = 5 * √2 := by
    have hsq : ‖(5 : ℂ) - 5 * Complex.I‖ ^ 2 = (5 * √2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hsum_nr : (A ∘L B + B† ∘L A).numericalRadius = 10 * √2 := by
    rw [hsum, numericalRadius_smul, h1_nr, mul_one, hnorm_sum]
  have hdiff_nr : (A ∘L B - B† ∘L A).numericalRadius = 0 := by
    rw [hdiff, numericalRadius_zero]
  have hprod_nr : (A ∘L B).numericalRadius = 5 * √2 := by
    rw [hprod, numericalRadius_smul, h1_nr, mul_one, hnorm_prod]
  have hgt : 11 < 10 * √2 := by
    have hsq : (11 : ℝ) ^ 2 < (10 * √2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨3 / 2, 25 / 2, A, B, by norm_num, by norm_num, hCA, hCIA, ?_, ?_⟩
  · rw [hsum_nr, h1_nr]
    linarith
  · rw [hprod_nr, hsum_nr, hdiff_nr, h1_nr, sub_zero, abs_of_nonneg (by positivity)]
    linarith

/-- **Vacuity check for Theorem 2.2**: for `0 < m` and `0 < M` on any
nontrivial complex Hilbert space `H`, `C_{M,m}([[0, S], [T†, 0]])` is never accretive. -/
theorem not_isAccretive_accretiveTransform_offDiag
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {M m : ℝ} (hm : 0 < m) (hM : 0 < M) (S T : H →L[ℂ] H) :
    ¬ IsAccretive (accretiveTransform M m (blockOp (0 : H →L[ℂ] H) S (T†) 0)) := by
  intro hC
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let z : WithLp 2 (H × H) := WithLp.toLp 2 (x, (0 : H))
  have hz : 0 ≤ RCLike.re ⟪z, accretiveTransform M m (blockOp (0 : H →L[ℂ] H) S (T†) 0) z⟫_ℂ :=
    PaperLib.ContinuousLinearMap.isAccretive_iff.mp hC z
  have hblk : accretiveTransform M m (blockOp (0 : H →L[ℂ] H) S (T†) 0) =
      blockOp (-((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) - T ∘L (T†))
        ((M : ℂ) • S + (m : ℂ) • T)
        ((M : ℂ) • (T†) + (m : ℂ) • (S†))
        (-((M * m : ℝ) : ℂ) • (1 : H →L[ℂ] H) - (S†) ∘L S) := by
    rw [accretiveTransform_def, ← blockOp_one, ← blockOp_smul, ← blockOp_smul,
      smul_zero, smul_zero, adjoint_blockOp, map_zero, adjoint_adjoint,
      ← blockOp_sub, ← blockOp_sub, sub_zero, sub_zero, sub_zero, zero_sub, zero_sub, zero_sub,
      blockOp_comp_blockOp, blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [comp_neg, neg_comp, smul_comp, comp_smul, one_def, id_comp, smul_smul,
        ← Complex.ofReal_mul, neg_smul, sub_eq_add_neg]
    · rw [smul_comp, neg_comp, comp_neg, neg_neg, comp_smul, one_def, id_comp, comp_id]
    · rw [neg_comp, comp_neg, neg_neg, comp_smul, smul_comp, one_def, comp_id, id_comp, add_comm]
    · rw [neg_comp, comp_neg, smul_comp, comp_smul, one_def, id_comp, smul_smul,
        ← Complex.ofReal_mul, neg_smul, sub_eq_add_neg, add_comm]
  rw [hblk, inner_blockOp_apply] at hz
  have hz_coords : z.fst = x ∧ z.snd = 0 := ⟨rfl, rfl⟩
  rw [hz_coords.1, hz_coords.2, map_zero, inner_zero_right, inner_zero_left, inner_zero_left,
    add_zero, add_zero, add_zero, sub_apply, smul_apply, one_apply_eq_self, comp_apply,
    inner_sub_right, inner_smul_right, neg_mul, ← adjoint_inner_left,
    map_sub, map_neg, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at hz
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  nlinarith [mul_pos hM hm, sq_nonneg ‖(T†) x‖]

end Counterexamples

end Papers.arxiv_2204_07618
