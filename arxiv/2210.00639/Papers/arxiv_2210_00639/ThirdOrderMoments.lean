module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Bavaud, "Exact first moments of
   the RV coefficient by invariant orthogonal integration", arXiv:2210.00639,
   https://arxiv.org/abs/2210.00639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00639.SixthOrderMonomials

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Third-Order Overlap Contraction and CV Moments

This module derives the three-pair joint-orthogonality contraction, Lemma 3
for the expected product of three overlap entries under Haar integration on $\mathbb{O}_{n-1}$,
marginal reduction identities, and uncentered and centered third moments of the rotated CV
coefficient (Section 3.5 /  of `arXiv:2210.00639v1`). Standard-kernel trace forms,
effective dimensionality, and RV cumulants up to order 3 follow in
`Papers.arxiv_2210_00639.RVCumulants`.

## Main declarations

- `Papers.arxiv_2210_00639.joint_orthogonality_contract_three`:
  three-pair joint-orthogonality contraction for `pairWeight6`.
- `Papers.arxiv_2210_00639.integral_mul_three_overlapMatrixRot`:
  Lemma 3 (, Equations (37)--(39)) giving
  $\mathbb{E}(P_{\alpha\beta} P_{\gamma\delta} P_{\varepsilon\zeta})$.
- `Papers.arxiv_2210_00639.sum_integral_mul_three_overlapMatrixRot_left`,
  `Papers.arxiv_2210_00639.sum_integral_mul_three_overlapMatrixRot_right`:
  marginal consistency with $\mathbb{E}(P_{\alpha\beta} P_{\gamma\delta})$.
- `Papers.arxiv_2210_00639.cvMoment_three`,
  `Papers.arxiv_2210_00639.cvCenteredMoment_three_eq`,
  `Papers.arxiv_2210_00639.cvCenteredMoment_three`:
  uncentered and centered third moments of `cvCoeffRot` (Equations (8), (40)--(41), and
  ).

## Source correspondence

- `ArXivVersionFirstRvMomentsFB.tex`:
  - Section 3.1 (, Eq. (8) / ):
    `cvCenteredMoment_three`.
  - Section 3.5 (, lines 521--610) & Appendix (, lines 851--983):
    `joint_orthogonality_contract_three`, `integral_mul_three_overlapMatrixRot_same`,
    `integral_mul_three_overlapMatrixRot_eq_left`,
    `integral_mul_three_overlapMatrixRot_eq_mid`,
    `integral_mul_three_overlapMatrixRot_eq_right`,
    `integral_mul_three_overlapMatrixRot_distinct`,
    `integral_mul_three_overlapMatrixRot` (Lemma 3 / , Eqs. (37)--(39)),
    `sum_integral_mul_three_overlapMatrixRot_left`,
    `sum_integral_mul_three_overlapMatrixRot_right`,
    `cvMoment_three` (Eq. (40) / ),
    `cvCenteredMoment_three_eq` (Eq. (41) / ), and
    `cvCenteredMoment_three` (, lines 598--609).

## Formalization Notes

- In the uncentered third-moment display of `arXiv:2210.00639v1` (Section 3.5 ,
  Equation (40) / , lines 583--590), a closing parenthesis is omitted after
  $\overline{\bm{\lambda}}^3\overline{\bm{\mu}^3}$ in the
  $16(\overline{\bm{\lambda}^3}\overline{\bm{\mu}}^3 +
  \overline{\bm{\lambda}}^3\overline{\bm{\mu}^3})$ term; `cvMoment_three` formalizes the
  mathematically intended parenthesized expression, confirmed by `cvCenteredMoment_three`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix

namespace Papers.arxiv_2210_00639

private lemma cast_sub_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma continuous_orth_entry (m : ℕ) (a ω : Fin m) :
    Continuous fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦
      (T : Matrix (Fin m) (Fin m) ℝ) a ω :=
  (continuous_apply ω).comp ((continuous_apply a).comp continuous_subtype_val)

private lemma continuous_overlapMatrixRot {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (α β : Fin m) :
    Continuous fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦ overlapMatrixRot U V T α β := by
  simp_rw [overlapMatrixRot_apply]
  refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
    Continuous.mul ?_ continuous_const
  exact (continuous_orth_entry m a α).mul (continuous_orth_entry m b α)

private lemma integral_sum_univ6 {m : ℕ}
    (G : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m →
      Matrix.orthogonalGroup (Fin m) ℝ → ℝ)
    (hG : ∀ a b c d₁ e f, Continuous (G a b c d₁ e f)) :
    (∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
        G a b c d₁ e f T ∂MeasureTheory.orthogonalHaarProbMeasure m) =
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
        G a b c d₁ e f T ∂MeasureTheory.orthogonalHaarProbMeasure m := by
  have hint : ∀ a b c d₁ e f, MeasureTheory.Integrable (G a b c d₁ e f)
      (MeasureTheory.orthogonalHaarProbMeasure m) := fun a b c d₁ e f ↦
    (hG a b c d₁ e f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint5 : ∀ a b c d₁ e, MeasureTheory.Integrable
      (fun T ↦ ∑ f : Fin m, G a b c d₁ e f T) (MeasureTheory.orthogonalHaarProbMeasure m) :=
    fun a b c d₁ e ↦ MeasureTheory.integrable_finsetSum _ fun f _ ↦ hint a b c d₁ e f
  have hint4 : ∀ a b c d₁, MeasureTheory.Integrable
      (fun T ↦ ∑ e : Fin m, ∑ f : Fin m, G a b c d₁ e f T)
      (MeasureTheory.orthogonalHaarProbMeasure m) :=
    fun a b c d₁ ↦ MeasureTheory.integrable_finsetSum _ fun e _ ↦ hint5 a b c d₁ e
  have hint3 : ∀ a b c, MeasureTheory.Integrable
      (fun T ↦ ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, G a b c d₁ e f T)
      (MeasureTheory.orthogonalHaarProbMeasure m) :=
    fun a b c ↦ MeasureTheory.integrable_finsetSum _ fun d₁ _ ↦ hint4 a b c d₁
  have hint2 : ∀ a b, MeasureTheory.Integrable
      (fun T ↦ ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, G a b c d₁ e f T)
      (MeasureTheory.orthogonalHaarProbMeasure m) :=
    fun a b ↦ MeasureTheory.integrable_finsetSum _ fun c _ ↦ hint3 a b c
  have hint1 : ∀ a, MeasureTheory.Integrable
      (fun T ↦ ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
        G a b c d₁ e f T)
      (MeasureTheory.orthogonalHaarProbMeasure m) :=
    fun a ↦ MeasureTheory.integrable_finsetSum _ fun b _ ↦ hint2 a b
  rw [MeasureTheory.integral_finsetSum _ fun a _ ↦ hint1 a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun b _ ↦ hint2 a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun c _ ↦ hint3 a b c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun d₁ _ ↦ hint4 a b c d₁]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun e _ ↦ hint5 a b c d₁ e]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun f _ ↦ hint a b c d₁ e f]

/-! ### 1. Three-Pair Joint-Orthogonality Contraction -/

section ContractionThree

private noncomputable def frameInner {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (a β : Fin m) : ℝ :=
  ∑ i : Fin n, U i a * V i β

private lemma sum6_prod_eq {ι : Type*} [Fintype ι] (f₁ f₂ f₃ f₄ f₅ f₆ : ι → ℝ) :
    (∑ i₁, f₁ i₁) * (∑ i₂, f₂ i₂) * (∑ i₃, f₃ i₃) *
      (∑ i₄, f₄ i₄) * (∑ i₅, f₅ i₅) * (∑ i₆, f₆ i₆) =
    ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, ∑ i₅, ∑ i₆,
      f₁ i₁ * f₂ i₂ * f₃ i₃ * f₄ i₄ * f₅ i₅ * f₆ i₆ := by
  symm
  have h6 : ∀ i₁ i₂ i₃ i₄ i₅,
      (∑ i₆, f₁ i₁ * f₂ i₂ * f₃ i₃ * f₄ i₄ * f₅ i₅ * f₆ i₆) =
        (f₁ i₁ * f₂ i₂ * f₃ i₃ * f₄ i₄ * f₅ i₅) * ∑ i₆, f₆ i₆ := fun _ _ _ _ _ ↦
    (Finset.mul_sum _ _ _).symm
  have h5 : ∀ i₁ i₂ i₃ i₄,
      (∑ i₅, (f₁ i₁ * f₂ i₂ * f₃ i₃ * f₄ i₄ * f₅ i₅) * ∑ i₆, f₆ i₆) =
        ((f₁ i₁ * f₂ i₂ * f₃ i₃ * f₄ i₄) * ∑ i₅, f₅ i₅) * ∑ i₆, f₆ i₆ := fun _ _ _ _ ↦ by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h4 : ∀ i₁ i₂ i₃,
      (∑ i₄, ((f₁ i₁ * f₂ i₂ * f₃ i₃ * f₄ i₄) * ∑ i₅, f₅ i₅) * ∑ i₆, f₆ i₆) =
        (((f₁ i₁ * f₂ i₂ * f₃ i₃) * ∑ i₄, f₄ i₄) * ∑ i₅, f₅ i₅) * ∑ i₆, f₆ i₆ :=
    fun _ _ _ ↦ by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h3 : ∀ i₁ i₂,
      (∑ i₃, (((f₁ i₁ * f₂ i₂ * f₃ i₃) * ∑ i₄, f₄ i₄) * ∑ i₅, f₅ i₅) * ∑ i₆, f₆ i₆) =
        ((((f₁ i₁ * f₂ i₂) * ∑ i₃, f₃ i₃) * ∑ i₄, f₄ i₄) * ∑ i₅, f₅ i₅) * ∑ i₆, f₆ i₆ :=
    fun _ _ ↦ by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h2 : ∀ i₁,
      (∑ i₂, ((((f₁ i₁ * f₂ i₂) * ∑ i₃, f₃ i₃) * ∑ i₄, f₄ i₄) * ∑ i₅, f₅ i₅) * ∑ i₆, f₆ i₆) =
        (((((f₁ i₁ * ∑ i₂, f₂ i₂) * ∑ i₃, f₃ i₃) * ∑ i₄, f₄ i₄) * ∑ i₅, f₅ i₅) *
          ∑ i₆, f₆ i₆) :=
    fun _ ↦ by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [h6, h5, h4, h3, h2, ← Finset.sum_mul]

private lemma frameInner_six_eq {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (a b c d₁ e f β δ ζ : Fin m) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n, ∑ t : Fin n,
      U i a * U j b * U k c * U l d₁ * U s e * U t f *
        V i β * V j β * V k δ * V l δ * V s ζ * V t ζ) =
      frameInner U V a β * frameInner U V b β * frameInner U V c δ *
        frameInner U V d₁ δ * frameInner U V e ζ * frameInner U V f ζ := by
  simp only [frameInner]
  rw [sum6_prod_eq]
  iterate 6 refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private lemma contract_pair_delta {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (β δ : Fin m) :
    (∑ a : Fin m, ∑ b : Fin m,
      kroneckerDelta a b * (frameInner U V a β * frameInner U V b δ)) =
      kroneckerDelta β δ := by
  have hinner : ∀ a : Fin m,
      (∑ b : Fin m, kroneckerDelta a b * (frameInner U V a β * frameInner U V b δ)) =
      frameInner U V a β * frameInner U V a δ := fun a ↦ by
    have hterm : ∀ b : Fin m,
        kroneckerDelta a b * (frameInner U V a β * frameInner U V b δ) =
        if b = a then frameInner U V a β * frameInner U V b δ else 0 := fun b ↦ by
      by_cases hab : a = b
      · subst hab; simp [kroneckerDelta_apply]
      · have hba : b ≠ a := Ne.symm hab
        simp [kroneckerDelta_apply, hab, hba]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]
  exact joint_orthogonality_dot hjoint β δ

private lemma sum6_factor_01_23_45 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a b * B c d₁ * C e f) =
      (∑ a : Fin m, ∑ b : Fin m, A a b) *
        (∑ c : Fin m, ∑ d₁ : Fin m, B c d₁) *
        (∑ e : Fin m, ∑ f : Fin m, C e f) := by
  have h1 : ∀ a b c d₁ : Fin m,
      (∑ e : Fin m, ∑ f : Fin m, A a b * B c d₁ * C e f) =
        (A a b * B c d₁) * ∑ e : Fin m, ∑ f : Fin m, C e f := fun a b c d₁ ↦ by
    simp_rw [← Finset.mul_sum]
  simp_rw [h1, ← Finset.sum_mul]
  have h2 : ∀ a b : Fin m,
      (∑ c : Fin m, ∑ d₁ : Fin m, A a b * B c d₁) =
        A a b * ∑ c : Fin m, ∑ d₁ : Fin m, B c d₁ := fun a b ↦ by
    simp_rw [← Finset.mul_sum]
  simp_rw [h2, ← Finset.sum_mul]

private lemma sum6_factor_01_24_35 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a b * B c e * C d₁ f) =
      (∑ a : Fin m, ∑ b : Fin m, A a b) *
        (∑ c : Fin m, ∑ e : Fin m, B c e) *
        (∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f) := by
  have h1 : ∀ a b c : Fin m,
      (∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a b * B c e * C d₁ f) =
        (A a b * ∑ e : Fin m, B c e) * ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f := by
    intro a b c
    rw [Finset.sum_comm]
    have h2 : ∀ e : Fin m,
        (∑ d₁ : Fin m, ∑ f : Fin m, A a b * B c e * C d₁ f) =
          (A a b * B c e) * ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f := fun e ↦ by
      simp_rw [← Finset.mul_sum]
    simp_rw [h2, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [h1, ← Finset.sum_mul]
  have h3 : ∀ a b : Fin m,
      (∑ c : Fin m, A a b * ∑ e : Fin m, B c e) =
        A a b * ∑ c : Fin m, ∑ e : Fin m, B c e := fun a b ↦ by
    rw [← Finset.mul_sum]
  simp_rw [h3, ← Finset.sum_mul]

private lemma sum6_factor_02_13_45 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a c * B b d₁ * C e f) =
      (∑ a : Fin m, ∑ c : Fin m, A a c) *
        (∑ b : Fin m, ∑ d₁ : Fin m, B b d₁) *
        (∑ e : Fin m, ∑ f : Fin m, C e f) := by
  have h1 : ∀ a b c d₁ : Fin m,
      (∑ e : Fin m, ∑ f : Fin m, A a c * B b d₁ * C e f) =
        (A a c * B b d₁) * ∑ e : Fin m, ∑ f : Fin m, C e f := fun a b c d₁ ↦ by
    simp_rw [← Finset.mul_sum]
  simp_rw [h1, ← Finset.sum_mul]
  have h2 : ∀ a : Fin m,
      (∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, A a c * B b d₁) =
        (∑ c : Fin m, A a c) * ∑ b : Fin m, ∑ d₁ : Fin m, B b d₁ := by
    intro a
    rw [Finset.sum_comm]
    have h3 : ∀ c b : Fin m, (∑ d₁ : Fin m, A a c * B b d₁) = A a c * ∑ d₁ : Fin m, B b d₁ :=
      fun c b ↦ (Finset.mul_sum _ _ _).symm
    have h4 : ∀ c : Fin m,
        (∑ b : Fin m, A a c * ∑ d₁ : Fin m, B b d₁) =
          A a c * ∑ b : Fin m, ∑ d₁ : Fin m, B b d₁ :=
      fun c ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [h3, h4, ← Finset.sum_mul]
  simp_rw [h2, ← Finset.sum_mul]

private lemma sum6_factor_04_15_23 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a e * B b f * C c d₁) =
      (∑ a : Fin m, ∑ e : Fin m, A a e) *
        (∑ b : Fin m, ∑ f : Fin m, B b f) *
        (∑ c : Fin m, ∑ d₁ : Fin m, C c d₁) := by
  have h1 : ∀ a b c d₁ : Fin m,
      (∑ e : Fin m, ∑ f : Fin m, A a e * B b f * C c d₁) =
        ((∑ e : Fin m, A a e) * ∑ f : Fin m, B b f) * C c d₁ := by
    intro a b c d₁
    have h2 : ∀ e : Fin m,
        (∑ f : Fin m, A a e * B b f * C c d₁) =
          (A a e * ∑ f : Fin m, B b f) * C c d₁ := fun e ↦ by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [h2, ← Finset.sum_mul]
  have h3 : ∀ a b : Fin m,
      (∑ c : Fin m, ∑ d₁ : Fin m, ((∑ e : Fin m, A a e) * ∑ f : Fin m, B b f) * C c d₁) =
        ((∑ e : Fin m, A a e) * ∑ f : Fin m, B b f) * ∑ c : Fin m, ∑ d₁ : Fin m, C c d₁ :=
    fun a b ↦ by simp_rw [← Finset.mul_sum]
  simp_rw [h1, h3, ← Finset.sum_mul]
  have h4 : ∀ a : Fin m,
      (∑ b : Fin m, (∑ e : Fin m, A a e) * ∑ f : Fin m, B b f) =
        (∑ e : Fin m, A a e) * ∑ b : Fin m, ∑ f : Fin m, B b f := fun a ↦
    (Finset.mul_sum _ _ _).symm
  simp_rw [h4, ← Finset.sum_mul]

private lemma sum6_factor_02_14_35 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a c * B b e * C d₁ f) =
      (∑ a : Fin m, ∑ c : Fin m, A a c) *
        (∑ b : Fin m, ∑ e : Fin m, B b e) *
        (∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f) := by
  have h1 : ∀ a b c : Fin m,
      (∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a c * B b e * C d₁ f) =
        (A a c * ∑ e : Fin m, B b e) * ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f := by
    intro a b c
    rw [Finset.sum_comm]
    have h2 : ∀ e : Fin m,
        (∑ d₁ : Fin m, ∑ f : Fin m, A a c * B b e * C d₁ f) =
          (A a c * B b e) * ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f := fun e ↦ by
      simp_rw [← Finset.mul_sum]
    simp_rw [h2, ← Finset.sum_mul, ← Finset.mul_sum]
  have h1' : ∀ a b : Fin m,
      (∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a c * B b e * C d₁ f) =
        ((∑ c : Fin m, A a c) * ∑ e : Fin m, B b e) * ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f := by
    intro a b
    simp_rw [h1, ← Finset.sum_mul]
  simp_rw [h1', ← Finset.sum_mul]
  have h3 : ∀ a : Fin m,
      (∑ b : Fin m, (∑ c : Fin m, A a c) * ∑ e : Fin m, B b e) =
        (∑ c : Fin m, A a c) * ∑ b : Fin m, ∑ e : Fin m, B b e :=
    fun a ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [h3, ← Finset.sum_mul]

private lemma sum6_add {m : ℕ}
    (F G : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      (F a b c d₁ e f + G a b c d₁ e f)) =
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      F a b c d₁ e f) +
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      G a b c d₁ e f) := by
  simp only [Finset.sum_add_distrib]

private lemma sum6_sub {m : ℕ}
    (F G : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      (F a b c d₁ e f - G a b c d₁ e f)) =
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      F a b c d₁ e f) -
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      G a b c d₁ e f) := by
  simp only [Finset.sum_sub_distrib]

private lemma sum6_const_mul {m : ℕ} (C : ℝ)
    (F : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      C * F a b c d₁ e f) =
    C * ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      F a b c d₁ e f := by
  simp_rw [← Finset.mul_sum]

private lemma sum6_congr_left {m : ℕ}
    {f g : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → ℝ}
    (w : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → ℝ)
    (h : ∀ a b c d₁ e f₁, f a b c d₁ e f₁ = g a b c d₁ e f₁) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f₁ : Fin m,
      f a b c d₁ e f₁ * w a b c d₁ e f₁) =
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f₁ : Fin m,
      g a b c d₁ e f₁ * w a b c d₁ e f₁ := by
  iterate 6 refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [h]

private lemma sum6_factor_01_25_34 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a b * B c f * C d₁ e) =
      (∑ a : Fin m, ∑ b : Fin m, A a b) *
        (∑ c : Fin m, ∑ f : Fin m, B c f) *
        (∑ d₁ : Fin m, ∑ e : Fin m, C d₁ e) := by
  have h : ∀ a b c d₁ : Fin m,
      (∑ e : Fin m, ∑ f : Fin m, A a b * B c f * C d₁ e) =
      ∑ f : Fin m, ∑ e : Fin m, A a b * B c f * C d₁ e := fun _ _ _ _ ↦ Finset.sum_comm
  simp_rw [h]
  exact sum6_factor_01_24_35 A B C

private lemma sum6_factor_03_12_45 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a d₁ * B b c * C e f) =
      (∑ a : Fin m, ∑ d₁ : Fin m, A a d₁) *
        (∑ b : Fin m, ∑ c : Fin m, B b c) *
        (∑ e : Fin m, ∑ f : Fin m, C e f) := by
  have h : ∀ a b : Fin m,
      (∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a d₁ * B b c * C e f) =
      ∑ d₁ : Fin m, ∑ c : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a d₁ * B b c * C e f :=
    fun _ _ ↦ Finset.sum_comm
  simp_rw [h]
  exact sum6_factor_02_13_45 A B C

private lemma sum6_factor_05_14_23 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a f * B b e * C c d₁) =
      (∑ a : Fin m, ∑ f : Fin m, A a f) *
        (∑ b : Fin m, ∑ e : Fin m, B b e) *
        (∑ c : Fin m, ∑ d₁ : Fin m, C c d₁) := by
  have h : ∀ a b c d₁ : Fin m,
      (∑ e : Fin m, ∑ f : Fin m, A a f * B b e * C c d₁) =
      ∑ f : Fin m, ∑ e : Fin m, A a f * B b e * C c d₁ := fun _ _ _ _ ↦ Finset.sum_comm
  simp_rw [h]
  exact sum6_factor_04_15_23 A B C

private lemma sum6_factor_02_15_34 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a c * B b f * C d₁ e) =
      (∑ a : Fin m, ∑ c : Fin m, A a c) *
        (∑ b : Fin m, ∑ f : Fin m, B b f) *
        (∑ d₁ : Fin m, ∑ e : Fin m, C d₁ e) := by
  have h : ∀ a b c d₁ : Fin m,
      (∑ e : Fin m, ∑ f : Fin m, A a c * B b f * C d₁ e) =
      ∑ f : Fin m, ∑ e : Fin m, A a c * B b f * C d₁ e := fun _ _ _ _ ↦ Finset.sum_comm
  simp_rw [h]
  exact sum6_factor_02_14_35 A B C

private lemma sum6_factor_03_14_25 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a d₁ * B b e * C c f) =
      (∑ a : Fin m, ∑ d₁ : Fin m, A a d₁) *
        (∑ b : Fin m, ∑ e : Fin m, B b e) *
        (∑ c : Fin m, ∑ f : Fin m, C c f) := by
  have h : ∀ a b : Fin m,
      (∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a d₁ * B b e * C c f) =
      ∑ d₁ : Fin m, ∑ c : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a d₁ * B b e * C c f :=
    fun _ _ ↦ Finset.sum_comm
  simp_rw [h]
  exact sum6_factor_02_14_35 A B C

private lemma sum6_factor_03_15_24 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a d₁ * B b f * C c e) =
      (∑ a : Fin m, ∑ d₁ : Fin m, A a d₁) *
        (∑ b : Fin m, ∑ f : Fin m, B b f) *
        (∑ c : Fin m, ∑ e : Fin m, C c e) := by
  have h : ∀ a b : Fin m,
      (∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a d₁ * B b f * C c e) =
      ∑ d₁ : Fin m, ∑ c : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a d₁ * B b f * C c e :=
    fun _ _ ↦ Finset.sum_comm
  simp_rw [h]
  exact sum6_factor_02_15_34 A B C

private lemma sum6_factor_04_12_35 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a e * B b c * C d₁ f) =
      (∑ a : Fin m, ∑ e : Fin m, A a e) *
        (∑ b : Fin m, ∑ c : Fin m, B b c) *
        (∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f) := by
  have h1 : ∀ a b c : Fin m,
      (∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a e * B b c * C d₁ f) =
        ((∑ e : Fin m, A a e) * B b c) * ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f := by
    intro a b c
    rw [Finset.sum_comm]
    have h2 : ∀ e : Fin m,
        (∑ d₁ : Fin m, ∑ f : Fin m, A a e * B b c * C d₁ f) =
          (A a e * B b c) * ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f := fun e ↦ by
      simp_rw [← Finset.mul_sum]
    simp_rw [h2, ← Finset.sum_mul]
  have h3 : ∀ a b : Fin m,
      (∑ c : Fin m, ((∑ e : Fin m, A a e) * B b c) * ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f) =
        ((∑ e : Fin m, A a e) * ∑ c : Fin m, B b c) * ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f := by
    intro a b
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h4 : ∀ a : Fin m,
      (∑ b : Fin m, ((∑ e : Fin m, A a e) * ∑ c : Fin m, B b c) *
          ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f) =
        ((∑ e : Fin m, A a e) * ∑ b : Fin m, ∑ c : Fin m, B b c) *
          ∑ d₁ : Fin m, ∑ f : Fin m, C d₁ f := by
    intro a
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [h1, h3, h4, ← Finset.sum_mul]

private lemma sum6_factor_04_13_25 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a e * B b d₁ * C c f) =
      (∑ a : Fin m, ∑ e : Fin m, A a e) *
        (∑ b : Fin m, ∑ d₁ : Fin m, B b d₁) *
        (∑ c : Fin m, ∑ f : Fin m, C c f) := by
  have h : ∀ a b : Fin m,
      (∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a e * B b d₁ * C c f) =
      ∑ d₁ : Fin m, ∑ c : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a e * B b d₁ * C c f :=
    fun _ _ ↦ Finset.sum_comm
  simp_rw [h]
  exact sum6_factor_04_12_35 A B C

private lemma sum6_factor_05_12_34 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a f * B b c * C d₁ e) =
      (∑ a : Fin m, ∑ f : Fin m, A a f) *
        (∑ b : Fin m, ∑ c : Fin m, B b c) *
        (∑ d₁ : Fin m, ∑ e : Fin m, C d₁ e) := by
  have h : ∀ a b c d₁ : Fin m,
      (∑ e : Fin m, ∑ f : Fin m, A a f * B b c * C d₁ e) =
      ∑ f : Fin m, ∑ e : Fin m, A a f * B b c * C d₁ e := fun _ _ _ _ ↦ Finset.sum_comm
  simp_rw [h]
  exact sum6_factor_04_12_35 A B C

private lemma sum6_factor_05_13_24 {m : ℕ} (A B C : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      A a f * B b d₁ * C c e) =
      (∑ a : Fin m, ∑ f : Fin m, A a f) *
        (∑ b : Fin m, ∑ d₁ : Fin m, B b d₁) *
        (∑ c : Fin m, ∑ e : Fin m, C c e) := by
  have h : ∀ a b : Fin m,
      (∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a f * B b d₁ * C c e) =
      ∑ d₁ : Fin m, ∑ c : Fin m, ∑ e : Fin m, ∑ f : Fin m, A a f * B b d₁ * C c e :=
    fun _ _ ↦ Finset.sum_comm
  simp_rw [h]
  exact sum6_factor_05_12_34 A B C

/-- Three-pair joint-orthogonality contraction under `Vᵀ * U * Uᵀ * V = 1`. -/
theorem joint_orthogonality_contract_three {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (β δ ζ : Fin m) (U0 V0 W0 : ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      pairWeight6 U0 V0 W0 a b c d₁ e f *
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n, ∑ t : Fin n,
          U i a * U j b * U k c * U l d₁ * U s e * U t f *
            V i β * V j β * V k δ * V l δ * V s ζ * V t ζ)) =
      U0 + 2 * V0 * (kroneckerDelta β δ + kroneckerDelta β ζ + kroneckerDelta δ ζ) +
        8 * W0 * (kroneckerDelta β δ * kroneckerDelta β ζ * kroneckerDelta δ ζ) := by
  let g : Fin m → Fin m → ℝ := frameInner U V
  have h1 : ∀ a b c d₁ e f : Fin m,
      pairWeight6 U0 V0 W0 a b c d₁ e f *
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n, ∑ t : Fin n,
          U i a * U j b * U k c * U l d₁ * U s e * U t f *
            V i β * V j β * V k δ * V l δ * V s ζ * V t ζ) =
      U0 * ((kroneckerDelta a b * (g a β * g b β)) *
            (kroneckerDelta c d₁ * (g c δ * g d₁ δ)) *
            (kroneckerDelta e f * (g e ζ * g f ζ))) +
      V0 * ((kroneckerDelta a b * (g a β * g b β)) *
            (kroneckerDelta c e * (g c δ * g e ζ)) *
            (kroneckerDelta d₁ f * (g d₁ δ * g f ζ))) +
      V0 * ((kroneckerDelta a b * (g a β * g b β)) *
            (kroneckerDelta c f * (g c δ * g f ζ)) *
            (kroneckerDelta d₁ e * (g d₁ δ * g e ζ))) +
      V0 * ((kroneckerDelta a c * (g a β * g c δ)) *
            (kroneckerDelta b d₁ * (g b β * g d₁ δ)) *
            (kroneckerDelta e f * (g e ζ * g f ζ))) +
      V0 * ((kroneckerDelta a d₁ * (g a β * g d₁ δ)) *
            (kroneckerDelta b c * (g b β * g c δ)) *
            (kroneckerDelta e f * (g e ζ * g f ζ))) +
      V0 * ((kroneckerDelta a e * (g a β * g e ζ)) *
            (kroneckerDelta b f * (g b β * g f ζ)) *
            (kroneckerDelta c d₁ * (g c δ * g d₁ δ))) +
      V0 * ((kroneckerDelta a f * (g a β * g f ζ)) *
            (kroneckerDelta b e * (g b β * g e ζ)) *
            (kroneckerDelta c d₁ * (g c δ * g d₁ δ))) +
      W0 * ((kroneckerDelta a c * (g a β * g c δ)) *
            (kroneckerDelta b e * (g b β * g e ζ)) *
            (kroneckerDelta d₁ f * (g d₁ δ * g f ζ))) +
      W0 * ((kroneckerDelta a c * (g a β * g c δ)) *
            (kroneckerDelta b f * (g b β * g f ζ)) *
            (kroneckerDelta d₁ e * (g d₁ δ * g e ζ))) +
      W0 * ((kroneckerDelta a d₁ * (g a β * g d₁ δ)) *
            (kroneckerDelta b e * (g b β * g e ζ)) *
            (kroneckerDelta c f * (g c δ * g f ζ))) +
      W0 * ((kroneckerDelta a d₁ * (g a β * g d₁ δ)) *
            (kroneckerDelta b f * (g b β * g f ζ)) *
            (kroneckerDelta c e * (g c δ * g e ζ))) +
      W0 * ((kroneckerDelta a e * (g a β * g e ζ)) *
            (kroneckerDelta b c * (g b β * g c δ)) *
            (kroneckerDelta d₁ f * (g d₁ δ * g f ζ))) +
      W0 * ((kroneckerDelta a e * (g a β * g e ζ)) *
            (kroneckerDelta b d₁ * (g b β * g d₁ δ)) *
            (kroneckerDelta c f * (g c δ * g f ζ))) +
      W0 * ((kroneckerDelta a f * (g a β * g f ζ)) *
            (kroneckerDelta b c * (g b β * g c δ)) *
            (kroneckerDelta d₁ e * (g d₁ δ * g e ζ))) +
      W0 * ((kroneckerDelta a f * (g a β * g f ζ)) *
            (kroneckerDelta b d₁ * (g b β * g d₁ δ)) *
            (kroneckerDelta c e * (g c δ * g e ζ))) := by
    intro a b c d₁ e f
    rw [frameInner_six_eq]
    dsimp only [g]
    simp only [pairWeight6_def, groupB6_def, groupC6_def, pair6_def]
    ring
  simp_rw [h1]
  simp only [sum6_add, sum6_const_mul]
  rw [sum6_factor_01_23_45, sum6_factor_01_24_35, sum6_factor_01_25_34,
    sum6_factor_02_13_45, sum6_factor_03_12_45, sum6_factor_04_15_23, sum6_factor_05_14_23,
    sum6_factor_02_14_35, sum6_factor_02_15_34, sum6_factor_03_14_25, sum6_factor_03_15_24,
    sum6_factor_04_12_35, sum6_factor_04_13_25, sum6_factor_05_12_34, sum6_factor_05_13_24]
  dsimp only [g]
  simp only [contract_pair_delta hjoint, kroneckerDelta_self, one_mul, mul_one,
    kroneckerDelta_mul_self]
  ring

private lemma joint_orthogonality_contract_three_two {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ}
    (hjoint : Vᵀ * U * Uᵀ * V = 1) (β δ ζ : Fin m) (wS wT : ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      pairWeight6Two wS wT a b c d₁ e f *
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n, ∑ t : Fin n,
          U i a * U j b * U k c * U l d₁ * U s e * U t f *
            V i β * V j β * V k δ * V l δ * V s ζ * V t ζ)) =
      (1 + 2 * kroneckerDelta β δ) * wS +
        (2 * kroneckerDelta β ζ + 2 * kroneckerDelta δ ζ +
          8 * (kroneckerDelta β δ * kroneckerDelta β ζ * kroneckerDelta δ ζ)) * wT := by
  let g : Fin m → Fin m → ℝ := frameInner U V
  have hsplit : ∀ a b c d₁ e f : Fin m,
      pairWeight6Two wS wT a b c d₁ e f *
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n, ∑ t : Fin n,
          U i a * U j b * U k c * U l d₁ * U s e * U t f *
            V i β * V j β * V k δ * V l δ * V s ζ * V t ζ) =
      pairWeight6 wS wT wT a b c d₁ e f *
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n, ∑ t : Fin n,
          U i a * U j b * U k c * U l d₁ * U s e * U t f *
            V i β * V j β * V k δ * V l δ * V s ζ * V t ζ) +
      (wS - wT) * ((kroneckerDelta a c * (g a β * g c δ)) *
          (kroneckerDelta b d₁ * (g b β * g d₁ δ)) *
          (kroneckerDelta e f * (g e ζ * g f ζ))) +
      (wS - wT) * ((kroneckerDelta a d₁ * (g a β * g d₁ δ)) *
          (kroneckerDelta b c * (g b β * g c δ)) *
          (kroneckerDelta e f * (g e ζ * g f ζ))) := by
    intro a b c d₁ e f
    simp_rw [frameInner_six_eq]
    dsimp only [g]
    simp only [pairWeight6Two_def, pair6_def]
    ring
  have hsum_split :
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
        pairWeight6Two wS wT a b c d₁ e f *
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n, ∑ t : Fin n,
            U i a * U j b * U k c * U l d₁ * U s e * U t f *
              V i β * V j β * V k δ * V l δ * V s ζ * V t ζ)) =
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
        (pairWeight6 wS wT wT a b c d₁ e f *
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n, ∑ t : Fin n,
            U i a * U j b * U k c * U l d₁ * U s e * U t f *
              V i β * V j β * V k δ * V l δ * V s ζ * V t ζ) +
        (wS - wT) * ((kroneckerDelta a c * (g a β * g c δ)) *
            (kroneckerDelta b d₁ * (g b β * g d₁ δ)) *
            (kroneckerDelta e f * (g e ζ * g f ζ))) +
        (wS - wT) * ((kroneckerDelta a d₁ * (g a β * g d₁ δ)) *
            (kroneckerDelta b c * (g b β * g c δ)) *
            (kroneckerDelta e f * (g e ζ * g f ζ)))) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d₁ _ ↦
      Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    exact hsplit a b c d₁ e f
  rw [hsum_split, sum6_add, sum6_add, sum6_const_mul (C := wS - wT),
    sum6_const_mul (C := wS - wT), joint_orthogonality_contract_three hjoint β δ ζ wS wT wT,
    sum6_factor_02_13_45, sum6_factor_03_12_45]
  dsimp only [g]
  simp only [contract_pair_delta hjoint, kroneckerDelta_self, mul_one, kroneckerDelta_mul_self]
  ring

end ContractionThree

/-! ### 2. Lemma 3: Expected Triple Overlap and Marginal Reductions -/

section TripleOverlap

private lemma continuous_mul_three_overlapMatrixRot {n m : ℕ}
    (U V : Matrix (Fin n) (Fin m) ℝ) (α β γ δ ε ζ : Fin m) :
    Continuous fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T ε ζ :=
  ((continuous_overlapMatrixRot U V α β).mul (continuous_overlapMatrixRot U V γ δ)).mul
    (continuous_overlapMatrixRot U V ε ζ)

private lemma integral_mul_three_overlapMatrixRot_expand {n m : ℕ}
    (U V : Matrix (Fin n) (Fin m) ℝ) (α β γ δ ε ζ : Fin m) :
    (∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T ε ζ
      ∂MeasureTheory.orthogonalHaarProbMeasure m) =
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
      orthHaarIntegral m 6 ![a, b, c, d₁, e, f] ![α, α, γ, γ, ε, ε] *
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n, ∑ t : Fin n,
          U i a * U j b * U k c * U l d₁ * U s e * U t f *
            V i β * V j β * V k δ * V l δ * V s ζ * V t ζ) := by
  let h : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → ℝ :=
    fun a b c d₁ e f ↦
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n, ∑ t : Fin n,
        U i a * U j b * U k c * U l d₁ * U s e * U t f *
          V i β * V j β * V k δ * V l δ * V s ζ * V t ζ
  let G : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m →
      Matrix.orthogonalGroup (Fin m) ℝ → ℝ :=
    fun a b c d₁ e f T ↦
      (T.1 a α * T.1 b α * T.1 c γ * T.1 d₁ γ * T.1 e ε * T.1 f ε) * h a b c d₁ e f
  have hpt : ∀ T : Matrix.orthogonalGroup (Fin m) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T ε ζ =
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d₁ : Fin m, ∑ e : Fin m, ∑ f : Fin m,
        G a b c d₁ e f T := by
    intro T
    rw [overlapMatrixRot_apply, overlapMatrixRot_apply, overlapMatrixRot_apply,
      ← sum6_factor_01_23_45]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d₁ _ ↦
      Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    have hinner :
        (∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β) *
          (∑ k : Fin n, ∑ l : Fin n, U k c * U l d₁ * V k δ * V l δ) *
          (∑ s : Fin n, ∑ t : Fin n, U s e * U t f * V s ζ * V t ζ) =
          h a b c d₁ e f := by
      dsimp only [h]
      rw [← sum6_factor_01_23_45 (m := n)]
      iterate 6 refine Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    dsimp only [G]
    rw [← hinner]
    ring
  have hint_prod : ∀ a b c d₁ e f : Fin m,
      (∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
        T.1 a α * T.1 b α * T.1 c γ * T.1 d₁ γ * T.1 e ε * T.1 f ε
        ∂MeasureTheory.orthogonalHaarProbMeasure m) =
      orthHaarIntegral m 6 ![a, b, c, d₁, e, f] ![α, α, γ, γ, ε, ε] := by
    intro a b c d₁ e f
    rw [orthHaarIntegral_def]
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun T ↦ ?_)
    simp [Fin.prod_univ_six, mul_assoc]
  have hcont : ∀ a b c d₁ e f : Fin m, Continuous (G a b c d₁ e f) := fun a b c d₁ e f ↦ by
    have hc0 : Continuous fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦
        T.1 a α * T.1 b α * T.1 c γ * T.1 d₁ γ * T.1 e ε * T.1 f ε :=
      ((((((continuous_orth_entry m a α).mul (continuous_orth_entry m b α)).mul
          (continuous_orth_entry m c γ)).mul (continuous_orth_entry m d₁ γ)).mul
        (continuous_orth_entry m e ε)).mul (continuous_orth_entry m f ε))
    exact hc0.mul continuous_const
  rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hpt),
    integral_sum_univ6 G hcont]
  iterate 6 refine Finset.sum_congr rfl fun _ _ ↦ ?_
  dsimp only [G]
  rw [MeasureTheory.integral_mul_const, hint_prod, mul_comm]

/-- Triple overlap expectation for coinciding first indices (`α = γ = ε`). -/
theorem integral_mul_three_overlapMatrixRot_same {n : ℕ} (hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (α β δ ζ : Fin (n - 1)) :
    (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T α δ *
        overlapMatrixRot U V T α ζ
      ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      (1 + 2 * kroneckerDelta β δ + 2 * kroneckerDelta β ζ + 2 * kroneckerDelta δ ζ +
          8 * (kroneckerDelta β δ * kroneckerDelta β ζ * kroneckerDelta δ ζ)) *
        (((n : ℝ) - 2) / ((n : ℝ) + 3) * kappa2 n) := by
  rw [integral_mul_three_overlapMatrixRot_expand,
    sum6_congr_left _ (fun a b c d₁ e f ↦ orthHaarIntegral_six_same_upper hn a b c d₁ e f α),
    joint_orthogonality_contract_three hjoint]
  ring

/-- Triple overlap expectation when `α = γ ≠ ε`. -/
theorem integral_mul_three_overlapMatrixRot_eq_left {n : ℕ} (hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    {α ε : Fin (n - 1)} (hαε : α ≠ ε) (β δ ζ : Fin (n - 1)) :
    (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T α δ *
        overlapMatrixRot U V T ε ζ
      ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      (1 + 2 * kroneckerDelta β δ) * (((n : ℝ) + 2) / ((n : ℝ) + 3) * kappa2 n) +
        (2 * kroneckerDelta β ζ + 2 * kroneckerDelta δ ζ +
          8 * (kroneckerDelta β δ * kroneckerDelta β ζ * kroneckerDelta δ ζ)) *
          (-1 / ((n : ℝ) + 3) * kappa2 n) := by
  rw [integral_mul_three_overlapMatrixRot_expand,
    sum6_congr_left _ (fun a b c d₁ e f ↦ orthHaarIntegral_six_two_upper_of_ne hn a b c d₁ e f hαε),
    joint_orthogonality_contract_three_two hjoint]

/-- Triple overlap expectation when `α = ε ≠ γ`. -/
theorem integral_mul_three_overlapMatrixRot_eq_mid {n : ℕ} (hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    {α γ : Fin (n - 1)} (hαγ : α ≠ γ) (β δ ζ : Fin (n - 1)) :
    (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T α ζ
      ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      (1 + 2 * kroneckerDelta β ζ) * (((n : ℝ) + 2) / ((n : ℝ) + 3) * kappa2 n) +
        (2 * kroneckerDelta β δ + 2 * kroneckerDelta δ ζ +
          8 * (kroneckerDelta β δ * kroneckerDelta β ζ * kroneckerDelta δ ζ)) *
          (-1 / ((n : ℝ) + 3) * kappa2 n) := by
  have hcomm : (fun T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T α ζ) =
      fun T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦
      overlapMatrixRot U V T α β * overlapMatrixRot U V T α ζ *
        overlapMatrixRot U V T γ δ := by
    funext T; ring
  rw [hcomm, integral_mul_three_overlapMatrixRot_eq_left hn hjoint hαγ β ζ δ,
    kroneckerDelta_comm ζ δ]
  have hprod : kroneckerDelta β ζ * kroneckerDelta β δ * kroneckerDelta δ ζ =
      kroneckerDelta β δ * kroneckerDelta β ζ * kroneckerDelta δ ζ := by ring
  rw [hprod]

/-- Triple overlap expectation when `γ = ε ≠ α`. -/
theorem integral_mul_three_overlapMatrixRot_eq_right {n : ℕ} (hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    {α γ : Fin (n - 1)} (hαγ : α ≠ γ) (β δ ζ : Fin (n - 1)) :
    (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T γ ζ
      ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      (1 + 2 * kroneckerDelta δ ζ) * (((n : ℝ) + 2) / ((n : ℝ) + 3) * kappa2 n) +
        (2 * kroneckerDelta β δ + 2 * kroneckerDelta β ζ +
          8 * (kroneckerDelta β δ * kroneckerDelta β ζ * kroneckerDelta δ ζ)) *
          (-1 / ((n : ℝ) + 3) * kappa2 n) := by
  have hcomm : (fun T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T γ ζ) =
      fun T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦
      overlapMatrixRot U V T γ δ * overlapMatrixRot U V T γ ζ *
        overlapMatrixRot U V T α β := by
    funext T; ring
  rw [hcomm, integral_mul_three_overlapMatrixRot_eq_left hn hjoint hαγ.symm δ ζ β,
    kroneckerDelta_comm δ β, kroneckerDelta_comm ζ β]
  have hprod : kroneckerDelta δ ζ * kroneckerDelta β δ * kroneckerDelta β ζ =
      kroneckerDelta β δ * kroneckerDelta β ζ * kroneckerDelta δ ζ := by ring
  rw [hprod]

/-- Triple overlap expectation when `α`, `γ`, `ε` are pairwise distinct. -/
theorem integral_mul_three_overlapMatrixRot_distinct {n : ℕ} (hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    {α γ ε : Fin (n - 1)} (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε)
    (β δ ζ : Fin (n - 1)) :
    (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T ε ζ
      ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      (((n : ℝ) ^ 2 + (n : ℝ) - 4) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n) +
        (2 * kroneckerDelta β δ + 2 * kroneckerDelta β ζ + 2 * kroneckerDelta δ ζ) *
          (-((n : ℝ) + 1) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n) +
        8 * (kroneckerDelta β δ * kroneckerDelta β ζ * kroneckerDelta δ ζ) *
          (2 / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n) := by
  rw [integral_mul_three_overlapMatrixRot_expand,
    sum6_congr_left _
      (fun a b c d₁ e f ↦ orthHaarIntegral_six_distinct_upper hn a b c d₁ e f hαγ hαε hγε),
    joint_orthogonality_contract_three hjoint]
  ring

/-- Lemma 3 (, Equations (37)--(39) of `arXiv:2210.00639v1`): general
expected product of three overlap entries under Haar integration on $\mathbb{O}_{n-1}$. -/
theorem integral_mul_three_overlapMatrixRot {n : ℕ} (hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (α β γ δ ε ζ : Fin (n - 1)) :
    (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T ε ζ
      ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      kappa3 n *
        (((n : ℝ) ^ 2 + (n : ℝ) - 4) -
         2 * ((n : ℝ) + 1) *
           ((if α = γ then (1 : ℝ) else 0) + (if α = ε then (1 : ℝ) else 0) +
            (if γ = ε then (1 : ℝ) else 0) +
            (if β = δ then (1 : ℝ) else 0) + (if β = ζ then (1 : ℝ) else 0) +
            (if δ = ζ then (1 : ℝ) else 0)) +
         16 * ((if α = γ then (1 : ℝ) else 0) * (if α = ε then (1 : ℝ) else 0) *
                 (if γ = ε then (1 : ℝ) else 0) +
               (if β = δ then (1 : ℝ) else 0) * (if β = ζ then (1 : ℝ) else 0) *
                 (if δ = ζ then (1 : ℝ) else 0)) +
         8 * ((if α = γ then (1 : ℝ) else 0) + (if α = ε then (1 : ℝ) else 0) +
              (if γ = ε then (1 : ℝ) else 0)) *
             ((if β = δ then (1 : ℝ) else 0) + (if β = ζ then (1 : ℝ) else 0) +
              (if δ = ζ then (1 : ℝ) else 0)) -
         8 * ((n : ℝ) - 1) *
           (((if α = γ then (1 : ℝ) else 0) + (if α = ε then (1 : ℝ) else 0) +
             (if γ = ε then (1 : ℝ) else 0)) *
            ((if β = δ then (1 : ℝ) else 0) * (if β = ζ then (1 : ℝ) else 0) *
             (if δ = ζ then (1 : ℝ) else 0)) +
            ((if β = δ then (1 : ℝ) else 0) + (if β = ζ then (1 : ℝ) else 0) +
             (if δ = ζ then (1 : ℝ) else 0)) *
            ((if α = γ then (1 : ℝ) else 0) * (if α = ε then (1 : ℝ) else 0) *
             (if γ = ε then (1 : ℝ) else 0))) +
         8 * ((n : ℝ) - 1) ^ 2 *
           ((if α = γ then (1 : ℝ) else 0) * (if α = ε then (1 : ℝ) else 0) *
            (if γ = ε then (1 : ℝ) else 0)) *
           ((if β = δ then (1 : ℝ) else 0) * (if β = ζ then (1 : ℝ) else 0) *
            (if δ = ζ then (1 : ℝ) else 0)) +
         2 * ((n : ℝ) - 3) * ((n : ℝ) + 3) *
           ((if α = γ then (1 : ℝ) else 0) * (if β = δ then (1 : ℝ) else 0) +
            (if α = ε then (1 : ℝ) else 0) * (if β = ζ then (1 : ℝ) else 0) +
            (if γ = ε then (1 : ℝ) else 0) * (if δ = ζ then (1 : ℝ) else 0))) := by
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hkd : ∀ x y : Fin (n - 1), (if x = y then (1 : ℝ) else 0) = kroneckerDelta x y :=
    fun _ _ ↦ rfl
  rw [kappa3_eq_kappa2]
  simp_rw [hkd]
  rcases eq_or_ne α γ with rfl | hαγ
  · rcases eq_or_ne α ε with rfl | hαε
    · rw [integral_mul_three_overlapMatrixRot_same (by omega) hjoint]
      simp only [kroneckerDelta_self]
      field_simp
      ring
    · rw [integral_mul_three_overlapMatrixRot_eq_left (by omega) hjoint hαε]
      simp only [kroneckerDelta_self, kroneckerDelta_of_ne hαε]
      field_simp
      ring
  · rcases eq_or_ne α ε with rfl | hαε
    · rw [integral_mul_three_overlapMatrixRot_eq_mid (by omega) hjoint hαγ]
      simp only [kroneckerDelta_self, kroneckerDelta_of_ne hαγ, kroneckerDelta_of_ne hαγ.symm]
      field_simp
      ring
    · rcases eq_or_ne γ ε with rfl | hγε
      · rw [integral_mul_three_overlapMatrixRot_eq_right (by omega) hjoint hαγ]
        simp only [kroneckerDelta_self, kroneckerDelta_of_ne hαγ]
        field_simp
        ring
      · rw [integral_mul_three_overlapMatrixRot_distinct hn hjoint hαγ hαε hγε]
        simp only [kroneckerDelta_of_ne hαγ, kroneckerDelta_of_ne hαε, kroneckerDelta_of_ne hγε]
        field_simp
        ring

private lemma overlapMatrixRot_sum_left {n m : ℕ}
    {U V : Matrix (Fin n) (Fin m) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (T : Matrix.orthogonalGroup (Fin m) ℝ) (ζ : Fin m) :
    (∑ ε : Fin m, overlapMatrixRot U V T ε ζ) = 1 := by
  have hTT : T.1 * T.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp T.2
  have hrot : Vᵀ * (U * T.1) * (U * T.1)ᵀ * V = 1 := by
    calc Vᵀ * (U * T.1) * (U * T.1)ᵀ * V
        = Vᵀ * U * (T.1 * T.1ᵀ) * Uᵀ * V := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Vᵀ * U * Uᵀ * V := by rw [hTT, Matrix.mul_one]
      _ = 1 := hjoint
  have hdiag := congrFun (congrFun hrot ζ) ζ
  simp only [Matrix.one_apply, ↓reduceIte] at hdiag
  rw [← hdiag]
  have hsplit : Vᵀ * (U * T.1) * (U * T.1)ᵀ * V =
      (Vᵀ * (U * T.1)) * ((U * T.1)ᵀ * V) := by
    simp only [Matrix.mul_assoc]
  rw [hsplit, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  simp only [overlapMatrixRot_def, overlapMatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  have h1 : (∑ i : Fin n, V i ζ * ∑ k : Fin m, U i k * T.1 k ε) =
      ∑ i : Fin n, (∑ k : Fin m, U i k * T.1 k ε) * V i ζ :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, sq]

private lemma overlapMatrixRot_sum_right {n m : ℕ}
    {U V : Matrix (Fin n) (Fin m) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (T : Matrix.orthogonalGroup (Fin m) ℝ) (ε : Fin m) :
    (∑ ζ : Fin m, overlapMatrixRot U V T ε ζ) = 1 := by
  have hTT : T.1ᵀ * T.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp T.2
  have hA : (Vᵀ * U) * (Vᵀ * U)ᵀ = 1 := by
    calc (Vᵀ * U) * (Vᵀ * U)ᵀ
        = Vᵀ * U * Uᵀ * V := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = 1 := hjoint
  have hA' : (Vᵀ * U)ᵀ * (Vᵀ * U) = 1 := mul_eq_one_comm.mp hA
  have hrot : (U * T.1)ᵀ * V * Vᵀ * (U * T.1) = 1 := by
    calc (U * T.1)ᵀ * V * Vᵀ * (U * T.1)
        = T.1ᵀ * ((Vᵀ * U)ᵀ * (Vᵀ * U)) * T.1 := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA', Matrix.mul_one, hTT]
  have hdiag := congrFun (congrFun hrot ε) ε
  simp only [Matrix.one_apply, ↓reduceIte] at hdiag
  rw [← hdiag]
  have hsplit : (U * T.1)ᵀ * V * Vᵀ * (U * T.1) =
      ((U * T.1)ᵀ * V) * (Vᵀ * (U * T.1)) := by
    simp only [Matrix.mul_assoc]
  rw [hsplit, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  simp only [overlapMatrixRot_def, overlapMatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  have h1 : (∑ i : Fin n, V i ζ * ∑ k : Fin m, U i k * T.1 k ε) =
      ∑ i : Fin n, (∑ k : Fin m, U i k * T.1 k ε) * V i ζ :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, sq]

/-- Marginal consistency: summing
$\mathbb{E}(P_{\alpha\beta} P_{\gamma\delta} P_{\varepsilon\zeta})$ over
$\varepsilon \in \{1,\dots,n-1\}$ recovers $\mathbb{E}(P_{\alpha\beta} P_{\gamma\delta})$. -/
theorem sum_integral_mul_three_overlapMatrixRot_left {n : ℕ} (_hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (α β γ δ ζ : Fin (n - 1)) :
    (∑ ε : Fin (n - 1), ∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T ε ζ
      ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      ∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
        overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ
        ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1) := by
  rw [← MeasureTheory.integral_finsetSum _ fun ε _ ↦
    (continuous_mul_three_overlapMatrixRot U V α β γ δ ε ζ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  have hsum : ∀ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      (∑ ε : Fin (n - 1),
        overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
          overlapMatrixRot U V T ε ζ) =
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ := by
    intro T
    rw [← Finset.mul_sum, overlapMatrixRot_sum_left hjoint T ζ, mul_one]
  simp_rw [hsum]

/-- Marginal consistency: summing
$\mathbb{E}(P_{\alpha\beta} P_{\gamma\delta} P_{\varepsilon\zeta})$ over
$\zeta \in \{1,\dots,n-1\}$ recovers $\mathbb{E}(P_{\alpha\beta} P_{\gamma\delta})$. -/
theorem sum_integral_mul_three_overlapMatrixRot_right {n : ℕ} (_hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (α β γ δ ε : Fin (n - 1)) :
    (∑ ζ : Fin (n - 1), ∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
        overlapMatrixRot U V T ε ζ
      ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      ∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
        overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ
        ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1) := by
  rw [← MeasureTheory.integral_finsetSum _ fun ζ _ ↦
    (continuous_mul_three_overlapMatrixRot U V α β γ δ ε ζ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  have hsum : ∀ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      (∑ ζ : Fin (n - 1),
        overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
          overlapMatrixRot U V T ε ζ) =
      overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ := by
    intro T
    rw [← Finset.mul_sum, overlapMatrixRot_sum_right hjoint T ε, mul_one]
  simp_rw [hsum]

end TripleOverlap

/-! ### 3. Third Uncentered and Centered CV Moments -/

section ThirdCVMoments

private lemma sum_spectralMoment_one {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → ℝ) :
    (∑ α : Fin (n - 1), lam α) = ((n : ℝ) - 1) * spectralMoment lam 1 := by
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one (by omega)
  have hm0 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rw [spectralMoment_def, hm_cast]
  simp only [pow_one]
  field_simp

private lemma sum_spectralMoment_two {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → ℝ) :
    (∑ α : Fin (n - 1), lam α ^ 2) = ((n : ℝ) - 1) * spectralMoment lam 2 := by
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one (by omega)
  have hm0 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rw [spectralMoment_def, hm_cast]
  field_simp

private lemma sum_spectralMoment_three {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → ℝ) :
    (∑ α : Fin (n - 1), lam α ^ 3) = ((n : ℝ) - 1) * spectralMoment lam 3 := by
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_sub_one (by omega)
  have hm0 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rw [spectralMoment_def, hm_cast]
  field_simp

private lemma sum_triple_lam {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → ℝ) :
    (∑ α : Fin (n - 1), ∑ γ : Fin (n - 1), ∑ ε : Fin (n - 1), lam α * lam γ * lam ε) =
      ((n : ℝ) - 1) ^ 3 * spectralMoment lam 1 ^ 3 := by
  have h1 := sum_spectralMoment_one hn lam
  have h3 : ∀ α γ : Fin (n - 1),
      (∑ ε : Fin (n - 1), lam α * lam γ * lam ε) =
        lam α * lam γ * (((n : ℝ) - 1) * spectralMoment lam 1) := fun α γ ↦ by
    rw [← Finset.mul_sum, h1]
  have h2 : ∀ α : Fin (n - 1),
      (∑ γ : Fin (n - 1), ∑ ε : Fin (n - 1), lam α * lam γ * lam ε) =
        lam α * (((n : ℝ) - 1) * spectralMoment lam 1) ^ 2 := fun α ↦ by
    simp_rw [h3, ← Finset.sum_mul, ← Finset.mul_sum, h1]
    ring
  simp_rw [h2, ← Finset.sum_mul, h1]
  ring

private lemma sum_triple_lam_d2_12 {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → ℝ) :
    (∑ α : Fin (n - 1), ∑ γ : Fin (n - 1), ∑ ε : Fin (n - 1),
      lam α * lam γ * lam ε * kroneckerDelta α γ) =
      ((n : ℝ) - 1) ^ 2 * spectralMoment lam 1 * spectralMoment lam 2 := by
  have h1 := sum_spectralMoment_one hn lam
  have h2 := sum_spectralMoment_two hn lam
  have h3 : ∀ α γ : Fin (n - 1),
      (∑ ε : Fin (n - 1), lam α * lam γ * lam ε * kroneckerDelta α γ) =
        (lam α * lam γ * kroneckerDelta α γ) * (((n : ℝ) - 1) * spectralMoment lam 1) :=
    fun α γ ↦ by
      simp_rw [mul_right_comm _ (lam _) (kroneckerDelta α γ), ← Finset.mul_sum, h1]
  simp_rw [h3, ← Finset.sum_mul]
  have h4 : ∀ α : Fin (n - 1),
      (∑ γ : Fin (n - 1), lam α * lam γ * kroneckerDelta α γ) = lam α ^ 2 := fun α ↦ by
    have h5 : ∀ γ : Fin (n - 1),
        lam α * lam γ * kroneckerDelta α γ = if γ = α then lam α * lam γ else 0 := fun γ ↦ by
      by_cases hαγ : α = γ
      · subst hαγ; simp [kroneckerDelta_apply]
      · simp [kroneckerDelta_apply, hαγ, Ne.symm hαγ]
    simp_rw [h5, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]
  simp_rw [h4, h2]
  ring

private lemma sum_triple_lam_d2_13 {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → ℝ) :
    (∑ α : Fin (n - 1), ∑ γ : Fin (n - 1), ∑ ε : Fin (n - 1),
      lam α * lam γ * lam ε * kroneckerDelta α ε) =
      ((n : ℝ) - 1) ^ 2 * spectralMoment lam 1 * spectralMoment lam 2 := by
  have h1 := sum_spectralMoment_one hn lam
  have h2 := sum_spectralMoment_two hn lam
  have h3 : ∀ α γ : Fin (n - 1),
      (∑ ε : Fin (n - 1), lam α * lam γ * lam ε * kroneckerDelta α ε) =
        lam γ * (lam α ^ 2) := fun α γ ↦ by
    have h4 : ∀ ε : Fin (n - 1),
        lam α * lam γ * lam ε * kroneckerDelta α ε =
          if ε = α then lam γ * (lam α * lam ε) else 0 := fun ε ↦ by
      by_cases hαε : α = ε
      · subst hαε; simp [kroneckerDelta_apply]; ring
      · simp [kroneckerDelta_apply, hαε, Ne.symm hαε]
    simp_rw [h4, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]
  simp_rw [h3, ← Finset.sum_mul, h1, ← Finset.mul_sum, h2]
  ring

private lemma sum_triple_lam_d2_23 {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → ℝ) :
    (∑ α : Fin (n - 1), ∑ γ : Fin (n - 1), ∑ ε : Fin (n - 1),
      lam α * lam γ * lam ε * kroneckerDelta γ ε) =
      ((n : ℝ) - 1) ^ 2 * spectralMoment lam 1 * spectralMoment lam 2 := by
  have h1 := sum_spectralMoment_one hn lam
  have h2 := sum_spectralMoment_two hn lam
  have h3 : ∀ α γ : Fin (n - 1),
      (∑ ε : Fin (n - 1), lam α * lam γ * lam ε * kroneckerDelta γ ε) =
        lam α * (lam γ ^ 2) := fun α γ ↦ by
    have h4 : ∀ ε : Fin (n - 1),
        lam α * lam γ * lam ε * kroneckerDelta γ ε =
          if ε = γ then lam α * (lam γ * lam ε) else 0 := fun ε ↦ by
      by_cases hγε : γ = ε
      · subst hγε; simp [kroneckerDelta_apply]; ring
      · simp [kroneckerDelta_apply, hγε, Ne.symm hγε]
    simp_rw [h4, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]
  simp_rw [h3, ← Finset.mul_sum, h2, ← Finset.sum_mul, h1]
  ring

private lemma sum_triple_lam_d2_all {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → ℝ) :
    (∑ α : Fin (n - 1), ∑ γ : Fin (n - 1), ∑ ε : Fin (n - 1),
      lam α * lam γ * lam ε * (kroneckerDelta α γ * kroneckerDelta α ε * kroneckerDelta γ ε)) =
      ((n : ℝ) - 1) * spectralMoment lam 3 := by
  have h3 := sum_spectralMoment_three hn lam
  have h1 : ∀ α γ : Fin (n - 1),
      (∑ ε : Fin (n - 1),
        lam α * lam γ * lam ε *
          (kroneckerDelta α γ * kroneckerDelta α ε * kroneckerDelta γ ε)) =
        if γ = α then lam α ^ 3 else 0 := fun α γ ↦ by
    by_cases hαγ : α = γ
    · subst hαγ
      have h2 : ∀ ε : Fin (n - 1),
          lam α * lam α * lam ε *
            (kroneckerDelta α α * kroneckerDelta α ε * kroneckerDelta α ε) =
            if ε = α then lam α * lam α * lam ε else 0 := fun ε ↦ by
        by_cases hαε : α = ε
        · subst hαε; simp [kroneckerDelta_apply]
        · simp [kroneckerDelta_apply, hαε, Ne.symm hαε]
      simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · have hγα : γ ≠ α := Ne.symm hαγ
      simp [kroneckerDelta_apply, hαγ, hγα]
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h3]

private lemma sum_triple_sigma {n : ℕ} (hn : 2 ≤ n) (lam : Fin (n - 1) → ℝ) :
    (∑ α : Fin (n - 1), ∑ γ : Fin (n - 1), ∑ ε : Fin (n - 1),
      lam α * lam γ * lam ε * (kroneckerDelta α γ + kroneckerDelta α ε + kroneckerDelta γ ε)) =
      3 * ((n : ℝ) - 1) ^ 2 * spectralMoment lam 1 * spectralMoment lam 2 := by
  have h1 : ∀ α γ ε : Fin (n - 1),
      lam α * lam γ * lam ε * (kroneckerDelta α γ + kroneckerDelta α ε + kroneckerDelta γ ε) =
        lam α * lam γ * lam ε * kroneckerDelta α γ +
        lam α * lam γ * lam ε * kroneckerDelta α ε +
        lam α * lam γ * lam ε * kroneckerDelta γ ε := fun _ _ _ ↦ by ring
  simp_rw [h1, Finset.sum_add_distrib,
    sum_triple_lam_d2_12 hn, sum_triple_lam_d2_13 hn, sum_triple_lam_d2_23 hn]
  ring

private lemma sum_six_sep {m : ℕ} (F G : Fin m → Fin m → Fin m → ℝ) :
    (∑ α : Fin m, ∑ β : Fin m, ∑ γ : Fin m, ∑ δ : Fin m, ∑ ε : Fin m, ∑ ζ : Fin m,
      F α γ ε * G β δ ζ) =
      (∑ α : Fin m, ∑ γ : Fin m, ∑ ε : Fin m, F α γ ε) *
        (∑ β : Fin m, ∑ δ : Fin m, ∑ ζ : Fin m, G β δ ζ) := by
  have h1 : ∀ α β γ δ : Fin m,
      (∑ ε : Fin m, ∑ ζ : Fin m, F α γ ε * G β δ ζ) =
        (∑ ε : Fin m, F α γ ε) * (∑ ζ : Fin m, G β δ ζ) := by
    intro α β γ δ
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [h1]
  have h2 : ∀ α β : Fin m,
      (∑ γ : Fin m, ∑ δ : Fin m, (∑ ε : Fin m, F α γ ε) * (∑ ζ : Fin m, G β δ ζ)) =
        (∑ γ : Fin m, ∑ ε : Fin m, F α γ ε) * (∑ δ : Fin m, ∑ ζ : Fin m, G β δ ζ) := by
    intro α β
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [h2, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Uncentered third moment of the rotated CV coefficient (Equation (40) /
of `arXiv:2210.00639v1`, with the missing closing parenthesis after
$\overline{\bm{\lambda}}^3\overline{\bm{\mu}^3}$ restored):
$\mathbb{E}({\tt CV}^3) = (n - 1)^4 \hat{\kappa} \bigl[
(n^2 + n - 4)(n - 1)^2 \overline{\bm{\lambda}}^3 \overline{\bm{\mu}}^3
- 6(n + 1)(n - 1)(\overline{\bm{\lambda}}\overline{\bm{\lambda}^2}\overline{\bm{\mu}}^3 +
  \overline{\bm{\lambda}}^3\overline{\bm{\mu}}\overline{\bm{\mu}^2})
+ 16(\overline{\bm{\lambda}^3}\overline{\bm{\mu}}^3 +
  \overline{\bm{\lambda}}^3\overline{\bm{\mu}^3})
+ 6(n^2 + 3)\overline{\bm{\lambda}}\overline{\bm{\lambda}^2}
  \overline{\bm{\mu}}\overline{\bm{\mu}^2}
- 24(\overline{\bm{\lambda}}\overline{\bm{\lambda}^2}\overline{\bm{\mu}^3} +
  \overline{\bm{\lambda}^3}\overline{\bm{\mu}}\overline{\bm{\mu}^2})
+ 8 \overline{\bm{\lambda}^3} \overline{\bm{\mu}^3} \bigr]$. -/
theorem cvMoment_three {n : ℕ} (hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (lam μ : Fin (n - 1) → ℝ) :
    cvMoment U V lam μ 3 =
      ((n : ℝ) - 1) ^ 4 * kappa3 n *
        (((n : ℝ) ^ 2 + (n : ℝ) - 4) * ((n : ℝ) - 1) ^ 2 *
           spectralMoment lam 1 ^ 3 * spectralMoment μ 1 ^ 3 -
         6 * ((n : ℝ) + 1) * ((n : ℝ) - 1) *
           (spectralMoment lam 1 * spectralMoment lam 2 * spectralMoment μ 1 ^ 3 +
            spectralMoment lam 1 ^ 3 * spectralMoment μ 1 * spectralMoment μ 2) +
         16 * (spectralMoment lam 3 * spectralMoment μ 1 ^ 3 +
               spectralMoment lam 1 ^ 3 * spectralMoment μ 3) +
         6 * ((n : ℝ) ^ 2 + 3) *
           spectralMoment lam 1 * spectralMoment lam 2 * spectralMoment μ 1 * spectralMoment μ 2 -
         24 * (spectralMoment lam 1 * spectralMoment lam 2 * spectralMoment μ 3 +
               spectralMoment lam 3 * spectralMoment μ 1 * spectralMoment μ 2) +
         8 * spectralMoment lam 3 * spectralMoment μ 3) := by
  let F : Fin (n - 1) → Fin (n - 1) → Fin (n - 1) → Fin (n - 1) →
      Fin (n - 1) → Fin (n - 1) → Matrix.orthogonalGroup (Fin (n - 1)) ℝ → ℝ :=
    fun α β γ δ ε ζ T ↦ (lam α * lam γ * lam ε * μ β * μ δ * μ ζ) *
      (overlapMatrixRot U V T α β * overlapMatrixRot U V T γ δ *
       overlapMatrixRot U V T ε ζ)
  have hcube : ∀ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
      cvCoeffRot U V lam μ T ^ 3 =
      ∑ α : Fin (n - 1), ∑ β : Fin (n - 1), ∑ γ : Fin (n - 1),
        ∑ δ : Fin (n - 1), ∑ ε : Fin (n - 1), ∑ ζ : Fin (n - 1),
          F α β γ δ ε ζ T := by
    intro T
    rw [pow_three, ← mul_assoc, cvCoeffRot_eq_sum, ← sum6_factor_01_23_45]
    iterate 6 refine Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [F]
    ring
  rw [cvMoment_def, MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hcube),
    integral_sum_univ6 F fun α β γ δ ε ζ ↦
      continuous_const.mul (continuous_mul_three_overlapMatrixRot U V α β γ δ ε ζ)]
  let σ : Fin (n - 1) → Fin (n - 1) → Fin (n - 1) → ℝ :=
    fun α γ ε ↦ kroneckerDelta α γ + kroneckerDelta α ε + kroneckerDelta γ ε
  let τ : Fin (n - 1) → Fin (n - 1) → Fin (n - 1) → ℝ :=
    fun β δ ζ ↦ kroneckerDelta β δ + kroneckerDelta β ζ + kroneckerDelta δ ζ
  let φ : Fin (n - 1) → Fin (n - 1) → Fin (n - 1) → ℝ :=
    fun α γ ε ↦ kroneckerDelta α γ * kroneckerDelta α ε * kroneckerDelta γ ε
  let ψ : Fin (n - 1) → Fin (n - 1) → Fin (n - 1) → ℝ :=
    fun β δ ζ ↦ kroneckerDelta β δ * kroneckerDelta β ζ * kroneckerDelta δ ζ
  have hexp : ∀ α β γ δ ε ζ : Fin (n - 1),
      (∫ T : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
        F α β γ δ ε ζ T ∂MeasureTheory.orthogonalHaarProbMeasure (n - 1)) =
      (kappa3 n * ((n : ℝ) ^ 2 + (n : ℝ) - 4)) *
        ((lam α * lam γ * lam ε) * (μ β * μ δ * μ ζ)) -
      (2 * ((n : ℝ) + 1) * kappa3 n) *
        ((lam α * lam γ * lam ε * σ α γ ε) * (μ β * μ δ * μ ζ)) -
      (2 * ((n : ℝ) + 1) * kappa3 n) *
        ((lam α * lam γ * lam ε) * (μ β * μ δ * μ ζ * τ β δ ζ)) +
      (16 * kappa3 n) *
        ((lam α * lam γ * lam ε * φ α γ ε) * (μ β * μ δ * μ ζ)) +
      (16 * kappa3 n) *
        ((lam α * lam γ * lam ε) * (μ β * μ δ * μ ζ * ψ β δ ζ)) +
      (8 * kappa3 n) *
        ((lam α * lam γ * lam ε * σ α γ ε) * (μ β * μ δ * μ ζ * τ β δ ζ)) -
      (8 * ((n : ℝ) - 1) * kappa3 n) *
        ((lam α * lam γ * lam ε * σ α γ ε) * (μ β * μ δ * μ ζ * ψ β δ ζ)) -
      (8 * ((n : ℝ) - 1) * kappa3 n) *
        ((lam α * lam γ * lam ε * φ α γ ε) * (μ β * μ δ * μ ζ * τ β δ ζ)) +
      (8 * ((n : ℝ) - 1) ^ 2 * kappa3 n) *
        ((lam α * lam γ * lam ε * φ α γ ε) * (μ β * μ δ * μ ζ * ψ β δ ζ)) +
      (2 * ((n : ℝ) - 3) * ((n : ℝ) + 3) * kappa3 n) *
        ((lam α * lam γ * lam ε * kroneckerDelta α γ) *
          (μ β * μ δ * μ ζ * kroneckerDelta β δ)) +
      (2 * ((n : ℝ) - 3) * ((n : ℝ) + 3) * kappa3 n) *
        ((lam α * lam γ * lam ε * kroneckerDelta α ε) *
          (μ β * μ δ * μ ζ * kroneckerDelta β ζ)) +
      (2 * ((n : ℝ) - 3) * ((n : ℝ) + 3) * kappa3 n) *
        ((lam α * lam γ * lam ε * kroneckerDelta γ ε) *
          (μ β * μ δ * μ ζ * kroneckerDelta δ ζ)) := by
    intro α β γ δ ε ζ
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul, integral_mul_three_overlapMatrixRot hn hjoint]
    have hkd : ∀ x y : Fin (n - 1), (if x = y then (1 : ℝ) else 0) = kroneckerDelta x y :=
      fun _ _ ↦ rfl
    simp_rw [hkd]
    dsimp only [σ, τ, φ, ψ]
    ring
  simp_rw [hexp]
  simp only [sum6_add, sum6_sub, sum6_const_mul]
  simp_rw [sum_six_sep]
  dsimp only [σ, τ, φ, ψ]
  rw [sum_triple_lam (by omega) lam, sum_triple_lam (by omega) μ,
    sum_triple_sigma (by omega) lam, sum_triple_sigma (by omega) μ,
    sum_triple_lam_d2_all (by omega) lam, sum_triple_lam_d2_all (by omega) μ,
    sum_triple_lam_d2_12 (by omega) lam, sum_triple_lam_d2_12 (by omega) μ,
    sum_triple_lam_d2_13 (by omega) lam, sum_triple_lam_d2_13 (by omega) μ,
    sum_triple_lam_d2_23 (by omega) lam, sum_triple_lam_d2_23 (by omega) μ]
  ring

/-- Third centered moment in terms of uncentered moments (Equation (41) / ):
$\mathbb{E}({\tt CV}_c^3) = \mathbb{E}({\tt CV}^3) - 3 \mathbb{E}({\tt CV}^2) \mathbb{E}({\tt CV}) +
2 \mathbb{E}({\tt CV})^3$. -/
theorem cvCenteredMoment_three_eq {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) :
    cvCenteredMoment U V lam μ 3 =
      cvMoment U V lam μ 3 - 3 * cvMoment U V lam μ 2 * cvMoment U V lam μ 1 +
        2 * cvMoment U V lam μ 1 ^ 3 := by
  rw [cvCenteredMoment_def]
  set c := cvMoment U V lam μ 1
  have hexp : ∀ T : Matrix.orthogonalGroup (Fin m) ℝ,
      cvCoeffRotCentered U V lam μ T ^ 3 =
      ((cvCoeffRot U V lam μ T ^ 3 - 3 * c * cvCoeffRot U V lam μ T ^ 2) +
        3 * c ^ 2 * cvCoeffRot U V lam μ T) - c ^ 3 := fun T ↦ by
    rw [cvCoeffRotCentered_def]
    ring
  rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hexp)]
  have hint3 := integrable_cvCoeffRot_pow U V lam μ 3
  have hint2 : MeasureTheory.Integrable
      (fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦ 3 * c * cvCoeffRot U V lam μ T ^ 2)
      (MeasureTheory.orthogonalHaarProbMeasure m) :=
    (integrable_cvCoeffRot_pow U V lam μ 2).const_mul (3 * c)
  have hint1 : MeasureTheory.Integrable
      (fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦ 3 * c ^ 2 * cvCoeffRot U V lam μ T)
      (MeasureTheory.orthogonalHaarProbMeasure m) := by
    simpa only [pow_one] using (integrable_cvCoeffRot_pow U V lam μ 1).const_mul (3 * c ^ 2)
  have hintc : MeasureTheory.Integrable
      (fun _ : Matrix.orthogonalGroup (Fin m) ℝ ↦ c ^ 3)
      (MeasureTheory.orthogonalHaarProbMeasure m) :=
    MeasureTheory.integrable_const _
  have hint32 : MeasureTheory.Integrable
      (fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦
        cvCoeffRot U V lam μ T ^ 3 - 3 * c * cvCoeffRot U V lam μ T ^ 2)
      (MeasureTheory.orthogonalHaarProbMeasure m) := hint3.sub hint2
  have hint321 : MeasureTheory.Integrable
      (fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦
        (cvCoeffRot U V lam μ T ^ 3 - 3 * c * cvCoeffRot U V lam μ T ^ 2) +
          3 * c ^ 2 * cvCoeffRot U V lam μ T)
      (MeasureTheory.orthogonalHaarProbMeasure m) := hint32.add hint1
  rw [MeasureTheory.integral_sub hint321 hintc,
    MeasureTheory.integral_add hint32 hint1,
    MeasureTheory.integral_sub hint3 hint2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const]
  have hm1 : (∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
      cvCoeffRot U V lam μ T ∂MeasureTheory.orthogonalHaarProbMeasure m) = c := by
    simpa only [pow_one] using (cvMoment_def U V lam μ 1).symm
  simp only [MeasureTheory.probReal_univ, one_smul, ← cvMoment_def, hm1]
  ring

private lemma four_le_denom_ne_zero {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) - 1 ≠ 0 ∧ (n : ℝ) - 2 ≠ 0 ∧ (n : ℝ) - 3 ≠ 0 ∧
      (n : ℝ) + 1 ≠ 0 ∧ (n : ℝ) + 3 ≠ 0 := by
  have hn' : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Theorem 1 part 3 (Equation (8) /  and , lines 598--609
of `arXiv:2210.00639v1`): third centered moment of the rotated CV coefficient:
$\mathbb{E}({\tt CV}_c^3) = \frac{8(n - 1)^3}{(n - 3)(n - 2)(n + 1)(n + 3)}
\overline{\bm{\lambda}_c^3} \overline{\bm{\mu}_c^3}$. -/
theorem cvCenteredMoment_three {n : ℕ} (hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hjoint : Vᵀ * U * Uᵀ * V = 1)
    (lam μ : Fin (n - 1) → ℝ) :
    cvCenteredMoment U V lam μ 3 =
      8 * ((n : ℝ) - 1) ^ 3 /
        (((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) + 1) * ((n : ℝ) + 3)) *
        centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3 := by
  have hd : 0 < n - 1 := by omega
  obtain ⟨hn1, hn2, hn3, hnp1, hnp3⟩ := four_le_denom_ne_zero hn
  rw [cvCenteredMoment_three_eq, cvMoment_three hn hjoint, cvMoment_two (by omega) hjoint,
    cvMoment_one (by omega) hjoint, centeredSpectralMoment_three hd lam,
    centeredSpectralMoment_three hd μ, kappa3_def, kappa2_def]
  field_simp
  ring

end ThirdCVMoments

end Papers.arxiv_2210_00639
