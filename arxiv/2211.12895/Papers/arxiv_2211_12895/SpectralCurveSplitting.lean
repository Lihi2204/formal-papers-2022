module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2211_12895.DressingRecurrence
public import Papers.arxiv_2211_12895.OrthogonalGauge
public import Papers.arxiv_2211_12895.SpectralCurve

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Spectral Curve Splitting for Linearly Dependent Potentials

Formalizes the `(2 \times 2) \oplus (1 \times 1)` monodromy splitting and polynomial-ring spectral
curve factorization for aligned and general rank-1 linearly dependent potentials in
`arXiv:2211.12895v2`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».canonical_aligned_components`,
  `Papers.«arxiv-2211.12895».charpoly_monodromyMatrix_of_aligned`: block-diagonal splitting when
  `p_2 \equiv q_2 \equiv 0` and `c_{n+3} = c_{n+4} = 0`.
* `Papers.«arxiv-2211.12895».charpoly_monodromyMatrix_of_rankOne`,
  `Papers.«arxiv-2211.12895».charpoly_monodromyPoly_of_rankOne`: uniform `(\lambda, t)`-independent
  similarity gauge splitting and `(ℂ[X])[Y]` characteristic-polynomial factorization for general
  rank-1 potentials `p(t) = \varphi(t) v`, `q(t) = \psi(t) w` (`v \cdot w \neq 0`,
  `C_n^t v = \mu_1 v`, `C_n w = \mu_2 w`).

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`), Introduction and
  Discussions & conclusions (lines 189, 1029): `canonical_aligned_components`,
  `charpoly_monodromyMatrix_of_aligned`, `charpoly_monodromyMatrix_of_rankOne`,
  `charpoly_monodromyPoly_of_rankOne`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix Polynomial

private lemma fin3_cases_zero {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (0 : Fin 3) = a := rfl
private lemma fin3_cases_one {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (1 : Fin 3) = f 0 := rfl
private lemma fin3_cases_two {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (2 : Fin 3) = f 1 := rfl
private lemma fin2_cases_one {α : Fin 2 → Sort*} (a : α 0) (f : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α a f (1 : Fin 2) = f 0 := rfl

private lemma mat_map_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A B : Matrix (Fin 3) (Fin 3) R) : A.map φ * B.map φ = (A * B).map φ :=
  Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, map_sum, map_mul]

private def IsBlock2Plus1 (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0

private lemma isBlock2Plus1_mul {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsBlock2Plus1 A) (hB : IsBlock2Plus1 B) : IsBlock2Plus1 (A * B) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2,
        hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]; ring

private lemma isBlock2Plus1_deriv {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ t, IsBlock2Plus1 (A t)) (t : ℝ) : IsBlock2Plus1 (deriv A t) := by
  have hz : ∀ i j, (∀ τ, A τ i j = 0) → deriv A t i j = 0 := fun i j h0 ↦ by
    by_cases hd : DifferentiableAt ℝ A t
    · have hent : HasDerivAt (fun τ ↦ A τ i j) (deriv A t i j) t :=
        hasDerivAt_pi.mp (hasDerivAt_pi.mp hd.hasDerivAt i) j
      rw [← hent.deriv, show (fun τ ↦ A τ i j) = fun _ ↦ 0 from funext h0, deriv_const]
    · rw [deriv_zero_of_not_differentiableAt hd]; rfl
  exact ⟨hz 0 2 (fun τ ↦ (hA τ).1), hz 1 2 (fun τ ↦ (hA τ).2.1),
    hz 2 0 (fun τ ↦ (hA τ).2.2.1), hz 2 1 (fun τ ↦ (hA τ).2.2.2)⟩

private lemma dressingW_isBlock2Plus1_of_aligned {p q : ℝ → Fin 2 → ℂ}
    (hpq : ∀ t, p t 1 = 0 ∧ q t 1 = 0) (r : ℝ → ℂ) :
    ∀ m t, IsBlock2Plus1 (dressingW p q r m t) ∧ (m ≥ 1 → dressingW p q r m t 2 2 = 0) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t; cases m with
    | zero => exact ⟨by simp [dressingW_zero, IsBlock2Plus1], fun h ↦ absurd h (by decide)⟩
    | succ m =>
      refine ⟨?_, fun _ ↦ dressingW_succ_diag_zero p q r m t (by decide)⟩
      have hQ : IsBlock2Plus1 (matrixQ (p t) (q t)) := by
        simp [IsBlock2Plus1, matrixQ_apply, fin3_cases_one, fin3_cases_two, hpq t]
      have hJ : IsBlock2Plus1 matrixJ := by simp [IsBlock2Plus1, matrixJ_apply]
      have hadd : ∀ {A B}, IsBlock2Plus1 A → IsBlock2Plus1 B → IsBlock2Plus1 (A + B) :=
        fun hA hB ↦ ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], by simp [hA.2.2.1, hB.2.2.1],
          by simp [hA.2.2.2, hB.2.2.2]⟩
      have hsub : ∀ {A B}, IsBlock2Plus1 A → IsBlock2Plus1 B → IsBlock2Plus1 (A - B) :=
        fun hA hB ↦ ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], by simp [hA.2.2.1, hB.2.2.1],
          by simp [hA.2.2.2, hB.2.2.2]⟩
      have hsmul : ∀ (a : ℂ) {A}, IsBlock2Plus1 A → IsBlock2Plus1 (a • A) :=
        fun _ _ hA ↦ ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2.1], by simp [hA.2.2.2]⟩
      have hproj : ∀ {A}, IsBlock2Plus1 A → IsBlock2Plus1 (projDiag A) := fun hA ↦
        ⟨by simp [projDiag_apply], by simp [projDiag_apply, hA.2.1], by simp [projDiag_apply],
          by simp [projDiag_apply, hA.2.2.2]⟩
      have hinv : ∀ {A}, IsBlock2Plus1 A → IsBlock2Plus1 (invAdJOff A) := fun hA ↦
        ⟨by simp [invAdJOff_apply, hA.1], by simp [invAdJOff_apply],
          by simp [invAdJOff_apply, hA.2.2.1], by simp [invAdJOff_apply]⟩
      rw [dressingW_succ]
      have hder := isBlock2Plus1_deriv (fun τ ↦ (ih m (by omega) τ).1) t
      have hsum_blk : IsBlock2Plus1 (∑ j : Fin m, dressingW p q r j.1 t *
          projDiag (matrixQ (p t) (q t) * dressingW p q r (m - j.1) t)) := by
        have hterm : ∀ j : Fin m, IsBlock2Plus1 (dressingW p q r j.1 t *
            projDiag (matrixQ (p t) (q t) * dressingW p q r (m - j.1) t)) := fun j ↦
          isBlock2Plus1_mul (ih j.1 (Nat.lt_succ_of_lt j.isLt) t).1
            (hproj (isBlock2Plus1_mul hQ
              (ih (m - j.1) (Nat.lt_succ_of_le (Nat.sub_le _ _)) t).1))
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          · simp only [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦
              by first | exact (hterm j).1 | exact (hterm j).2.1 |
                exact (hterm j).2.2.1 | exact (hterm j).2.2.2
      refine hinv (hsub (hadd (hsmul Complex.I hder)
        (isBlock2Plus1_mul (hadd hQ (hsmul (r t) hJ)) (ih m (by omega) t).1))
        (hadd (isBlock2Plus1_mul (ih m (by omega) t).1 (hsmul (r t) hJ)) hsum_blk))

private lemma canonicalV0Coeff_isBlock2Plus1_of_aligned {p q : ℝ → Fin 2 → ℂ}
    (hpq : ∀ t, p t 1 = 0 ∧ q t 1 = 0) (r : ℝ → ℂ) :
    ∀ m t, IsBlock2Plus1 (canonicalV0Coeff p q r m t) ∧
      (m ≥ 1 → canonicalV0Coeff p q r m t 2 2 = 0) := by
  have hW := dressingW_isBlock2Plus1_of_aligned hpq r
  have hWInv : ∀ m t, IsBlock2Plus1 (dressingWInv p q r m t) ∧
      (m ≥ 1 → dressingWInv p q r m t 2 2 = 0) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro t; cases m with
      | zero => exact ⟨by simp [dressingWInv_zero, IsBlock2Plus1], fun h ↦ absurd h (by decide)⟩
      | succ m =>
        rw [dressingWInv_succ]
        have hterm : ∀ j ∈ Finset.range (m + 1),
            IsBlock2Plus1 (dressingW p q r (j + 1) t * dressingWInv p q r (m - j) t) ∧
            (dressingW p q r (j + 1) t * dressingWInv p q r (m - j) t) 2 2 = 0 := fun j _ ↦ by
          have hj1 := hW (j + 1) t
          refine ⟨isBlock2Plus1_mul hj1.1 (ih (m - j) (by omega) t).1, ?_⟩
          simp only [Matrix.mul_apply, Fin.sum_univ_three, hj1.1.2.2.1, hj1.1.2.2.2,
            hj1.2 (Nat.succ_pos j), zero_mul, add_zero]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ ↦ ?_⟩ <;>
          · simp only [Matrix.neg_apply, Matrix.sum_apply, neg_eq_zero]
            exact Finset.sum_eq_zero fun j hj ↦ by
              first | exact (hterm j hj).1.1 | exact (hterm j hj).1.2.1 |
                exact (hterm j hj).1.2.2.1 | exact (hterm j hj).1.2.2.2 | exact (hterm j hj).2
  intro m t
  have hterm : ∀ a ∈ Finset.range (m + 1),
      IsBlock2Plus1 (dressingW p q r a t * (-matrixJ) * dressingWInv p q r (m - a) t) ∧
      (m ≥ 1 → (dressingW p q r a t * (-matrixJ) * dressingWInv p q r (m - a) t) 2 2 = 0) := by
    intro a _
    have hJ : IsBlock2Plus1 (-matrixJ) := by simp [IsBlock2Plus1, matrixJ_apply]
    refine ⟨isBlock2Plus1_mul (isBlock2Plus1_mul (hW a t).1 hJ) (hWInv (m - a) t).1, fun hm ↦ ?_⟩
    by_cases ha0 : a = 0
    · subst ha0; have hi := hWInv m t
      simp only [Matrix.mul_apply, Fin.sum_univ_three, (hW 0 t).1.2.2.1, (hW 0 t).1.2.2.2,
        hi.1.1, hi.1.2.1, hi.2 hm, Nat.sub_zero, zero_mul, mul_zero, add_zero]
    · have hw := hW a t
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hw.1.2.2.1, hw.1.2.2.2,
        hw.2 (Nat.pos_of_ne_zero ha0), zero_mul, add_zero]
  rw [canonicalV0Coeff_def]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hm ↦ ?_⟩ <;>
    · simp only [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun a ha ↦ by
        first | exact (hterm a ha).1.1 | exact (hterm a ha).1.2.1 |
          exact (hterm a ha).1.2.2.1 | exact (hterm a ha).1.2.2.2 | exact (hterm a ha).2 hm

/-- When `p` and `q` vanish in their second coordinate (`p_2 \equiv 0`, `q_2 \equiv 0`), all
canonical differential polynomials `H_k`, `G_k`, and `F_k` split off the third coordinate. -/
theorem canonical_aligned_components {p q : ℝ → Fin 2 → ℂ}
    (hpq : ∀ t, p t 1 = 0 ∧ q t 1 = 0) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    canonicalH p q r k t 1 = 0 ∧ canonicalG p q r k t 1 = 0 ∧
      canonicalF p q r k t 0 1 = 0 ∧ canonicalF p q r k t 1 0 = 0 ∧
      canonicalF p q r k t 1 1 = 0 := by
  cases k with
  | zero => simp [canonicalH_def, canonicalG_def, canonicalF_def]
  | succ k =>
    have hC := canonicalV0Coeff_isBlock2Plus1_of_aligned hpq r (k + 2) t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [canonicalH_apply] using hC.1.1
    · simpa [canonicalG_apply] using hC.1.2.2.1
    · simpa [canonicalF_apply] using hC.1.2.1
    · simpa [canonicalF_apply] using hC.1.2.2.2
    · simpa [canonicalF_apply] using hC.2 (by omega)

/-- When `p_2 \equiv 0`, `q_2 \equiv 0`, and `c_{n+3} = c_{n+4} = 0`, the monodromy matrix is
block-diagonal `(2 \times 2) \oplus (1 \times 1)` and its characteristic polynomial factors into a
monic quadratic factor and the linear factor `X - C (M_{22})`. -/
theorem charpoly_monodromyMatrix_of_aligned {p q : ℝ → Fin 2 → ℂ}
    (hpq : ∀ t, p t 1 = 0 ∧ q t 1 = 0) (r : ℝ → ℂ) (n : ℕ) {c : ℕ → ℂ}
    (hc : c (n + 3) = 0 ∧ c (n + 4) = 0) (lam : ℂ) (t : ℝ) :
    let M := monodromyMatrix p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c lam t
    let M₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ M i.castSucc j.castSucc
    M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
      M.charpoly = M₂.charpoly * (Polynomial.X - Polynomial.C (M 2 2)) ∧
      M₂.charpoly = Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X +
        Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  intro M M₂
  have hU0 : ∀ τ, IsBlock2Plus1 (matrixU0 lam (p τ) (q τ)) := fun τ ↦ by
    simp [IsBlock2Plus1, matrixU0_apply, matrixJ_apply, matrixQ_apply, fin3_cases_one,
      fin3_cases_two, hpq τ]
  have hVk : ∀ k, IsBlock2Plus1
      (laxVk p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) k lam t) := fun k ↦ by
    induction k with
    | zero => simpa [laxVk_zero] using hU0 t
    | succ k ih =>
      have hcomp := canonical_aligned_components hpq r (k + 1) t
      simp only [IsBlock2Plus1, laxVk_succ, Matrix.add_apply, Matrix.smul_apply, blockV0_apply,
        fin3_cases_zero, fin3_cases_one, fin3_cases_two, smul_eq_mul, ih.1, ih.2.1, ih.2.2.1,
        ih.2.2.2, hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1]
      exact ⟨by simp, by simp, by simp, by simp⟩
  have hJn : IsBlock2Plus1 (matrixJn n c) := by
    simp [IsBlock2Plus1, matrixJn_apply, fin3_cases_one, fin3_cases_two, fin2_cases_one, hc.1, hc.2]
  have hM : IsBlock2Plus1 M := by
    dsimp only [M]; rw [monodromyMatrix_def]
    have hsum : IsBlock2Plus1 (∑ k ∈ Finset.Icc 1 (n - 1), c k •
        laxVk p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) (n - k) lam t) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun k _ ↦ by
            have hk := hVk (n - k); simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, (hVk n).1, (hVk n).2.1,
        (hVk n).2.2.1, (hVk n).2.2.2, hsum.1, hsum.2.1, hsum.2.2.1, hsum.2.2.2, (hU0 t).1,
        (hU0 t).2.1, (hU0 t).2.2.1, (hU0 t).2.2.2, hJn.1, hJn.2.1, hJn.2.2.1, hJn.2.2.2, mul_zero,
        add_zero]
  have hM2_ch : M₂.charpoly = Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X +
      Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    rw [Matrix.charpoly_fin_two]
    simp [M₂, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, map_add, map_sub, map_mul]
  have hM_ch : M.charpoly = M₂.charpoly * (Polynomial.X - Polynomial.C (M 2 2)) := by
    rw [charpoly_fin_three M, hM2_ch]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Fin.isValue,
      spectralCurveA_apply, spectralCurveB_apply, Matrix.det_fin_three, hM.1, hM.2.1, hM.2.2.1,
      hM.2.2.2, map_add, map_sub, map_mul, map_neg, map_zero]
    ring
  exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2, hM_ch, hM2_ch⟩

private lemma rankOne_aligned_gauge {p q : ℝ → Fin 2 → ℂ}
    {φ ψ : ℝ → ℂ} {v w : Fin 2 → ℂ} (hvw : dotProduct v w ≠ 0)
    (hp : ∀ t, p t = φ t • v) (hq : ∀ t, q t = ψ t • w)
    (n : ℕ) {c : ℕ → ℂ} {μ₁ μ₂ : ℂ}
    (hv : (matrixCn n c)ᵀ *ᵥ v = μ₁ • v) (hw : matrixCn n c *ᵥ w = μ₂ • w) :
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![v 0, v 1; -w 1, w 0]
    T.det ≠ 0 ∧
      (∀ τ, orthoTransformP T (p τ) 1 = 0 ∧ orthoTransformQ T (q τ) 1 = 0) ∧
      (orthoTransformC n T c (n + 3) = 0 ∧ orthoTransformC n T c (n + 4) = 0) := by
  intro T
  have hT : T.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simpa [T, dotProduct, Fin.sum_univ_two, sub_neg_eq_add] using hvw
  have hTv : orthoTransformP T v = ![1, 0] := by
    have hTT : Tᵀ *ᵥ ![1, 0] = v := by
      ext j; fin_cases j <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [orthoTransformP_def, ← hTT, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hT),
      Matrix.one_mulVec]
  have hTw : orthoTransformQ T w = ![dotProduct v w, 0] := by
    ext i; fin_cases i
    · simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hpq' : ∀ τ, orthoTransformP T (p τ) 1 = 0 ∧ orthoTransformQ T (q τ) 1 = 0 := fun τ ↦ by
    have hp1 : orthoTransformP T (p τ) = φ τ • orthoTransformP T v := by
      rw [hp τ, orthoTransformP_def, orthoTransformP_def, Matrix.mulVec_smul]
    have hq1 : orthoTransformQ T (q τ) = ψ τ • orthoTransformQ T w := by
      rw [hq τ, orthoTransformQ_def, orthoTransformQ_def, Matrix.mulVec_smul]
    rw [hp1, hq1, hTv, hTw]; simp
  have hCn_off : orthoTransformC n T c (n + 3) = 0 ∧ orthoTransformC n T c (n + 4) = 0 := by
    have hA_eq := matrixCn_orthoTransform n T c
    have h4 : orthoTransformC n T c (n + 4) * dotProduct v w = 0 := by
      have hcol := congr_fun (congr_arg (matrixCn n (orthoTransformC n T c) *ᵥ ·) hTw) 1
      have hmul : matrixCn n (orthoTransformC n T c) *ᵥ orthoTransformQ T w =
          μ₂ • orthoTransformQ T w := by
        rw [hA_eq, orthoTransformQ_def, Matrix.mulVec_mulVec,
          Matrix.mul_assoc (T * matrixCn n c),
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT), Matrix.mul_one,
          ← Matrix.mulVec_mulVec w T (matrixCn n c), hw, Matrix.mulVec_smul]
      rw [hmul, hTw] at hcol
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrixCn_apply, fin2_cases_one] using
        hcol.symm
    have h3 : orthoTransformC n T c (n + 3) = 0 := by
      have hrow := congr_fun (show (matrixCn n (orthoTransformC n T c))ᵀ *ᵥ orthoTransformP T v =
          μ₁ • orthoTransformP T v by
        rw [hA_eq, orthoTransformP_def, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv (Tᵀ)
            (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hT), Matrix.mul_one,
          ← Matrix.mulVec_mulVec v ((Tᵀ)⁻¹) (matrixCn n c)ᵀ, hv, Matrix.mulVec_smul]) 1
      rw [hTv] at hrow
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrixCn_apply, fin2_cases_one] using hrow
    exact ⟨h3, (mul_eq_zero.mp h4).resolve_right hvw⟩
  exact ⟨hT, hpq', hCn_off⟩

/-- General rank-1 uniform similarity splitting of the monodromy matrix: if
`p(t) = \varphi(t) v` and `q(t) = \psi(t) w` with constant vectors `v, w` satisfying
`v \cdot w \neq 0`, `C_n^t v = \mu_1 v`, and `C_n w = \mu_2 w` (in particular whenever `C_n` is
scalar), there exists a single invertible `2 \times 2` gauge matrix `T` independent of
`(\lambda, t)` such that `\widetilde{T} M \widetilde{T}^{-1}` is `(2 \times 2) \oplus (1 \times 1)`
block-diagonal for all `(\lambda, t)`, factoring `\det(\mu I - M)` uniformly into its top-left
quadratic block and `(\mu - M'_{22})`. -/
theorem charpoly_monodromyMatrix_of_rankOne {p q : ℝ → Fin 2 → ℂ}
    {φ ψ : ℝ → ℂ} {v w : Fin 2 → ℂ} (hvw : dotProduct v w ≠ 0)
    (hp : ∀ t, p t = φ t • v) (hq : ∀ t, q t = ψ t • w)
    (r : ℝ → ℂ) (n : ℕ) {c : ℕ → ℂ} {μ₁ μ₂ : ℂ}
    (hv : (matrixCn n c)ᵀ *ᵥ v = μ₁ • v) (hw : matrixCn n c *ᵥ w = μ₂ • w) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ, T.det ≠ 0 ∧ ∀ (lam : ℂ) (t : ℝ),
      let M :=
        monodromyMatrix p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c lam t
      let M' := liftMatrix3 T * M * liftMatrix3 T⁻¹
      let M₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ M' i.castSucc j.castSucc
      M' 0 2 = 0 ∧ M' 1 2 = 0 ∧ M' 2 0 = 0 ∧ M' 2 1 = 0 ∧
        M.charpoly = M₂.charpoly * (Polynomial.X - Polynomial.C (M' 2 2)) ∧
        M₂.charpoly = Polynomial.X ^ 2 - Polynomial.C (M₂ 0 0 + M₂ 1 1) * Polynomial.X +
          Polynomial.C (M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0) := by
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![v 0, v 1; -w 1, w 0]
  obtain ⟨hT, hpq', hCn_off⟩ := rankOne_aligned_gauge hvw hp hq n hv hw
  refine ⟨T, hT, fun lam t ↦ ?_⟩
  let p' := fun τ ↦ orthoTransformP T (p τ)
  let q' := fun τ ↦ orthoTransformQ T (q τ)
  have hM'_ch := charpoly_monodromyMatrix_orthoTransform hT p q
    (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c lam t
  have hH : canonicalH p' q' r =
      fun k τ ↦ orthoTransformP T (canonicalH p q r k τ) :=
    funext₂ fun k τ ↦ canonicalH_orthoTransform hT p q r k τ
  have hG : canonicalG p' q' r =
      fun k τ ↦ orthoTransformQ T (canonicalG p q r k τ) :=
    funext₂ fun k τ ↦ canonicalG_orthoTransform hT p q r k τ
  have hF : canonicalF p' q' r =
      fun k τ ↦ T * canonicalF p q r k τ * T⁻¹ :=
    funext₂ fun k τ ↦ canonicalF_orthoTransform hT p q r k τ
  have hcanon : monodromyMatrix p' q' (canonicalH p' q' r) (canonicalG p' q' r)
      (canonicalF p' q' r) n (orthoTransformC n T c) lam t =
      liftMatrix3 T *
        monodromyMatrix p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c lam t *
        liftMatrix3 T⁻¹ := by
    rw [hH, hG, hF]
    exact monodromyMatrix_orthoTransform hT p q
      (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c lam t
  have hfact := charpoly_monodromyMatrix_of_aligned hpq' r n hCn_off lam t
  rw [hcanon] at hfact
  dsimp only
  refine ⟨hfact.1, hfact.2.1, hfact.2.2.1, hfact.2.2.2.1, ?_, hfact.2.2.2.2.2⟩
  rw [← hM'_ch, ← hH, ← hG, ← hF, hcanon]
  exact hfact.2.2.2.2.1

/-- Polynomial-ring `(ℂ[X])[Y]` spectral curve factorization for general rank-1 potentials: under
the hypotheses of `charpoly_monodromyMatrix_of_rankOne`, there is a constant invertible `T`
(independent of `\lambda` and `t`) conjugating `monodromyPoly` into block-diagonal
`(2 \times 2) \oplus (1 \times 1)` form over `ℂ[X]`, factoring the bivariate spectral polynomial
`\det(\mu I - M(\lambda))` in `(ℂ[X])[Y]`. -/
theorem charpoly_monodromyPoly_of_rankOne {p q : ℝ → Fin 2 → ℂ}
    {φ ψ : ℝ → ℂ} {v w : Fin 2 → ℂ} (hvw : dotProduct v w ≠ 0)
    (hp : ∀ t, p t = φ t • v) (hq : ∀ t, q t = ψ t • w)
    (r : ℝ → ℂ) (n : ℕ) {c : ℕ → ℂ} {μ₁ μ₂ : ℂ}
    (hv : (matrixCn n c)ᵀ *ᵥ v = μ₁ • v) (hw : matrixCn n c *ᵥ w = μ₂ • w) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ, T.det ≠ 0 ∧ ∀ (t : ℝ),
      let M := monodromyPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
      let M' := (liftMatrix3 T).map Polynomial.C * M * (liftMatrix3 T⁻¹).map Polynomial.C
      let M₂ : Matrix (Fin 2) (Fin 2) ℂ[X] := Matrix.of fun i j ↦ M' i.castSucc j.castSucc
      M' 0 2 = 0 ∧ M' 1 2 = 0 ∧ M' 2 0 = 0 ∧ M' 2 1 = 0 ∧
        M.charpoly = M₂.charpoly * (Polynomial.X - Polynomial.C (M' 2 2)) ∧
        M₂.charpoly = Polynomial.X ^ 2 - Polynomial.C (M₂ 0 0 + M₂ 1 1) * Polynomial.X +
          Polynomial.C (M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0) := by
  obtain ⟨T, hT, hpt⟩ := charpoly_monodromyMatrix_of_rankOne hvw hp hq r n hv hw
  refine ⟨T, hT, fun t ↦ ?_⟩
  intro M M' M₂
  have hmap : ∀ lam : ℂ,
      M'.map (Polynomial.evalRingHom lam) =
        liftMatrix3 T *
          monodromyMatrix p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c lam t *
          liftMatrix3 T⁻¹ := fun lam ↦ by
    have hev : ∀ A : Matrix (Fin 3) (Fin 3) ℂ,
        (A.map Polynomial.C).map (Polynomial.evalRingHom lam) = A := fun A ↦ by
      ext i j; simp
    dsimp only [M', M]
    rw [← mat_map_mul, ← mat_map_mul, hev, hev, monodromyPoly_map_eval]
  have h02 : M' 0 2 = 0 := Polynomial.funext fun lam ↦ by
    simpa [← hmap lam] using (hpt lam t).1
  have h12 : M' 1 2 = 0 := Polynomial.funext fun lam ↦ by
    simpa [← hmap lam] using (hpt lam t).2.1
  have h20 : M' 2 0 = 0 := Polynomial.funext fun lam ↦ by
    simpa [← hmap lam] using (hpt lam t).2.2.1
  have h21 : M' 2 1 = 0 := Polynomial.funext fun lam ↦ by
    simpa [← hmap lam] using (hpt lam t).2.2.2.1
  have hM2_ch : M₂.charpoly = Polynomial.X ^ 2 - Polynomial.C (M' 0 0 + M' 1 1) * Polynomial.X +
      Polynomial.C (M' 0 0 * M' 1 1 - M' 0 1 * M' 1 0) := by
    rw [Matrix.charpoly_fin_two]
    simp [M₂, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, map_add, map_sub, map_mul]
  have hM'_ch : M'.charpoly = M₂.charpoly * (Polynomial.X - Polynomial.C (M' 2 2)) := by
    rw [charpoly_fin_three M', hM2_ch]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Fin.isValue,
      spectralCurveA_apply, spectralCurveB_apply, Matrix.det_fin_three, h02, h12, h20, h21,
      map_add, map_sub, map_mul, map_neg, map_zero]
    ring
  have hsim : M'.charpoly = M.charpoly := by
    have hinv : (liftMatrix3 T⁻¹).map (Polynomial.C : ℂ →+* ℂ[X]) *
        (liftMatrix3 T).map Polynomial.C = 1 := by
      rw [mat_map_mul, liftMatrix3_inv_mul hT, Matrix.map_one _ (map_zero _) (map_one _)]
    dsimp only [M']
    rw [Matrix.mul_assoc ((liftMatrix3 T).map Polynomial.C), Matrix.charpoly_mul_comm,
      Matrix.mul_assoc M, hinv, Matrix.mul_one]
  exact ⟨h02, h12, h20, h21, hsim.symm.trans hM'_ch, hM2_ch⟩

end Papers.arxiv_2211_12895
