module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guanghua Shi, "Norm Inequalities Related to
Heinz and Logarithmic Means", arXiv:2206.05632 (v1), https://arxiv.org/abs/2206.05632. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2206_05632.HyperbolicPosDef
public import Papers.arxiv_2206_05632.Means

import PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral
import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Strong Domination and Positive-Semidefinite Mean Kernel Matrices

This module formalizes the strong domination preorder $M \ll N$, Theorem 2.2(i)--(iii), Drissi's
strong domination criterion ($s = 0$) and its sharpness for $|1 - 2t| \ge 1$, and the `[RCLike 𝕜]`
positive-semidefinite kernel matrices used for matrix norm inequalities in Guanghua Shi, *"Norm
Inequalities Related to Heinz and Logarithmic Means"* (`arXiv:2206.05632v1`), reusing
`Papers.arxiv_2206_05632.Means` and `Papers.arxiv_2206_05632.HyperbolicPosDef`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2206_05632`:

* `IsStronglyDominatedBy`, `isStronglyDominatedBy_def`, `IsStronglyDominatedBy.posSemidef`,
  `IsStronglyDominatedBy.abs_div_le_one`, `IsStronglyDominatedBy.le_of_self`: strong domination
  $M \ll N$ and the induced Loewner comparison $M \le N$.
* `isStronglyDominatedBy_heinzMean_genLogMean_of_le`, `isStronglyDominatedBy_heinzMean_genLogMean`,
  `isStronglyDominatedBy_heinzMean_heinzMean_of_le`, `isStronglyDominatedBy_heinzMean_heinzMean`,
  `isStronglyDominatedBy_genLogMean_genLogMean`: Theorem 2.2(i)--(iii).
* `isStronglyDominatedBy_heinzMean_logMean`, `not_isStronglyDominatedBy_heinzMean_zero_logMean`,
  `not_isStronglyDominatedBy_heinzMean_logMean_of_one_le_abs`: Drissi's domination ($s = 0$,
  $1 / 4 \le t \le 3 / 4$) and sharpness for $|1 - 2t| \ge 1$.
* `sub_rpow_eq_sinhRatio_mul`, `posSemidef_heinzMean_div_genLogMean`,
  `posSemidef_heinzMean_div_heinzMean`, `posSemidef_genLogMean_div_heinzMean`,
  `posSemidef_sinhRatio_log`: reusable `[RCLike 𝕜]` positive-semidefinite kernel matrices.

## Source correspondence (`main.tex`, `arXiv:2206.05632v1`)

* Section 1 ($M \ll N$, Drissi's criterion $s = 0$, sharpness): `IsStronglyDominatedBy`,
  `isStronglyDominatedBy_heinzMean_logMean`, `not_isStronglyDominatedBy_heinzMean_zero_logMean`,
  `not_isStronglyDominatedBy_heinzMean_logMean_of_one_le_abs`.
* Theorem 2.2(i)--(iii): `isStronglyDominatedBy_heinzMean_genLogMean_of_le`,
  `isStronglyDominatedBy_heinzMean_genLogMean`, `isStronglyDominatedBy_heinzMean_heinzMean_of_le`,
  `isStronglyDominatedBy_heinzMean_heinzMean`, `isStronglyDominatedBy_genLogMean_genLogMean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05632

open ComplexConjugate Filter MeasureTheory Set Real Matrix
open scoped ComplexOrder Topology

/-! ### Strong domination preorder -/

/-- A binary mean `M` is strongly dominated by `N` (`M ≪ N`) if for every `n : ℕ` and positive
vector `lam : Fin n → ℝ`, the ratio matrix `[M (lam i) (lam j) / N (lam i) (lam j)]` is positive
semidefinite. -/
def IsStronglyDominatedBy (M N : ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℝ), (∀ i, 0 < lam i) →
    (Matrix.of fun i j ↦ M (lam i) (lam j) / N (lam i) (lam j)).PosSemidef

/-- Definitional unfolding of `Papers.arxiv_2206_05632.IsStronglyDominatedBy`. -/
theorem isStronglyDominatedBy_def (M N : ℝ → ℝ → ℝ) :
    IsStronglyDominatedBy M N ↔
      ∀ (n : ℕ) (lam : Fin n → ℝ), (∀ i, 0 < lam i) →
        (Matrix.of fun i j ↦ M (lam i) (lam j) / N (lam i) (lam j)).PosSemidef :=
  Iff.rfl

/-- Strong domination yields positive semidefiniteness for any index type `ι`. -/
theorem IsStronglyDominatedBy.posSemidef {ι : Type*}
    {M N : ℝ → ℝ → ℝ} (h : IsStronglyDominatedBy M N) (lam : ι → ℝ) (hlam : ∀ i, 0 < lam i) :
    (Matrix.of fun i j : ι ↦ M (lam i) (lam j) / N (lam i) (lam j)).PosSemidef := by
  refine (TauCeti.posSemidef_iff_finite_sum.{_, _, 0} (R := ℝ)).mpr
    ⟨fun a b ↦ ?_, fun {κ} _ v x ↦ ?_⟩
  · have h2 := (h 2 ![lam a, lam b] fun i ↦ by fin_cases i <;> exact hlam _).isHermitian.apply 1 0
    simpa using h2
  · let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
    have hfin := h (Fintype.card κ) (lam ∘ v ∘ e.symm) fun i ↦ hlam _
    have hq := ((TauCeti.posSemidef_iff_finite_sum.{_, _, 0} (R := ℝ)).mp hfin).2 id (x ∘ e.symm)
    refine hq.trans_eq ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

/-- Cauchy--Schwarz bound `|M a b / N a b| ≤ 1` from strong domination when diagonal ratios are at
most `1`. -/
theorem IsStronglyDominatedBy.abs_div_le_one {M N : ℝ → ℝ → ℝ}
    (h : IsStronglyDominatedBy M N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdiag_a : M a a / N a a ≤ 1) (hdiag_b : M b b / N b b ≤ 1) :
    |M a b / N a b| ≤ 1 := by
  have hpsd := h 2 ![a, b] fun i ↦ by fin_cases i <;> assumption
  have hcs := hpsd.normSq_le 0 1
  have ha0 : 0 ≤ M a a / N a a := by simpa using hpsd.diag_nonneg (i := 0)
  have hb0 : 0 ≤ M b b / N b b := by simpa using hpsd.diag_nonneg (i := 1)
  have hsq : (M a b / N a b) ^ 2 ≤ 1 := by
    have hmul : (M a a / N a a) * (M b b / N b b) ≤ 1 := by nlinarith
    have hcs' : (M a b / N a b) ^ 2 ≤ (M a a / N a a) * (M b b / N b b) := by
      simpa [RCLike.normSq_apply, ← pow_two, div_pow] using hcs
    exact hcs'.trans hmul
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq.trans_eq (one_pow 2).symm) zero_le_one)

/-- Loewner order comparison `M a b ≤ N a b` implied by `M ≪ N` when `M ≤ N` on the diagonal and
`N` is strictly positive at `(a, a)`, `(b, b)`, and `(a, b)`. -/
theorem IsStronglyDominatedBy.le_of_self {M N : ℝ → ℝ → ℝ}
    (h : IsStronglyDominatedBy M N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hMaa : M a a ≤ N a a) (hNaa : 0 < N a a)
    (hMbb : M b b ≤ N b b) (hNbb : 0 < N b b) (hNab : 0 < N a b) :
    M a b ≤ N a b := by
  have habs := h.abs_div_le_one ha hb ((div_le_one hNaa).mpr hMaa) ((div_le_one hNbb).mpr hMbb)
  exact (div_le_one hNab).mp (le_trans (le_abs_self _) habs)

/-! ### Bridge from positive-definite functions to `RCLike` PSD matrices -/

private lemma posSemidef_ofReal_of_complex {𝕜 ι : Type*} [RCLike 𝕜]
    {M : ι → ι → ℝ} (hC : (Matrix.of fun i j : ι ↦ (M i j : ℂ)).PosSemidef) :
    (Matrix.of fun i j : ι ↦ (M i j : 𝕜)).PosSemidef := by
  obtain ⟨hsymmC, hposC⟩ := (TauCeti.posSemidef_iff_finite_sum.{_, _, 0} (R := ℂ)).mp hC
  have hsymm : ∀ a b, M a b = M b a := fun a b ↦ by
    have h := hsymmC a b
    simp only [Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal] at h
    exact Complex.ofReal_injective h
  have hposR : ∀ {κ : Type} [Fintype κ] (v : κ → ι) (x : κ → ℝ),
      0 ≤ ∑ i, ∑ j, x i * M (v i) (v j) * x j := by
    intro κ _ v x
    have h := hposC v fun i ↦ (x i : ℂ)
    have hre : 0 ≤ (∑ i, ∑ j, star (x i : ℂ) * (M (v i) (v j) : ℂ) * (x j : ℂ)).re := by
      simpa only [Matrix.of_apply] using (Complex.nonneg_iff.mp h).1
    simpa [Complex.re_sum] using hre
  refine (TauCeti.posSemidef_iff_finite_sum.{_, _, 0} (R := 𝕜)).mpr
    ⟨fun a b ↦ ?_, fun {κ} _ v c ↦ ?_⟩
  · simp [hsymm a b]
  · rw [RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.of_apply, map_sum]
      have hterm : ∀ i j : κ,
          RCLike.re (star (c i) * (M (v i) (v j) : 𝕜) * c j) =
            RCLike.re (c i) * M (v i) (v j) * RCLike.re (c j) +
              RCLike.im (c i) * M (v i) (v j) * RCLike.im (c j) := fun i j ↦ by
        simp [RCLike.mul_re]
      simp_rw [hterm, Finset.sum_add_distrib]
      exact add_nonneg (hposR v fun i ↦ RCLike.re (c i)) (hposR v fun i ↦ RCLike.im (c i))
    · simp only [Matrix.of_apply, map_sum]
      have hterm : ∀ i j : κ,
          RCLike.im (star (c i) * (M (v i) (v j) : 𝕜) * c j) =
            RCLike.re (c i) * M (v i) (v j) * RCLike.im (c j) -
              RCLike.im (c i) * M (v i) (v j) * RCLike.re (c j) := fun i j ↦ by
        simp [RCLike.mul_im]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, sub_eq_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm (v j) (v i)]
      ring

private lemma posSemidef_of_isPositiveDefiniteSub_half_log {𝕜 ι : Type*} [RCLike 𝕜]
    {φ : ℝ → ℝ} (hφ : TauCeti.IsPositiveDefiniteSub (fun u : ℝ ↦ (φ u : ℂ))) (lam : ι → ℝ) :
    (Matrix.of fun i j : ι ↦ (φ ((log (lam i) - log (lam j)) / 2) : 𝕜)).PosSemidef := by
  have heq :
      (fun u : ℝ ↦ (φ ((1 / 2 : ℝ) • u) : ℂ)) = fun u : ℝ ↦ (φ (u / 2) : ℂ) := by
    ext u
    simp [smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hhalf : TauCeti.IsPositiveDefiniteSub (fun u : ℝ ↦ (φ (u / 2) : ℂ)) :=
    heq ▸ hφ.comp_smul (1 / 2 : ℝ)
  have hC :
      (Matrix.of fun i j : ι ↦ (φ ((log (lam i) - log (lam j)) / 2) : ℂ)).PosSemidef :=
    hhalf.posSemidef.submatrix (fun i ↦ log (lam i))
  exact posSemidef_ofReal_of_complex hC

/-! ### Strong domination for Heinz and generalized logarithmic means -/

/-- Strong domination `heinzMean t ≪ genLogMean s` for `0 ≤ s < 1 / 2` and
`|1 - 2 * t| ≤ (1 - 2 * s) / 2`. -/
theorem isStronglyDominatedBy_heinzMean_genLogMean_of_le {s t : ℝ} (hs : 0 ≤ s ∧ s < 1 / 2)
    (ht : |1 - 2 * t| ≤ (1 - 2 * s) / 2) :
    IsStronglyDominatedBy (heinzMean t) (genLogMean s) := by
  intro n lam hlam
  have hβ : 0 < 1 - 2 * s := by linarith [hs.2]
  have hpd := isPositiveDefiniteSub_coshSinhRatio_of_le hβ ht
  have hpsd := posSemidef_of_isPositiveDefiniteSub_half_log (𝕜 := ℝ) hpd lam
  have heq :
      Matrix.of (fun i j : Fin n ↦
        coshSinhRatio (1 - 2 * t) (1 - 2 * s) ((log (lam i) - log (lam j)) / 2)) =
        Matrix.of fun i j : Fin n ↦ heinzMean t (lam i) (lam j) / genLogMean s (lam i) (lam j) := by
    ext i j
    simp only [Matrix.of_apply]
    conv_rhs => rw [← exp_log (hlam i), ← exp_log (hlam j)]
    rw [heinzMean_exp, genLogMean_exp, coshSinhRatio_def,
      mul_div_mul_left _ _ (exp_pos _).ne']
  exact heq ▸ hpsd

/-- If `0 ≤ s < 1 / 2` and `|1 - 2 * t| < (1 - 2 * s) / 2`, then
`heinzMean t ≪ genLogMean s`. -/
theorem isStronglyDominatedBy_heinzMean_genLogMean {s t : ℝ} (hs : 0 ≤ s ∧ s < 1 / 2)
    (ht : |1 - 2 * t| < (1 - 2 * s) / 2) :
    IsStronglyDominatedBy (heinzMean t) (genLogMean s) :=
  isStronglyDominatedBy_heinzMean_genLogMean_of_le hs ht.le

/-- Strong domination `heinzMean t ≪ heinzMean s` for `|1 - 2 * t| ≤ |1 - 2 * s|`. -/
theorem isStronglyDominatedBy_heinzMean_heinzMean_of_le {s t : ℝ}
    (ht : |1 - 2 * t| ≤ |1 - 2 * s|) :
    IsStronglyDominatedBy (heinzMean t) (heinzMean s) := by
  intro n lam hlam
  have hpd := isPositiveDefiniteSub_cosh_div_cosh ht
  have hpsd := posSemidef_of_isPositiveDefiniteSub_half_log (𝕜 := ℝ) hpd lam
  have heq :
      Matrix.of (fun i j : Fin n ↦
        cosh ((1 - 2 * t) * ((log (lam i) - log (lam j)) / 2)) /
          cosh ((1 - 2 * s) * ((log (lam i) - log (lam j)) / 2))) =
        Matrix.of fun i j : Fin n ↦ heinzMean t (lam i) (lam j) / heinzMean s (lam i) (lam j) := by
    ext i j
    simp only [Matrix.of_apply]
    conv_rhs => rw [← exp_log (hlam i), ← exp_log (hlam j)]
    rw [heinzMean_exp, heinzMean_exp, mul_div_mul_left _ _ (exp_pos _).ne']
  exact heq ▸ hpsd

/-- If `|1 - 2 * t| < |1 - 2 * s|`, then `heinzMean t ≪ heinzMean s`. -/
theorem isStronglyDominatedBy_heinzMean_heinzMean {s t : ℝ} (ht : |1 - 2 * t| < |1 - 2 * s|) :
    IsStronglyDominatedBy (heinzMean t) (heinzMean s) :=
  isStronglyDominatedBy_heinzMean_heinzMean_of_le ht.le

/-- If `0 ≤ s < t < 1 / 2` or `1 / 2 < t < s ≤ 1`, then `genLogMean t ≪ genLogMean s`. -/
theorem isStronglyDominatedBy_genLogMean_genLogMean {s t : ℝ}
    (hst : (0 ≤ s ∧ s < t ∧ t < 1 / 2) ∨ (1 / 2 < t ∧ t < s ∧ s ≤ 1)) :
    IsStronglyDominatedBy (genLogMean t) (genLogMean s) := by
  intro n lam hlam
  have hαβ : |1 - 2 * t| < |1 - 2 * s| := by
    rcases hst with ⟨_, hst, ht₁⟩ | ⟨ht₁, hts, _⟩
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
  have hsign : 0 < (1 - 2 * t) * (1 - 2 * s) := by
    rcases hst with ⟨_, _, ht₁⟩ | ⟨ht₁, hts, _⟩
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hq_nonneg : 0 ≤ (1 - 2 * s) / (1 - 2 * t) := by
    have hq_eq : (1 - 2 * s) / (1 - 2 * t) =
        ((1 - 2 * t) * (1 - 2 * s)) / (1 - 2 * t) ^ 2 := by
      have ht_ne : 1 - 2 * t ≠ 0 := left_ne_zero_of_mul hsign.ne'
      field_simp
    rw [hq_eq]
    exact div_nonneg hsign.le (sq_nonneg _)
  have hpd := (isPositiveDefiniteSub_sinhRatio hαβ hsign).real_smul hq_nonneg
  have heq_pd :
      (fun u : ℝ ↦ ((1 - 2 * s) / (1 - 2 * t)) • (sinhRatio (1 - 2 * t) (1 - 2 * s) u : ℂ)) =
        fun u : ℝ ↦ (((1 - 2 * s) / (1 - 2 * t) *
          sinhRatio (1 - 2 * t) (1 - 2 * s) u : ℝ) : ℂ) := by
    ext u
    rw [Complex.real_smul, ← Complex.ofReal_mul]
  have hpsd := posSemidef_of_isPositiveDefiniteSub_half_log (𝕜 := ℝ) (heq_pd ▸ hpd) lam
  have heq :
      Matrix.of (fun i j : Fin n ↦
        (1 - 2 * s) / (1 - 2 * t) *
          sinhRatio (1 - 2 * t) (1 - 2 * s) ((log (lam i) - log (lam j)) / 2)) =
        Matrix.of fun i j : Fin n ↦
          genLogMean t (lam i) (lam j) / genLogMean s (lam i) (lam j) := by
    ext i j
    simp only [Matrix.of_apply]
    conv_rhs => rw [← exp_log (hlam i), ← exp_log (hlam j)]
    have hs_ne : 1 - 2 * s ≠ 0 := right_ne_zero_of_mul hsign.ne'
    have ht_ne : 1 - 2 * t ≠ 0 := left_ne_zero_of_mul hsign.ne'
    rw [genLogMean_exp, genLogMean_exp, mul_div_mul_left _ _ (exp_pos _).ne',
      sinhRatio_eq_div_mul_sinhc_div hs_ne]
    field_simp
  exact heq ▸ hpsd

/-- Drissi's strong domination criterion ($s = 0$): for `1 / 4 ≤ t ≤ 3 / 4`,
`heinzMean t ≪ Real.logMean`. -/
theorem isStronglyDominatedBy_heinzMean_logMean {t : ℝ} (ht₁ : 1 / 4 ≤ t) (ht₂ : t ≤ 3 / 4) :
    IsStronglyDominatedBy (heinzMean t) Real.logMean := by
  have ht_abs : |1 - 2 * t| ≤ (1 - 2 * (0 : ℝ)) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hdom := isStronglyDominatedBy_heinzMean_genLogMean_of_le (s := 0) (t := t)
    ⟨le_rfl, by norm_num⟩ ht_abs
  intro n lam hlam
  have heq :
      Matrix.of (fun i j : Fin n ↦ heinzMean t (lam i) (lam j) / genLogMean 0 (lam i) (lam j)) =
        Matrix.of fun i j : Fin n ↦ heinzMean t (lam i) (lam j) / Real.logMean (lam i) (lam j) := by
    ext i j
    simp only [Matrix.of_apply, genLogMean_zero (hlam i) (hlam j)]
  exact heq ▸ hdom n lam hlam

/-- Sharpness witness for Drissi's domination across all parameters with `1 ≤ |1 - 2 * t|`:
`heinzMean t` is not strongly dominated by `Real.logMean`. -/
theorem not_isStronglyDominatedBy_heinzMean_logMean_of_one_le_abs {t : ℝ}
    (ht : 1 ≤ |1 - 2 * t|) :
    ¬ IsStronglyDominatedBy (heinzMean t) Real.logMean := by
  intro hdom
  have hle := hdom.le_of_self zero_lt_one (exp_pos 1)
    (by simp) (by simp) (by simp [(exp_pos 1).le]) (by simp [exp_pos 1])
    (Real.logMean_pos zero_lt_one (exp_pos 1))
  have h0 : (1 + exp 1) / 2 = exp (1 / 2) * cosh (1 / 2) := by
    have h := heinzMean_exp 0 0 1
    rw [exp_zero, heinzMean_zero, zero_add, zero_sub, mul_zero, sub_zero, one_mul, neg_div,
      cosh_neg] at h
    exact h
  have h1 : heinzMean t 1 (exp 1) = exp (1 / 2) * cosh ((1 - 2 * t) * (-1 / 2)) := by
    have h := heinzMean_exp t 0 1
    rw [exp_zero, zero_add, zero_sub] at h
    exact h
  have harg : |(1 / 2 : ℝ)| ≤ |(1 - 2 * t) * (-1 / 2)| := by
    rw [abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num,
      show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    nlinarith
  have harith : (1 + exp 1) / 2 ≤ heinzMean t 1 (exp 1) := by
    rw [h0, h1]
    exact mul_le_mul_of_nonneg_left (cosh_le_cosh.mpr harg) (exp_pos _).le
  linarith [Real.sqrt_lt_logMean_one_exp_lt_arithMean.2]

/-- Sharpness witness for Drissi's domination at `t = 0`: `heinzMean 0` is not strongly dominated
by `Real.logMean`. -/
theorem not_isStronglyDominatedBy_heinzMean_zero_logMean :
    ¬ IsStronglyDominatedBy (heinzMean 0) Real.logMean :=
  not_isStronglyDominatedBy_heinzMean_logMean_of_one_le_abs (by norm_num)

/-! ### Reusable `RCLike` positive-semidefinite kernel matrices -/

private lemma sub_rpow_eq_two_mul_exp_mul_sinh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    a ^ (1 - u) * b ^ u - a ^ u * b ^ (1 - u) =
      2 * exp ((log a + log b) / 2) * sinh ((1 - 2 * u) * ((log a - log b) / 2)) := by
  have h1 : (log a + log b) / 2 + (1 - 2 * u) * ((log a - log b) / 2) =
      log a * (1 - u) + log b * u := by ring
  have h2 : (log a + log b) / 2 + -((1 - 2 * u) * ((log a - log b) / 2)) =
      log a * u + log b * (1 - u) := by ring
  nth_rw 1 [← exp_log ha, ← exp_log hb]
  nth_rw 2 [← exp_log ha, ← exp_log hb]
  rw [← exp_mul, ← exp_mul, ← exp_mul, ← exp_mul, ← exp_add, ← exp_add, sinh_eq,
    mul_div_assoc' (2 * exp _), mul_assoc (2 : ℝ), mul_div_cancel_left₀ _ two_ne_zero]
  conv_rhs => rw [mul_sub, ← exp_add, ← exp_add, h1, h2]

/-- Scalar clearing-denominators identity connecting difference of `rpow` products to `sinhRatio`
at half the log ratio. -/
theorem sub_rpow_eq_sinhRatio_mul {s t a b : ℝ} (hs : s ≠ 1 / 2) (ha : 0 < a) (hb : 0 < b) :
    a ^ (1 - t) * b ^ t - a ^ t * b ^ (1 - t) =
      sinhRatio (1 - 2 * t) (1 - 2 * s) ((log a - log b) / 2) *
        (a ^ (1 - s) * b ^ s - a ^ s * b ^ (1 - s)) := by
  have hs_ne : 1 - 2 * s ≠ 0 := sub_ne_zero.mpr fun h ↦ hs (by linarith)
  by_cases hab : a = b
  · subst hab
    simp [mul_comm]
  · have hlog_ne : (log a - log b) / 2 ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr fun h ↦ hab (log_injOn_pos ha hb h)) two_ne_zero
    have hsin_s : sinh ((1 - 2 * s) * ((log a - log b) / 2)) ≠ 0 :=
      sinh_ne_zero.mpr (mul_ne_zero hs_ne hlog_ne)
    rw [sub_rpow_eq_two_mul_exp_mul_sinh ha hb t, sub_rpow_eq_two_mul_exp_mul_sinh ha hb s,
      sinhRatio_of_ne_zero hlog_ne]
    generalize sinh ((1 - 2 * s) * ((log a - log b) / 2)) = sh at hsin_s ⊢
    field_simp

/-- Positive semidefiniteness of the kernel matrix
`(2 * heinzMean t (lam i) (lam j)) / ((1 - 2 * s) * genLogMean s (lam i) (lam j))` over any
`[RCLike 𝕜]` for `0 ≤ s < 1 / 2` and `|1 - 2 * t| ≤ (1 - 2 * s) / 2`. -/
theorem posSemidef_heinzMean_div_genLogMean {𝕜 ι : Type*} [RCLike 𝕜]
    {s t : ℝ} (hs : 0 ≤ s ∧ s < 1 / 2) (ht : |1 - 2 * t| ≤ (1 - 2 * s) / 2)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    (Matrix.of fun i j : ι ↦
      (((2 * heinzMean t (lam i) (lam j)) /
        ((1 - 2 * s) * genLogMean s (lam i) (lam j)) : ℝ) : 𝕜)).PosSemidef := by
  have hβ : 0 < 1 - 2 * s := by linarith [hs.2]
  have hpd0 := (isPositiveDefiniteSub_coshSinhRatio_of_le hβ ht).real_smul
    (div_nonneg zero_le_two hβ.le)
  have heq_pd :
      (fun u : ℝ ↦ (2 / (1 - 2 * s)) • (coshSinhRatio (1 - 2 * t) (1 - 2 * s) u : ℂ)) =
        fun u : ℝ ↦ (((2 / (1 - 2 * s)) *
          coshSinhRatio (1 - 2 * t) (1 - 2 * s) u : ℝ) : ℂ) := by
    ext u
    rw [Complex.real_smul, ← Complex.ofReal_mul]
  have hpsd := posSemidef_of_isPositiveDefiniteSub_half_log (𝕜 := 𝕜) (heq_pd ▸ hpd0) lam
  have heq :
      Matrix.of (fun i j : ι ↦
        ((2 / (1 - 2 * s) *
          coshSinhRatio (1 - 2 * t) (1 - 2 * s) ((log (lam i) - log (lam j)) / 2) : ℝ) : 𝕜)) =
        Matrix.of fun i j : ι ↦
          (((2 * heinzMean t (lam i) (lam j)) /
            ((1 - 2 * s) * genLogMean s (lam i) (lam j)) : ℝ) : 𝕜) := by
    ext i j
    simp only [Matrix.of_apply]
    congr 1
    conv_rhs => rw [← exp_log (hlam i), ← exp_log (hlam j)]
    rw [heinzMean_exp, genLogMean_exp, coshSinhRatio_def]
    have hexp_ne : exp ((log (lam i) + log (lam j)) / 2) ≠ 0 := (exp_pos _).ne'
    have hsin_ne : sinhc ((1 - 2 * s) * ((log (lam i) - log (lam j)) / 2)) ≠ 0 :=
      (sinhc_pos _).ne'
    field_simp
  exact heq ▸ hpsd

/-- Positive semidefiniteness of the kernel matrix
`heinzMean t (lam i) (lam j) / heinzMean s (lam i) (lam j)` over any `[RCLike 𝕜]` for
`|1 - 2 * t| ≤ |1 - 2 * s|`. -/
theorem posSemidef_heinzMean_div_heinzMean {𝕜 ι : Type*} [RCLike 𝕜]
    {s t : ℝ} (ht : |1 - 2 * t| ≤ |1 - 2 * s|) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    (Matrix.of fun i j : ι ↦
      ((heinzMean t (lam i) (lam j) / heinzMean s (lam i) (lam j) : ℝ) : 𝕜)).PosSemidef := by
  have hpd := isPositiveDefiniteSub_cosh_div_cosh ht
  have hpsd := posSemidef_of_isPositiveDefiniteSub_half_log (𝕜 := 𝕜) hpd lam
  have heq :
      Matrix.of (fun i j : ι ↦
        ((cosh ((1 - 2 * t) * ((log (lam i) - log (lam j)) / 2)) /
          cosh ((1 - 2 * s) * ((log (lam i) - log (lam j)) / 2)) : ℝ) : 𝕜)) =
        Matrix.of fun i j : ι ↦
          ((heinzMean t (lam i) (lam j) / heinzMean s (lam i) (lam j) : ℝ) : 𝕜) := by
    ext i j
    simp only [Matrix.of_apply]
    congr 1
    conv_rhs => rw [← exp_log (hlam i), ← exp_log (hlam j)]
    rw [heinzMean_exp, heinzMean_exp, mul_div_mul_left _ _ (exp_pos _).ne']
  exact heq ▸ hpsd

/-- Positive semidefiniteness of the kernel matrix
`((1 - 2 * s) * genLogMean s (lam i) (lam j)) / (2 * heinzMean s (lam i) (lam j))` over any
`[RCLike 𝕜]` for `0 ≤ s < 1 / 2`. -/
theorem posSemidef_genLogMean_div_heinzMean {𝕜 ι : Type*} [RCLike 𝕜]
    {s : ℝ} (hs : 0 ≤ s ∧ s < 1 / 2) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    (Matrix.of fun i j : ι ↦
      ((((1 - 2 * s) * genLogMean s (lam i) (lam j)) /
        (2 * heinzMean s (lam i) (lam j)) : ℝ) : 𝕜)).PosSemidef := by
  have hhalf_nonneg : 0 ≤ (1 - 2 * s) / 2 := by linarith [hs.2]
  have hpd0 := (isPositiveDefiniteSub_tanhc.comp_smul (1 - 2 * s)).real_smul hhalf_nonneg
  have heq_pd :
      (fun u : ℝ ↦ ((1 - 2 * s) / 2) • (tanhc ((1 - 2 * s) • u) : ℂ)) =
        fun u : ℝ ↦ ((((1 - 2 * s) / 2) * tanhc ((1 - 2 * s) * u) : ℝ) : ℂ) := by
    ext u
    rw [Complex.real_smul, ← Complex.ofReal_mul, smul_eq_mul]
  have hpsd := posSemidef_of_isPositiveDefiniteSub_half_log (𝕜 := 𝕜) (heq_pd ▸ hpd0) lam
  have heq :
      Matrix.of (fun i j : ι ↦
        ((((1 - 2 * s) / 2) *
          tanhc ((1 - 2 * s) * ((log (lam i) - log (lam j)) / 2)) : ℝ) : 𝕜)) =
        Matrix.of fun i j : ι ↦
          ((((1 - 2 * s) * genLogMean s (lam i) (lam j)) /
            (2 * heinzMean s (lam i) (lam j)) : ℝ) : 𝕜) := by
    ext i j
    simp only [Matrix.of_apply]
    congr 1
    conv_rhs => rw [← exp_log (hlam i), ← exp_log (hlam j)]
    rw [genLogMean_exp, heinzMean_exp, tanhc_def]
    have hexp_ne : exp ((log (lam i) + log (lam j)) / 2) ≠ 0 := (exp_pos _).ne'
    have hcosh_ne : cosh ((1 - 2 * s) * ((log (lam i) - log (lam j)) / 2)) ≠ 0 :=
      (cosh_pos _).ne'
    field_simp
  exact heq ▸ hpsd

/-- Positive semidefiniteness of the kernel matrix
`sinhRatio (1 - 2 * t) (1 - 2 * s) ((log (lam i) - log (lam j)) / 2)` over any `[RCLike 𝕜]` for
`|1 - 2 * t| ≤ |1 - 2 * s|` and `0 < (1 - 2 * t) * (1 - 2 * s)`. -/
theorem posSemidef_sinhRatio_log {𝕜 ι : Type*} [RCLike 𝕜]
    {s t : ℝ} (ht : |1 - 2 * t| ≤ |1 - 2 * s|) (hsign : 0 < (1 - 2 * t) * (1 - 2 * s))
    (lam : ι → ℝ) :
    (Matrix.of fun i j : ι ↦
      (sinhRatio (1 - 2 * t) (1 - 2 * s)
        ((log (lam i) - log (lam j)) / 2) : 𝕜)).PosSemidef :=
  posSemidef_of_isPositiveDefiniteSub_half_log (𝕜 := 𝕜)
    (isPositiveDefiniteSub_sinhRatio_of_le ht hsign) lam

end Papers.arxiv_2206_05632
