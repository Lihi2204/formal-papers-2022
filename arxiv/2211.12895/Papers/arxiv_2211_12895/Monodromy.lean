module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v1), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12895.DressingRecurrence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Low-Order Differential Polynomials and Monodromy Lax Equations

Derives the explicit low-order differential-polynomial formulas
`(F_1, \mathcal{F}_1, \mathbf{H}_2, \mathbf{G}_2, F_2, \mathcal{F}_2, \mathbf{H}_3, \mathbf{G}_3,
F_3, \mathcal{F}_3)` and their Manakov specialization `r \equiv 0`, and proves the equivalence
between the polynomial monodromy Lax equation `i M_t + [U, M] = 0` and the stationary Novikov
equations in `arXiv:2211.12895v1`, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».f_one_eq`, `trace_f_one_eq`, `h_two_eq`, `g_two_eq`,
  `canonicalF_two_eq`, `trace_canonicalF_two_eq`, `deriv_f_two_eq`, `h_three_eq`, `g_three_eq`,
  `canonicalH_three_eq`, `canonicalG_three_eq`, `canonicalF_three_eq`, `trace_canonicalF_three_eq`,
  `deriv_f_three_eq`, `manakov_low_order_eq`: explicit differential-polynomial formulas of orders
  `k = 1, 2, 3` and the `r = 0` Manakov specialization.
* `Papers.«arxiv-2211.12895».lax_eigenfunction_mul_monodromy`: preservation of `i \Psi_t + U \Psi`
  under multiplication by `M` solving `i M_t + [U, M] = 0`.
* `Papers.«arxiv-2211.12895».laxVk_t_deriv_commutator`, `monodromy_lax_eq`,
  `monodromy_lax_iff_isStationaryEquation`: polynomial monodromy Lax commutator and equivalence
  with `IsStationaryEquation`.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v1`):
  * Section 1 (`\label{lax.1}`–`\label{eq.rec}`, lines 231–298): `lax_eigenfunction_mul_monodromy`,
    `f_one_eq`, `trace_f_one_eq`, `h_two_eq`, `g_two_eq`, `canonicalF_two_eq`,
    `trace_canonicalF_two_eq`, `deriv_f_two_eq`, `h_three_eq`, `g_three_eq`, `canonicalH_three_eq`,
    `canonicalG_three_eq`, `canonicalF_three_eq`, `trace_canonicalF_three_eq`, `deriv_f_three_eq`,
    `manakov_low_order_eq`, `laxVk_t_deriv_commutator`.
  * Section 2 (`\label{eq.stat}`, lines 301–315): `monodromy_lax_eq`,
    `monodromy_lax_iff_isStationaryEquation`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Private Fin, calculus, and matrix helpers -/

private lemma fin3_cases_zero {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (0 : Fin 3) = a := rfl
private lemma fin3_cases_one {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (1 : Fin 3) = f 0 := rfl
private lemma fin3_cases_two {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (2 : Fin 3) = f 1 := rfl
private lemma fin2_cases_zero {α : Fin 2 → Sort*} (a : α 0) (f : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α a f (0 : Fin 2) = a := rfl
private lemma fin2_cases_one {α : Fin 2 → Sort*} (a : α 0) (f : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α a f (1 : Fin 2) = f 0 := rfl
private lemma fin3_val0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
private lemma fin3_val1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
private lemma fin3_val2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
private lemma fin2_val0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
private lemma fin2_val1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
private lemma fin3_succ_zero : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
private lemma fin3_succ_one : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
private lemma infty_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

private lemma contDiff_infty_of_le_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) : ContDiff ℝ n f :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma contDiff_two_deriv_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (deriv f) :=
  (hf.deriv' (n := 1)).differentiable one_ne_zero

private lemma contDiff_three_deriv2_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : Differentiable ℝ (deriv (deriv f)) :=
  contDiff_two_deriv_diff (hf.deriv' (n := 2))

private lemma hasDerivAt_entry {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (i : m) (j : n) : HasDerivAt (fun τ ↦ A τ i j) (A' i j) t := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℂ} {B : ℝ → Matrix m n ℂ} {A' : Matrix l m ℂ} {B' : Matrix m n ℂ}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun τ ↦ A τ * B τ) (A' * B t + A t * B') t := by
  have := Fintype.ofFinite l; have := Fintype.ofFinite n
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hsum : HasDerivAt (fun τ ↦ ∑ k : m, A τ i k * B τ k j)
      (∑ k : m, (A' i k * B t k j + A t i k * B' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_entry hA i k).mul (hasDerivAt_entry hB k j)
  convert hsum using 1
  · ext τ; exact Matrix.mul_apply
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma deriv_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℂ} {B : ℝ → Matrix m n ℂ} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t) :
    deriv (fun τ ↦ A τ * B τ) t = deriv A t * B t + A t * deriv B t := by
  have := Fintype.ofFinite l; have := Fintype.ofFinite n
  exact (hasDerivAt_matrix_mul hA.hasDerivAt hB.hasDerivAt).deriv

private lemma hasDerivAt_dotProduct2 {u v : ℝ → Fin 2 → ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun τ ↦ dotProduct (u τ) (v τ))
      (dotProduct (deriv u t) (v t) + dotProduct (u t) (deriv v t)) t := by
  have h0 := (hasDerivAt_pi.mp hu.hasDerivAt 0).mul (hasDerivAt_pi.mp hv.hasDerivAt 0)
  have h1 := (hasDerivAt_pi.mp hu.hasDerivAt 1).mul (hasDerivAt_pi.mp hv.hasDerivAt 1)
  convert h0.add h1 using 1
  · ext τ; simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]; ring

private lemma hasDerivAt_vecMulVec2 {u v : ℝ → Fin 2 → ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun τ ↦ Matrix.vecMulVec (u τ) (v τ))
      (Matrix.vecMulVec (deriv u t) (v t) + Matrix.vecMulVec (u t) (deriv v t)) t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp hu.hasDerivAt i).mul (hasDerivAt_pi.mp hv.hasDerivAt j)

private lemma hasDerivAt_sq_fn {r : ℝ → ℂ} {t : ℝ} (hr : DifferentiableAt ℝ r t) :
    HasDerivAt (fun τ ↦ r τ ^ 2) (2 * r t * deriv r t) t := by
  convert hr.hasDerivAt.pow 2 using 1; push_cast; ring

private lemma matrixQ_eq_blockV0 (p q : Fin 2 → ℂ) : matrixQ p q = blockV0 0 p (-q) 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fin3_val2, matrixQ_apply, blockV0_apply, fin3_cases_one, fin3_cases_two]

private lemma hasDerivAt_blockV0 {Ff : ℝ → ℂ} {H G : ℝ → Fin 2 → ℂ}
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {Ff' : ℂ} {H' G' : Fin 2 → ℂ}
    {F' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hFf : HasDerivAt Ff Ff' t) (hH : HasDerivAt H H' t)
    (hG : HasDerivAt G G' t) (hF : HasDerivAt F F' t) :
    HasDerivAt (fun τ ↦ blockV0 (Ff τ) (H τ) (G τ) (F τ)) (blockV0 Ff' H' G' F') t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [fin3_val0, fin3_val1, fin3_val2, blockV0_apply,
      fin3_cases_zero, fin3_cases_one, fin3_cases_two]
  · exact hFf.neg
  · exact hasDerivAt_pi.mp hH 0
  · exact hasDerivAt_pi.mp hH 1
  · exact hasDerivAt_pi.mp hG 0
  · exact hasDerivAt_entry hF 0 0
  · exact hasDerivAt_entry hF 0 1
  · exact hasDerivAt_pi.mp hG 1
  · exact hasDerivAt_entry hF 1 0
  · exact hasDerivAt_entry hF 1 1

private lemma hasDerivAt_trace2 {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) :
    HasDerivAt (fun τ ↦ Matrix.trace (F τ)) (Matrix.trace (deriv F t)) t := by
  have heq : (fun τ ↦ Matrix.trace (F τ)) = fun τ ↦ F τ 0 0 + F τ 1 1 :=
    funext fun _ ↦ by simp [Matrix.trace, Fin.sum_univ_two]
  rw [heq]; rw [show Matrix.trace (deriv F t) = deriv F t 0 0 + deriv F t 1 1 by
    simp [Matrix.trace, Fin.sum_univ_two]]
  exact (hasDerivAt_entry hF.hasDerivAt 0 0).add (hasDerivAt_entry hF.hasDerivAt 1 1)

/-! ### Explicit low-order differential-polynomial formulas (Section 1) -/

/-- First-order matrix `F_1(t) = q(t) p(t)^t`. -/
theorem f_one_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F) (t : ℝ) :
    F 1 t = Matrix.vecMulVec (q t) (p t) := hrec.f_one t

/-- First-order scalar trace `\mathcal{F}_1(t) = \mathrm{Tr}(F_1(t)) = p(t)^t q(t)`. -/
theorem trace_f_one_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F) (t : ℝ) :
    Matrix.trace (F 1 t) = dotProduct (p t) (q t) ∧
      Matrix.trace (F 1 t) = dotProduct (q t) (p t) := by
  rw [hrec.f_one t]
  exact ⟨by simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two, mul_comm],
    by simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two]⟩

/-- Second-order vector field `\mathbf{H}_2(t)` from the Lax recurrence. -/
theorem h_two_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F)
    (hp : ContDiff ℝ 2 p) (hr : Differentiable ℝ r) (t : ℝ) :
    H 2 t = -deriv (deriv p) t + (2 * Complex.I * r t) • deriv p t +
      (2 * dotProduct (p t) (q t) + r t ^ 2 + Complex.I * deriv r t) • p t := by
  have hdH1 : deriv (H 1) t =
      Complex.I • deriv (deriv p) t + (r t • deriv p t + deriv r t • p t) := by
    rw [show H 1 = fun τ ↦ Complex.I • deriv p τ + r τ • p τ from funext hrec.h_one]
    exact (((contDiff_two_deriv_diff hp t).hasDerivAt.const_smul Complex.I).add
      ((hr t).hasDerivAt.smul (hrec.diff_p t).hasDerivAt)).deriv
  rw [hrec.h_succ 1 le_rfl t, hdH1, hrec.h_one t, (trace_f_one_eq hrec t).1, hrec.f_one t]
  ext i; fin_cases i <;>
    (simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
     norm_num; ring_nf; simp only [Complex.I_sq]; ring)

/-- Second-order vector field `\mathbf{G}_2(t)` from the Lax recurrence. -/
theorem g_two_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F)
    (hq : ContDiff ℝ 2 q) (hr : Differentiable ℝ r) (t : ℝ) :
    G 2 t = deriv (deriv q) t + (2 * Complex.I * r t) • deriv q t -
      (2 * dotProduct (p t) (q t) + r t ^ 2 - Complex.I * deriv r t) • q t := by
  have hdG1 : deriv (G 1) t =
      Complex.I • deriv (deriv q) t - (r t • deriv q t + deriv r t • q t) := by
    rw [show G 1 = fun τ ↦ Complex.I • deriv q τ - r τ • q τ from funext hrec.g_one]
    exact (((contDiff_two_deriv_diff hq t).hasDerivAt.const_smul Complex.I).sub
      ((hr t).hasDerivAt.smul (hrec.diff_q t).hasDerivAt)).deriv
  rw [hrec.g_succ 1 le_rfl t, hdG1, hrec.g_one t, (trace_f_one_eq hrec t).1, hrec.f_one t]
  ext i; fin_cases i <;>
    (simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
     norm_num; ring_nf; simp only [Complex.I_sq]; ring)

private lemma dressingW_two_top (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (t : ℝ) (j : Fin 2) :
    dressingW p q r 2 t 0 (Fin.succ j) = canonicalH p q r 1 t j := by
  have hCW2 := canonicalV0Coeff_mul_dressingW p q r 2 t
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hCW2
  simp only [Nat.sub_self, Nat.sub_zero, dressingW_zero, mul_one,
    canonicalV0Coeff_zero, canonicalV0Coeff_one] at hCW2
  have h0j := congr_fun (congr_fun hCW2 0) (Fin.succ j)
  rw [canonicalV0Coeff_succ_eq_blockV0 p q r (k := 1) le_rfl t, dressingW_one_eq] at h0j
  fin_cases j <;>
    (simp only [fin2_val0, fin2_val1, fin3_succ_zero, fin3_succ_one, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply, blockV0_apply, invAdJOff_apply,
      fin3_cases_zero, fin3_cases_one, fin3_cases_two] at h0j ⊢
     norm_num at h0j ⊢; linear_combination -h0j)

private lemma dressingW_three_top {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (t : ℝ) (j : Fin 2) :
    dressingW p q r 3 t 0 (Fin.succ j) =
      canonicalH p q r 2 t j - dotProduct (p t) (q t) * p t j := by
  have hrec := isLaxRecurrence_canonical hp hq hr
  have hCW3 := canonicalV0Coeff_mul_dressingW p q r 3 t
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hCW3
  simp only [Nat.sub_self, Nat.sub_zero, dressingW_zero, mul_one,
    canonicalV0Coeff_zero, canonicalV0Coeff_one] at hCW3
  have htr1 : Matrix.trace (canonicalF p q r 1 t) = dotProduct (p t) (q t) :=
    (trace_f_one_eq hrec t).1
  have h0j := congr_fun (congr_fun hCW3 0) (Fin.succ j)
  rw [canonicalV0Coeff_succ_eq_blockV0 p q r (k := 1) le_rfl t,
    canonicalV0Coeff_succ_eq_blockV0 p q r (k := 2) (by decide) t, dressingW_one_eq] at h0j
  have h11 : dressingW p q r 2 t 1 1 = 0 := dressingW_succ_diag_zero p q r 1 t (by decide)
  have h12 : dressingW p q r 2 t 1 2 = 0 := dressingW_succ_diag_zero p q r 1 t (by decide)
  have h21 : dressingW p q r 2 t 2 1 = 0 := dressingW_succ_diag_zero p q r 1 t (by decide)
  have h22 : dressingW p q r 2 t 2 2 = 0 := dressingW_succ_diag_zero p q r 1 t (by decide)
  fin_cases j <;>
    (simp only [fin2_val0, fin2_val1, fin3_succ_zero, fin3_succ_one, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply, blockV0_apply, invAdJOff_apply,
      fin3_cases_zero, fin3_cases_one, fin3_cases_two, h11, h12, h21, h22, htr1, dotProduct,
      Fin.sum_univ_two] at h0j ⊢
     norm_num at h0j ⊢; linear_combination -h0j)

/-- Exact second-order canonical matrix `F_2(t)` in both algebraic and differential forms. -/
theorem canonicalF_two_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (t : ℝ) :
    canonicalF p q r 2 t =
      Matrix.vecMulVec (q t) (canonicalH p q r 1 t) -
        Matrix.vecMulVec (canonicalG p q r 1 t) (p t) ∧
    canonicalF p q r 2 t =
      (2 * r t) • Matrix.vecMulVec (q t) (p t) +
        Complex.I • (Matrix.vecMulVec (q t) (deriv p t) -
          Matrix.vecMulVec (deriv q t) (p t)) := by
  have hrec := isLaxRecurrence_canonical hp hq hr
  have halg : canonicalF p q r 2 t =
      Matrix.vecMulVec (q t) (canonicalH p q r 1 t) -
        Matrix.vecMulVec (canonicalG p q r 1 t) (p t) := by
    have hCW3 := canonicalV0Coeff_mul_dressingW p q r 3 t
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hCW3
    simp only [Nat.sub_self, Nat.sub_zero, dressingW_zero, mul_one,
      canonicalV0Coeff_zero, canonicalV0Coeff_one] at hCW3
    ext i j; have hij := congr_fun (congr_fun hCW3 (Fin.succ i)) (Fin.succ j)
    rw [canonicalV0Coeff_succ_eq_blockV0 p q r (k := 1) le_rfl t,
      canonicalV0Coeff_succ_eq_blockV0 p q r (k := 2) (by decide) t, dressingW_one_eq] at hij
    have hW20 : dressingW p q r 2 t 0 1 = canonicalH p q r 1 t 0 := dressingW_two_top p q r t 0
    have hW21 : dressingW p q r 2 t 0 2 = canonicalH p q r 1 t 1 := dressingW_two_top p q r t 1
    fin_cases i <;> fin_cases j <;>
      (simp only [fin2_val0, fin2_val1, fin3_succ_zero, fin3_succ_one, Matrix.add_apply,
        Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply, blockV0_apply,
        invAdJOff_apply, Matrix.vecMulVec_apply, fin3_cases_zero, fin3_cases_one, fin3_cases_two,
        hW20, hW21] at hij ⊢
       norm_num at hij ⊢; linear_combination hij)
  refine ⟨halg, ?_⟩
  rw [halg, hrec.h_one t, hrec.g_one t]; ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- Second-order scalar trace `\mathcal{F}_2(t) = \mathrm{Tr}(F_2(t))`. -/
theorem trace_canonicalF_two_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (t : ℝ) :
    Matrix.trace (canonicalF p q r 2 t) =
      2 * dotProduct (p t) (q t) * r t +
        Complex.I * (dotProduct (q t) (deriv p t) - dotProduct (p t) (deriv q t)) ∧
    Matrix.trace (canonicalF p q r 2 t) =
      dotProduct (canonicalH p q r 1 t) (q t) - dotProduct (p t) (canonicalG p q r 1 t) := by
  obtain ⟨h1, h2⟩ := canonicalF_two_eq hp hq hr t
  exact ⟨by rw [h2]; simp [Matrix.trace, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two]; ring,
    by rw [h1]; simp [Matrix.trace, Matrix.sub_apply, Matrix.vecMulVec_apply, dotProduct,
      Fin.sum_univ_two]; ring⟩

private lemma trace_f2_formula {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hM : M = (2 * r t) • Matrix.vecMulVec (q t) (p t) +
      Complex.I • (Matrix.vecMulVec (q t) (deriv p t) -
        Matrix.vecMulVec (deriv q t) (p t))) :
    Matrix.trace M = 2 * dotProduct (p t) (q t) * r t +
      Complex.I * (dotProduct (q t) (deriv p t) - dotProduct (p t) (deriv q t)) := by
  rw [hM]; simp [Matrix.trace, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two]; ring

private lemma I_smul_inj {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h : Complex.I • A = Complex.I • B) : A = B := by
  simpa [smul_smul, Complex.I_mul_I] using congr_arg (fun M ↦ (-Complex.I) • M) h

/-- Differential identity `F_2'(t)` for any solution of `IsLaxRecurrence`, showing `F_2` matches
the canonical differential polynomial up to a constant matrix. -/
theorem deriv_f_two_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (hr : Differentiable ℝ r) (t : ℝ) :
    deriv (F 2) t =
      deriv (fun τ ↦ (2 * r τ) • Matrix.vecMulVec (q τ) (p τ) +
        Complex.I • (Matrix.vecMulVec (q τ) (deriv p τ) -
          Matrix.vecMulVec (deriv q τ) (p τ))) t := by
  refine I_smul_inj ?_
  let rhsFn : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun τ ↦
    (2 * r τ) • Matrix.vecMulVec (q τ) (p τ) +
      Complex.I • (Matrix.vecMulVec (q τ) (deriv p τ) - Matrix.vecMulVec (deriv q τ) (p τ))
  have hd : HasDerivAt rhsFn (_ : Matrix (Fin 2) (Fin 2) ℂ) t :=
    (((hr t).hasDerivAt.const_mul 2).smul
      (hasDerivAt_vecMulVec2 (hrec.diff_q t) (hrec.diff_p t))).add
      (((hasDerivAt_vecMulVec2 (hrec.diff_q t) (contDiff_two_deriv_diff hp t)).sub
        (hasDerivAt_vecMulVec2 (contDiff_two_deriv_diff hq t) (hrec.diff_p t))).const_smul
          Complex.I)
  change Complex.I • deriv (F 2) t = Complex.I • deriv rhsFn t
  rw [hrec.f_deriv 2 (by decide) t, h_two_eq hrec hp hr t,
    g_two_eq hrec hq hr t, (show deriv rhsFn t = _ from hd.deriv)]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, dotProduct, smul_eq_mul,
      Fin.sum_univ_two, Fin.isValue]
     ring_nf; simp only [Complex.I_sq]; ring)

/-- Third-order vector field `\mathbf{H}_3(t)` assuming `F_2` is in canonical form. -/
theorem h_three_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F)
    (hp : ContDiff ℝ 3 p) (hr : ContDiff ℝ 2 r)
    (hF2 : ∀ τ, F 2 τ = (2 * r τ) • Matrix.vecMulVec (q τ) (p τ) +
      Complex.I • (Matrix.vecMulVec (q τ) (deriv p τ) -
        Matrix.vecMulVec (deriv q τ) (p τ))) (t : ℝ) :
    H 3 t = -Complex.I • deriv (deriv (deriv p)) t - (3 * r t) • deriv (deriv p) t +
      (3 * Complex.I * (dotProduct (p t) (q t) + r t ^ 2 + Complex.I * deriv r t)) • deriv p t +
      (3 * Complex.I * dotProduct (deriv p t) (q t) + r t ^ 3 + 6 * r t * dotProduct (p t) (q t) +
        3 * Complex.I * r t * deriv r t - deriv (deriv r) t) • p t := by
  have hp2d : ContDiff ℝ 2 p := hp.of_le (by norm_num)
  have hr_diff : Differentiable ℝ r := hr.differentiable (by simp)
  have hH2_fn : H 2 = fun τ ↦ -deriv (deriv p) τ + (2 * Complex.I * r τ) • deriv p τ +
      (2 * dotProduct (p τ) (q τ) + r τ ^ 2 + Complex.I * deriv r τ) • p τ :=
    funext fun τ ↦ h_two_eq hrec hp2d hr_diff τ
  have hdH2 : HasDerivAt (fun τ ↦ -deriv (deriv p) τ + (2 * Complex.I * r τ) • deriv p τ +
      (2 * dotProduct (p τ) (q τ) + r τ ^ 2 + Complex.I * deriv r τ) • p τ) _ t :=
    ((contDiff_three_deriv2_diff hp t).hasDerivAt.neg.add
      (((hr_diff t).hasDerivAt.const_mul (2 * Complex.I)).smul
        (contDiff_two_deriv_diff hp2d t).hasDerivAt)).add
      ((((hasDerivAt_dotProduct2 (hrec.diff_p t) (hrec.diff_q t)).const_mul 2).add
        (hasDerivAt_sq_fn (hr_diff t)) |>.add
        ((contDiff_two_deriv_diff hr t).hasDerivAt.const_mul Complex.I)).smul
        (hrec.diff_p t).hasDerivAt)
  rw [hrec.h_succ 2 (by decide) t, hH2_fn, hdH2.deriv, trace_f2_formula (hF2 t), hF2 t]
  ext i; fin_cases i <;>
    (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
     norm_num; ring_nf; simp only [Complex.I_sq]; ring)

/-- Third-order vector field `\mathbf{G}_3(t)` assuming `F_2` is in canonical form
(with `\partial_r r` corrected to `\partial_t r`). -/
theorem g_three_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F)
    (hq : ContDiff ℝ 3 q) (hr : ContDiff ℝ 2 r)
    (hF2 : ∀ τ, F 2 τ = (2 * r τ) • Matrix.vecMulVec (q τ) (p τ) +
      Complex.I • (Matrix.vecMulVec (q τ) (deriv p τ) -
        Matrix.vecMulVec (deriv q τ) (p τ))) (t : ℝ) :
    G 3 t = -Complex.I • deriv (deriv (deriv q)) t + (3 * r t) • deriv (deriv q) t +
      (3 * Complex.I * (dotProduct (p t) (q t) + r t ^ 2 - Complex.I * deriv r t)) • deriv q t +
      (3 * Complex.I * dotProduct (p t) (deriv q t) - r t ^ 3 - 6 * r t * dotProduct (p t) (q t) +
        3 * Complex.I * r t * deriv r t + deriv (deriv r) t) • q t := by
  have hq2d : ContDiff ℝ 2 q := hq.of_le (by norm_num)
  have hr_diff : Differentiable ℝ r := hr.differentiable (by simp)
  have hG2_fn : G 2 = fun τ ↦ deriv (deriv q) τ + (2 * Complex.I * r τ) • deriv q τ -
      (2 * dotProduct (p τ) (q τ) + r τ ^ 2 - Complex.I * deriv r τ) • q τ :=
    funext fun τ ↦ g_two_eq hrec hq2d hr_diff τ
  have hdG2 : HasDerivAt (fun τ ↦ deriv (deriv q) τ + (2 * Complex.I * r τ) • deriv q τ -
      (2 * dotProduct (p τ) (q τ) + r τ ^ 2 - Complex.I * deriv r τ) • q τ) _ t :=
    ((contDiff_three_deriv2_diff hq t).hasDerivAt.add
      (((hr_diff t).hasDerivAt.const_mul (2 * Complex.I)).smul
        (contDiff_two_deriv_diff hq2d t).hasDerivAt)).fun_sub
      ((((hasDerivAt_dotProduct2 (hrec.diff_p t) (hrec.diff_q t)).const_mul 2).add
        (hasDerivAt_sq_fn (hr_diff t)) |>.fun_sub
        ((contDiff_two_deriv_diff hr t).hasDerivAt.const_mul Complex.I)).smul
        (hrec.diff_q t).hasDerivAt)
  rw [hrec.g_succ 2 (by decide) t, hG2_fn, hdG2.deriv, trace_f2_formula (hF2 t), hF2 t]
  ext i; fin_cases i <;>
    (simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
     norm_num; ring_nf; simp only [Complex.I_sq]; ring)

/-- Unconditional third-order canonical vector field `\mathbf{H}_3(t)`. -/
theorem canonicalH_three_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (t : ℝ) :
    canonicalH p q r 3 t = -Complex.I • deriv (deriv (deriv p)) t - (3 * r t) • deriv (deriv p) t +
      (3 * Complex.I * (dotProduct (p t) (q t) + r t ^ 2 + Complex.I * deriv r t)) • deriv p t +
      (3 * Complex.I * dotProduct (deriv p t) (q t) + r t ^ 3 + 6 * r t * dotProduct (p t) (q t) +
        3 * Complex.I * r t * deriv r t - deriv (deriv r) t) • p t := by
  have hrec := isLaxRecurrence_canonical hp hq hr
  exact h_three_eq hrec (contDiff_infty_of_le_nat hp 3)
    (contDiff_infty_of_le_nat hr 2) (fun τ ↦ (canonicalF_two_eq hp hq hr τ).2) t

/-- Unconditional third-order canonical vector field `\mathbf{G}_3(t)`. -/
theorem canonicalG_three_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (t : ℝ) :
    canonicalG p q r 3 t = -Complex.I • deriv (deriv (deriv q)) t + (3 * r t) • deriv (deriv q) t +
      (3 * Complex.I * (dotProduct (p t) (q t) + r t ^ 2 - Complex.I * deriv r t)) • deriv q t +
      (3 * Complex.I * dotProduct (p t) (deriv q t) - r t ^ 3 - 6 * r t * dotProduct (p t) (q t) +
        3 * Complex.I * r t * deriv r t + deriv (deriv r) t) • q t := by
  have hrec := isLaxRecurrence_canonical hp hq hr
  exact g_three_eq hrec (contDiff_infty_of_le_nat hq 3)
    (contDiff_infty_of_le_nat hr 2) (fun τ ↦ (canonicalF_two_eq hp hq hr τ).2) t

/-- Exact third-order canonical matrix `F_3(t)` in both algebraic and differential forms. -/
theorem canonicalF_three_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (t : ℝ) :
    canonicalF p q r 3 t =
      Matrix.vecMulVec (q t) (canonicalH p q r 2 t) -
        Matrix.vecMulVec (canonicalG p q r 2 t) (p t) -
        Matrix.vecMulVec (canonicalG p q r 1 t) (canonicalH p q r 1 t) -
        dotProduct (p t) (q t) • Matrix.vecMulVec (q t) (p t) ∧
    canonicalF p q r 3 t =
      (3 * r t ^ 2) • Matrix.vecMulVec (q t) (p t) +
        (3 * Complex.I * r t) • (Matrix.vecMulVec (q t) (deriv p t) -
          Matrix.vecMulVec (deriv q t) (p t)) +
        Matrix.vecMulVec (deriv q t) (deriv p t) -
        Matrix.vecMulVec (q t) (deriv (deriv p) t) -
        Matrix.vecMulVec (deriv (deriv q) t) (p t) +
        (3 * dotProduct (p t) (q t)) • Matrix.vecMulVec (q t) (p t) := by
  have hrec := isLaxRecurrence_canonical hp hq hr
  have halg : canonicalF p q r 3 t =
      Matrix.vecMulVec (q t) (canonicalH p q r 2 t) -
        Matrix.vecMulVec (canonicalG p q r 2 t) (p t) -
        Matrix.vecMulVec (canonicalG p q r 1 t) (canonicalH p q r 1 t) -
        dotProduct (p t) (q t) • Matrix.vecMulVec (q t) (p t) := by
    have hCW4 := canonicalV0Coeff_mul_dressingW p q r 4 t
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hCW4
    simp only [Nat.sub_self, Nat.sub_zero, dressingW_zero, mul_one,
      canonicalV0Coeff_zero, canonicalV0Coeff_one] at hCW4
    ext i j; have hij := congr_fun (congr_fun hCW4 (Fin.succ i)) (Fin.succ j)
    rw [canonicalV0Coeff_succ_eq_blockV0 p q r (k := 1) le_rfl t,
      canonicalV0Coeff_succ_eq_blockV0 p q r (k := 2) (by decide) t,
      canonicalV0Coeff_succ_eq_blockV0 p q r (k := 3) (by decide) t, dressingW_one_eq] at hij
    have h2_11 : dressingW p q r 2 t 1 1 = 0 := dressingW_succ_diag_zero p q r 1 t (by decide)
    have h2_12 : dressingW p q r 2 t 1 2 = 0 := dressingW_succ_diag_zero p q r 1 t (by decide)
    have h2_21 : dressingW p q r 2 t 2 1 = 0 := dressingW_succ_diag_zero p q r 1 t (by decide)
    have h2_22 : dressingW p q r 2 t 2 2 = 0 := dressingW_succ_diag_zero p q r 1 t (by decide)
    have hW20 : dressingW p q r 2 t 0 1 = canonicalH p q r 1 t 0 := dressingW_two_top p q r t 0
    have hW21 : dressingW p q r 2 t 0 2 = canonicalH p q r 1 t 1 := dressingW_two_top p q r t 1
    have hW30 : dressingW p q r 3 t 0 1 = canonicalH p q r 2 t 0 - dotProduct (p t) (q t) * p t 0 :=
      dressingW_three_top hp hq hr t 0
    have hW31 : dressingW p q r 3 t 0 2 = canonicalH p q r 2 t 1 - dotProduct (p t) (q t) * p t 1 :=
      dressingW_three_top hp hq hr t 1
    fin_cases i <;> fin_cases j <;>
      (simp only [fin2_val0, fin2_val1, fin3_succ_zero, fin3_succ_one, Matrix.add_apply,
        Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply, blockV0_apply,
        invAdJOff_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, fin3_cases_zero, fin3_cases_one,
        fin3_cases_two, h2_11, h2_12, h2_21, h2_22, hW20, hW21, hW30, hW31, dotProduct,
        Fin.sum_univ_two, smul_eq_mul] at hij ⊢
       norm_num at hij ⊢; linear_combination hij)
  refine ⟨halg, ?_⟩
  rw [halg, hrec.h_one t, hrec.g_one t,
    h_two_eq hrec (contDiff_infty_of_le_nat hp 2) (hr.differentiable infty_ne_zero) t,
    g_two_eq hrec (contDiff_infty_of_le_nat hq 2) (hr.differentiable infty_ne_zero) t]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, dotProduct, Fin.sum_univ_two,
      smul_eq_mul, Fin.isValue]
     ring_nf; simp only [Complex.I_sq]; ring)

/-- Third-order scalar trace `\mathcal{F}_3(t) = \mathrm{Tr}(F_3(t))`. -/
theorem trace_canonicalF_three_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (t : ℝ) :
    Matrix.trace (canonicalF p q r 3 t) =
      3 * dotProduct (p t) (q t) * r t ^ 2 +
        3 * Complex.I * (dotProduct (q t) (deriv p t) - dotProduct (p t) (deriv q t)) * r t +
        3 * dotProduct (p t) (q t) ^ 2 + dotProduct (deriv p t) (deriv q t) -
        dotProduct (p t) (deriv (deriv q) t) - dotProduct (q t) (deriv (deriv p) t) := by
  rw [(canonicalF_three_eq hp hq hr t).2]
  simp [Matrix.trace, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two]; ring

/-- Differential identity `F_3'(t)` for any solution of `IsLaxRecurrence` whose `F_2` matches the
canonical second-order formula. -/
theorem deriv_f_three_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F)
    (hp : ContDiff ℝ 3 p) (hq : ContDiff ℝ 3 q) (hr : ContDiff ℝ 2 r)
    (hF2 : ∀ τ, F 2 τ = (2 * r τ) • Matrix.vecMulVec (q τ) (p τ) +
      Complex.I • (Matrix.vecMulVec (q τ) (deriv p τ) -
        Matrix.vecMulVec (deriv q τ) (p τ))) (t : ℝ) :
    deriv (F 3) t =
      deriv (fun τ ↦
        (3 * r τ ^ 2) • Matrix.vecMulVec (q τ) (p τ) +
          (3 * Complex.I * r τ) • (Matrix.vecMulVec (q τ) (deriv p τ) -
            Matrix.vecMulVec (deriv q τ) (p τ)) +
          Matrix.vecMulVec (deriv q τ) (deriv p τ) -
          Matrix.vecMulVec (q τ) (deriv (deriv p) τ) -
          Matrix.vecMulVec (deriv (deriv q) τ) (p τ) +
          (3 * dotProduct (p τ) (q τ)) • Matrix.vecMulVec (q τ) (p τ)) t := by
  have hdp_d := contDiff_two_deriv_diff (hp.of_le (by norm_num)) t
  have hdq_d := contDiff_two_deriv_diff (hq.of_le (by norm_num)) t
  have hddp_d := contDiff_three_deriv2_diff hp t
  have hddq_d := contDiff_three_deriv2_diff hq t
  have hrt := hr.differentiable (by simp) t
  refine I_smul_inj ?_
  let rhsFn : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun τ ↦
    (3 * r τ ^ 2) • Matrix.vecMulVec (q τ) (p τ) +
      (3 * Complex.I * r τ) • (Matrix.vecMulVec (q τ) (deriv p τ) -
        Matrix.vecMulVec (deriv q τ) (p τ)) +
      Matrix.vecMulVec (deriv q τ) (deriv p τ) -
      Matrix.vecMulVec (q τ) (deriv (deriv p) τ) -
      Matrix.vecMulVec (deriv (deriv q) τ) (p τ) +
      (3 * dotProduct (p τ) (q τ)) • Matrix.vecMulVec (q τ) (p τ)
  have hd : HasDerivAt rhsFn (_ : Matrix (Fin 2) (Fin 2) ℂ) t :=
    (((((((hasDerivAt_sq_fn hrt).const_mul 3).smul
      (hasDerivAt_vecMulVec2 (hrec.diff_q t) (hrec.diff_p t))).add
      ((hrt.hasDerivAt.const_mul (3 * Complex.I)).smul
        ((hasDerivAt_vecMulVec2 (hrec.diff_q t) hdp_d).sub
          (hasDerivAt_vecMulVec2 hdq_d (hrec.diff_p t))))).add
      (hasDerivAt_vecMulVec2 hdq_d hdp_d)).sub
      (hasDerivAt_vecMulVec2 (hrec.diff_q t) hddp_d)).sub
      (hasDerivAt_vecMulVec2 hddq_d (hrec.diff_p t))).add
      (((hasDerivAt_dotProduct2 (hrec.diff_p t) (hrec.diff_q t)).const_mul 3).smul
        (hasDerivAt_vecMulVec2 (hrec.diff_q t) (hrec.diff_p t)))
  change Complex.I • deriv (F 3) t = Complex.I • deriv rhsFn t
  rw [hrec.f_deriv 3 (by decide) t, h_three_eq hrec hp hr hF2 t,
    g_three_eq hrec hq hr hF2 t, (show deriv rhsFn t = _ from hd.deriv)]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, dotProduct, Fin.sum_univ_two,
      smul_eq_mul, Fin.isValue]
     ring_nf; simp only [Complex.I_sq]; ring)

/-- Manakov specialization (`r = 0`) of the low-order canonical differential polynomials
`(H_1, G_1, H_2, G_2, F_2, H_3, G_3, F_3)`. -/
theorem manakov_low_order_eq {p q : ℝ → Fin 2 → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (t : ℝ) :
    let r0 : ℝ → ℂ := fun _ ↦ 0
    canonicalH p q r0 1 t = Complex.I • deriv p t ∧
    canonicalG p q r0 1 t = Complex.I • deriv q t ∧
    canonicalH p q r0 2 t = -deriv (deriv p) t + (2 * dotProduct (p t) (q t)) • p t ∧
    canonicalG p q r0 2 t = deriv (deriv q) t - (2 * dotProduct (p t) (q t)) • q t ∧
    canonicalF p q r0 2 t =
      Complex.I • (Matrix.vecMulVec (q t) (deriv p t) - Matrix.vecMulVec (deriv q t) (p t)) ∧
    canonicalH p q r0 3 t =
      -Complex.I • deriv (deriv (deriv p)) t +
        (3 * Complex.I * dotProduct (p t) (q t)) • deriv p t +
        (3 * Complex.I * dotProduct (deriv p t) (q t)) • p t ∧
    canonicalG p q r0 3 t =
      -Complex.I • deriv (deriv (deriv q)) t +
        (3 * Complex.I * dotProduct (p t) (q t)) • deriv q t +
        (3 * Complex.I * dotProduct (p t) (deriv q t)) • q t ∧
    canonicalF p q r0 3 t =
      Matrix.vecMulVec (deriv q t) (deriv p t) -
        Matrix.vecMulVec (q t) (deriv (deriv p) t) -
        Matrix.vecMulVec (deriv (deriv q) t) (p t) +
        (3 * dotProduct (p t) (q t)) • Matrix.vecMulVec (q t) (p t) := by
  intro r0; have hr0 : ContDiff ℝ (⊤ : ℕ∞) r0 := contDiff_const
  have hrec := isLaxRecurrence_canonical hp hq hr0
  have hdr0 : deriv r0 t = 0 := deriv_const t (0 : ℂ)
  have hddr0 : deriv (deriv r0) t = 0 := by
    rw [show deriv r0 = fun _ ↦ (0 : ℂ) from funext fun τ ↦ deriv_const τ (0 : ℂ), deriv_const]
  refine ⟨by simp [hrec.h_one t, r0], by simp [hrec.g_one t, r0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_two_eq hrec (contDiff_infty_of_le_nat hp 2)
      (hr0.differentiable infty_ne_zero) t, hdr0]; simp [r0]
  · rw [g_two_eq hrec (contDiff_infty_of_le_nat hq 2)
      (hr0.differentiable infty_ne_zero) t, hdr0]; simp [r0]
  · rw [(canonicalF_two_eq hp hq hr0 t).2]; simp [r0]
  · rw [canonicalH_three_eq hp hq hr0 t, hdr0, hddr0]; simp [r0]
  · rw [canonicalG_three_eq hp hq hr0 t, hdr0, hddr0]; simp [r0]
  · rw [(canonicalF_three_eq hp hq hr0 t).2]; simp [r0]

/-! ### Monodromy Lax equation and stationary Novikov equations (Section 1 & Section 2) -/

/-- If `\Psi(t)` solves `i \Psi_t + U \Psi = 0` and `M(t)` solves `i M_t + [U, M] = 0`, then
`\widehat{\Psi}(t) = M(t) \Psi(t)` also solves `i \widehat{\Psi}_t + U \widehat{\Psi} = 0`. -/
theorem lax_eigenfunction_mul_monodromy {κ : Type*} [Finite κ]
    {U M : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {Ψ : ℝ → Matrix (Fin 3) κ ℂ} {t : ℝ}
    (hM_diff : DifferentiableAt ℝ M t) (hΨ_diff : DifferentiableAt ℝ Ψ t)
    (hΨ_eq : Complex.I • deriv Ψ t + U t * Ψ t = 0)
    (hM_eq : Complex.I • deriv M t + (U t * M t - M t * U t) = 0) :
    Complex.I • deriv (fun τ ↦ M τ * Ψ τ) t + U t * (M t * Ψ t) = 0 := by
  have := Fintype.ofFinite κ
  rw [deriv_matrix_mul hM_diff hΨ_diff, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
  calc Complex.I • deriv M t * Ψ t + M t * (Complex.I • deriv Ψ t) + U t * (M t * Ψ t)
      = (Complex.I • deriv M t + (U t * M t - M t * U t)) * Ψ t +
          M t * (Complex.I • deriv Ψ t + U t * Ψ t) := by
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = 0 := by rw [hM_eq, hΨ_eq, Matrix.zero_mul, Matrix.mul_zero, add_zero]

private lemma commutator_matrixJ_blockV0 (Ff : ℂ) (H G : Fin 2 → ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixJ * blockV0 Ff H G F - blockV0 Ff H G F * matrixJ = blockV0 0 H (-G) 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [fin3_val0, fin3_val1, fin3_val2, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three, matrixJ_apply, blockV0_apply, Pi.neg_apply, Matrix.zero_apply,
      fin3_cases_zero, fin3_cases_one, fin3_cases_two]; norm_num; ring)

private lemma commutator_matrixQ_blockV0 (p q : Fin 2 → ℂ) (Ff : ℂ) (H G : Fin 2 → ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixQ p q * blockV0 Ff H G F - blockV0 Ff H G F * matrixQ p q =
      blockV0 (-(dotProduct p G + dotProduct H q))
        ((Fᵀ + Ff • 1) *ᵥ p) ((F + Ff • 1) *ᵥ q)
        (-(Matrix.vecMulVec G p + Matrix.vecMulVec q H)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [fin3_val0, fin3_val1, fin3_val2, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three, matrixQ_apply, blockV0_apply, dotProduct, Matrix.mulVec,
      Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, fin3_cases_zero, fin3_cases_one,
      fin3_cases_two, smul_eq_mul, Fin.isValue]; norm_num; ring)

private lemma blockV0_add (Ff₁ Ff₂ : ℂ) (H₁ H₂ G₁ G₂ : Fin 2 → ℂ)
    (F₁ F₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockV0 Ff₁ H₁ G₁ F₁ + blockV0 Ff₂ H₂ G₂ F₂ =
      blockV0 (Ff₁ + Ff₂) (H₁ + H₂) (G₁ + G₂) (F₁ + F₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [fin3_val0, fin3_val1, fin3_val2, Matrix.add_apply, blockV0_apply, Pi.add_apply,
      fin3_cases_zero, fin3_cases_one, fin3_cases_two]
  · ring

private lemma blockV0_smul (c : ℂ) (Ff : ℂ) (H G : Fin 2 → ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    c • blockV0 Ff H G F = blockV0 (c * Ff) (c • H) (c • G) (c • F) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fin3_val2, blockV0_apply, fin3_cases_one, fin3_cases_two, smul_eq_mul]

private lemma sum_blockV0 {ι : Type*} (s : Finset ι) (Ff : ι → ℂ) (H G : ι → Fin 2 → ℂ)
    (F : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ x ∈ s, blockV0 (Ff x) (H x) (G x) (F x) =
      blockV0 (∑ x ∈ s, Ff x) (∑ x ∈ s, H x) (∑ x ∈ s, G x) (∑ x ∈ s, F x) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fin3_val2, blockV0_apply, fin3_cases_one, fin3_cases_two]
  | cons a s ha ih => simp [Finset.sum_cons, ih, blockV0_add]

private lemma blockV0_eq_zero_iff (Ff : ℂ) (H G : Fin 2 → ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    blockV0 Ff H G F = 0 ↔ Ff = 0 ∧ H = 0 ∧ G = 0 ∧ F = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ ↦ by
    rw [h1, h2, h3, h4]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [fin3_val2, blockV0_apply, fin3_cases_one, fin3_cases_two]⟩
  · simpa [blockV0_apply, fin3_cases_zero] using congr_fun (congr_fun h 0) 0
  · ext j; have h0j := congr_fun (congr_fun h 0) (Fin.succ j)
    fin_cases j <;> simpa [fin2_val0, fin2_val1, blockV0_apply, fin3_succ_zero, fin3_succ_one,
      fin3_cases_zero, fin3_cases_one, fin3_cases_two] using h0j
  · ext i; have hi0 := congr_fun (congr_fun h (Fin.succ i)) 0
    fin_cases i <;> simpa [fin2_val0, fin2_val1, blockV0_apply, fin3_succ_zero, fin3_succ_one,
      fin3_cases_zero, fin3_cases_one, fin3_cases_two] using hi0
  · ext i j; have hij := congr_fun (congr_fun h (Fin.succ i)) (Fin.succ j)
    fin_cases i <;> fin_cases j <;> simpa [fin2_val0, fin2_val1, blockV0_apply, fin3_succ_zero,
      fin3_succ_one, fin3_cases_zero, fin3_cases_one, fin3_cases_two] using hij

private lemma commutator_matrixU_matrixJn (lam r : ℂ) (p q : Fin 2 → ℂ)
    (n : ℕ) (c : ℕ → ℂ) :
    matrixU lam r p q * matrixJn n c - matrixJn n c * matrixU lam r p q =
      blockV0 0 ((matrixCn n c)ᵀ *ᵥ p) (matrixCn n c *ᵥ q) 0 := by
  rw [matrixU_def, matrixU0_def]; ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [fin3_val0, fin3_val1, fin3_val2, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, matrixJ_apply, matrixQ_apply,
      matrixJn_apply, matrixCn_apply, blockV0_apply, Matrix.mulVec, Matrix.transpose_apply,
      dotProduct, Fin.sum_univ_two, fin3_cases_zero, fin3_cases_one, fin3_cases_two,
      fin2_cases_zero, fin2_cases_one, smul_eq_mul]; norm_num; ring)

private lemma laxVk_t_evolution {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F) (k : ℕ) (lam : ℂ) (t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ laxVk p q H G F k lam τ) t ∧
    Complex.I • deriv (fun τ ↦ laxVk p q H G F k lam τ) t +
      (matrixU lam (r t) (p t) (q t) * laxVk p q H G F k lam t -
        laxVk p q H G F k lam t * matrixU lam (r t) (p t) (q t)) =
      blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0 := by
  induction k with
  | zero =>
    have hV0_fn : (fun τ ↦ laxVk p q H G F 0 lam τ) =
        fun τ ↦ (-lam) • matrixJ + blockV0 0 (p τ) ((-q) τ) 0 :=
      funext fun τ ↦ by rw [laxVk_zero, matrixU0_def, matrixQ_eq_blockV0]; rfl
    have hB := hasDerivAt_blockV0 (hasDerivAt_const t (0 : ℂ)) (hrec.diff_p t).hasDerivAt
      (hrec.diff_q t).hasDerivAt.neg (hasDerivAt_const t (0 : Matrix (Fin 2) (Fin 2) ℂ))
    refine ⟨by rw [hV0_fn]; exact hB.differentiableAt.const_add _, ?_⟩
    have hderivV0 : deriv (fun τ ↦ laxVk p q H G F 0 lam τ) t =
        blockV0 0 (deriv p t) (-deriv q t) 0 := by
      rw [hV0_fn]; exact (hB.const_add _).deriv
    rw [hderivV0, laxVk_zero, matrixU_def, matrixU0_def, matrixQ_eq_blockV0]
    rw [show ((-lam) • matrixJ + blockV0 0 (p t) (-q t) 0 + r t • matrixJ) *
          ((-lam) • matrixJ + blockV0 0 (p t) (-q t) 0) -
        ((-lam) • matrixJ + blockV0 0 (p t) (-q t) 0) *
          ((-lam) • matrixJ + blockV0 0 (p t) (-q t) 0 + r t • matrixJ) =
        r t • (matrixJ * blockV0 0 (p t) (-q t) 0 - blockV0 0 (p t) (-q t) 0 * matrixJ) by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [smul_comm (-lam) (r t)]; abel]
    rw [commutator_matrixJ_blockV0, blockV0_smul, blockV0_smul, blockV0_add]
    simp only [mul_zero, smul_zero, zero_add]
    rw [hrec.h_one t, hrec.g_one t]; congr 1
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  | succ k ih =>
    have hk1 : k + 1 ≥ 1 := by omega
    have hdiffF := hrec.diff_F (k + 1) hk1 t
    have hB := hasDerivAt_blockV0 (hasDerivAt_trace2 hdiffF)
      (hrec.diff_H (k + 1) hk1 t).hasDerivAt (hrec.diff_G (k + 1) hk1 t).hasDerivAt
      hdiffF.hasDerivAt
    have hVk1_fn : (fun τ ↦ laxVk p q H G F (k + 1) lam τ) = fun τ ↦
        lam • laxVk p q H G F k lam τ +
          blockV0 (Matrix.trace (F (k + 1) τ)) (H (k + 1) τ) (G (k + 1) τ) (F (k + 1) τ) :=
      funext fun τ ↦ laxVk_succ p q H G F k lam τ
    refine ⟨by rw [hVk1_fn]; exact (ih.1.const_smul lam).add hB.differentiableAt, ?_⟩
    have hderivVk1 : deriv (fun τ ↦ laxVk p q H G F (k + 1) lam τ) t =
        lam • deriv (fun τ ↦ laxVk p q H G F k lam τ) t +
          blockV0 (Matrix.trace (deriv (F (k + 1)) t))
            (deriv (H (k + 1)) t) (deriv (G (k + 1)) t) (deriv (F (k + 1)) t) := by
      have hd : HasDerivAt (fun τ ↦ lam • laxVk p q H G F k lam τ +
          blockV0 (Matrix.trace (F (k + 1) τ)) (H (k + 1) τ) (G (k + 1) τ) (F (k + 1) τ)) _ t :=
        (ih.1.hasDerivAt.const_smul lam).add hB
      rw [hVk1_fn]; exact hd.deriv
    set V0k1 := blockV0 (Matrix.trace (F (k + 1) t)) (H (k + 1) t) (G (k + 1) t) (F (k + 1) t)
    set U := matrixU lam (r t) (p t) (q t)
    rw [hderivVk1, laxVk_succ]
    rw [show Complex.I • (lam • deriv (fun τ ↦ laxVk p q H G F k lam τ) t +
          blockV0 (Matrix.trace (deriv (F (k + 1)) t))
            (deriv (H (k + 1)) t) (deriv (G (k + 1)) t) (deriv (F (k + 1)) t)) +
        (U * (lam • laxVk p q H G F k lam t + V0k1) -
          (lam • laxVk p q H G F k lam t + V0k1) * U) =
        lam • (Complex.I • deriv (fun τ ↦ laxVk p q H G F k lam τ) t +
          (U * laxVk p q H G F k lam t - laxVk p q H G F k lam t * U)) +
        (Complex.I • blockV0 (Matrix.trace (deriv (F (k + 1)) t))
          (deriv (H (k + 1)) t) (deriv (G (k + 1)) t) (deriv (F (k + 1)) t) +
          (U * V0k1 - V0k1 * U)) by
      simp only [smul_add, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [smul_comm Complex.I lam]; abel, ih.2]
    rw [show U * V0k1 - V0k1 * U =
        (-lam) • (matrixJ * V0k1 - V0k1 * matrixJ) +
        (matrixQ (p t) (q t) * V0k1 - V0k1 * matrixQ (p t) (q t)) +
        r t • (matrixJ * V0k1 - V0k1 * matrixJ) by
      dsimp [U]; rw [matrixU_def, matrixU0_def]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel,
      commutator_matrixJ_blockV0, commutator_matrixQ_blockV0]
    have hreassoc : ∀ (X Y Z W : Matrix (Fin 3) (Fin 3) ℂ),
        lam • X + (Y + ((-lam) • X + Z + W)) = Y + Z + W := fun X Y Z W ↦ by
      calc lam • X + (Y + ((-lam) • X + Z + W)) = (lam • X + (-lam) • X) + (Y + Z + W) := by abel
        _ = Y + Z + W := by rw [← add_smul, add_neg_cancel, zero_smul, zero_add]
    rw [hreassoc, blockV0_smul, blockV0_smul, blockV0_add, blockV0_add]
    have hf_eq := hrec.f_deriv (k + 1) hk1 t
    have htr_eq : Complex.I * Matrix.trace (deriv (F (k + 1)) t) =
        dotProduct (p t) (G (k + 1) t) + dotProduct (H (k + 1) t) (q t) := by
      calc Complex.I * Matrix.trace (deriv (F (k + 1)) t)
          = Matrix.trace (Complex.I • deriv (F (k + 1)) t) := by rw [Matrix.trace_smul, smul_eq_mul]
        _ = Matrix.trace (Matrix.vecMulVec (G (k + 1) t) (p t) +
              Matrix.vecMulVec (q t) (H (k + 1) t)) := by rw [hf_eq]
        _ = dotProduct (p t) (G (k + 1) t) + dotProduct (H (k + 1) t) (q t) := by
            simp [Matrix.trace_add, Matrix.trace_vecMulVec, dotProduct_comm]
    rw [show Complex.I * Matrix.trace (deriv (F (k + 1)) t) +
          -(dotProduct (p t) (G (k + 1) t) + dotProduct (H (k + 1) t) (q t)) + r t * 0 = 0 by
          rw [htr_eq]; ring,
      show Complex.I • deriv (H (k + 1)) t +
          ((F (k + 1) t)ᵀ + Matrix.trace (F (k + 1) t) • 1) *ᵥ p t +
          r t • H (k + 1) t = H (k + 2) t by rw [hrec.h_succ (k + 1) hk1 t]; abel,
      show Complex.I • deriv (G (k + 1)) t +
          (F (k + 1) t + Matrix.trace (F (k + 1) t) • 1) *ᵥ q t +
          r t • -G (k + 1) t = -G (k + 2) t by
          rw [hrec.g_succ (k + 1) hk1 t]; ext i
          simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
      show Complex.I • deriv (F (k + 1)) t +
          -(Matrix.vecMulVec (G (k + 1) t) (p t) + Matrix.vecMulVec (q t) (H (k + 1) t)) +
          r t • 0 = 0 by rw [hf_eq, smul_zero]; abel]

/-- Time-evolution commutator identity `i \partial_t V_k + [U, V_k] = V_{k+1}^0|_{\mathrm{off}}`
for the inductive Lax matrix polynomials `V_k(\lambda, t)`. -/
theorem laxVk_t_deriv_commutator {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F) (k : ℕ) (lam : ℂ) (t : ℝ) :
    Complex.I • deriv (fun τ ↦ laxVk p q H G F k lam τ) t +
      (matrixU lam (r t) (p t) (q t) * laxVk p q H G F k lam t -
        laxVk p q H G F k lam t * matrixU lam (r t) (p t) (q t)) =
      blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0 :=
  (laxVk_t_evolution hrec k lam t).2

/-- Differentiability in `t` of the monodromy matrix `M(\lambda, t)` for any solution of
`IsLaxRecurrence` (`n ≥ 1`). -/
theorem differentiableAt_monodromyMatrix {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F) {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ)
    (lam : ℂ) (t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ monodromyMatrix p q H G F n c lam τ) t := by
  have hM_eq : (fun τ ↦ monodromyMatrix p q H G F n c lam τ) = fun τ ↦
      laxVk p q H G F n lam τ +
        (∑ k ∈ Finset.Icc 1 n, c k • laxVk p q H G F (n - k) lam τ) + matrixJn n c := by
    ext τ; rw [monodromyMatrix_def]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.sub_self, laxVk_zero]
    abel_nf
  have hds := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.Icc 1 n) ↦
    (laxVk_t_evolution hrec (n - k) lam t).1.hasDerivAt.const_smul (c k)
  rw [hM_eq]
  exact (((laxVk_t_evolution hrec n lam t).1.hasDerivAt.add hds).add
    (hasDerivAt_const t (matrixJn n c))).differentiableAt

/-- Explicit `blockV0` formula for the monodromy Lax commutator `i M_t + [U, M]` (`n ≥ 1`),
showing independence of `\lambda` and direct identification with the stationary residuals. -/
theorem monodromy_lax_eq {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F) {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ)
    (lam : ℂ) (t : ℝ) :
    Complex.I • deriv (fun τ ↦ monodromyMatrix p q H G F n c lam τ) t +
      (matrixU lam (r t) (p t) (q t) * monodromyMatrix p q H G F n c lam t -
        monodromyMatrix p q H G F n c lam t * matrixU lam (r t) (p t) (q t)) =
      blockV0 0
        (H (n + 1) t + (∑ k ∈ Finset.Icc 1 n, c k • H (n + 1 - k) t) +
          (matrixCn n c)ᵀ *ᵥ p t)
        (-(G (n + 1) t + (∑ k ∈ Finset.Icc 1 n, c k • G (n + 1 - k) t) -
          matrixCn n c *ᵥ q t)) 0 := by
  have hM_eq : (fun τ ↦ monodromyMatrix p q H G F n c lam τ) = fun τ ↦
      laxVk p q H G F n lam τ +
        (∑ k ∈ Finset.Icc 1 n, c k • laxVk p q H G F (n - k) lam τ) + matrixJn n c := by
    ext τ; rw [monodromyMatrix_def]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.sub_self, laxVk_zero]
    abel_nf
  have hds := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.Icc 1 n) ↦
    (laxVk_t_evolution hrec (n - k) lam t).1.hasDerivAt.const_smul (c k)
  have hderivM : deriv (fun τ ↦ monodromyMatrix p q H G F n c lam τ) t =
      deriv (fun τ ↦ laxVk p q H G F n lam τ) t +
        ∑ k ∈ Finset.Icc 1 n, c k • deriv (fun τ ↦ laxVk p q H G F (n - k) lam τ) t := by
    have hd := ((laxVk_t_evolution hrec n lam t).1.hasDerivAt.add hds).add
      (hasDerivAt_const t (matrixJn n c))
    rw [hM_eq]; exact hd.deriv.trans (add_zero _)
  set U := matrixU lam (r t) (p t) (q t)
  rw [hderivM, congr_fun hM_eq t]
  rw [show Complex.I • (deriv (fun τ ↦ laxVk p q H G F n lam τ) t +
        ∑ k ∈ Finset.Icc 1 n, c k • deriv (fun τ ↦ laxVk p q H G F (n - k) lam τ) t) +
      (U * (laxVk p q H G F n lam t +
          (∑ k ∈ Finset.Icc 1 n, c k • laxVk p q H G F (n - k) lam t) + matrixJn n c) -
        (laxVk p q H G F n lam t +
          (∑ k ∈ Finset.Icc 1 n, c k • laxVk p q H G F (n - k) lam t) + matrixJn n c) * U) =
      (Complex.I • deriv (fun τ ↦ laxVk p q H G F n lam τ) t +
        (U * laxVk p q H G F n lam t - laxVk p q H G F n lam t * U)) +
      (∑ k ∈ Finset.Icc 1 n, c k • (Complex.I • deriv (fun τ ↦ laxVk p q H G F (n - k) lam τ) t +
        (U * laxVk p q H G F (n - k) lam t - laxVk p q H G F (n - k) lam t * U))) +
      (U * matrixJn n c - matrixJn n c * U) by
    simp only [smul_add, Finset.smul_sum, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun k _ ↦ smul_comm Complex.I (c k) _]; abel]
  dsimp only [U]; rw [laxVk_t_deriv_commutator hrec n lam t]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      c k • (Complex.I • deriv (fun τ ↦ laxVk p q H G F (n - k) lam τ) t +
        (matrixU lam (r t) (p t) (q t) * laxVk p q H G F (n - k) lam t -
          laxVk p q H G F (n - k) lam t * matrixU lam (r t) (p t) (q t))) =
      blockV0 0 (c k • H (n + 1 - k) t) (-(c k • G (n + 1 - k) t)) 0 := fun k hk ↦ by
    rw [laxVk_t_deriv_commutator hrec (n - k) lam t,
      Nat.sub_add_comm (Finset.mem_Icc.mp hk).2, blockV0_smul]
    simp [smul_neg]
  rw [Finset.sum_congr rfl hterm, sum_blockV0, Finset.sum_const_zero, Finset.sum_const_zero,
    commutator_matrixU_matrixJn, blockV0_add, blockV0_add]
  simp only [add_zero]; congr 1; ext i; simp [Finset.sum_apply, Finset.sum_neg_distrib]; ring

/-- Equivalence between the polynomial monodromy Lax equation `i M_t + [U, M] = 0` for all
`(\lambda, t)` and the `n`-th stationary Novikov equations (`n ≥ 1`). -/
theorem monodromy_lax_iff_isStationaryEquation {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F) {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ) :
    (∀ lam t,
      Complex.I • deriv (fun τ ↦ monodromyMatrix p q H G F n c lam τ) t +
        (matrixU lam (r t) (p t) (q t) * monodromyMatrix p q H G F n c lam t -
          monodromyMatrix p q H G F n c lam t * matrixU lam (r t) (p t) (q t)) = 0) ↔
      IsStationaryEquation p q H G n c := by
  rw [isStationaryEquation_def]
  refine ⟨fun h t ↦ ?_, fun hstat lam t ↦ ?_⟩
  · have h0 := h 0 t; rw [monodromy_lax_eq hrec hn c 0 t, blockV0_eq_zero_iff] at h0
    exact ⟨h0.2.1, neg_eq_zero.mp h0.2.2.1⟩
  · obtain ⟨hH, hG⟩ := hstat t
    rw [monodromy_lax_eq hrec hn c lam t, hH, hG, neg_zero]
    exact (blockV0_eq_zero_iff 0 0 0 0).mpr ⟨rfl, rfl, rfl, rfl⟩

end Papers.arxiv_2211_12895
