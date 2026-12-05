module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Rat.Interval
public import Papers.arxiv_2207_08632.BluesIntervalCert
public import Papers.arxiv_2207_08632.ResidualOptimization

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# BLUES Mann and Ishikawa Optimization ($n = 1, 2, 3$, $T = 1, a = 2$)

Formalizes the optimal Mann ($n = 1, 2, 3$) and optimal Ishikawa ($n = 1, 2, 3$) convergence-control
parameter optimization for BLUES at $T = 1, a = 2$ from Section 4.2 of Jonas Berx, *Convergence
acceleration for the BLUES
function method* (`arXiv:2207.08632`), using the fixed-point `ScaledInterval` certificates from
`BluesIntervalCert`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08632

open Filter Topology

/-! ### 1. BLUES Mann Optimization ($n = 1, 2, 3$) -/

/-- Optimal Mann polynomial sequence for BLUES at $a = 2, T = 1$. -/
@[expose] def bluesMannOptPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
    let Q := bluesMannOptPoly n; let D := bluesPolyStep Q - Q;
    let α := -bluesResInner Q D / bluesResInner D D; (1 - α) • Q + α • bluesPolyStep Q

/-- Recursive sequence of optimal Mann convergence-control parameters for BLUES at $T = 1$,
$a = 2$. -/
@[expose] def bluesMannOptParam (n : ℕ) : ℝ :=
  let Q := bluesMannOptPoly n; let D := bluesPolyStep Q - Q; -bluesResInner Q D / bluesResInner D D

/-- Function-level defining formula for `bluesMannOptParam`. -/
theorem bluesMannOptParam_def : bluesMannOptParam = fun n ↦
    let Q := bluesMannOptPoly n; let D := bluesPolyStep Q - Q;
    -bluesResInner Q D / bluesResInner D D := rfl

/-- Pointwise evaluation formula for `bluesMannOptParam`. -/
@[simp, grind =] theorem bluesMannOptParam_apply (n : ℕ) : bluesMannOptParam n =
    -bluesResInner (bluesMannOptPoly n) (bluesPolyStep (bluesMannOptPoly n) -
      bluesMannOptPoly n) /
      bluesResInner (bluesPolyStep (bluesMannOptPoly n) - bluesMannOptPoly n)
        (bluesPolyStep (bluesMannOptPoly n) - bluesMannOptPoly n) := rfl

/-- Optimal first-step Mann parameter $\alpha_1 \approx 1.2118$. -/
@[expose] def bluesMannOptAlpha1 : ℝ := bluesMannOptParam 0
/-- Optimal second-step Mann parameter $\alpha_2 \approx 1.1993$. -/
@[expose] def bluesMannOptAlpha2 : ℝ := bluesMannOptParam 1
/-- Optimal third-step Mann parameter $\alpha_3 \approx 1.0524$. -/
@[expose] def bluesMannOptAlpha3 : ℝ := bluesMannOptParam 2
/-- Defining equality for `bluesMannOptAlpha1`. -/
theorem bluesMannOptAlpha1_def : bluesMannOptAlpha1 = bluesMannOptParam 0 := rfl
/-- Defining equality for `bluesMannOptAlpha2`. -/
theorem bluesMannOptAlpha2_def : bluesMannOptAlpha2 = bluesMannOptParam 1 := rfl
/-- Defining equality for `bluesMannOptAlpha3`. -/
theorem bluesMannOptAlpha3_def : bluesMannOptAlpha3 = bluesMannOptParam 2 := rfl

/-- Agreement of `bluesMannPoly bluesMannOptParam n` with `bluesMannOptPoly n`. -/
theorem bluesMannPoly_optParam_eq (n : ℕ) :
    bluesMannPoly bluesMannOptParam n = bluesMannOptPoly n := by
  induction n with | zero => rfl | succ k ih => rw [bluesMannPoly_succ, ih]; rfl

/-- First BLUES Picard polynomial step `bluesPolyStep 1 = 1 + X`. -/
theorem bluesPolyStep_one_eq : bluesPolyStep 1 = 1 + Polynomial.X := by
  ext i; rcases i with _ | _ | n <;>
    simp only [bluesPolyStep_coeff_zero, bluesPolyStep_coeff_succ, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_X] <;> norm_num

/-- Closed-form expression $\alpha_1 = (6 + 2\mathrm{e}^{-4}) / (5 - \mathrm{e}^{-4})$. -/
theorem bluesMannOptAlpha1_eq :
    bluesMannOptAlpha1 = (6 + 2 * Real.exp (-4)) / (5 - Real.exp (-4)) := by
  have hD : bluesPolyStep (1 : Polynomial ℝ) - 1 = Polynomial.X := by
    rw [bluesPolyStep_one_eq]; abel
  have h1 : bluesResPoly (1 : Polynomial ℝ) = -1 := by simp [bluesResPoly_apply]
  have hX : bluesResPoly (Polynomial.X : Polynomial ℝ) = 1 - Polynomial.X := by
    simp [bluesResPoly_apply]
  have hQD : bluesResInner (1 : Polynomial ℝ) Polynomial.X = -(3 + Real.exp (-4)) / 16 := by
    rw [bluesResInner_eq_sum_of_natDegree_le (d₁ := 0) (d₂ := 1) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.sub_zero,
      h1, hX, Polynomial.coeff_neg, Polynomial.coeff_one, Polynomial.coeff_sub, Polynomial.coeff_X,
      expNegFourMoment_zero, expNegFourMoment_succ]
    norm_num; ring
  have hDD : bluesResInner (Polynomial.X : Polynomial ℝ) Polynomial.X =
      (5 - Real.exp (-4)) / 32 := by
    rw [bluesResInner_eq_sum_of_natDegree_le (d₁ := 1) (d₂ := 1) (by simp) (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.sub_zero,
      hX, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X, expNegFourMoment_zero,
      expNegFourMoment_succ]
    norm_num; ring
  rw [bluesMannOptAlpha1_def, bluesMannOptParam_apply]
  change -bluesResInner 1 (bluesPolyStep 1 - 1) /
      bluesResInner (bluesPolyStep 1 - 1) (bluesPolyStep 1 - 1) = _
  rw [hD, hQD, hDD]
  have h5 : 5 - Real.exp (-4) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-4 : ℝ) < 0)]
  field_simp [h5]; ring

private lemma mann_step_cert {n : ℕ} {QI QNext : List ScaledInterval}
    {g : ScaledInterval × ScaledInterval}
    (hLen : QI.length + 1 + (QI.length + 1) ≤ 15) (hQ : decPolyMem (bluesMannOptPoly n) QI)
    (hgEq : decMannGram QI = g) (hDen : 0 < g.2.lo)
    (hUpd : decMannUpdate QI g = QNext) :
    decPolyMem (bluesMannOptPoly (n + 1)) QNext ∧
      (g.1.divPos decScale g.2).mem decScale (bluesMannOptParam n) ∧
      0 < bluesResInner (bluesPolyStep (bluesMannOptPoly n) - bluesMannOptPoly n)
        (bluesPolyStep (bluesMannOptPoly n) - bluesMannOptPoly n) := by
  have hD := decPolyMem_sub (decPolyMem_bStep hQ) hQ
  have hDlen : (decPolySub (decBStep QI) QI).length = QI.length + 1 := by
    rw [decPolySub_len, decBStep_len]; omega
  have h1e : g.1 = (decBInner QI (decPolySub (decBStep QI) QI)).neg := by
    rw [← hgEq, decMannGram_def]
  have h2e : g.2 = decBInner (decPolySub (decBStep QI) QI) (decPolySub (decBStep QI) QI) := by
    rw [← hgEq, decMannGram_def]
  have hg1 : g.1.mem decScale (-bluesResInner (bluesMannOptPoly n)
      (bluesPolyStep (bluesMannOptPoly n) - bluesMannOptPoly n)) :=
    h1e ▸ ScaledInterval.mem_neg (decBInner_mem (by omega) hQ hD)
  have hg2 : g.2.mem decScale (bluesResInner (bluesPolyStep (bluesMannOptPoly n) -
      bluesMannOptPoly n) (bluesPolyStep (bluesMannOptPoly n) - bluesMannOptPoly n)) :=
    h2e ▸ decBInner_mem (by rw [hDlen]; omega) hD hD
  have ha : (g.1.divPos decScale g.2).mem decScale (bluesMannOptParam n) := by
    simpa [bluesMannOptParam_apply, neg_div] using scaled_mem_divPos hDen hg1 hg2
  refine ⟨?_, ha, scaled_pos hDen hg2⟩
  rw [← hUpd, bluesMannOptPoly, decMannUpdate_def]
  have hEq : (1 - bluesMannOptParam n) • bluesMannOptPoly n +
      bluesMannOptParam n • bluesPolyStep (bluesMannOptPoly n) = bluesMannOptPoly n +
        bluesMannOptParam n • (bluesPolyStep (bluesMannOptPoly n) - bluesMannOptPoly n) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  change decPolyMem ((1 - bluesMannOptParam n) • bluesMannOptPoly n +
    bluesMannOptParam n • bluesPolyStep (bluesMannOptPoly n))
    (decPolyAdd QI (decPolySmul (g.1.divPos decScale g.2) (decPolySub (decBStep QI) QI)))
  rw [hEq]; exact decPolyMem_add hQ (decPolyMem_smul ha hD)

/-- Certified enclosure chain for optimal BLUES Mann polynomials and parameters ($n = 1, 2, 3$). -/
theorem mann_cert_chain :
    decPolyMem (bluesMannOptPoly 3) mannQ3Cert ∧
    (mannGram1Cert.1.divPos decScale mannGram1Cert.2).mem decScale (bluesMannOptParam 0) ∧
    (mannGram2Cert.1.divPos decScale mannGram2Cert.2).mem decScale (bluesMannOptParam 1) ∧
    (mannGram3Cert.1.divPos decScale mannGram3Cert.2).mem decScale (bluesMannOptParam 2) ∧
    0 < bluesResInner (bluesPolyStep (bluesMannOptPoly 0) - bluesMannOptPoly 0)
      (bluesPolyStep (bluesMannOptPoly 0) - bluesMannOptPoly 0) ∧
    0 < bluesResInner (bluesPolyStep (bluesMannOptPoly 1) - bluesMannOptPoly 1)
      (bluesPolyStep (bluesMannOptPoly 1) - bluesMannOptPoly 1) ∧
    0 < bluesResInner (bluesPolyStep (bluesMannOptPoly 2) - bluesMannOptPoly 2)
      (bluesPolyStep (bluesMannOptPoly 2) - bluesMannOptPoly 2) := by
  have ⟨g1, q1, g2, q2, g3, q3⟩ := mann_certs_ok
  have s1 := mann_step_cert (n := 0) (by decide) decPolyMem_one g1 mannGram1_den q1
  have s2 := mann_step_cert (n := 1) (by decide) s1.1 g2 mannGram2_den q2
  have s3 := mann_step_cert (n := 2) (by decide) s2.1 g3 mannGram3_den q3
  exact ⟨s3.1, s1.2.1, s2.2.1, s3.2.1, s1.2.2, s2.2.2, s3.2.2⟩

/-- Reported numerical approximations (`\eqref{eq:ramos_BLUES_mann_alphas}`) for BLUES Mann
parameters $\alpha_1 \approx 1.2118$, $\alpha_2 \approx 1.1993$, $\alpha_3 \approx 1.0524$. -/
theorem bluesMannOptAlpha_approx :
    |bluesMannOptAlpha1 - 1.2118| < 5e-5 ∧
      |bluesMannOptAlpha2 - 1.1993| < 5e-5 ∧ |bluesMannOptAlpha3 - 1.0524| < 5e-5 :=
  have hc := mann_cert_chain
  ⟨dec_approx_tol (121175 * 10 ^ 25) (121185 * 10 ^ 25) hc.2.1
     (by norm_num) (by norm_num) (by decide) (by decide),
   dec_approx_tol (119925 * 10 ^ 25) (119935 * 10 ^ 25) hc.2.2.1
     (by norm_num) (by norm_num) (by decide) (by decide),
   dec_approx_tol (105235 * 10 ^ 25) (105245 * 10 ^ 25) hc.2.2.2.1
     (by norm_num) (by norm_num) (by decide) (by decide)⟩

/-- Monotonicity and lower bound $1 < \alpha_3 < \alpha_2 < \alpha_1$ for the optimal Mann BLUES
parameters at $T = 1, a = 2$ (witnessing the approach toward Picard iteration $\alpha = 1$). -/
theorem bluesMannOpt_alpha_gt_one :
    1 < bluesMannOptAlpha3 ∧
      bluesMannOptAlpha3 < bluesMannOptAlpha2 ∧ bluesMannOptAlpha2 < bluesMannOptAlpha1 := by
  have hc := bluesMannOptAlpha_approx
  have h1 := abs_lt.mp hc.1
  have h2 := abs_lt.mp hc.2.1
  have h3 := abs_lt.mp hc.2.2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma bluesMann_step_min_core (k : ℕ)
    (hD : 0 < bluesResInner (bluesPolyStep (bluesMannOptPoly k) - bluesMannOptPoly k)
      (bluesPolyStep (bluesMannOptPoly k) - bluesMannOptPoly k))
    {αs₁ αs₂ : ℕ → ℝ} (hpre₁ : ∀ j, j < k → αs₁ j = bluesMannOptParam j)
    (hpre₂ : ∀ j, j < k → αs₂ j = bluesMannOptParam j)
    (hk₁ : αs₁ k = bluesMannOptParam k) (x : ℝ) :
    residualSquareError 2 (bluesMannSeq 2 αs₁ (k + 1)) x 1 ≤
      residualSquareError 2 (bluesMannSeq 2 αs₂ (k + 1)) x 1 := by
  have hagree : ∀ f, (∀ j, j < k → f j = bluesMannOptParam j) →
      bluesMannPoly f k = bluesMannOptPoly k := fun f hf ↦ by
    have heq : ∀ m, m ≤ k → bluesMannPoly f m = bluesMannOptPoly m := fun m hm ↦ by
      induction m with | zero => rfl | succ m ih =>
        rw [bluesMannPoly_succ, ih (Nat.le_of_succ_le hm), hf m (Nat.lt_of_succ_le hm)]; rfl
    exact heq k le_rfl
  rw [residualSquareError_bluesMannSeq_one, residualSquareError_bluesMannSeq_one]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [bluesMannPoly_succ, bluesMannPoly_succ, hagree αs₁ hpre₁, hagree αs₂ hpre₂, hk₁]
  have hform : ∀ c : ℝ, (1 - c) • bluesMannOptPoly k + c • bluesPolyStep (bluesMannOptPoly k) =
      bluesMannOptPoly k + c • (bluesPolyStep (bluesMannOptPoly k) - bluesMannOptPoly k) :=
    fun c ↦ by rw [sub_smul, one_smul, smul_sub]; abel
  rw [hform (bluesMannOptParam k), hform (αs₂ k)]
  exact bluesResInner_mann_step_min _ _ hD rfl (αs₂ k)

/-- Global optimality of $\alpha_1$ (`bluesMannOptAlpha1`) for step 1 of BLUES Mann at
$T = 1, a = 2$. -/
theorem bluesMann_step1_global_min (x α : ℝ) :
    residualSquareError 2 (bluesMannSeq 2 (fun _ ↦ bluesMannOptAlpha1) 1) x 1 ≤
      residualSquareError 2 (bluesMannSeq 2 (fun _ ↦ α) 1) x 1 :=
  bluesMann_step_min_core 0 mann_cert_chain.2.2.2.2.1
    (fun _ h ↦ (by omega : False).elim) (fun _ h ↦ (by omega : False).elim) rfl x

/-- Global optimality of $\alpha_2$ (`bluesMannOptAlpha2`) for step 2 of BLUES Mann at
$T = 1, a = 2$. -/
theorem bluesMann_step2_global_min (x α : ℝ) :
    residualSquareError 2
        (bluesMannSeq 2 (fun n ↦ if n = 0 then bluesMannOptAlpha1 else bluesMannOptAlpha2) 2)
        x 1 ≤
      residualSquareError 2
        (bluesMannSeq 2 (fun n ↦ if n = 0 then bluesMannOptAlpha1 else α) 2) x 1 :=
  bluesMann_step_min_core 1 mann_cert_chain.2.2.2.2.2.1
    (fun j hj ↦ by obtain rfl : j = 0 := (by omega); rfl)
    (fun j hj ↦ by obtain rfl : j = 0 := (by omega); rfl) rfl x

/-- Global optimality of $\alpha_3$ (`bluesMannOptAlpha3`) for step 3 of BLUES Mann at
$T = 1, a = 2$. -/
theorem bluesMann_step3_global_min (x α : ℝ) :
    residualSquareError 2 (bluesMannSeq 2 bluesMannOptParam 3) x 1 ≤
      residualSquareError 2 (bluesMannSeq 2 (fun n ↦ if n < 2 then bluesMannOptParam n else α) 3)
        x 1 :=
  bluesMann_step_min_core 2 mann_cert_chain.2.2.2.2.2.2
    (fun _ _ ↦ rfl) (fun j hj ↦ by simp [hj]) rfl x

/-! ### 2. BLUES Ishikawa Optimization ($n = 1, 2, 3$) -/

/-- One-step optimal Ishikawa update `(Q', α*, β*)` on $\mathbb{R}[X]$ for BLUES at
$a = 2, T = 1$. -/
@[expose] def bluesIshikawaOptStep (Q : Polynomial ℝ) : Polynomial ℝ × ℝ × ℝ :=
  let TQ := bluesPolyStep Q; let TTQ := bluesPolyStep TQ;
  let D₁ := TQ - Q; let D₂ := TTQ - TQ;
  let a₁₁ := bluesResInner D₁ D₁; let a₁₂ := bluesResInner D₁ D₂; let a₂₂ := bluesResInner D₂ D₂;
  let b₁ := -bluesResInner Q D₁; let b₂ := -bluesResInner Q D₂;
  let det := a₁₁ * a₂₂ - a₁₂ ^ 2; let numA := b₁ * a₂₂ - b₂ * a₁₂;
  let numAB := a₁₁ * b₂ - a₁₂ * b₁; let α := numA / det; let β := numAB / numA;
  (Q + α • D₁ + (numAB / det) • D₂, α, β)

/-- Recursive state `(Q_n, α_{n-1}, β_{n-1})` for optimal BLUES Ishikawa iteration at
$a = 2, T = 1$. -/
@[expose] def bluesIshikawaOptState : ℕ → Polynomial ℝ × ℝ × ℝ
  | 0 => bluesIshikawaOptStep 1
  | n + 1 => bluesIshikawaOptStep (bluesIshikawaOptState n).1

/-- Optimal Ishikawa outer parameter sequence $(\alpha_n)$ for BLUES at $T = 1, a = 2$. -/
@[expose] def bluesIshikawaOptAlphaParam (n : ℕ) : ℝ := (bluesIshikawaOptState n).2.1
/-- Optimal Ishikawa inner parameter sequence $(\beta_n)$ for BLUES at $T = 1, a = 2$. -/
@[expose] def bluesIshikawaOptBetaParam (n : ℕ) : ℝ := (bluesIshikawaOptState n).2.2
/-- Function-level defining formula for `bluesIshikawaOptAlphaParam`. -/
theorem bluesIshikawaOptAlphaParam_def :
    bluesIshikawaOptAlphaParam = fun n ↦ (bluesIshikawaOptState n).2.1 := rfl
/-- Pointwise evaluation formula for `bluesIshikawaOptAlphaParam`. -/
@[simp, grind =] theorem bluesIshikawaOptAlphaParam_apply (n : ℕ) :
    bluesIshikawaOptAlphaParam n = (bluesIshikawaOptState n).2.1 := rfl
/-- Function-level defining formula for `bluesIshikawaOptBetaParam`. -/
theorem bluesIshikawaOptBetaParam_def :
    bluesIshikawaOptBetaParam = fun n ↦ (bluesIshikawaOptState n).2.2 := rfl
/-- Pointwise evaluation formula for `bluesIshikawaOptBetaParam`. -/
@[simp, grind =] theorem bluesIshikawaOptBetaParam_apply (n : ℕ) :
    bluesIshikawaOptBetaParam n = (bluesIshikawaOptState n).2.2 := rfl

/-- Optimal first-step Ishikawa outer parameter $\alpha_1 \approx 0.95312$. -/
@[expose] def bluesIshikawaOptAlpha1 : ℝ := bluesIshikawaOptAlphaParam 0
/-- Optimal first-step Ishikawa inner parameter $\beta_1 \approx 1.52507$. -/
@[expose] def bluesIshikawaOptBeta1 : ℝ := bluesIshikawaOptBetaParam 0
/-- Optimal second-step Ishikawa outer parameter $\alpha_2 \approx 0.98052$. -/
@[expose] def bluesIshikawaOptAlpha2 : ℝ := bluesIshikawaOptAlphaParam 1
/-- Optimal second-step Ishikawa inner parameter $\beta_2 \approx 1.14221$. -/
@[expose] def bluesIshikawaOptBeta2 : ℝ := bluesIshikawaOptBetaParam 1
/-- Optimal third-step Ishikawa outer parameter $\alpha_3 \approx 0.99276$. -/
@[expose] def bluesIshikawaOptAlpha3 : ℝ := bluesIshikawaOptAlphaParam 2
/-- Optimal third-step Ishikawa inner parameter $\beta_3 \approx 1.16009$. -/
@[expose] def bluesIshikawaOptBeta3 : ℝ := bluesIshikawaOptBetaParam 2

/-- Positivity of the first diagonal entry and $2 \times 2$ Gram determinant for the BLUES
Ishikawa step at polynomial `Q`. -/
@[expose] def ishPos (Q : Polynomial ℝ) : Prop :=
  let TQ := bluesPolyStep Q; let D₁ := TQ - Q; let D₂ := bluesPolyStep TQ - TQ
  0 < bluesResInner D₁ D₁ ∧
    0 < bluesResInner D₁ D₁ * bluesResInner D₂ D₂ - (bluesResInner D₁ D₂) ^ 2

/-- Defining formula for `ishPos`. -/
theorem ishPos_def (Q : Polynomial ℝ) :
    ishPos Q ↔
      let TQ := bluesPolyStep Q; let D₁ := TQ - Q; let D₂ := bluesPolyStep TQ - TQ
      0 < bluesResInner D₁ D₁ ∧
        0 < bluesResInner D₁ D₁ * bluesResInner D₂ D₂ - (bluesResInner D₁ D₂) ^ 2 := Iff.rfl

private lemma ish_step_gram {Q : Polynomial ℝ} {QI : List ScaledInterval} {g : IshGram}
    (hLen : QI.length + 2 + (QI.length + 2) ≤ 15) (hQ : decPolyMem Q QI)
    (hgEq : decIshGram QI = g) :
    let TQ := bluesPolyStep Q; let TTQ := bluesPolyStep TQ; let D₁ := TQ - Q; let D₂ := TTQ - TQ
    g.a11.mem decScale (bluesResInner D₁ D₁) ∧
    g.a12.mem decScale (bluesResInner D₁ D₂) ∧
    g.a22.mem decScale (bluesResInner D₂ D₂) ∧
    g.b1.mem decScale (-bluesResInner Q D₁) ∧
    g.b2.mem decScale (-bluesResInner Q D₂) := by
  subst hgEq
  set TQ := bluesPolyStep Q; set TTQ := bluesPolyStep TQ; set D₁ := TQ - Q; set D₂ := TTQ - TQ
  have hTQ := decPolyMem_bStep hQ; have hTTQ := decPolyMem_bStep hTQ
  have hD₁ := decPolyMem_sub hTQ hQ; have hD₂ := decPolyMem_sub hTTQ hTQ
  have hD₁l : (decPolySub (decBStep QI) QI).length = QI.length + 1 := by
    rw [decPolySub_len, decBStep_len]; omega
  have hD₂l : (decPolySub (decBStep (decBStep QI)) (decBStep QI)).length = QI.length + 2 := by
    rw [decPolySub_len, decBStep_len, decBStep_len]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [decIshGram_def]; dsimp only; exact decBInner_mem (by rw [hD₁l]; omega) hD₁ hD₁
  · rw [decIshGram_def]; dsimp only; exact decBInner_mem (by rw [hD₁l, hD₂l]; omega) hD₁ hD₂
  · rw [decIshGram_def]; dsimp only; exact decBInner_mem (by rw [hD₂l]; omega) hD₂ hD₂
  · rw [decIshGram_def]; dsimp only
    exact ScaledInterval.mem_neg (decBInner_mem (by rw [hD₁l]; omega) hQ hD₁)
  · rw [decIshGram_def]; dsimp only
    exact ScaledInterval.mem_neg (decBInner_mem (by rw [hD₂l]; omega) hQ hD₂)

private lemma ish_step_lemma {Q : Polynomial ℝ} {QI QNext : List ScaledInterval} {g : IshGram}
    (hLen : QI.length + 2 + (QI.length + 2) ≤ 15) (hQ : decPolyMem Q QI)
    (hgEq : decIshGram QI = g) (ha11Pos : 0 < g.a11.lo) (hdetPos : 0 < g.det.lo)
    (hnumAPos : 0 < g.numA.lo) (hUpd : decIshUpdate QI g = QNext) :
    let st := bluesIshikawaOptStep Q
    decPolyMem st.1 QNext ∧
      (g.numA.divPos decScale g.det).mem decScale st.2.1 ∧
      (g.numAB.divPos decScale g.numA).mem decScale st.2.2 ∧ ishPos Q := by
  obtain ⟨ha11, ha12, ha22, hb1, hb2⟩ := ish_step_gram hLen hQ hgEq
  set TQ := bluesPolyStep Q; set TTQ := bluesPolyStep TQ; set D₁ := TQ - Q; set D₂ := TTQ - TQ
  have hD₁ := decPolyMem_sub (decPolyMem_bStep hQ) hQ
  have hD₂ := decPolyMem_sub (decPolyMem_bStep (decPolyMem_bStep hQ)) (decPolyMem_bStep hQ)
  have hdet : g.det.mem decScale
      (bluesResInner D₁ D₁ * bluesResInner D₂ D₂ - (bluesResInner D₁ D₂) ^ 2) := by
    rw [sq]
    exact ScaledInterval.mem_sub (ScaledInterval.mem_mul decScale_pos ha11 ha22)
      (ScaledInterval.mem_mul decScale_pos ha12 ha12)
  have hnumA : g.numA.mem decScale
      (-bluesResInner Q D₁ * bluesResInner D₂ D₂ - -bluesResInner Q D₂ * bluesResInner D₁ D₂) :=
    ScaledInterval.mem_sub (ScaledInterval.mem_mul decScale_pos hb1 ha22)
      (ScaledInterval.mem_mul decScale_pos hb2 ha12)
  have hnumAB : g.numAB.mem decScale
      (bluesResInner D₁ D₁ * -bluesResInner Q D₂ - bluesResInner D₁ D₂ * -bluesResInner Q D₁) :=
    ScaledInterval.mem_sub (ScaledInterval.mem_mul decScale_pos ha11 hb2)
      (ScaledInterval.mem_mul decScale_pos ha12 hb1)
  have hα : (g.numA.divPos decScale g.det).mem decScale (bluesIshikawaOptStep Q).2.1 :=
    scaled_mem_divPos hdetPos hnumA hdet
  have hβ : (g.numAB.divPos decScale g.numA).mem decScale (bluesIshikawaOptStep Q).2.2 :=
    scaled_mem_divPos hnumAPos hnumAB hnumA
  have hQ' : decPolyMem (bluesIshikawaOptStep Q).1 QNext := by
    rw [← hUpd, decIshUpdate_def]
    exact decPolyMem_add (decPolyMem_add hQ (decPolyMem_smul hα hD₁))
      (decPolyMem_smul (scaled_mem_divPos hdetPos hnumAB hdet) hD₂)
  exact ⟨hQ', hα, hβ, scaled_pos ha11Pos ha11, scaled_pos hdetPos hdet⟩

/-- Certified enclosure chain for optimal BLUES Ishikawa polynomials and parameters
($n = 1, 2, 3$). -/
theorem ish_cert_chain :
    decPolyMem (bluesIshikawaOptState 2).1 ishQ3Cert ∧
    (ishGram1Cert.numA.divPos decScale ishGram1Cert.det).mem decScale
      (bluesIshikawaOptAlphaParam 0) ∧
    (ishGram1Cert.numAB.divPos decScale ishGram1Cert.numA).mem decScale
      (bluesIshikawaOptBetaParam 0) ∧
    (ishGram2Cert.numA.divPos decScale ishGram2Cert.det).mem decScale
      (bluesIshikawaOptAlphaParam 1) ∧
    (ishGram2Cert.numAB.divPos decScale ishGram2Cert.numA).mem decScale
      (bluesIshikawaOptBetaParam 1) ∧
    (ishGram3Cert.numA.divPos decScale ishGram3Cert.det).mem decScale
      (bluesIshikawaOptAlphaParam 2) ∧
    (ishGram3Cert.numAB.divPos decScale ishGram3Cert.numA).mem decScale
      (bluesIshikawaOptBetaParam 2) ∧
    ishPos 1 ∧ ishPos (bluesIshikawaOptState 0).1 ∧ ishPos (bluesIshikawaOptState 1).1 := by
  have ⟨g1, a1, q1, g2, a2, q2, g3, a3, q3⟩ := ish_certs_ok
  have s1 := ish_step_lemma (by decide) decPolyMem_one g1 a1 ishGram1_det ishGram1_numA q1
  have s2 := ish_step_lemma (by decide) s1.1 g2 a2 ishGram2_det ishGram2_numA q2
  have s3 := ish_step_lemma (by decide) s2.1 g3 a3 ishGram3_det ishGram3_numA q3
  exact ⟨s3.1, s1.2.1, s1.2.2.1, s2.2.1, s2.2.2.1, s3.2.1, s3.2.2.1, s1.2.2.2, s2.2.2.2, s3.2.2.2⟩

/-- Reported numerical approximations (`\eqref{eq:ramos_BLUES_ishikawa_alphas_betas}`) for BLUES
Ishikawa parameters $\alpha_{1,2,3}$ and $\beta_{1,2,3}$. -/
theorem bluesIshikawaOpt_approx :
    |bluesIshikawaOptAlpha1 - 0.95312| < 1e-5 ∧ |bluesIshikawaOptBeta1 - 1.52507| < 1e-5 ∧
      |bluesIshikawaOptAlpha2 - 0.98052| < 1e-5 ∧ |bluesIshikawaOptBeta2 - 1.14221| < 1e-5 ∧
      |bluesIshikawaOptAlpha3 - 0.99276| < 1e-5 ∧ |bluesIshikawaOptBeta3 - 1.16009| < 1e-5 ∧
      |bluesIshikawaOptBeta3 - 1.1600| < 1e-4 :=
  have hc := ish_cert_chain
  ⟨dec_approx_tol (95311 * 10 ^ 25) (95313 * 10 ^ 25) hc.2.1
     (by norm_num) (by norm_num) (by decide) (by decide),
   dec_approx_tol (152506 * 10 ^ 25) (152508 * 10 ^ 25) hc.2.2.1
     (by norm_num) (by norm_num) (by decide) (by decide),
   dec_approx_tol (98051 * 10 ^ 25) (98053 * 10 ^ 25) hc.2.2.2.1
     (by norm_num) (by norm_num) (by decide) (by decide),
   dec_approx_tol (114220 * 10 ^ 25) (114222 * 10 ^ 25) hc.2.2.2.2.1
     (by norm_num) (by norm_num) (by decide) (by decide),
   dec_approx_tol (99275 * 10 ^ 25) (99277 * 10 ^ 25) hc.2.2.2.2.2.1
     (by norm_num) (by norm_num) (by decide) (by decide),
   dec_approx_tol (116008 * 10 ^ 25) (116010 * 10 ^ 25) hc.2.2.2.2.2.2.1
     (by norm_num) (by norm_num) (by decide) (by decide),
   dec_approx_tol (11599 * 10 ^ 26) (11601 * 10 ^ 26) hc.2.2.2.2.2.2.1
     (by norm_num) (by norm_num) (by decide) (by decide)⟩

/-- Monotonicity and upper bound $\alpha_1 < \alpha_2 < \alpha_3 < 1$ for the optimal Ishikawa BLUES
outer parameters at $T = 1, a = 2$. -/
theorem bluesIshikawaOpt_alpha_lt_one :
    bluesIshikawaOptAlpha1 < bluesIshikawaOptAlpha2 ∧
      bluesIshikawaOptAlpha2 < bluesIshikawaOptAlpha3 ∧ bluesIshikawaOptAlpha3 < 1 := by
  have hc := bluesIshikawaOpt_approx
  have h1 := abs_lt.mp hc.1
  have h2 := abs_lt.mp hc.2.2.1
  have h3 := abs_lt.mp hc.2.2.2.2.1
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Truncation gap between exact optimal $\beta_3 \approx 1.160094$ and the reported 4-decimal
approximation $1.1600$ (`\eqref{eq:ramos_BLUES_ishikawa_alphas_betas}`):
$5 \times 10^{-5} < |\beta_3 - 1.1600| < 10^{-4}$. -/
theorem bluesIshikawaOpt_beta3_reported_gap :
    5e-5 < |bluesIshikawaOptBeta3 - 1.1600| ∧ |bluesIshikawaOptBeta3 - 1.1600| < 1e-4 := by
  have hb := abs_lt.mp bluesIshikawaOpt_approx.2.2.2.2.2.1
  have hpos : 0 < bluesIshikawaOptBeta3 - 1.1600 := by linarith
  rw [abs_of_pos hpos]
  exact ⟨by linarith, by linarith⟩

private lemma bluesIshikawaOptStep_prod_eq (Q : Polynomial ℝ)
    (hα : (bluesIshikawaOptStep Q).2.1 ≠ 0) :
    let TQ := bluesPolyStep Q; let D₁ := TQ - Q; let D₂ := bluesPolyStep TQ - TQ
    (bluesIshikawaOptStep Q).2.1 * (bluesIshikawaOptStep Q).2.2 =
      (bluesResInner D₁ D₁ * (-bluesResInner Q D₂) -
        bluesResInner D₁ D₂ * (-bluesResInner Q D₁)) /
        (bluesResInner D₁ D₁ * bluesResInner D₂ D₂ - (bluesResInner D₁ D₂) ^ 2) := by
  dsimp only [bluesIshikawaOptStep] at hα ⊢
  have hnum : (-bluesResInner Q (bluesPolyStep Q - Q) *
        bluesResInner (bluesPolyStep (bluesPolyStep Q) - bluesPolyStep Q)
          (bluesPolyStep (bluesPolyStep Q) - bluesPolyStep Q) -
      -bluesResInner Q (bluesPolyStep (bluesPolyStep Q) - bluesPolyStep Q) *
        bluesResInner (bluesPolyStep Q - Q)
          (bluesPolyStep (bluesPolyStep Q) - bluesPolyStep Q)) ≠ 0 := by
    intro hz; rw [hz, zero_div] at hα; exact hα rfl
  rw [mul_comm, div_mul_div_cancel₀ hnum]

/-- Agreement of `bluesIshikawaPoly` at optimal parameters with `(bluesIshikawaOptState k).1`. -/
theorem bluesIshikawaOptPoly_step_eq (k : ℕ)
    (hα : ∀ j, j ≤ k → bluesIshikawaOptAlphaParam j ≠ 0) :
    bluesIshikawaPoly bluesIshikawaOptAlphaParam bluesIshikawaOptBetaParam (k + 1) =
      (bluesIshikawaOptState k).1 := by
  induction k with
  | zero =>
    rw [bluesIshikawaPoly_succ, bluesIshikawaPoly_zero, bluesIshikawaOptState]
    have hprod := bluesIshikawaOptStep_prod_eq 1 (hα 0 le_rfl)
    simp only [bluesIshikawaOptAlphaParam_apply, bluesIshikawaOptBetaParam_apply,
      bluesIshikawaOptState] at hprod ⊢; rw [hprod]; rfl
  | succ k ih =>
    rw [bluesIshikawaPoly_succ, ih (fun j hj ↦ hα j (Nat.le_succ_of_le hj)), bluesIshikawaOptState]
    have hprod := bluesIshikawaOptStep_prod_eq (bluesIshikawaOptState k).1 (hα (k + 1) le_rfl)
    simp only [bluesIshikawaOptAlphaParam_apply, bluesIshikawaOptBetaParam_apply,
      bluesIshikawaOptState] at hprod ⊢; rw [hprod]; rfl

/-- Non-vanishing of the first three optimal Ishikawa BLUES outer parameters $\alpha_1, \alpha_2,
\alpha_3$. -/
theorem bluesIshikawa_opt_nz : ∀ j, j ≤ 2 → bluesIshikawaOptAlphaParam j ≠ 0 := by
  have hc := ish_cert_chain; intro j hj
  rcases Nat.le_succ_iff.mp hj with hj1 | rfl
  · rcases Nat.le_succ_iff.mp hj1 with hj0 | rfl
    · obtain rfl : j = 0 := Nat.le_zero.mp hj0
      exact (scaled_pos (by decide) hc.2.1).ne'
    · exact (scaled_pos (by decide) hc.2.2.2.1).ne'
  · exact (scaled_pos (by decide) hc.2.2.2.2.2.1).ne'

private lemma bluesIshikawa_step_min_core (k : ℕ) (hk2 : k ≤ 2) (Q : Polynomial ℝ)
    (hQ : Q = if k = 0 then 1 else (bluesIshikawaOptState (k - 1)).1) (hpos : ishPos Q)
    {αs₁ αs₂ βs₁ βs₂ : ℕ → ℝ}
    (hpre₁ : ∀ j, j < k →
      αs₁ j = bluesIshikawaOptAlphaParam j ∧ βs₁ j = bluesIshikawaOptBetaParam j)
    (hpre₂ : ∀ j, j < k →
      αs₂ j = bluesIshikawaOptAlphaParam j ∧ βs₂ j = bluesIshikawaOptBetaParam j)
    (hk₁ : αs₁ k = bluesIshikawaOptAlphaParam k ∧ βs₁ k = bluesIshikawaOptBetaParam k) (x : ℝ) :
    residualSquareError 2 (bluesIshikawaSeq 2 αs₁ βs₁ (k + 1)) x 1 ≤
      residualSquareError 2 (bluesIshikawaSeq 2 αs₂ βs₂ (k + 1)) x 1 := by
  have hagree : ∀ (f g : ℕ → ℝ)
      (hfg : ∀ j, j < k → f j = bluesIshikawaOptAlphaParam j ∧ g j = bluesIshikawaOptBetaParam j),
      bluesIshikawaPoly f g k = Q := fun f g hfg ↦ by
    rcases k with _ | k'
    · subst hQ; simp [bluesIshikawaPoly_zero]
    · have hcongr : ∀ m, m ≤ k' + 1 → bluesIshikawaPoly f g m =
          bluesIshikawaPoly bluesIshikawaOptAlphaParam bluesIshikawaOptBetaParam m := fun m hm ↦ by
        induction m with | zero => rfl | succ m ihm =>
          rw [bluesIshikawaPoly_succ, bluesIshikawaPoly_succ, ihm (Nat.le_of_succ_le hm),
            (hfg m (Nat.lt_of_succ_le hm)).1, (hfg m (Nat.lt_of_succ_le hm)).2]
      rw [hcongr (k' + 1) le_rfl,
        bluesIshikawaOptPoly_step_eq k' (fun j hj ↦ bluesIshikawa_opt_nz j (by omega)), hQ]; simp
  rw [residualSquareError_bluesIshikawaSeq_one, residualSquareError_bluesIshikawaSeq_one]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [bluesIshikawaPoly_succ, bluesIshikawaPoly_succ, hagree αs₁ βs₁ hpre₁,
    hagree αs₂ βs₂ hpre₂, hk₁.1, hk₁.2]
  set TQ := bluesPolyStep Q; set D₁ := TQ - Q; set D₂ := bluesPolyStep TQ - TQ
  have hα : bluesIshikawaOptAlphaParam k =
      ((-bluesResInner Q D₁) * bluesResInner D₂ D₂ - (-bluesResInner Q D₂) * bluesResInner D₁ D₂) /
        (bluesResInner D₁ D₁ * bluesResInner D₂ D₂ - (bluesResInner D₁ D₂) ^ 2) := by
    rcases k with _ | k'
    · subst hQ; rfl
    · have hQ' : Q = (bluesIshikawaOptState k').1 := by simpa using hQ
      simp [bluesIshikawaOptAlphaParam_apply, bluesIshikawaOptState, bluesIshikawaOptStep, hQ',
        TQ, D₁, D₂]
  have hβ : bluesIshikawaOptAlphaParam k * bluesIshikawaOptBetaParam k =
      (bluesResInner D₁ D₁ * (-bluesResInner Q D₂) - bluesResInner D₁ D₂ * (-bluesResInner Q D₁)) /
        (bluesResInner D₁ D₁ * bluesResInner D₂ D₂ - (bluesResInner D₁ D₂) ^ 2) := by
    rcases k with _ | k'
    · subst hQ; exact bluesIshikawaOptStep_prod_eq 1 (bluesIshikawa_opt_nz 0 (by omega))
    · have hQ' : Q = (bluesIshikawaOptState k').1 := by simpa using hQ
      have hprod := bluesIshikawaOptStep_prod_eq Q (by
        have hnz := bluesIshikawa_opt_nz (k' + 1) hk2
        simpa [bluesIshikawaOptAlphaParam_apply, bluesIshikawaOptState, ← hQ'] using hnz)
      simpa [bluesIshikawaOptAlphaParam_apply, bluesIshikawaOptBetaParam_apply,
        bluesIshikawaOptState, ← hQ', TQ, D₁, D₂] using hprod
  exact bluesResInner_ishikawa_step_min Q D₁ D₂ hpos.1 hpos.2 hα hβ (αs₂ k) (βs₂ k)

/-- Global optimality of $(\alpha_1, \beta_1)$ for step 1 of BLUES Ishikawa at $T = 1, a = 2$. -/
theorem bluesIshikawa_step1_global_min (x α β : ℝ) :
    residualSquareError 2 (bluesIshikawaSeq 2
        (fun _ ↦ bluesIshikawaOptAlpha1) (fun _ ↦ bluesIshikawaOptBeta1) 1) x 1 ≤
      residualSquareError 2 (bluesIshikawaSeq 2 (fun _ ↦ α) (fun _ ↦ β) 1) x 1 :=
  bluesIshikawa_step_min_core 0 (by omega) 1 rfl ish_cert_chain.2.2.2.2.2.2.2.1
    (fun _ h ↦ (by omega : False).elim) (fun _ h ↦ (by omega : False).elim) ⟨rfl, rfl⟩ x

/-- Global optimality of $(\alpha_2, \beta_2)$ for step 2 of BLUES Ishikawa at $T = 1, a = 2$. -/
theorem bluesIshikawa_step2_global_min (x α β : ℝ) :
    residualSquareError 2 (bluesIshikawaSeq 2
        (fun n ↦ if n = 0 then bluesIshikawaOptAlpha1 else bluesIshikawaOptAlpha2)
        (fun n ↦ if n = 0 then bluesIshikawaOptBeta1 else bluesIshikawaOptBeta2) 2) x 1 ≤
      residualSquareError 2 (bluesIshikawaSeq 2
        (fun n ↦ if n = 0 then bluesIshikawaOptAlpha1 else α)
        (fun n ↦ if n = 0 then bluesIshikawaOptBeta1 else β) 2) x 1 :=
  bluesIshikawa_step_min_core 1 (by omega) (bluesIshikawaOptState 0).1 rfl
    ish_cert_chain.2.2.2.2.2.2.2.2.1
    (fun j hj ↦ by obtain rfl : j = 0 := (by omega); exact ⟨rfl, rfl⟩)
    (fun j hj ↦ by obtain rfl : j = 0 := (by omega); exact ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ x

/-- Global optimality of $(\alpha_3, \beta_3)$ for step 3 of BLUES Ishikawa at $T = 1, a = 2$. -/
theorem bluesIshikawa_step3_global_min (x α β : ℝ) :
    residualSquareError 2
        (bluesIshikawaSeq 2 bluesIshikawaOptAlphaParam bluesIshikawaOptBetaParam 3) x 1 ≤
      residualSquareError 2 (bluesIshikawaSeq 2
        (fun n ↦ if n < 2 then bluesIshikawaOptAlphaParam n else α)
        (fun n ↦ if n < 2 then bluesIshikawaOptBetaParam n else β) 3) x 1 :=
  bluesIshikawa_step_min_core 2 (by omega) (bluesIshikawaOptState 1).1 rfl
    ish_cert_chain.2.2.2.2.2.2.2.2.2
    (fun _ _ ↦ ⟨rfl, rfl⟩) (fun j hj ↦ by simp [hj]) ⟨rfl, rfl⟩ x

end Papers.arxiv_2207_08632

end
