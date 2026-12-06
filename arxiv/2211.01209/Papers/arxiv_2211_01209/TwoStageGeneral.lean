module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason R. Calbert, Ryan E. Dougherty, "Upper
   Bounds for Covering Arrays of Higher Index", arXiv:2211.01209 (v1),
   https://arxiv.org/abs/2211.01209v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2211_01209.Basic
public import Papers.arxiv_2211_01209.LambertWBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Two-Stage Alteration Bounds for Covering Arrays of Arbitrary Index

This module formalizes under standard Lean axioms the general two-stage alteration upper bound on
$\mathsf{CAN}_\lambda(t, k, v)$ for arbitrary index $\lambda \ge 1$ and the harmonic-number
derivative identity for the continuous generalized-binomial two-stage row objective from Section
6.1 of Mason R. Calbert and Ryan E. Dougherty, *Upper Bounds for Covering Arrays of Higher Index*
(`arXiv:2211.01209v1`).

## Main declarations

- `Papers.arxiv_2211_01209.hasDerivAt_ringChoose_nat`,
  `Papers.arxiv_2211_01209.hasDerivAt_ringChoose_mul_rpow_nat`,
  `Papers.arxiv_2211_01209.hasDerivAt_twoStageGeneralObjective_nat`: harmonic-number derivative
  identities for `Ring.choose x i` and the continuous two-stage row objective at integer row counts
  $N \ge \lambda$.
- `Papers.arxiv_2211_01209.twoStageGeneralMinRows`,
  `Papers.arxiv_2211_01209.twoStageGeneralMinRows_def`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_twoStage_general`: closed-form first-stage row
  parameter $m$ and upper bound $\mathsf{CAN}_\lambda(t, k, v) \le m + \lambda \binom{k}{t} v^t
  \sum_{i = 0}^{\lambda - 1} \binom{m}{i} p^i (1 - p)^{m - i}$ for all $2 \le t \le k$, $v \ge 2$,
  and $\lambda \ge 1$.
- `Papers.arxiv_2211_01209.intended_domain_twoStageGeneral_witness`: concrete higher-index
  intended-domain witness at $(t, k, v, \lambda) = (3, 10, 3, 4)$.

## Source correspondence

Source: `ex_article.tex` (`arXiv:2211.01209v1`), Section 6.1:
- Equations (6.3)–(6.5) (lines 635–686): `hasDerivAt_ringChoose_nat`,
  `hasDerivAt_ringChoose_mul_rpow_nat`, `hasDerivAt_twoStageGeneralObjective_nat`.
- Theorem 6.3 (lines 653–692): `twoStageGeneralMinRows`,
  `twoStageGeneralMinRows_def`, `coveringArrayNumber_le_twoStage_general`.

## Formalization Notes

- **Standing alphabet hypothesis $2 \le v$ in Theorem 6.3 (`ex_article.tex`, lines 163, 654)**:
  Theorem 6.3 inherits its parameters from Theorem 4.1, which omitted repeating the $2 \le v$
  condition stated in Lemma 3.1 (line 163). At $v = 1$, $p = 1$, making $\log(1 / (1 - p))$ and
  $\sqrt{((1 - p)^{2\lambda} - p^{2\lambda}) / (1 - 2p)}$ undefined on the real domain intended in
  Lemma 3.1; hence `hv : 2 ≤ v` is stated explicitly.
-/

public section

namespace Papers.arxiv_2211_01209

section ArbitraryLambda

private lemma hasDerivAt_const_rpow_sub_const {b : ℝ} (hb : 0 < b) (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ b ^ (y - c)) (b ^ (x - c) * Real.log b) x := by
  rw [funext fun y ↦ Real.rpow_def_of_pos hb (y - c)]
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.log b * (y - c)) (Real.log b) x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul (Real.log b)
  convert hlin.exp using 1; rw [Real.rpow_def_of_pos hb (x - c)]

private lemma ringChoose_real_eq (x : ℝ) (i : ℕ) :
    Ring.choose x i = (∏ j ∈ Finset.range i, (x - (j : ℝ))) / (i.factorial : ℝ) := by
  have hsmul := Ring.descPochhammer_eq_factorial_smul_choose x i
  have hsmeval : ∀ m : ℕ,
      (descPochhammer ℤ m).smeval x = ∏ j ∈ Finset.range m, (x - (j : ℝ)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
        nsmul_one]
  rw [hsmeval i, nsmul_eq_mul] at hsmul
  rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero i : (i.factorial : ℝ) ≠ 0), mul_comm]
  exact hsmul.symm

private lemma natChoose_le_ringChoose_of_le {N i : ℕ} {m : ℝ} (hi : i ≤ N) (hNm : (N : ℝ) ≤ m) :
    (N.choose i : ℝ) ≤ Ring.choose m i := by
  rw [← Ring.choose_natCast (R := ℝ) N i, ringChoose_real_eq, ringChoose_real_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le hi).le
    refine mul_le_mul (ih (Nat.le_of_succ_le hi)) (sub_le_sub_right hNm _) (by linarith)
      (Finset.prod_nonneg fun j hj ↦ ?_)
    have : (j : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.mem_range.mp hj).le.trans (Nat.le_of_succ_le hi)
    linarith

/-- Derivative of $x \mapsto \mathrm{Ring.choose}\;x\;i$ at integer $N \ge i$:
$\frac{d}{dx}\binom{x}{i}\big|_{x = N} = \binom{N}{i} (H_N - H_{N - i})$. -/
theorem hasDerivAt_ringChoose_nat {N i : ℕ} (hi : i ≤ N) :
    HasDerivAt (fun x : ℝ ↦ Ring.choose x i)
      ((N.choose i : ℝ) * (((harmonic N : ℚ) : ℝ) - ((harmonic (N - i) : ℚ) : ℝ))) (N : ℝ) := by
  induction i with
  | zero =>
    rw [funext fun x : ℝ ↦ Ring.choose_zero_right x, Nat.sub_zero, sub_self, mul_zero]
    exact hasDerivAt_const (N : ℝ) 1
  | succ m ih =>
    have hm_le : m ≤ N := Nat.le_of_succ_le hi
    have hstep_fun : (fun x : ℝ ↦ Ring.choose x (m + 1)) =
        fun x : ℝ ↦ Ring.choose x m * ((x - (m : ℝ)) / ((m + 1 : ℕ) : ℝ)) := by
      ext x; rw [ringChoose_real_eq, ringChoose_real_eq, Finset.prod_range_succ, Nat.factorial_succ]
      push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0),
        (by exact_mod_cast Nat.factorial_ne_zero m : (m.factorial : ℝ) ≠ 0)]
    rw [hstep_fun]
    have hd2 : HasDerivAt (fun x : ℝ ↦ (x - (m : ℝ)) / ((m + 1 : ℕ) : ℝ))
        (1 / ((m + 1 : ℕ) : ℝ)) (N : ℝ) := by
      simpa [one_div] using
        ((hasDerivAt_id (N : ℝ)).sub_const (m : ℝ)).div_const ((m + 1 : ℕ) : ℝ)
    refine ((ih hm_le).mul hd2).congr_deriv ?_
    rw [Ring.choose_natCast, (Nat.cast_sub hm_le).symm]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hNsub_ne : ((N - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 0 < N - m by omega).ne'
    have hchoose_rec : (N.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
        (N.choose m : ℝ) * ((N - m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq N m
    have hdiv1 : (N.choose m : ℝ) * (((N - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        (N.choose (m + 1) : ℝ) := by rw [← mul_div_assoc, div_eq_iff hm1_pos.ne', hchoose_rec]
    have hdiv2 : (N.choose m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) =
        (N.choose (m + 1) : ℝ) * (((N - m : ℕ) : ℝ))⁻¹ := by
      field_simp [hm1_pos.ne', hNsub_ne]; linarith [hchoose_rec]
    have hharm_rec : ((harmonic (N - m) : ℚ) : ℝ) =
        ((harmonic (N - (m + 1)) : ℚ) : ℝ) + (((N - m : ℕ) : ℝ))⁻¹ := by
      have hidx : N - m = (N - (m + 1)) + 1 := by omega
      conv_lhs => rw [hidx, harmonic_succ]
      push_cast [← hidx]; rfl
    rw [show (N.choose m : ℝ) * (((harmonic N : ℚ) : ℝ) - ((harmonic (N - m) : ℚ) : ℝ)) *
          (((N - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) + (N.choose m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) =
        ((N.choose m : ℝ) * (((N - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) *
          (((harmonic N : ℚ) : ℝ) - ((harmonic (N - m) : ℚ) : ℝ)) +
          (N.choose m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) by ring, hdiv1, hdiv2, hharm_rec]
    ring

/-- Harmonic-number derivative identity for `Ring.choose x i * (1 - p) ^ (x - i)` at integer
$N \ge i$ (for $p < 1$). -/
theorem hasDerivAt_ringChoose_mul_rpow_nat {N i : ℕ} {p : ℝ} (hi : i ≤ N) (hp : p < 1) :
    HasDerivAt (fun x : ℝ ↦ Ring.choose x i * (1 - p) ^ (x - (i : ℝ)))
      ((N.choose i : ℝ) * (1 - p) ^ (N - i) *
        (((harmonic N : ℚ) : ℝ) - ((harmonic (N - i) : ℚ) : ℝ) + Real.log (1 - p))) (N : ℝ) := by
  refine ((hasDerivAt_ringChoose_nat hi).mul
    (hasDerivAt_const_rpow_sub_const (sub_pos.mpr hp) (i : ℝ) (N : ℝ))).congr_deriv ?_
  rw [Ring.choose_natCast, (Nat.cast_sub hi).symm, Real.rpow_natCast]; ring

/-- Full derivative identity for the continuous arbitrary-$\lambda$ two-stage alteration objective
at any integer $N \ge \lambda$ ($2 \le t, v$). -/
theorem hasDerivAt_twoStageGeneralObjective_nat {N t k v lam : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v)
    (hN : lam ≤ N) :
    let p := interactionProb t v
    HasDerivAt
      (fun x : ℝ ↦ x + (lam : ℝ) * (k.choose t : ℝ) * (v : ℝ) ^ t *
        ∑ i ∈ Finset.range lam, Ring.choose x i * p ^ i * (1 - p) ^ (x - (i : ℝ)))
      (1 + (lam : ℝ) * (k.choose t : ℝ) * (v : ℝ) ^ t * ∑ i ∈ Finset.range lam,
        (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i) *
          (((harmonic N : ℚ) : ℝ) - ((harmonic (N - i) : ℚ) : ℝ) + Real.log (1 - p))) (N : ℝ) := by
  intro p; have hp_lt : p < 1 := interactionProb_lt_one ht hv
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ i ∈ Finset.range lam, Ring.choose x i * p ^ i * (1 - p) ^ (x - (i : ℝ)))
      (∑ i ∈ Finset.range lam, (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i) *
        (((harmonic N : ℚ) : ℝ) - ((harmonic (N - i) : ℚ) : ℝ) + Real.log (1 - p))) (N : ℝ) :=
    HasDerivAt.fun_sum fun i hi ↦ by
      have hi_le : i ≤ N := (Finset.mem_range.mp hi).le.trans hN
      have hrew : (fun x : ℝ ↦ Ring.choose x i * p ^ i * (1 - p) ^ (x - (i : ℝ))) =
          fun x : ℝ ↦ p ^ i * (Ring.choose x i * (1 - p) ^ (x - (i : ℝ))) :=
        funext fun _ ↦ by ring
      rw [hrew]
      exact ((hasDerivAt_ringChoose_mul_rpow_nat hi_le hp_lt).const_mul (p ^ i)).congr_deriv
        (by ring)
  exact (hasDerivAt_id (N : ℝ)).add (hsum.const_mul ((lam : ℝ) * (k.choose t : ℝ) * (v : ℝ) ^ t))

/-- First-stage row parameter $m$ for general two-stage alteration at arbitrary index $\lambda$. -/
noncomputable def twoStageGeneralMinRows (t k v lam : ℕ) : ℝ :=
  1 + ((lam : ℝ) * Real.exp 1 / ((Real.exp 1 - 1) * Real.log (1 / (1 - interactionProb t v)))) *
    (1 + Real.log (1 + (((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam *
      (1 - interactionProb t v)) ^ (1 / (lam : ℝ))) /
        (Real.log (1 / (1 - interactionProb t v))) ^ (1 - 1 / (lam : ℝ))))

/-- Definitional unfolding of `twoStageGeneralMinRows`. -/
theorem twoStageGeneralMinRows_def (t k v lam : ℕ) :
    twoStageGeneralMinRows t k v lam =
      1 + ((lam : ℝ) * Real.exp 1 /
          ((Real.exp 1 - 1) * Real.log (1 / (1 - interactionProb t v)))) *
        (1 + Real.log (1 + (((k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam *
          (1 - interactionProb t v)) ^ (1 / (lam : ℝ))) /
            (Real.log (1 / (1 - interactionProb t v))) ^ (1 - 1 / (lam : ℝ)))) := by rfl

private lemma chernoff_binomialFailureSum_le {N lam : ℕ} {p : ℝ} (hlam : 1 ≤ lam) (hN : lam ≤ N)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hmean : (1 - p) * (lam : ℝ) < (N : ℝ) * p) :
    binomialFailureSum N lam p ≤ ((lam : ℝ) / (N : ℝ)) * (p / (1 - p)) ^ (lam - 1) * (1 - p) ^ N *
      (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hlam.trans hN)
  let x : ℝ := ((1 - p) * (lam : ℝ)) / ((N : ℝ) * p)
  have hx_pos : 0 < x := div_pos (mul_pos h1p_pos hlam_pos) (mul_pos hN_pos hp₀)
  have hx_le_one : x ≤ 1 := (div_le_one (mul_pos hN_pos hp₀)).mpr hmean.le
  have hsum_mul : x ^ (lam - 1) * binomialFailureSum N lam p ≤
      ∑ i ∈ Finset.range lam, (p * x) ^ i * (1 - p) ^ (N - i) * (N.choose i : ℝ) := by
    rw [binomialFailureSum_def, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hx_pow := pow_le_pow_of_le_one hx_pos.le hx_le_one
      (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
    exact (mul_le_mul_of_nonneg_right hx_pow (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have hsub_full := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.range lam)
    (t := Finset.range (N + 1)) (f := fun i ↦ (p * x) ^ i * (1 - p) ^ (N - i) * (N.choose i : ℝ))
    (Finset.range_mono (by omega)) fun _ _ _ ↦ by positivity
  have hbinom_eq :
      (∑ i ∈ Finset.range (N + 1), (p * x) ^ i * (1 - p) ^ (N - i) * (N.choose i : ℝ)) =
        (1 - p) ^ N * ((lam : ℝ) / (N : ℝ) + 1) ^ N := by
    rw [← add_pow (p * x) (1 - p) N, ← mul_pow]; congr 1
    dsimp [x]; field_simp [hN_pos.ne', hp₀.ne']
  have hexp_le : ((lam : ℝ) / (N : ℝ) + 1) ^ N ≤ (Real.exp 1) ^ lam :=
    (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) N).trans_eq
      ((Real.exp_nat_mul _ N).symm.trans (by
        rw [show (N : ℝ) * ((lam : ℝ) / (N : ℝ)) = (lam : ℝ) * 1 by field_simp [hN_pos.ne'],
          Real.exp_nat_mul]))
  have hprod_le : binomialFailureSum N lam p * x ^ (lam - 1) ≤ (1 - p) ^ N * (Real.exp 1) ^ lam :=
    ((mul_comm (binomialFailureSum N lam p) (x ^ (lam - 1))).trans_le
      (hsum_mul.trans hsub_full)).trans
      (hbinom_eq.trans_le (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg h1p_pos.le N)))
  rw [← le_div_iff₀ (pow_pos hx_pos (lam - 1))] at hprod_le
  refine hprod_le.trans_eq ?_
  dsimp [x]; obtain ⟨d, rfl⟩ : ∃ d, lam = d + 1 := ⟨lam - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ, div_pow, mul_pow]
  field_simp [h1p_pos.ne', (by positivity : ((d + 1 : ℕ) : ℝ) ≠ 0), hN_pos.ne', hp₀.ne']

private lemma ratio_pow_pred_le_sljFactor_mul {t v lam : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v)
    (hlam2 : 2 ≤ lam) :
    (interactionProb t v / (1 - interactionProb t v)) ^ (lam - 1) ≤
      sljFactor t v lam * (1 - interactionProb t v) := by
  let p := interactionProb t v
  have hp_pos : 0 < p := interactionProb_pos (by omega)
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hp_le : p ≤ 1 / 4 := interactionProb_le_one_fourth ht hv
  have hrat_le : p / (1 - p) ≤ 1 / 3 := by rw [div_le_iff₀ h1p_pos]; linarith
  obtain ⟨d, rfl⟩ : ∃ d, lam = d + 2 := ⟨lam - 2, by omega⟩
  have hpow_13 : (1 / 3 : ℝ) ^ (d + 2 - 1) ≤ (3 / 4 : ℝ) ^ (d + 2) := by
    rw [show d + 2 - 1 = d + 1 by omega, pow_succ, pow_add]
    have hd : (1 / 3 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) d]
  exact ((pow_le_pow_left₀ (by positivity) hrat_le _).trans
    (hpow_13.trans (pow_le_pow_left₀ (by norm_num) (by linarith) (d + 2)))).trans
    ((by rw [show d + 2 - 1 = d + 1 by omega, pow_succ] :
        (1 - p) ^ (d + 2) = (1 - p) ^ (d + 2 - 1) * (1 - p)).trans_le
      (mul_le_mul_of_nonneg_right (one_sub_pow_pred_le_sljFactor ht hv (by omega)) h1p_pos.le))

private lemma hasDerivAt_mul_exp (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp t) (Real.exp w * (w + 1)) w :=
  ((hasDerivAt_id w).mul (Real.hasDerivAt_exp w)).congr_deriv (by dsimp; ring)

private lemma mul_exp_antiOn_Iic : AntitoneOn (fun w : ℝ ↦ w * Real.exp w) (Set.Iic (-1)) := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ t * Real.exp t) :=
    fun w ↦ (hasDerivAt_mul_exp w).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Iic (-1)) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun w hw ↦ ?_
  rw [interior_Iic] at hw; rw [(hasDerivAt_mul_exp w).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos w).le (by linarith [Set.mem_Iio.mp hw])

private lemma mul_exp_neg_le_of_le {u₁ u₂ : ℝ} (hu₁ : 1 ≤ u₁) (hle : u₁ ≤ u₂) :
    u₂ * Real.exp (-u₂) ≤ u₁ * Real.exp (-u₁) := by
  linarith [mul_exp_antiOn_Iic (show -u₂ ≤ -1 by linarith) (show -u₁ ≤ -1 by linarith)
    (by linarith : -u₂ ≤ -u₁)]

/-- **General two-stage alteration upper bound**: for all $2 \le t \le k$, $v \ge 2$, and
$\lambda \ge 1$, $\mathsf{CAN}_\lambda(t, k, v) \le m + \lambda \binom{k}{t} v^t
\sum_{i = 0}^{\lambda - 1} \binom{m}{i} p^i (1 - p)^{m - i}$ where $m$ is
`twoStageGeneralMinRows`. -/
theorem coveringArrayNumber_le_twoStage_general {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    let m := twoStageGeneralMinRows t k v lam
    (coveringArrayNumber lam t k v : ℝ) ≤ m + (lam : ℝ) * (k.choose t : ℝ) * (v : ℝ) ^ t *
      ∑ i ∈ Finset.range lam, Ring.choose m i * (interactionProb t v) ^ i *
        (1 - interactionProb t v) ^ (m - (i : ℝ)) := by
  intro m; let p := interactionProb t v
  have hp_pos : 0 < p := interactionProb_pos (by omega)
  have hp_le : p ≤ 1 / 4 := interactionProb_le_one_fourth ht hv
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hlog_neg : Real.log (1 - p) < 0 := log_one_sub_interactionProb_neg ht hv
  let L := Real.log (1 / (1 - p))
  have hL_eq : L = -Real.log (1 - p) := by dsimp [L]; rw [one_div, Real.log_inv]
  have hL_pos : 0 < L := hL_eq ▸ neg_pos.mpr hlog_neg
  have hL_lt_13 : L < 1 / 3 := hL_eq ▸ neg_log_one_sub_interactionProb_lt_one_third ht hv
  have hL_lt_div : L < p / (1 - p) := hL_eq ▸ neg_log_one_sub_interactionProb_lt_div ht hv
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hslj_pos : 0 < sljFactor t v lam := sljFactor_pos ht hv hlam
  let M := (k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - p)
  have hM_pos : 0 < M := by positivity
  let u := (M ^ (1 / (lam : ℝ))) / (L ^ (1 - 1 / (lam : ℝ)))
  have hu_pos : 0 < u := div_pos (Real.rpow_pos_of_pos hM_pos _) (Real.rpow_pos_of_pos hL_pos _)
  let c := (Real.exp 1 / (Real.exp 1 - 1)) * (1 + Real.log (1 + u))
  have he_gt : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he_sub : 0 < Real.exp 1 - 1 := by linarith
  have hc_gt : 3 / 2 < c := by
    have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
    have hrat_gt : (3 / 2 : ℝ) < Real.exp 1 / (Real.exp 1 - 1) := by
      rw [lt_div_iff₀ he_sub]; linarith
    exact (mul_one (3 / 2 : ℝ)).symm.trans_lt
      (mul_lt_mul'' hrat_gt (by linarith) (by norm_num) zero_le_one)
  have hm_eq : m = 1 + ((lam : ℝ) * c) / L := by
    dsimp [m, c, u, M, L, p]; rw [twoStageGeneralMinRows_def]; field_simp [he_sub.ne', hL_pos.ne']
  have hm_sub_gt : (9 / 2 : ℝ) * (lam : ℝ) < m - 1 := by
    have h1 : (9 / 2 : ℝ) < c / L := by rw [lt_div_iff₀ hL_pos]; nlinarith
    rw [hm_eq, add_sub_cancel_left, show ((lam : ℝ) * c) / L = (c / L) * (lam : ℝ) by ring]
    exact mul_lt_mul_of_pos_right h1 hlam_pos
  let N : ℕ := ⌊m⌋₊
  have hm_pos : 0 < m := by linarith
  have hm1_lt_N : m - 1 < (N : ℝ) := Nat.sub_one_lt_floor m
  have hN_le_m : (N : ℝ) ≤ m := Nat.floor_le hm_pos.le
  have hN_gt_lam : (9 / 2 : ℝ) * (lam : ℝ) < (N : ℝ) := hm_sub_gt.trans hm1_lt_N
  have hlam_le_N : lam ≤ N := by exact_mod_cast (by linarith : (lam : ℝ) < (N : ℝ)).le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let y : ℝ := (L * (N : ℝ)) / (lam : ℝ)
  have hy_gt_c : c < y := by
    dsimp [y]; rw [lt_div_iff₀ hlam_pos]
    linarith [(div_lt_iff₀ hL_pos).mp (by linarith [hm_eq, hm1_lt_N] : ((lam : ℝ) * c) / L < N)]
  have hcore_le :
      L * M * (1 - p) ^ N * (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam ≤ (8 / 9 : ℝ) ^ lam := by
    have h1p_N : (1 - p) ^ N = (Real.exp (-y)) ^ lam := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1p_pos, ← Real.exp_nat_mul]
      congr 1; dsimp [y]; rw [hL_eq]; field_simp [hlam_pos.ne']
    have hu_pow : u ^ lam = L * M / L ^ lam := by
      dsimp [u]
      rw [← Real.rpow_natCast _ lam, Real.div_rpow (Real.rpow_nonneg hM_pos.le _)
        (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hL_pos.le,
        one_div_mul_cancel hlam_pos.ne', Real.rpow_one,
        show (1 - 1 / (lam : ℝ)) * (lam : ℝ) = (lam : ℝ) - 1 by field_simp [hlam_pos.ne'],
        Real.rpow_sub hL_pos, Real.rpow_one, Real.rpow_natCast]
      field_simp [hL_pos.ne', (pow_pos hL_pos lam).ne']
    have hbase : Real.exp (-y) * (Real.exp 1 * (N : ℝ) / (lam : ℝ)) =
        (Real.exp 1 * (y * Real.exp (-y))) / L := by
      dsimp [y]; field_simp [hlam_pos.ne', hL_pos.ne']
    have hlhs_eq : L * M * (1 - p) ^ N * (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam =
        (u * (Real.exp 1 * (y * Real.exp (-y)))) ^ lam := by
      rw [h1p_N, mul_assoc (L * M), ← mul_pow, hbase, div_pow, mul_pow u, hu_pow]
      field_simp [(pow_pos hL_pos lam).ne']
    rw [hlhs_eq]
    have hbase_le_c : u * (Real.exp 1 * (y * Real.exp (-y))) ≤ u * c * Real.exp (1 - c) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_exp_neg_le_of_le (by linarith) hy_gt_c.le) (Real.exp_pos 1).le) hu_pos.le).trans_eq
        (by rw [sub_eq_add_neg, Real.exp_add]; ring)
    exact pow_le_pow_left₀ (by positivity) (hbase_le_c.trans (mul_alzahrani_exp_le hu_pos.le)) lam
  have hSN_le_one :
      L * (lam : ℝ) * (k.choose t : ℝ) * (v : ℝ) ^ t * binomialFailureSum N lam p ≤ 1 := by
    rcases eq_or_lt_of_le hlam with rfl | hlam2
    · rw [binomialFailureSum_one, Nat.cast_one]
      have hcore1 : L * ((k.choose t : ℝ) * (v : ℝ) ^ t * (1 - p)) * (1 - p) ^ N *
          (Real.exp 1 * (N : ℝ) / 1) ≤ 8 / 9 := by simpa [M, sljFactor_one ht hv] using hcore_le
      have hN_gt : (9 / 2 : ℝ) < (N : ℝ) := by simpa using hN_gt_lam
      have heN : 12 < Real.exp 1 * (N : ℝ) := by nlinarith
      have hfac_gt : (1 : ℝ) ≤ (1 - p) * (Real.exp 1 * (N : ℝ)) := by nlinarith
      have hstep := mul_le_mul_of_nonneg_left hfac_gt
        (by positivity : 0 ≤ L * 1 * (k.choose t : ℝ) * (v : ℝ) ^ t * (1 - p) ^ N)
      linarith [show (L * 1 * (k.choose t : ℝ) * (v : ℝ) ^ t * (1 - p) ^ N) *
          ((1 - p) * (Real.exp 1 * (N : ℝ))) =
        L * ((k.choose t : ℝ) * (v : ℝ) ^ t * (1 - p)) * (1 - p) ^ N *
          (Real.exp 1 * (N : ℝ) / 1) by ring]
    · have hmean : (1 - p) * (lam : ℝ) < (N : ℝ) * p := by
        have h1 : c * (lam : ℝ) < L * (N : ℝ) := (lt_div_iff₀ hlam_pos).mp hy_gt_c
        have h2 : (lam : ℝ) < c * (lam : ℝ) := lt_mul_of_one_lt_left hlam_pos (by linarith)
        have h3 := (h2.trans h1).trans (mul_lt_mul_of_pos_right hL_lt_div hN_pos)
        rw [div_mul_eq_mul_div, lt_div_iff₀ h1p_pos] at h3; linarith
      have hchern := chernoff_binomialFailureSum_le hlam hlam_le_N hp_pos
        (interactionProb_lt_one ht hv) hmean
      have hbf_le : binomialFailureSum N lam p ≤
          ((lam : ℝ) / (N : ℝ)) * (sljFactor t v lam * (1 - p)) * (1 - p) ^ N *
            (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam := by
        refine hchern.trans ?_
        have hnonneg : 0 ≤ ((lam : ℝ) / (N : ℝ)) * (1 - p) ^ N *
            (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam := by positivity
        linarith [mul_le_mul_of_nonneg_right (ratio_pow_pred_le_sljFactor_mul ht hv hlam2) hnonneg]
      have hprod_le : L * (lam : ℝ) * (k.choose t : ℝ) * (v : ℝ) ^ t * binomialFailureSum N lam p ≤
          ((lam : ℝ) / (N : ℝ)) * (lam : ℝ) *
            (L * M * (1 - p) ^ N * (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam) :=
        (mul_le_mul_of_nonneg_left hbf_le (by positivity)).trans_eq (by dsimp [M]; ring)
      have hdiv_lt : (lam : ℝ) / (N : ℝ) < 2 / 9 := by rw [div_lt_iff₀ hN_pos]; linarith
      exact (hprod_le.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcore_le (Nat.cast_nonneg lam)) (by positivity))).trans
        ((mul_le_mul hdiv_lt.le (nat_mul_eight_ninths_pow_le lam) (by positivity)
          (by norm_num)).trans (by norm_num))
  have halt_bf : (coveringArrayNumber lam t k v : ℝ) ≤
      (N : ℝ) + (lam : ℝ) * (k.choose t : ℝ) * (v : ℝ) ^ t * binomialFailureSum N lam p :=
    (coveringArrayNumber_le_add_mul_expected_uncovered N lam (t := t) (k := k) (v := v)
      htk (by omega)).trans_eq (by dsimp [p]; rw [binomialFailureSum_def, interactionProb_def])
  let K := (lam : ℝ) * (k.choose t : ℝ) * (v : ℝ) ^ t
  have hK_nonneg : 0 ≤ K := by positivity
  have hbf_nonneg := binomialFailureSum_nonneg N lam hp_pos.le (interactionProb_lt_one ht hv).le
  have hsum_scale : binomialFailureSum N lam p * Real.exp (-L * (m - (N : ℝ))) ≤
      ∑ i ∈ Finset.range lam, Ring.choose m i * p ^ i * (1 - p) ^ (m - (i : ℝ)) := by
    rw [binomialFailureSum_def, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le_N : i ≤ N := (Finset.mem_range.mp hi).le.trans hlam_le_N
    have hrpow_eq : (1 - p) ^ (N - i) * Real.exp (-L * (m - (N : ℝ))) =
        (1 - p) ^ (m - (i : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1p_pos, Real.rpow_def_of_pos h1p_pos,
        ← Real.exp_add, Nat.cast_sub hi_le_N]
      congr 1; rw [hL_eq]; ring
    exact (show (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i) * Real.exp (-L * (m - (N : ℝ))) =
        (N.choose i : ℝ) * (p ^ i * (1 - p) ^ (m - (i : ℝ))) by rw [← hrpow_eq]; ring).trans_le
      ((mul_le_mul_of_nonneg_right (natChoose_le_ringChoose_of_le hi_le_N hN_le_m)
        (mul_nonneg (pow_nonneg hp_pos.le i) (Real.rpow_pos_of_pos h1p_pos _).le)).trans_eq
        (by ring))
  have hgap :
      K * binomialFailureSum N lam p * (1 - Real.exp (-L * (m - (N : ℝ)))) ≤ m - (N : ℝ) := by
    have h1_sub : 1 - Real.exp (-L * (m - (N : ℝ))) ≤ L * (m - (N : ℝ)) := by
      linarith [Real.add_one_le_exp (-L * (m - (N : ℝ)))]
    have h1 := mul_le_mul_of_nonneg_left h1_sub (mul_nonneg hK_nonneg hbf_nonneg)
    have h2 : (L * K * binomialFailureSum N lam p) * (m - (N : ℝ)) ≤ 1 * (m - (N : ℝ)) := by
      rw [show L * K * binomialFailureSum N lam p =
        L * (lam : ℝ) * (k.choose t : ℝ) * (v : ℝ) ^ t * binomialFailureSum N lam p by
          dsimp [K]; ring]
      exact mul_le_mul_of_nonneg_right hSN_le_one (sub_nonneg.mpr hN_le_m)
    linarith
  have hstep1 : (N : ℝ) + K * binomialFailureSum N lam p ≤
      m + K * (binomialFailureSum N lam p * Real.exp (-L * (m - (N : ℝ)))) := by linarith
  exact halt_bf.trans (hstep1.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hsum_scale hK_nonneg) m))

/-- Concrete higher-index intended-domain witness at $(t, k, v, \lambda) = (3, 10, 3, 4)$ verifying
joint satisfiability of the counting lower bound $4 \cdot 3^3 = 108 \le
\mathsf{CAN}_4(3, 10, 3)$ and the arbitrary-$\lambda$ two-stage alteration upper bound. -/
theorem intended_domain_twoStageGeneral_witness :
    4 * 3 ^ 3 ≤ coveringArrayNumber 4 3 10 3 ∧
      (coveringArrayNumber 4 3 10 3 : ℝ) ≤
        let m := twoStageGeneralMinRows 3 10 3 4
        m + 4 * (Nat.choose 10 3 : ℝ) * (3 : ℝ) ^ 3 * ∑ i ∈ Finset.range 4,
          Ring.choose m i * (interactionProb 3 3) ^ i *
            (1 - interactionProb 3 3) ^ (m - (i : ℝ)) := by
  refine ⟨mul_pow_le_coveringArrayNumber 4 (by norm_num) (by norm_num), ?_⟩
  have h := coveringArrayNumber_le_twoStage_general (t := 3) (k := 10) (v := 3) (lam := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

end ArbitraryLambda

end Papers.arxiv_2211_01209
