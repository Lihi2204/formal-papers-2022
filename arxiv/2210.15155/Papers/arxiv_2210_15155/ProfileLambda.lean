module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kreer, Ayse Kizilersu, Jake Guscott,
   Lukas Christopher Schmitz, Anthony W. Thomas, "Maximum likelihood estimation for
   left-truncated log-logistic distributions with a given truncation point", arXiv:2210.15155
   (v1), https://arxiv.org/abs/2210.15155. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2210_15155.ExistenceBounds

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Profile Lambda Locus, Polynomial Root Continuity, and Real Analyticity

Formalizes Lemma `thm:Lambda` (3)–(5), the unlabelled Lemma (lines 921–1004), and Eqs.
`eq:lambda_new`, `eq:lambda2`, `eq:k_funct`, `eq:l_funct`, `eq:h_function`, `eq:aux_funct_poly`,
`eq:secondorder` of Kreer, Kizilersu, Guscott, Schmitz, and Thomas (`arXiv:2210.15155v1`).

## Main declarations

- `lambdaRHSRational`, `lambdaLHSRational`, `lambdaDerivRatio`: rational functions $k(\lambda)$,
  $\ell(\lambda)$, $h(\lambda)$, equivalence with `mleScoreLambda`, derivative relations, and
  `strictMonoOn_lambdaDerivRatio`.
- `eq_zero_of_lambdaRHSRational_eq_of_le_betaCrit`,
  `existsUnique_pos_lambdaRHSRational_eq_of_betaCrit_lt`: Lemma `thm:Lambda` (3) and sign bounds.
- `profileLambda`: profile locus $\Lambda(\beta)$ on $\mathbb{R}$ and score characterizations.
- `continuousAt_profileLambda_joint`, `continuousOn_profileLambda_sample`,
  `continuousOn_profileLambda`, `tendsto_profileLambda_betaCrit_right`, `clearedMlePoly`,
  `eventually_rel_roots_clearedMlePoly_sample`, `eventually_rel_roots_clearedMlePoly_beta`:
  Lemma `thm:Lambda` (4)–(5) and Ostrowski multiset root continuity.
- `clearedMlePoly_deriv_profileLambda_lt_zero`, `rootMultiplicity_clearedMlePoly_profileLambda`,
  `second_order_profileLambda_pos`, `analyticOnNhd_profileLambda`: unlabelled Lemma.

## Source correspondence

- `loglogistic_paper_final.tex`, Section 2.3 (`thm:profile`) and
  Section 5.1, Lemma `thm:Lambda` (3)–(5) and unlabelled Lemma, lines 247–293 and 694–1006.
- Case III ($\beta = \beta_C$, lines 893–907): checking $k''(0) < \ell''(0)$ via
  $q(2\beta) < q(\beta) = 1/2$ controls only small $\lambda$; we prove $0 < \beta \le \beta_C$
  globally via `strictMonoOn_lambdaDerivRatio` and `strictAntiOn_of_deriv_neg`.
- Unlabelled Lemma (1) (lines 958–983): computing $p'(\Lambda)$ via the product rule on
  $(k - \ell) g$ directly gives $p'(\Lambda) < 0$, hence multiplicity $1$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_15155

open Filter Set Topology

public section

/-! ### Rational Equation Functions `k`, `ℓ`, `h` and Derivative Relations -/

/-- Right-hand side rational function
$k(\lambda) = \frac{2}{N} \sum_{i=1}^N \frac{X_i^\beta}{\lambda + X_i^\beta}$
(Eqs. `eq:lambda2`, `eq:k_funct`). -/
noncomputable def lambdaRHSRational {N : ℕ} (X : Fin N → ℝ) (β lam : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β / (lam + (X i) ^ β)

/-- Definitional equation for `lambdaRHSRational`. -/
theorem lambdaRHSRational_def {N : ℕ} (X : Fin N → ℝ) (β lam : ℝ) :
    lambdaRHSRational X β lam =
      (2 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β / (lam + (X i) ^ β) := by
  unfold lambdaRHSRational; rfl

/-- Value $k(0) = 2$ when $N \ge 1$ and $X_i > 0$ for all $i$. -/
theorem lambdaRHSRational_zero {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    (β : ℝ) :
    lambdaRHSRational X β 0 = 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [lambdaRHSRational_def]
  simp_rw [zero_add, fun i ↦ div_self (Real.rpow_pos_of_pos (hX i) β).ne',
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hN0]

/-- Left-hand side rational function $\ell(\lambda) = 1 + \frac{1}{\lambda + 1}$
(Eqs. `eq:lambda2`, `eq:l_funct`). -/
noncomputable def lambdaLHSRational (lam : ℝ) : ℝ :=
  1 + 1 / (lam + 1)

/-- Definitional equation for `lambdaLHSRational`. -/
theorem lambdaLHSRational_def (lam : ℝ) :
    lambdaLHSRational lam = 1 + 1 / (lam + 1) := by unfold lambdaLHSRational; rfl

/-- Value $\ell(0) = 2$. -/
@[simp]
theorem lambdaLHSRational_zero : lambdaLHSRational 0 = 2 := by
  rw [lambdaLHSRational_def]; norm_num

/-- Auxiliary derivative-ratio function
$h(\lambda) = \frac{1}{N} \sum_{i=1}^N X_i^\beta \frac{(\lambda + 1)^2}{(\lambda + X_i^\beta)^2}$
(Eq. `eq:h_function`). -/
noncomputable def lambdaDerivRatio {N : ℕ} (X : Fin N → ℝ) (β lam : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β * (lam + 1) ^ 2 / (lam + (X i) ^ β) ^ 2

/-- Definitional equation for `lambdaDerivRatio`. -/
theorem lambdaDerivRatio_def {N : ℕ} (X : Fin N → ℝ) (β lam : ℝ) :
    lambdaDerivRatio X β lam = (1 / (N : ℝ)) *
      ∑ i : Fin N, (X i) ^ β * (lam + 1) ^ 2 / (lam + (X i) ^ β) ^ 2 := by
  unfold lambdaDerivRatio; rfl

/-- At $\lambda = 0$, $h(0) = q(\beta)$ when $X_i > 0$ for all $i$. -/
theorem lambdaDerivRatio_zero {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i) (β : ℝ) :
    lambdaDerivRatio X β 0 = sampleInvPowerMean X β := by
  rw [lambdaDerivRatio_def, sampleInvPowerMean_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < (X i) ^ β := Real.rpow_pos_of_pos (hX i) β
  rw [zero_add, zero_add, one_pow, mul_one, sq, div_mul_eq_div_div, div_self hpos.ne', one_div,
    Real.rpow_neg (hX i).le]

/-- Equivalence between `mleScoreLambda X 1 lam β` and $k(\lambda) - \ell(\lambda)$ for
$\lambda > 0$ (Eq. `eq:lambda_new`). -/
theorem mleScoreLambda_eq_lambdaRHSRational_sub {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    {lam : ℝ} (hlam : 0 < lam) (β : ℝ) :
    mleScoreLambda X 1 lam β = lambdaRHSRational X β lam - lambdaLHSRational lam := by
  rw [mleScoreLambda_def, lambdaRHSRational_def, lambdaLHSRational_def, Real.one_rpow]
  have hsum : ∑ i : Fin N, ((X i) ^ β / lam) / (1 + (X i) ^ β / lam) =
      ∑ i : Fin N, (X i) ^ β / (lam + (X i) ^ β) := Finset.sum_congr rfl fun i _ ↦ by
    have hXiβ : 0 < (X i) ^ β := Real.rpow_pos_of_pos (hX i) β
    field_simp [hlam.ne', (by positivity : 1 + (X i) ^ β / lam ≠ 0),
      (by positivity : lam + (X i) ^ β ≠ 0)]
  have hterm : (1 / lam) / (1 + 1 / lam) = 1 / (lam + 1) := by
    field_simp [hlam.ne', (by positivity : 1 + 1 / lam ≠ 0), (by positivity : lam + 1 ≠ 0)]
  rw [hsum, hterm]; ring

/-- Derivative of $k(\lambda)$ for $\lambda \ge 0$ (Eq. `eq:k_slope`). -/
theorem hasDerivAt_lambdaRHSRational {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i) (β : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    HasDerivAt (lambdaRHSRational X β)
      (-(2 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β / (lam + (X i) ^ β) ^ 2) lam := by
  have hsum : HasDerivAt (fun l : ℝ ↦ ∑ i : Fin N, (X i) ^ β / (l + (X i) ^ β))
      (∑ i : Fin N, -((X i) ^ β / (lam + (X i) ^ β) ^ 2)) lam :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have hden : lam + (X i) ^ β ≠ 0 := by linarith [Real.rpow_pos_of_pos (hX i) β]
      convert (hasDerivAt_const lam ((X i) ^ β)).div
        ((hasDerivAt_id' lam).add_const ((X i) ^ β)) hden using 1; ring
  exact ((hsum.const_mul (2 / (N : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun l ↦ (lambdaRHSRational_def X β l).symm)).congr_deriv
    (by rw [Finset.sum_neg_distrib]; ring)

/-- Derivative of $\ell(\lambda)$ for $\lambda \ne -1$ (Eq. `eq:l_slope`). -/
theorem hasDerivAt_lambdaLHSRational {lam : ℝ} (hlam : lam ≠ -1) :
    HasDerivAt lambdaLHSRational (-(1 / (lam + 1) ^ 2)) lam := by
  have hd := ((hasDerivAt_const lam (1 : ℝ)).div
    ((hasDerivAt_id' lam).add_const 1) (fun h ↦ hlam (by linarith))).const_add 1
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun l ↦
    (lambdaLHSRational_def l).symm)).congr_deriv (by ring)

/-- Derivative of $k(\lambda) - \ell(\lambda)$ for $\lambda \ge 0$ in terms of
`lambdaDerivRatio`: $(k - \ell)'(\lambda) = (1 - 2 h(\lambda)) / (\lambda + 1)^2$. -/
theorem hasDerivAt_lambdaRHSRational_sub_lambdaLHSRational {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 0 < X i) (β : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasDerivAt (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l)
      ((1 - 2 * lambdaDerivRatio X β lam) / (lam + 1) ^ 2) lam := by
  convert (hasDerivAt_lambdaRHSRational hX β hlam).sub
    (hasDerivAt_lambdaLHSRational (lam := lam) (by linarith)) using 1
  rw [lambdaDerivRatio_def, show ∑ i : Fin N, (X i) ^ β * (lam + 1) ^ 2 / (lam + (X i) ^ β) ^ 2 =
      (lam + 1) ^ 2 * ∑ i : Fin N, (X i) ^ β / (lam + (X i) ^ β) ^ 2 from by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring]
  field_simp [(by linarith : lam + 1 ≠ 0)]; ring

/-- Sign equivalence $k'(\lambda) - \ell'(\lambda) < 0 \iff 1/2 < h(\lambda)$ for
$\lambda \ge 0$. -/
theorem lambdaRHSRational_sub_lambdaLHSRational_deriv_lt_iff {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 0 < X i) (β : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    deriv (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l) lam < 0 ↔
      1 / 2 < lambdaDerivRatio X β lam := by
  rw [(hasDerivAt_lambdaRHSRational_sub_lambdaLHSRational hX β hlam).deriv,
    div_lt_iff₀ (by positivity : 0 < (lam + 1) ^ 2), zero_mul]
  constructor <;> intro h <;> linarith

/-- Slope comparison $k'(\lambda) < \ell'(\lambda) \iff 1/2 < h(\lambda)$ for $\lambda \ge 0$. -/
theorem deriv_lambdaRHSRational_lt_deriv_lambdaLHSRational_iff {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 0 < X i) (β : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    deriv (lambdaRHSRational X β) lam < deriv lambdaLHSRational lam ↔
      1 / 2 < lambdaDerivRatio X β lam := by
  have hk := hasDerivAt_lambdaRHSRational hX β hlam
  have hl := hasDerivAt_lambdaLHSRational (lam := lam) (by linarith)
  have hsub := hasDerivAt_lambdaRHSRational_sub_lambdaLHSRational hX β hlam
  rw [← sub_lt_zero, hk.deriv, hl.deriv, (hk.sub hl).unique hsub, ← hsub.deriv]
  exact lambdaRHSRational_sub_lambdaLHSRational_deriv_lt_iff hX β hlam

/-- Strict monotonicity of $h(\lambda)$ on $[0, \infty)$ when $N \ge 1$, $X_i > 1$, and
$\beta > 0$. -/
theorem strictMonoOn_lambdaDerivRatio {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (lambdaDerivRatio X β) (Ici 0) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  intro a ha b hb hab
  rw [lambdaDerivRatio_def, lambdaDerivRatio_def]
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_)
    (div_pos zero_lt_one (Nat.cast_pos.mpr hN))
  have hYi : 1 < (X i) ^ β := Real.one_lt_rpow (hX i) hβ
  have hfrac : (a + 1) / (a + (X i) ^ β) < (b + 1) / (b + (X i) ^ β) := by
    rw [div_lt_div_iff₀ (by linarith [ha.out]) (by linarith [hb.out])]; nlinarith
  simpa only [div_pow, mul_div_assoc'] using mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hfrac (by have := ha.out; positivity) (by norm_num))
    (zero_lt_one.trans hYi)

/-! ### Lemma `thm:Lambda` (3): Uniqueness, Existence, and Sign Inequalities -/

private lemma continuousOn_lambdaRHSRational_sub_lambdaLHSRational {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 0 < X i) (β : ℝ) :
    ContinuousOn (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l) (Ici 0) :=
  fun _ hl ↦ (hasDerivAt_lambdaRHSRational_sub_lambdaLHSRational hX β hl).continuousAt
    |>.continuousWithinAt

/-- When $0 < \beta \le \beta_C$, $k(\lambda) < \ell(\lambda)$ for all $\lambda > 0$. -/
theorem lambdaRHSRational_lt_lambdaLHSRational_of_le_betaCrit {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ₀ : 0 < β) (hβ : β ≤ betaCrit X)
    {lam : ℝ} (hlam : 0 < lam) :
    lambdaRHSRational X β lam < lambdaLHSRational lam := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hanti : StrictAntiOn (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (continuousOn_lambdaRHSRational_sub_lambdaLHSRational hXpos β) fun l hl ↦ ?_
    rw [interior_Ici] at hl
    rw [lambdaRHSRational_sub_lambdaLHSRational_deriv_lt_iff hXpos β hl.le]
    have hq_ge : 1 / 2 ≤ lambdaDerivRatio X β 0 := by
      rw [lambdaDerivRatio_zero hXpos β, ← sampleInvPowerMean_betaCrit hN hX]
      exact (strictAnti_sampleInvPowerMean hN hX).antitone hβ
    exact hq_ge.trans_lt (strictMonoOn_lambdaDerivRatio hN hX hβ₀ le_rfl hl.le hl)
  have hlt := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlam.le) hlam
  dsimp only at hlt
  rw [lambdaRHSRational_zero hN hXpos β, lambdaLHSRational_zero, sub_self] at hlt
  exact sub_lt_zero.mp hlt

/-- **Lemma `thm:Lambda` (3), first case**: for $0 < \beta \le \beta_C$, $\lambda = 0$ is the
unique non-negative solution of $k(\lambda) = \ell(\lambda)$. -/
theorem eq_zero_of_lambdaRHSRational_eq_of_le_betaCrit {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ₀ : 0 < β) (hβ : β ≤ betaCrit X)
    {lam : ℝ} (hlam : 0 ≤ lam) (heq : lambdaRHSRational X β lam = lambdaLHSRational lam) :
    lam = 0 :=
  hlam.eq_or_lt.elim Eq.symm fun hpos ↦
    absurd heq (lambdaRHSRational_lt_lambdaLHSRational_of_le_betaCrit hN hX hβ₀ hβ hpos).ne

private lemma exists_pos_lt_lambdaRHSRational_sub_lambdaLHSRational {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) {B : ℝ} (hB : 0 < B) :
    ∃ t ∈ Ioo 0 B, 0 < lambdaRHSRational X β t - lambdaLHSRational t := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hDpos : 0 < (1 - 2 * lambdaDerivRatio X β 0) / (0 + 1) ^ 2 := by
    rw [lambdaDerivRatio_zero hXpos β, zero_add, one_pow, div_one]
    linarith [(betaCrit_lt_iff hN hX β).mp hβ]
  have hev1 := (tendsto_order.mp
    (hasDerivAt_lambdaRHSRational_sub_lambdaLHSRational hXpos β le_rfl).tendsto_slope_zero_right
    ).1 0 hDpos
  obtain ⟨t, ht_slope, ht_mem⟩ := (hev1.and (Ioo_mem_nhdsGT hB)).exists
  rw [zero_add, lambdaRHSRational_zero hN hXpos β, lambdaLHSRational_zero, sub_self, sub_zero,
    smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr ht_mem.1)] at ht_slope
  exact ⟨t, ht_mem, ht_slope⟩

private lemma lambdaRHSRational_lt_lambdaLHSRational_large {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 0 < X i) (β : ℝ) :
    let B : ℝ := 1 + (2 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β
    1 < B ∧ lambdaRHSRational X β B < lambdaLHSRational B := by
  let B : ℝ := 1 + (2 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β
  have hB1 : 1 < B := lt_add_of_pos_right 1 <| mul_pos (div_pos two_pos (Nat.cast_pos.mpr hN))
    (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hX i) β) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  have hB0 : 0 < B := zero_lt_one.trans hB1
  have hle : lambdaRHSRational X β B ≤ ((2 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β) / B := by
    rw [lambdaRHSRational_def, mul_div_assoc, Finset.sum_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left
      (Real.rpow_pos_of_pos (hX i) β).le hB0 (by linarith [Real.rpow_pos_of_pos (hX i) β]))
      (by positivity)
  have hlt1 : ((2 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β) / B < 1 := by
    rw [div_lt_one hB0]; dsimp [B]; linarith
  have hlt2 : (1 : ℝ) < lambdaLHSRational B := by
    rw [lambdaLHSRational_def]; linarith [div_pos zero_lt_one (by linarith : (0 : ℝ) < B + 1)]
  exact ⟨hB1, hle.trans_lt (hlt1.trans hlt2)⟩

private lemma lambdaDerivRatio_and_antiOn_of_pos_root {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : 0 < β)
    {Λ : ℝ} (hΛ : 0 < Λ) (hroot : lambdaRHSRational X β Λ = lambdaLHSRational Λ) :
    1 / 2 < lambdaDerivRatio X β Λ ∧
      StrictAntiOn (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l) (Ici Λ) := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hf_cont := continuousOn_lambdaRHSRational_sub_lambdaLHSRational hXpos β
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hΛ (hf_cont.mono Icc_subset_Ici_self)
    (by simp [lambdaRHSRational_zero hN hXpos β, hroot])
  have hc0 : 0 ≤ c := hc_mem.1.le
  have hc_ratio : lambdaDerivRatio X β c = 1 / 2 := by
    rw [(hasDerivAt_lambdaRHSRational_sub_lambdaLHSRational hXpos β hc0).deriv] at hc_deriv
    linarith [(div_eq_zero_iff.mp hc_deriv).resolve_right (by positivity : (c + 1) ^ 2 ≠ 0)]
  have hmono := strictMonoOn_lambdaDerivRatio hN hX hβ
  refine ⟨hc_ratio ▸ hmono hc0 hΛ.le hc_mem.2, strictAntiOn_of_deriv_neg
    (convex_Ici Λ) (hf_cont.mono (Ici_subset_Ici.mpr hΛ.le)) fun l hl ↦ ?_⟩
  rw [interior_Ici] at hl
  have hl0 : 0 ≤ l := (hΛ.trans hl).le
  rw [lambdaRHSRational_sub_lambdaLHSRational_deriv_lt_iff hXpos β hl0, ← hc_ratio]
  exact hmono hc0 hl0 (hc_mem.2.trans hl)

/-- **Lemma `thm:Lambda` (3), second case**: for $\beta > \beta_C$, there exists a unique
$\Lambda > 0$ such that $k(\Lambda) = \ell(\Lambda)$. -/
theorem existsUnique_pos_lambdaRHSRational_eq_of_betaCrit_lt {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    ∃! lam : ℝ, 0 < lam ∧ lambdaRHSRational X β lam = lambdaLHSRational lam := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hβpos : 0 < β := (betaCrit_pos hN hX).trans hβ
  let B : ℝ := 1 + (2 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β
  obtain ⟨hB1, hB_lt⟩ := lambdaRHSRational_lt_lambdaLHSRational_large hN hXpos β
  obtain ⟨t, ht_mem, ht_pos⟩ :=
    exists_pos_lt_lambdaRHSRational_sub_lambdaLHSRational hN hX hβ (zero_lt_one.trans hB1)
  have hf_cont : ContinuousOn (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l) (Icc t B) :=
    (continuousOn_lambdaRHSRational_sub_lambdaLHSRational hXpos β).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht_mem.1.le))
  obtain ⟨Λ, hΛ_mem, hΛ_root⟩ :=
    intermediate_value_Icc' ht_mem.2.le hf_cont ⟨(sub_lt_zero.mpr hB_lt).le, ht_pos.le⟩
  have hΛ_pos : 0 < Λ := ht_mem.1.trans_le hΛ_mem.1
  have hΛ_eq : lambdaRHSRational X β Λ = lambdaLHSRational Λ := sub_eq_zero.mp hΛ_root
  refine ⟨Λ, ⟨hΛ_pos, hΛ_eq⟩, fun Λ' ⟨hΛ'_pos, hΛ'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy Λ' Λ with hlt | rfl | hgt
  · have := (lambdaDerivRatio_and_antiOn_of_pos_root hN hX hβpos hΛ'_pos hΛ'_eq).2
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlt.le) hlt
    linarith [sub_eq_zero.mpr hΛ'_eq, sub_eq_zero.mpr hΛ_eq]
  · rfl
  · have := (lambdaDerivRatio_and_antiOn_of_pos_root hN hX hβpos hΛ_pos hΛ_eq).2
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
    linarith [sub_eq_zero.mpr hΛ'_eq, sub_eq_zero.mpr hΛ_eq]

/-- At any positive root $\Lambda > 0$ of $k(\Lambda) = \ell(\Lambda)$, $h(\Lambda) > 1/2$. -/
theorem one_half_lt_lambdaDerivRatio_of_root {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : 0 < β) {Λ : ℝ} (hΛ : 0 < Λ)
    (hroot : lambdaRHSRational X β Λ = lambdaLHSRational Λ) :
    1 / 2 < lambdaDerivRatio X β Λ :=
  (lambdaDerivRatio_and_antiOn_of_pos_root hN hX hβ hΛ hroot).1

/-- At any positive root $\Lambda > 0$ of $k(\Lambda) = \ell(\Lambda)$,
$k'(\Lambda) - \ell'(\Lambda) < 0$. -/
theorem deriv_lambdaRHSRational_sub_lambdaLHSRational_neg_of_root {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : 0 < β) {Λ : ℝ} (hΛ : 0 < Λ)
    (hroot : lambdaRHSRational X β Λ = lambdaLHSRational Λ) :
    deriv (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l) Λ < 0 := by
  rw [lambdaRHSRational_sub_lambdaLHSRational_deriv_lt_iff
    (fun i ↦ zero_lt_one.trans (hX i)) β hΛ.le]
  exact one_half_lt_lambdaDerivRatio_of_root hN hX hβ hΛ hroot

/-- On $(0, \Lambda)$, $\ell(\lambda) < k(\lambda)$ when $\beta > \beta_C$. -/
theorem lambdaLHSRational_lt_lambdaRHSRational_of_lt {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) {Λ lam : ℝ} (hΛ : 0 < Λ)
    (hroot : lambdaRHSRational X β Λ = lambdaLHSRational Λ) (hlam0 : 0 < lam) (hlam : lam < Λ) :
    lambdaLHSRational lam < lambdaRHSRational X β lam := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  by_contra hle; push Not at hle
  obtain ⟨t, ht_mem, ht_pos⟩ :=
    exists_pos_lt_lambdaRHSRational_sub_lambdaLHSRational hN hX hβ hlam0
  have hf_cont :
      ContinuousOn (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l) (Icc t lam) :=
    (continuousOn_lambdaRHSRational_sub_lambdaLHSRational hXpos β).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht_mem.1.le))
  obtain ⟨r, hr_mem, hr_root⟩ :=
    intermediate_value_Icc' ht_mem.2.le hf_cont ⟨sub_nonpos.mpr hle, ht_pos.le⟩
  exact (hr_mem.2.trans_lt hlam).ne
    ((existsUnique_pos_lambdaRHSRational_eq_of_betaCrit_lt hN hX hβ).unique
      ⟨ht_mem.1.trans_le hr_mem.1, sub_eq_zero.mp hr_root⟩ ⟨hΛ, hroot⟩)

/-- On $(\Lambda, \infty)$, $k(\lambda) < \ell(\lambda)$. -/
theorem lambdaRHSRational_lt_lambdaLHSRational_of_gt {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : 0 < β) {Λ lam : ℝ} (hΛ : 0 < Λ)
    (hroot : lambdaRHSRational X β Λ = lambdaLHSRational Λ) (hlam : Λ < lam) :
    lambdaRHSRational X β lam < lambdaLHSRational lam := by
  have hlt := (lambdaDerivRatio_and_antiOn_of_pos_root hN hX hβ hΛ hroot).2
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlam.le) hlam
  linarith [sub_eq_zero.mpr hroot]

/-! ### Canonical Definition and API of `profileLambda` -/

/-- Profile locus $\Lambda(\beta)$ (Eq. `eq:Lambda_beta`): $0$ for $\beta \le \beta_C$, and the
unique positive solution of $k(\lambda) = \ell(\lambda)$ for $\beta > \beta_C$. -/
noncomputable def profileLambda {N : ℕ} (X : Fin N → ℝ) (β : ℝ) : ℝ :=
  if betaCrit X < β then
    Classical.epsilon
      fun lam : ℝ ↦ 0 < lam ∧ lambdaRHSRational X β lam = lambdaLHSRational lam
  else 0

/-- Definitional equation for `profileLambda`. -/
theorem profileLambda_def {N : ℕ} (X : Fin N → ℝ) (β : ℝ) :
    profileLambda X β = if betaCrit X < β then Classical.epsilon
        fun lam : ℝ ↦ 0 < lam ∧ lambdaRHSRational X β lam = lambdaLHSRational lam
      else 0 := by
  unfold profileLambda; rfl

private lemma profileLambda_spec {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i)
    {β : ℝ} (hβ : betaCrit X < β) :
    0 < profileLambda X β ∧
      lambdaRHSRational X β (profileLambda X β) = lambdaLHSRational (profileLambda X β) := by
  rw [profileLambda_def, ite_eq_left hβ]
  exact Classical.epsilon_spec
    (existsUnique_pos_lambdaRHSRational_eq_of_betaCrit_lt hN hX hβ).exists

/-- For $\beta \le \beta_C$, $\Lambda(\beta) = 0$. -/
theorem profileLambda_of_le_betaCrit {N : ℕ} (X : Fin N → ℝ) {β : ℝ} (hβ : β ≤ betaCrit X) :
    profileLambda X β = 0 := by
  rw [profileLambda_def]; exact ite_eq_right fun h ↦ absurd h (not_lt_of_ge hβ)

/-- At the critical threshold $\beta = \beta_C$, $\Lambda(\beta_C) = 0$. -/
@[simp]
theorem profileLambda_betaCrit {N : ℕ} (X : Fin N → ℝ) :
    profileLambda X (betaCrit X) = 0 :=
  profileLambda_of_le_betaCrit X le_rfl

/-- Positivity of $\Lambda(\beta)$ for $\beta > \beta_C$. -/
theorem profileLambda_pos {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i)
    {β : ℝ} (hβ : betaCrit X < β) :
    0 < profileLambda X β :=
  (profileLambda_spec hN hX hβ).1

/-- Non-negativity of $\Lambda(\beta)$ for all $\beta \in \mathbb{R}$. -/
theorem profileLambda_nonneg {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) (β : ℝ) :
    0 ≤ profileLambda X β :=
  (le_or_gt β (betaCrit X)).elim (fun h ↦ (profileLambda_of_le_betaCrit X h).ge)
    fun h ↦ (profileLambda_pos hN hX h).le

/-- $\Lambda(\beta)$ solves $k(\Lambda(\beta)) = \ell(\Lambda(\beta))$ for all $\beta$. -/
theorem lambdaRHSRational_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (β : ℝ) :
    lambdaRHSRational X β (profileLambda X β) = lambdaLHSRational (profileLambda X β) := by
  by_cases hβ : betaCrit X < β
  · exact (profileLambda_spec hN hX hβ).2
  · rw [profileLambda_of_le_betaCrit X (not_lt.mp hβ),
      lambdaRHSRational_zero hN (fun i ↦ zero_lt_one.trans (hX i)) β, lambdaLHSRational_zero]

/-- For $\beta > \beta_C$, $\Lambda(\beta)$ annihilates `mleScoreLambda X 1 · β`. -/
theorem mleScoreLambda_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    mleScoreLambda X 1 (profileLambda X β) β = 0 := by
  rw [mleScoreLambda_eq_lambdaRHSRational_sub (fun i ↦ zero_lt_one.trans (hX i))
    (profileLambda_pos hN hX hβ) β, lambdaRHSRational_profileLambda hN hX β, sub_self]

/-- Uniqueness of the positive root $\Lambda(\beta)$ for any $\beta > 0$. -/
theorem profileLambda_unique {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (heq : lambdaRHSRational X β lam = lambdaLHSRational lam) :
    lam = profileLambda X β := by
  by_cases hcrit : betaCrit X < β
  · exact (existsUnique_pos_lambdaRHSRational_eq_of_betaCrit_lt hN hX hcrit).unique ⟨hlam, heq⟩
      (profileLambda_spec hN hX hcrit)
  · exact absurd (eq_zero_of_lambdaRHSRational_eq_of_le_betaCrit hN hX hβ (not_lt.mp hcrit)
      hlam.le heq) hlam.ne'

/-- On $(0, \Lambda(\beta))$, $\ell(\lambda) < k(\lambda)$ for $\beta > \beta_C$. -/
theorem lambdaLHSRational_lt_lambdaRHSRational_of_lt_profileLambda {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ : betaCrit X < β)
    (hlam0 : 0 < lam) (hlam : lam < profileLambda X β) :
    lambdaLHSRational lam < lambdaRHSRational X β lam :=
  lambdaLHSRational_lt_lambdaRHSRational_of_lt hN hX hβ (profileLambda_pos hN hX hβ)
    (lambdaRHSRational_profileLambda hN hX β) hlam0 hlam

/-- On $(\Lambda(\beta), \infty)$, $k(\lambda) < \ell(\lambda)$ for $\beta > \beta_C$. -/
theorem lambdaRHSRational_lt_lambdaLHSRational_of_profileLambda_lt {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ : betaCrit X < β)
    (hlam : profileLambda X β < lam) :
    lambdaRHSRational X β lam < lambdaLHSRational lam :=
  lambdaRHSRational_lt_lambdaLHSRational_of_gt hN hX ((betaCrit_pos hN hX).trans hβ)
    (profileLambda_pos hN hX hβ) (lambdaRHSRational_profileLambda hN hX β) hlam

/-- Sign of `mleScoreLambda` on $(0, \Lambda(\beta))$ for $\beta > \beta_C$. -/
theorem mleScoreLambda_pos_of_lt_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ : betaCrit X < β)
    (hlam0 : 0 < lam) (hlam : lam < profileLambda X β) :
    0 < mleScoreLambda X 1 lam β := by
  rw [mleScoreLambda_eq_lambdaRHSRational_sub (fun i ↦ zero_lt_one.trans (hX i)) hlam0 β, sub_pos]
  exact lambdaLHSRational_lt_lambdaRHSRational_of_lt_profileLambda hN hX hβ hlam0 hlam

/-- Sign of `mleScoreLambda` on $(\Lambda(\beta), \infty)$ for $\beta > \beta_C$. -/
theorem mleScoreLambda_neg_of_profileLambda_lt {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ : betaCrit X < β)
    (hlam : profileLambda X β < lam) :
    mleScoreLambda X 1 lam β < 0 := by
  have hpos : 0 < lam := (profileLambda_pos hN hX hβ).trans hlam
  rw [mleScoreLambda_eq_lambdaRHSRational_sub (fun i ↦ zero_lt_one.trans (hX i)) hpos β, sub_neg]
  exact lambdaRHSRational_lt_lambdaLHSRational_of_profileLambda_lt hN hX hβ hlam

/-- At $\Lambda(\beta)$ for $\beta > \beta_C$, $h(\Lambda(\beta)) > 1/2$. -/
theorem one_half_lt_lambdaDerivRatio_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    1 / 2 < lambdaDerivRatio X β (profileLambda X β) :=
  one_half_lt_lambdaDerivRatio_of_root hN hX ((betaCrit_pos hN hX).trans hβ)
    (profileLambda_pos hN hX hβ) (lambdaRHSRational_profileLambda hN hX β)

/-- At $\Lambda(\beta)$ for $\beta > \beta_C$, $(k - \ell)'(\Lambda(\beta)) < 0$. -/
theorem deriv_lambdaRHSRational_sub_lambdaLHSRational_neg {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    deriv (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l) (profileLambda X β) < 0 :=
  deriv_lambdaRHSRational_sub_lambdaLHSRational_neg_of_root hN hX
    ((betaCrit_pos hN hX).trans hβ) (profileLambda_pos hN hX hβ)
    (lambdaRHSRational_profileLambda hN hX β)

/-! ### Continuity and Ostrowski Root Continuity (Lemma `thm:Lambda` (4)–(5)) -/

private lemma continuousAt_lambdaRHSRational_joint {N : ℕ} {X₀ : Fin N → ℝ}
    (hX₀ : ∀ i, 0 < X₀ i) (β₀ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousAt (fun p : (Fin N → ℝ) × ℝ ↦ lambdaRHSRational p.1 p.2 lam) (X₀, β₀) := by
  have hsum : ContinuousAt (fun p : (Fin N → ℝ) × ℝ ↦
      ∑ i : Fin N, (p.1 i) ^ p.2 / (lam + (p.1 i) ^ p.2)) (X₀, β₀) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hrpow : ContinuousAt (fun p : (Fin N → ℝ) × ℝ ↦ (p.1 i) ^ p.2) (X₀, β₀) :=
      ((continuous_apply i).comp continuous_fst).continuousAt.rpow continuous_snd.continuousAt
        (Or.inl (hX₀ i).ne')
    exact hrpow.div (continuousAt_const.add hrpow) (by linarith [Real.rpow_pos_of_pos (hX₀ i) β₀])
  simp_rw [lambdaRHSRational_def]; exact continuousAt_const.mul hsum

/-- Joint continuity of $(X, \beta) \mapsto \Lambda(X, \beta)$ on
$\{X : \mathrm{Fin}\, N \to \mathbb{R} \mid \forall i,\, 1 < X_i\} \times (0, \infty)$. -/
theorem continuousAt_profileLambda_joint {N : ℕ} (hN : 0 < N) {X₀ : Fin N → ℝ}
    (hX₀ : ∀ i, 1 < X₀ i) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ContinuousAt (fun p : (Fin N → ℝ) × ℝ ↦ profileLambda p.1 p.2) (X₀, β₀) := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let Λ₀ : ℝ := profileLambda X₀ β₀
  have hΛ₀ : 0 ≤ Λ₀ := profileLambda_nonneg hN hX₀ β₀
  let s : Set ((Fin N → ℝ) × ℝ) := (⋂ i : Fin N, (fun X : Fin N → ℝ ↦ X i) ⁻¹' Ioi 1) ×ˢ Ioi 0
  have hs_open : IsOpen s :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)).prod isOpen_Ioi
  have hcont (l : ℝ) (hl : 0 ≤ l) : ContinuousAt (fun p : (Fin N → ℝ) × ℝ ↦
      lambdaRHSRational p.1 p.2 l - lambdaLHSRational l) (X₀, β₀) :=
    (continuousAt_lambdaRHSRational_joint (fun i ↦ zero_lt_one.trans (hX₀ i)) β₀ hl).sub
      (continuousAt_const (y := lambdaLHSRational l))
  let b : ℝ := Λ₀ + ε / 2
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hb_sign0 : lambdaRHSRational X₀ β₀ b - lambdaLHSRational b < 0 := sub_neg.mpr <|
    (lt_or_ge (betaCrit X₀) β₀).elim
      (fun h ↦ lambdaRHSRational_lt_lambdaLHSRational_of_profileLambda_lt hN hX₀ h
        (by dsimp [b, Λ₀]; linarith))
      (fun h ↦ lambdaRHSRational_lt_lambdaLHSRational_of_le_betaCrit hN hX₀ hβ₀ h hb_pos)
  have hev_upper : ∀ᶠ p in 𝓝 (X₀, β₀), p ∈ s → profileLambda p.1 p.2 < Λ₀ + ε := by
    filter_upwards [(tendsto_order.mp (hcont b hb_pos.le).tendsto).2 0 hb_sign0] with p hp hps
    by_cases hcrit : betaCrit p.1 < p.2
    · by_contra hge; push Not at hge
      linarith [lambdaLHSRational_lt_lambdaRHSRational_of_lt_profileLambda hN
        (Set.mem_iInter.mp hps.1) hcrit hb_pos (by dsimp [b]; linarith)]
    · rw [profileLambda_of_le_betaCrit p.1 (not_lt.mp hcrit)]; linarith
  have hev_lower : ∀ᶠ p in 𝓝 (X₀, β₀), p ∈ s → Λ₀ - ε < profileLambda p.1 p.2 := by
    by_cases hΛ₀_eq : Λ₀ = 0
    · filter_upwards with p hps; rw [hΛ₀_eq]
      linarith [profileLambda_nonneg hN (Set.mem_iInter.mp hps.1) p.2]
    · have hΛ₀_pos : 0 < Λ₀ := lt_of_le_of_ne hΛ₀ (Ne.symm hΛ₀_eq)
      have hcrit0 : betaCrit X₀ < β₀ :=
        by_contra fun hle ↦ hΛ₀_eq (profileLambda_of_le_betaCrit X₀ (not_lt.mp hle))
      let a : ℝ := max (Λ₀ / 2) (Λ₀ - ε / 2)
      have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hΛ₀_pos) (le_max_left _ _)
      have ha_sign0 : 0 < lambdaRHSRational X₀ β₀ a - lambdaLHSRational a := sub_pos.mpr
        (lambdaLHSRational_lt_lambdaRHSRational_of_lt_profileLambda hN hX₀ hcrit0 ha_pos
          (max_lt (half_lt_self hΛ₀_pos) (by linarith)))
      filter_upwards [(tendsto_order.mp (hcont a ha_pos.le).tendsto).1 0 ha_sign0] with p hp hps
      have hX1 : ∀ i, 1 < p.1 i := Set.mem_iInter.mp hps.1
      have hcrit : betaCrit p.1 < p.2 := by_contra fun hle ↦ by
        linarith [lambdaRHSRational_lt_lambdaLHSRational_of_le_betaCrit hN hX1 hps.2
          (not_lt.mp hle) ha_pos]
      by_contra hle; push Not at hle
      have hlt : profileLambda p.1 p.2 < a := lt_of_le_of_lt (by linarith)
        (lt_of_lt_of_le (by linarith) (le_max_right (Λ₀ / 2) (Λ₀ - ε / 2)))
      linarith [lambdaRHSRational_lt_lambdaLHSRational_of_profileLambda_lt hN hX1 hcrit hlt]
  filter_upwards [hs_open.mem_nhds ⟨Set.mem_iInter.mpr hX₀, hβ₀⟩, hev_upper, hev_lower] with
    p hps hu hl
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hl hps], by linarith [hu hps]⟩

/-- **Lemma `thm:Lambda` (4)**: continuity of `profileLambda · β` in $X$ at $X_0$ ($X_{0,i} > 1$)
for fixed $\beta > 0$. -/
theorem continuousAt_profileLambda_sample {N : ℕ} (hN : 0 < N) {X₀ : Fin N → ℝ}
    (hX₀ : ∀ i, 1 < X₀ i) {β : ℝ} (hβ : 0 < β) :
    ContinuousAt (fun X : Fin N → ℝ ↦ profileLambda X β) X₀ :=
  (continuousAt_profileLambda_joint hN hX₀ hβ).comp (f := fun X : Fin N → ℝ ↦ (X, β))
    (continuousAt_id.prodMk continuousAt_const)

/-- **Lemma `thm:Lambda` (4)**: `ContinuousWithinAt` version in $X$ for fixed $\beta > 0$. -/
theorem continuousWithinAt_profileLambda_sample {N : ℕ} (hN : 0 < N) {X₀ : Fin N → ℝ}
    (hX₀ : ∀ i, 1 < X₀ i) {β : ℝ} (hβ : 0 < β) (s : Set (Fin N → ℝ)) :
    ContinuousWithinAt (fun X : Fin N → ℝ ↦ profileLambda X β) s X₀ :=
  (continuousAt_profileLambda_sample hN hX₀ hβ).continuousWithinAt

/-- **Lemma `thm:Lambda` (4)**: continuity in $X$ on $\{X \mid \forall i,\, 1 < X_i\}$ for
fixed $\beta > 0$. -/
theorem continuousOn_profileLambda_sample {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun X : Fin N → ℝ ↦ profileLambda X β) {X | ∀ i, 1 < X i} :=
  fun _ hX ↦ (continuousAt_profileLambda_sample hN hX hβ).continuousWithinAt

/-- Continuity of $\beta \mapsto \Lambda(\beta)$ at any $\beta_0 > 0$. -/
theorem continuousAt_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ContinuousAt (profileLambda X) β₀ :=
  (continuousAt_profileLambda_joint hN hX hβ₀).comp (continuousAt_const.prodMk continuousAt_id)

/-- **Lemma `thm:Lambda` (5)**: continuity of $\beta \mapsto \Lambda(\beta)$ on $(0, \infty)$. -/
theorem continuousOn_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) :
    ContinuousOn (profileLambda X) (Ioi 0) :=
  fun _ hβ ↦ (continuousAt_profileLambda hN hX hβ).continuousWithinAt

/-- **Lemma `thm:Lambda` (5), right-hand limit at $\beta_C$**:
$\lim_{\beta \to \beta_C^+} \Lambda(\beta) = 0$. -/
theorem tendsto_profileLambda_betaCrit_right {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) :
    Tendsto (profileLambda X) (𝓝[>] (betaCrit X)) (𝓝 0) := by
  rw [← profileLambda_betaCrit X]
  exact (continuousAt_profileLambda hN hX (betaCrit_pos hN hX)).mono_left nhdsWithin_le_nhds

/-- Auxiliary polynomial $p(\lambda)$ obtained by clearing denominators in $k(\lambda) -
\ell(\lambda)$ (Eq. `eq:aux_funct_poly`). -/
noncomputable def clearedMlePoly {N : ℕ} (X : Fin N → ℝ) (β : ℝ) : Polynomial ℝ :=
  Polynomial.C (2 / (N : ℝ)) *
      ∑ i : Fin N, Polynomial.C ((X i) ^ β) * (Polynomial.X + 1) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C ((X j) ^ β)) -
    (Polynomial.X + 2) * ∏ j : Fin N, (Polynomial.X + Polynomial.C ((X j) ^ β))

/-- Definitional equation for `clearedMlePoly`. -/
theorem clearedMlePoly_def {N : ℕ} (X : Fin N → ℝ) (β : ℝ) :
    clearedMlePoly X β =
      Polynomial.C (2 / (N : ℝ)) *
          ∑ i : Fin N, Polynomial.C ((X i) ^ β) * (Polynomial.X + 1) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C ((X j) ^ β)) -
        (Polynomial.X + 2) * ∏ j : Fin N, (Polynomial.X + Polynomial.C ((X j) ^ β)) := by
  unfold clearedMlePoly; rfl

/-- `clearedMlePoly X β` has degree exactly $N + 1$. -/
theorem clearedMlePoly_degree {N : ℕ} (X : Fin N → ℝ) (β : ℝ) :
    (clearedMlePoly X β).degree = (N + 1 : ℕ) := by
  have hpd (s : Finset (Fin N)) :
      (∏ j ∈ s, (Polynomial.X + Polynomial.C ((X j) ^ β))).degree =
        ((s.card : ℕ) : WithBot ℕ) := by
    have hm : (∏ j ∈ s, (Polynomial.X + Polynomial.C ((X j) ^ β))).Monic :=
      Polynomial.monic_prod_of_monic s _ fun j _ ↦ Polynomial.monic_X_add_C _
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,
      Polynomial.natDegree_prod_of_monic s _ fun j _ ↦ Polynomial.monic_X_add_C _]; simp
  have hX2 : (Polynomial.X + 2 : Polynomial ℝ).degree = ((1 : ℕ) : WithBot ℕ) := by
    simpa only [← Polynomial.C_ofNat, Nat.cast_one] using Polynomial.degree_X_add_C (2 : ℝ)
  have hB_deg : ((Polynomial.X + 2) *
      ∏ j : Fin N, (Polynomial.X + Polynomial.C ((X j) ^ β))).degree = (N + 1 : ℕ) := by
    rw [Polynomial.degree_mul, hX2, hpd, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_add, add_comm]
  have hA_deg : (Polynomial.C (2 / (N : ℝ)) *
      ∑ i : Fin N, Polynomial.C ((X i) ^ β) * (Polynomial.X + 1) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C ((X j) ^ β))).degree ≤
      (N : ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le
      (Polynomial.degree_sum_le _ _)).trans ?_)
    rw [zero_add, Finset.sup_le_iff]; intro i _
    have h2 : (Polynomial.X + 1 : Polynomial ℝ).degree ≤ (1 : ℕ) := by
      rw [← map_one Polynomial.C, Polynomial.degree_X_add_C, Nat.cast_one]
    have hN0 : 0 < N := Fin.pos i
    refine ((Polynomial.degree_mul_le _ _).trans (add_le_add
      ((Polynomial.degree_mul_le _ _).trans (add_le_add Polynomial.degree_C_le h2))
      (hpd _).le)).trans_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      zero_add, ← Nat.cast_add]; congr 1; omega
  rw [clearedMlePoly_def]
  exact (Polynomial.degree_sub_eq_right_of_degree_lt (lt_of_le_of_lt hA_deg
    (hB_deg ▸ WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N)))).trans hB_deg

/-- `clearedMlePoly X β` has natural degree `N + 1`. -/
theorem clearedMlePoly_natDegree {N : ℕ} (X : Fin N → ℝ) (β : ℝ) :
    (clearedMlePoly X β).natDegree = N + 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (clearedMlePoly_degree X β)

/-- `clearedMlePoly X β` is nonzero. -/
theorem clearedMlePoly_ne_zero {N : ℕ} (X : Fin N → ℝ) (β : ℝ) :
    clearedMlePoly X β ≠ 0 := fun h0 ↦ by
  have hd := clearedMlePoly_degree X β; rw [h0, Polynomial.degree_zero] at hd
  exact WithBot.bot_ne_coe hd

/-- Evaluation of `clearedMlePoly` via $k(\lambda) - \ell(\lambda)$ for $\lambda \ge 0$. -/
theorem clearedMlePoly_eval_eq {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i) (β : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (clearedMlePoly X β).eval lam =
      (lambdaRHSRational X β lam - lambdaLHSRational lam) *
        ((lam + 1) * ∏ j : Fin N, (lam + (X j) ^ β)) := by
  have hden (j : Fin N) : lam + (X j) ^ β ≠ 0 := by linarith [Real.rpow_pos_of_pos (hX j) β]
  have hprod (i : Fin N) : (lam + (X i) ^ β) * ∏ j ∈ Finset.univ.erase i, (lam + (X j) ^ β) =
      ∏ j : Fin N, (lam + (X j) ^ β) :=
    Finset.mul_prod_erase Finset.univ (fun j ↦ lam + (X j) ^ β) (Finset.mem_univ i)
  rw [clearedMlePoly_def, lambdaRHSRational_def, lambdaLHSRational_def, sub_mul]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_finsetSum,
    Polynomial.eval_prod]
  congr 1
  · rw [mul_assoc, Finset.sum_mul]
    exact (congrArg ((2 / (N : ℝ)) * ·)
      (Finset.sum_congr rfl fun i _ ↦ by rw [← hprod i]; field_simp [hden i])).symm
  · rw [← mul_assoc, show (1 + 1 / (lam + 1)) * (lam + 1) = lam + 2 from by
      field_simp [(by linarith : lam + 1 ≠ 0)]; ring]

/-- $\Lambda(\beta)$ is a root of `clearedMlePoly X β` for every $\beta \in \mathbb{R}$. -/
theorem clearedMlePoly_eval_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (β : ℝ) :
    (clearedMlePoly X β).eval (profileLambda X β) = 0 := by
  rw [clearedMlePoly_eval_eq (fun i ↦ zero_lt_one.trans (hX i)) β (profileLambda_nonneg hN hX β),
    lambdaRHSRational_profileLambda hN hX β, sub_self, zero_mul]

section PolyCoeffContinuity

private lemma continuousAt_coeff_C {B : Type*} [TopologicalSpace B] {c : B → ℝ} {x₀ : B}
    (hc : ContinuousAt c x₀) (i : ℕ) :
    ContinuousAt (fun x ↦ (Polynomial.C (c x)).coeff i) x₀ := by
  simp only [Polynomial.coeff_C]; split_ifs; exacts [hc, continuousAt_const]

private lemma continuousAt_coeff_mul {B : Type*} [TopologicalSpace B] {P Q : B → Polynomial ℝ}
    {x₀ : B} (hP : ∀ i, ContinuousAt (fun x ↦ (P x).coeff i) x₀)
    (hQ : ∀ i, ContinuousAt (fun x ↦ (Q x).coeff i) x₀) (i : ℕ) :
    ContinuousAt (fun x ↦ (P x * Q x).coeff i) x₀ := by
  simp only [Polynomial.coeff_mul]
  exact tendsto_finsetSum (Finset.antidiagonal i) fun ab _ ↦ (hP ab.1).mul (hQ ab.2)

private lemma continuousAt_coeff_prod {B ι : Type*} [TopologicalSpace B]
    (s : Finset ι) {P : ι → B → Polynomial ℝ} {x₀ : B}
    (hP : ∀ j ∈ s, ∀ i, ContinuousAt (fun x ↦ (P j x).coeff i) x₀) :
    ∀ i, ContinuousAt (fun x ↦ (∏ j ∈ s, P j x).coeff i) x₀ := by
  classical
  induction s using Finset.induction with
  | empty => intro i; simp [continuousAt_const]
  | @insert a t ha ih =>
    intro i; simp_rw [Finset.prod_insert ha]
    exact continuousAt_coeff_mul (hP a (Finset.mem_insert_self a t))
      (ih fun j hj k ↦ hP j (Finset.mem_insert_of_mem hj) k) i

private lemma continuousAt_coeff_clearedMlePoly_joint {N : ℕ} {X₀ : Fin N → ℝ}
    (hX₀ : ∀ i, 0 < X₀ i) (β₀ : ℝ) (i : ℕ) :
    ContinuousAt (fun p : (Fin N → ℝ) × ℝ ↦ (clearedMlePoly p.1 p.2).coeff i) (X₀, β₀) := by
  have hrpow (j : Fin N) : ContinuousAt (fun p : (Fin N → ℝ) × ℝ ↦ (p.1 j) ^ p.2) (X₀, β₀) :=
    ((continuous_apply j).comp continuous_fst).continuousAt.rpow continuous_snd.continuousAt
      (Or.inl (hX₀ j).ne')
  have hlin (j : Fin N) (k : ℕ) : ContinuousAt (fun p : (Fin N → ℝ) × ℝ ↦
      (Polynomial.X + Polynomial.C ((p.1 j) ^ p.2)).coeff k) (X₀, β₀) := by
    simp only [Polynomial.coeff_add]
    exact continuousAt_const.add (continuousAt_coeff_C (hrpow j) k)
  simp_rw [clearedMlePoly_def, Polynomial.coeff_sub]
  refine ContinuousAt.sub (continuousAt_coeff_mul (fun _ ↦ continuousAt_const) (fun k ↦ ?_) i)
    (continuousAt_coeff_mul (fun _ ↦ continuousAt_const)
      (continuousAt_coeff_prod Finset.univ fun j _ ↦ hlin j) i)
  simp only [Polynomial.finsetSum_coeff]
  exact tendsto_finsetSum Finset.univ fun m _ ↦ continuousAt_coeff_mul
    (continuousAt_coeff_mul (continuousAt_coeff_C (hrpow m)) (fun _ ↦ continuousAt_const))
    (continuousAt_coeff_prod (Finset.univ.erase m) fun j _ ↦ hlin j) k

private lemma eventually_rel_roots_clearedMlePoly_comp {N : ℕ} {B : Type*} [TopologicalSpace B]
    {g : B → (Fin N → ℝ) × ℝ} {x₀ : B} (hg : ContinuousAt g x₀)
    (hgX : ∀ i, 0 < (g x₀).1 i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀,
      ((clearedMlePoly (g x₀).1 (g x₀).2).map Complex.ofRealHom).roots.Rel
        (fun z w ↦ ‖z - w‖ < ε)
        ((clearedMlePoly (g x).1 (g x).2).map Complex.ofRealHom).roots := by
  let F : B → Polynomial ℂ := fun x ↦ (clearedMlePoly (g x).1 (g x).2).map Complex.ofRealHom
  have hF : ∀ i ≤ N + 1, ContinuousAt (fun x ↦ (F x).coeff i) x₀ := fun i _ ↦ by
    simp only [F, Polynomial.coeff_map, Complex.ofRealHom_eq_coe]
    exact Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_coeff_clearedMlePoly_joint hgX (g x₀).2 i).comp (f := g) hg)
  exact Polynomial.eventually_rel_roots_norm_sub_lt hF (Eventually.of_forall fun x ↦ by
    rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective, clearedMlePoly_degree]) hε

end PolyCoeffContinuity

/-- **Lemma `thm:Lambda` (4), Ostrowski root continuity**: for fixed $\beta \in \mathbb{R}$,
the complex root multiset of `clearedMlePoly X β` varies continuously with $X$ near $X_0$. -/
theorem eventually_rel_roots_clearedMlePoly_sample {N : ℕ} {X₀ : Fin N → ℝ}
    (hX₀ : ∀ i, 0 < X₀ i) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in 𝓝 X₀,
      ((clearedMlePoly X₀ β).map Complex.ofRealHom).roots.Rel (fun z w ↦ ‖z - w‖ < ε)
        ((clearedMlePoly X β).map Complex.ofRealHom).roots :=
  eventually_rel_roots_clearedMlePoly_comp (g := fun X : Fin N → ℝ ↦ (X, β))
    (continuousAt_id.prodMk continuousAt_const) hX₀ hε

/-- **Lemma `thm:Lambda` (5), Ostrowski root continuity**: for fixed positive $X$, the
complex root multiset of `clearedMlePoly X β` varies continuously with $\beta$ near $\beta_0$. -/
theorem eventually_rel_roots_clearedMlePoly_beta {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 0 < X i) (β₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝 β₀,
      ((clearedMlePoly X β₀).map Complex.ofRealHom).roots.Rel (fun z w ↦ ‖z - w‖ < ε)
        ((clearedMlePoly X β).map Complex.ofRealHom).roots :=
  eventually_rel_roots_clearedMlePoly_comp (g := fun β : ℝ ↦ (X, β))
    (continuousAt_const.prodMk continuousAt_id) hX hε

/-! ### Simple Root Property, Second-Order Condition, and Analyticity (Unlabelled Lemma) -/

/-- **Unlabelled Lemma (1), derivative non-vanishing**: for $\beta > \beta_C$,
$p'(\Lambda(\beta)) < 0$. -/
theorem clearedMlePoly_deriv_profileLambda_lt_zero {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    (Polynomial.derivative (clearedMlePoly X β)).eval (profileLambda X β) < 0 := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  let Λ : ℝ := profileLambda X β
  have hΛ : 0 < Λ := profileLambda_pos hN hX hβ
  let g : ℝ → ℝ := fun l ↦ (l + 1) * ∏ j : Fin N, (l + (X j) ^ β)
  have hf_deriv := hasDerivAt_lambdaRHSRational_sub_lambdaLHSRational hXpos β hΛ.le
  have hg_diff : DifferentiableAt ℝ g Λ := (differentiableAt_id.add_const 1).mul
    (DifferentiableAt.fun_finsetProd fun j _ ↦ differentiableAt_id.add_const _)
  have hmul_deriv := hf_deriv.mul hg_diff.hasDerivAt
  rw [lambdaRHSRational_profileLambda hN hX β, sub_self, zero_mul, add_zero] at hmul_deriv
  rw [((clearedMlePoly X β).hasDerivAt Λ).unique (hmul_deriv.congr_of_eventuallyEq
    ((eventually_ge_nhds hΛ).mono fun l hl ↦ clearedMlePoly_eval_eq hXpos β hl))]
  refine mul_neg_of_neg_of_pos ?_ (mul_pos (by linarith)
    (Finset.prod_pos fun j _ ↦ by linarith [Real.rpow_pos_of_pos (hXpos j) β]))
  rw [← hf_deriv.deriv]; exact deriv_lambdaRHSRational_sub_lambdaLHSRational_neg hN hX hβ

/-- **Unlabelled Lemma (1)**: for $\beta > \beta_C$, $\Lambda(\beta)$ is a root of
`clearedMlePoly X β` of multiplicity $1$. -/
theorem rootMultiplicity_clearedMlePoly_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    (clearedMlePoly X β).rootMultiplicity (profileLambda X β) = 1 := by
  let p := clearedMlePoly X β; let Λ := profileLambda X β
  have hge : 1 ≤ p.rootMultiplicity Λ :=
    (Polynomial.rootMultiplicity_pos (clearedMlePoly_ne_zero X β)).mpr
      (clearedMlePoly_eval_profileLambda hN hX β)
  have hle : p.rootMultiplicity Λ - 1 ≤ 0 := by
    rw [← Polynomial.rootMultiplicity_eq_zero
      (clearedMlePoly_deriv_profileLambda_lt_zero hN hX hβ).ne]
    exact p.rootMultiplicity_sub_one_le_derivative_rootMultiplicity Λ
  change p.rootMultiplicity Λ = 1; omega

/-- **Unlabelled Lemma, Eq. `eq:secondorder`**: at $\Lambda(\beta)$ for $\beta > \beta_C$,
$\frac{1}{(\Lambda(\beta) + 1)^2} < \frac{2}{N} \sum_{i=1}^N \frac{X_i^\beta}{(\Lambda(\beta) +
X_i^\beta)^2}$. -/
theorem second_order_profileLambda_pos {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    1 / (profileLambda X β + 1) ^ 2 <
      (2 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β / (profileLambda X β + (X i) ^ β) ^ 2 := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hΛ : 0 < profileLambda X β := profileLambda_pos hN hX hβ
  have hlt := (deriv_lambdaRHSRational_lt_deriv_lambdaLHSRational_iff hXpos β hΛ.le).mpr
    (one_half_lt_lambdaDerivRatio_profileLambda hN hX hβ)
  rw [(hasDerivAt_lambdaRHSRational hXpos β hΛ.le).deriv,
    (hasDerivAt_lambdaLHSRational (lam := profileLambda X β) (by linarith)).deriv] at hlt
  linarith

section Analyticity

open scoped ContDiff

private lemma isInvertible_of_ne_zero_real {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) : L.IsInvertible := by
  let g : ℝ →L[ℝ] ℝ := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_ <;>
    · ext; simp [g, smul_eq_mul, inv_mul_cancel₀ hL]

/-- **Unlabelled Lemma (2)**: $\beta \mapsto \Lambda(\beta)$ is real analytic on
$(\beta_C, \infty)$. -/
theorem analyticOnNhd_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) :
    AnalyticOnNhd ℝ (profileLambda X) (Ioi (betaCrit X)) := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  let F : ℝ × ℝ → ℝ := fun p ↦ lambdaRHSRational X p.1 p.2 - lambdaLHSRational p.2
  let s : Set (ℝ × ℝ) := Ioi (betaCrit X) ×ˢ Ioi 0
  have hs : IsOpen s := isOpen_Ioi.prod isOpen_Ioi
  have hF_smooth : ContDiffOn ℝ ω F s := by
    have hexp (i : Fin N) : ContDiffOn ℝ ω (fun p : ℝ × ℝ ↦ Real.exp (Real.log (X i) * p.1)) s :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn
    have hrpow (i : Fin N) (p : ℝ) : (X i) ^ p = Real.exp (Real.log (X i) * p) :=
      Real.rpow_def_of_pos (hXpos i) p
    simp_rw [F, lambdaRHSRational_def, hrpow, lambdaLHSRational_def]
    refine (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ (hexp i).div (contDiffOn_snd.add
      (hexp i)) fun p hp ↦ (add_pos hp.2 (Real.exp_pos _)).ne')).sub
      (contDiffOn_const.add (contDiffOn_const.div (contDiffOn_snd.add contDiffOn_const)
        fun p hp ↦ (add_pos hp.2 zero_lt_one).ne'))
  intro β₀ hβ₀
  have hΛ₀ : 0 < profileLambda X β₀ := profileLambda_pos hN hX hβ₀
  let u : ℝ × ℝ := (β₀, profileLambda X β₀)
  have hu : u ∈ s := ⟨hβ₀, hΛ₀⟩
  have hF_at : ContDiffAt ℝ ω F u := hF_smooth.contDiffAt (hs.mem_nhds hu)
  have hfderiv_slice : HasFDerivAt (fun lam ↦ F (β₀, lam))
      (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) (profileLambda X β₀) :=
    (hF_at.differentiableAt (by simp)).hasFDerivAt.comp (profileLambda X β₀)
      (((hasFDerivAt_const β₀ (profileLambda X β₀)).prodMk
        (hasFDerivAt_id (profileLambda X β₀))).congr_fderiv (by ext <;> simp))
  have hi : (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    isInvertible_of_ne_zero_real (by
      rw [hfderiv_slice.hasDerivAt.unique
        (hasDerivAt_lambdaRHSRational_sub_lambdaLHSRational hXpos β₀ hΛ₀.le)]
      exact div_ne_zero (by linarith [one_half_lt_lambdaDerivRatio_profileLambda hN hX hβ₀])
        (by positivity))
  obtain ⟨U, hU, hβ₀U, hg⟩ :=
    hF_smooth.exists_isOpen_contDiffOn_implicitFunction hs hu (by simp : (ω : ℕ∞ω) ≠ 0) hi
  let g : ℝ → ℝ := hF_at.implicitFunction (by simp : (ω : ℕ∞ω) ≠ 0) hi
  have hg_at : ContDiffAt ℝ ω g β₀ := hg.contDiffAt (hU.mem_nhds hβ₀U)
  have hg_pos : ∀ᶠ β in 𝓝 β₀, 0 < g β := (tendsto_order.mp hg_at.continuousAt.tendsto).1 0
    (by rwa [show g β₀ = profileLambda X β₀ from hF_at.implicitFunction_apply_self _ _])
  refine hg_at.analyticAt.congr ?_
  filter_upwards [hF_at.eventually_apply_implicitFunction _ _, hg_pos,
    isOpen_Ioi.mem_nhds hβ₀] with β hFβ hgβ hcrit
  rw [show F u = 0 by dsimp [F, u]; rw [lambdaRHSRational_profileLambda hN hX β₀, sub_self],
    sub_eq_zero] at hFβ
  exact profileLambda_unique hN hX ((betaCrit_pos hN hX).trans hcrit) hgβ hFβ

end Analyticity

end

end Papers.arxiv_2210_15155
