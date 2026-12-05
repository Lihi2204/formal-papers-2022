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

public import Papers.arxiv_2210_15155.ProfileLocus
public import Papers.arxiv_2210_15155.ParetoLimit

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Existence of the MLE, Master Dichotomy, and Pareto Boundary Degeneration

Formalizes the main theorems of Kreer, Kizilersu, Guscott, Schmitz, and Thomas
(`arXiv:2210.15155v1`): Theorem `thm:exist` (1)–(2), Corollary `thm:master` (1)–(2), and the
profile-score sign analysis establishing strict global optimality of the Pareto boundary point
$(0, \beta_0)$ whenever $\beta_0 \le \beta_C$.

## Main declarations

- `profileScoreBeta_neg_of_le_betaCrit`, `profilePhi_lt_betaCrit_of_le_betaCrit`: strict
  negativity of the profile $\beta$-score (`eq:master`) on $(\beta_C, \infty)$ when
  $\beta_0 \le \beta_C$.
- `exists_global_max_objectivePhi_of_betaCrit_lt_betaZero`: Theorem `thm:exist` (1), existence of
  an interior global maximum $(\hat{\lambda}, \hat{\beta}) \in (0, \infty)^2$ solving the MLE
  equations and maximizing $\ln L_{LT}(\cdot \mid \cdot; 1)$ when $\beta_C < \beta_0$.
- `objectivePhi_strict_global_max_zero_betaZero_of_le_betaCrit`,
  `exists_local_max_zero_betaZero_of_le_betaCrit`: Theorem `thm:exist` (2), strict global (hence
  local) maximization on $[0, \infty) \times (0, \infty)$ at the boundary point $(0, \beta_0)$
  when $\beta_0 \le \beta_C$.
- `exists_mle_solution_iff_betaCrit_lt_betaZero`, `mle_solution_iff_profileScoreBeta_eq_zero`,
  `not_exists_mle_solution_iff_betaZero_le_betaCrit`,
  `pareto_degeneration_of_betaZero_le_betaCrit`: Corollary `thm:master` (1)–(2), Eq.
  (`eq:master`), and Eq. (`eq:Pareto_beta0`).
- `exists_sample_betaCrit_lt_betaZero`, `exists_sample_betaZero_le_betaCrit`: explicit
  non-vacuity witnesses inhabiting both parameter regimes.

## Source correspondence

- `loglogistic_paper_final.tex`, Section 2.3, Theorem `thm:exist`
  (lines 205–241), Corollary `thm:master`, Eq. (`eq:master`), and Eq. (`eq:Pareto_beta0`)
  (lines 324–348), and Section 4.1 / Section 5.2 proofs (lines 662–693, 1084–1089).
- Note on distinctness: like `thm:Lambda` and `thm:profile`, the global/local boundary optimality
  at $(0, \beta_0)$ for $\beta_0 \le \beta_C$, the profile reduction (`eq:master`), and the
  Pareto degeneration conclusion hold for all $N \ge 1$ without requiring distinct observations,
  so those statements take `0 < N` while `thm:exist` (1) and the bidirectional equivalences in
  `thm:master` retain the essential distinctness hypothesis `∃ i j : Fin N, X i ≠ X j`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_15155

open Filter MeasureTheory ProbabilityTheory Set Topology

public section

/-! ### Strict Negativity of `profileScoreBeta` for $\beta_0 \le \beta_C < \beta$ -/

private lemma pos_of_exists_ne {N : ℕ} {X : Fin N → ℝ}
    (hdiff : ∃ i j : Fin N, X i ≠ X j) : 0 < N := by
  obtain ⟨i, j, hij⟩ := hdiff
  have hij_idx : i ≠ j := fun h ↦ hij (congrArg X h)
  have h1 : 1 < Fintype.card (Fin N) := Fintype.one_lt_card_iff.mpr ⟨i, j, hij_idx⟩
  rw [Fintype.card_fin] at h1
  omega

private lemma sum_exp_neg_gamma_mul_eq {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    ∑ i : Fin N, Real.exp (-(betaCrit X / β) * (β * Real.log (X i))) = (N : ℝ) / 2 := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hβ_pos : 0 < β := (betaCrit_pos hN hX).trans hβ
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ i : Fin N,
      Real.exp (-(betaCrit X / β) * (β * Real.log (X i))) = (X i) ^ (-betaCrit X) := by
    intro i
    have hexp : -(betaCrit X / β) * (β * Real.log (X i)) = Real.log (X i) * (-betaCrit X) := by
      field_simp [hβ_pos.ne']
    rw [hexp, ← Real.rpow_def_of_pos (hXpos i) (-betaCrit X)]
  simp_rw [hterm]
  have hmean := sampleInvPowerMean_betaCrit hN hX
  rw [sampleInvPowerMean_def] at hmean
  field_simp [hN0] at hmean ⊢
  linarith

private lemma sum_lambda_add_one_div_eq {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    ∑ i : Fin N, (profileLambda X β + 1) /
        (profileLambda X β + Real.exp (β * Real.log (X i))) =
      (N : ℝ) / 2 := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let Λ : ℝ := profileLambda X β
  have hΛ : 0 < Λ := profileLambda_pos hN hX hβ
  have hΛ1 : Λ + 1 ≠ 0 := by linarith
  have hexp : ∀ i : Fin N, Real.exp (β * Real.log (X i)) = (X i) ^ β := fun i ↦ by
    rw [mul_comm, ← Real.rpow_def_of_pos (hXpos i) β]
  simp_rw [hexp]
  have hscore := lambdaRHSRational_profileLambda hN hX β
  rw [lambdaRHSRational_def, lambdaLHSRational_def] at hscore
  have hsum_split :
      ∑ i : Fin N, (Λ + 1) / (Λ + (X i) ^ β) =
        ((Λ + 1) / Λ) * ((N : ℝ) - ∑ i : Fin N, (X i) ^ β / (Λ + (X i) ^ β)) := by
    rw [show (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) by simp, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hden : Λ + (X i) ^ β ≠ 0 := (add_pos hΛ (Real.rpow_pos_of_pos (hXpos i) β)).ne'
    field_simp [hΛ.ne', hden]
    ring
  rw [hsum_split]
  have hsub : ∑ i : Fin N, (X i) ^ β / (Λ + (X i) ^ β) =
      ((N : ℝ) / 2) * (1 + 1 / (Λ + 1)) := by
    change (2 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ β / (Λ + (X i) ^ β) = 1 + 1 / (Λ + 1) at hscore
    field_simp [hN0] at hscore ⊢
    linarith
  rw [hsub]
  field_simp [hΛ.ne', hΛ1]
  ring

private lemma one_sub_gamma_div_gamma_lt_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    (1 - betaCrit X / β) / (betaCrit X / β) < profileLambda X β := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hβc_pos : 0 < betaCrit X := betaCrit_pos hN hX
  have hβ_pos : 0 < β := hβc_pos.trans hβ
  let γ : ℝ := betaCrit X / β
  have hγ_pos : 0 < γ := div_pos hβc_pos hβ_pos
  have hγ_lt : γ < 1 := (div_lt_one hβ_pos).mpr hβ
  let Λ : ℝ := profileLambda X β
  have hΛ : 0 < Λ := profileLambda_pos hN hX hβ
  by_contra hle
  push Not at hle
  change Λ ≤ (1 - γ) / γ at hle
  have hγΛ : γ * (Λ + 1) ≤ 1 := by
    have h1 : Λ * γ ≤ 1 - γ := (le_div_iff₀ hγ_pos).mp hle
    linarith
  let h : ℝ → ℝ := fun u ↦ (Λ + Real.exp u) - Real.exp (γ * u) * (Λ + 1)
  have hh0 : h 0 = 0 := by simp [h]
  have hh_deriv : ∀ u : ℝ,
      HasDerivAt h (Real.exp u - γ * (Λ + 1) * Real.exp (γ * u)) u := by
    intro u
    have hd1 : HasDerivAt (fun x ↦ Λ + Real.exp x) (Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_add Λ
    have hd2 : HasDerivAt (fun x ↦ Real.exp (γ * x) * (Λ + 1))
        (γ * (Λ + 1) * Real.exp (γ * u)) u := by
      have hmul : HasDerivAt (fun x ↦ γ * x) γ u := by
        simpa using (hasDerivAt_id' u).const_mul γ
      convert (hmul.exp).mul_const (Λ + 1) using 1
      ring
    exact hd1.sub hd2
  have hh_mono : StrictMonoOn h (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := hu
    rw [(hh_deriv u).deriv]
    have hexp_lt : Real.exp (γ * u) < Real.exp u :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hmul_le : γ * (Λ + 1) * Real.exp (γ * u) ≤ 1 * Real.exp (γ * u) :=
      mul_le_mul_of_nonneg_right hγΛ (Real.exp_pos _).le
    linarith
  have hlt_each : ∀ i : Fin N,
      (Λ + 1) / (Λ + Real.exp (β * Real.log (X i))) <
        Real.exp (-γ * (β * Real.log (X i))) := by
    intro i
    have hv : 0 < β * Real.log (X i) := mul_pos hβ_pos (Real.log_pos (hX i))
    have hh_pos : 0 < h (β * Real.log (X i)) := by
      rw [← hh0]
      exact hh_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv.le) hv
    have hmul_lt : Real.exp (γ * (β * Real.log (X i))) * (Λ + 1) <
        Λ + Real.exp (β * Real.log (X i)) := by
      dsimp [h] at hh_pos
      linarith
    rw [neg_mul, Real.exp_neg, ← one_div,
      div_lt_div_iff₀ (by positivity) (Real.exp_pos _)]
    linarith
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hsum_lt :
      ∑ i : Fin N, (Λ + 1) / (Λ + Real.exp (β * Real.log (X i))) <
        ∑ i : Fin N, Real.exp (-γ * (β * Real.log (X i))) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt_each i
  have h1 := sum_lambda_add_one_div_eq hN hX hβ
  have h2 := sum_exp_neg_gamma_mul_eq hN hX hβ
  dsimp [γ, Λ] at hsum_lt
  linarith

private noncomputable def dVal (γ t Λ v : ℝ) : ℝ :=
  (1 / γ + t) * (1 - Real.exp (-γ * v)) * (Real.exp v + Λ) -
    (1 + t) * (Real.exp v - 1) - Λ * v

private lemma dVal_zero (γ t Λ : ℝ) : dVal γ t Λ 0 = 0 := by
  simp [dVal]

private lemma hasDerivAt_dVal {γ t Λ : ℝ} (hγ : γ ≠ 0)
    (hΛ : Λ = ((1 - γ) / γ) * Real.exp t) (u : ℝ) :
    HasDerivAt (dVal γ t Λ)
      (((1 - γ) / γ) * (Real.exp u - Real.exp t) *
        (1 - (1 + γ * t) * Real.exp (-γ * u))) u := by
  have hd_lin : HasDerivAt (fun v : ℝ ↦ -γ * v) (-γ) u := by
    simpa using (hasDerivAt_id' u).const_mul (-γ)
  have hd_fac1 : HasDerivAt (fun v : ℝ ↦ 1 - Real.exp (-γ * v))
      (γ * Real.exp (-γ * u)) u := by
    convert (hasDerivAt_const u 1).sub (hd_lin.exp) using 1
    ring
  have hd_fac2 : HasDerivAt (fun v : ℝ ↦ Real.exp v + Λ) (Real.exp u) u :=
    (Real.hasDerivAt_exp u).add_const Λ
  have hd_term1 :
      HasDerivAt (fun v : ℝ ↦ (1 / γ + t) * (1 - Real.exp (-γ * v)) * (Real.exp v + Λ))
        ((1 / γ + t) * (γ * Real.exp (-γ * u) * (Real.exp u + Λ) +
          (1 - Real.exp (-γ * u)) * Real.exp u)) u := by
    have hmul := (hd_fac1.const_mul (1 / γ + t)).mul hd_fac2
    convert hmul using 1
    ring
  have hd_term2 : HasDerivAt (fun v : ℝ ↦ (1 + t) * (Real.exp v - 1))
      ((1 + t) * Real.exp u) u :=
    ((Real.hasDerivAt_exp u).sub_const 1).const_mul (1 + t)
  have hd_term3 : HasDerivAt (fun v : ℝ ↦ Λ * v) Λ u := by
    simpa using (hasDerivAt_id' u).const_mul Λ
  have hd_all := (hd_term1.sub hd_term2).sub hd_term3
  refine hd_all.congr_deriv ?_
  rw [hΛ]
  field_simp [hγ]
  ring

private lemma dVal_pos {γ t Λ v : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t)
    (hΛ : Λ = ((1 - γ) / γ) * Real.exp t) (hv : 0 < v) :
    0 < dVal γ t Λ v := by
  let v₁ : ℝ := Real.log (1 + γ * t) / γ
  have hγt : 0 < γ * t := mul_pos hγ0 ht
  have hv₁_pos : 0 < v₁ := div_pos (Real.log_pos (by linarith)) hγ0
  have hv₁_lt : v₁ < t := by
    have hexp_lt : 1 + γ * t < Real.exp (γ * t) := by
      linarith [Real.add_one_lt_exp hγt.ne']
    have hlog_lt : Real.log (1 + γ * t) < γ * t := by
      have := Real.log_lt_log (by linarith) hexp_lt
      rwa [Real.log_exp] at this
    exact (div_lt_iff₀ hγ0).mpr (by linarith)
  have hfac_eq : ∀ u : ℝ,
      (1 + γ * t) * Real.exp (-γ * u) = Real.exp (γ * (v₁ - u)) := by
    intro u
    have hexp_v₁ : 1 + γ * t = Real.exp (γ * v₁) := by
      have hmul : γ * v₁ = Real.log (1 + γ * t) := by
        dsimp [v₁]
        field_simp [hγ0.ne']
      rw [hmul, Real.exp_log (by linarith)]
    rw [hexp_v₁, ← Real.exp_add]
    congr 1
    ring
  have hc_pos : 0 < (1 - γ) / γ := div_pos (sub_pos.mpr hγ1) hγ0
  have hd_cont : Continuous (dVal γ t Λ) := by
    refine Continuous.sub (Continuous.sub ?_ ?_) (continuous_const.mul continuous_id)
    · exact ((continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul
        (Real.continuous_exp.add continuous_const))
    · exact continuous_const.mul (Real.continuous_exp.sub continuous_const)
  have hmono1 : StrictMonoOn (dVal γ t Λ) (Icc 0 v₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 v₁) hd_cont.continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_dVal hγ0.ne' hΛ u).deriv, hfac_eq u]
    have h1 : Real.exp u - Real.exp t < 0 :=
      sub_neg.mpr (Real.exp_lt_exp.mpr (hu.2.trans hv₁_lt))
    have h2 : 1 - Real.exp (γ * (v₁ - u)) < 0 :=
      sub_neg.mpr (Real.one_lt_exp_iff.mpr (mul_pos hγ0 (sub_pos.mpr hu.2)))
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc_pos h1) h2
  have hanti2 : AntitoneOn (dVal γ t Λ) (Icc v₁ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc v₁ t) hd_cont.continuousOn
      (fun u _ ↦ (hasDerivAt_dVal hγ0.ne' hΛ u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_dVal hγ0.ne' hΛ u).deriv, hfac_eq u]
    have h1 : Real.exp u - Real.exp t < 0 := sub_neg.mpr (Real.exp_lt_exp.mpr hu.2)
    have h2 : 0 < 1 - Real.exp (γ * (v₁ - u)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hγ0 (sub_neg.mpr hu.1)))
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc_pos h1) h2).le
  have hmono3 : MonotoneOn (dVal γ t Λ) (Ici t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t) hd_cont.continuousOn
      (fun u _ ↦ (hasDerivAt_dVal hγ0.ne' hΛ u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [(hasDerivAt_dVal hγ0.ne' hΛ u).deriv, hfac_eq u]
    have h1 : 0 < Real.exp u - Real.exp t := sub_pos.mpr (Real.exp_lt_exp.mpr hu)
    have h2 : 0 < 1 - Real.exp (γ * (v₁ - u)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg hγ0 (sub_neg.mpr (hv₁_lt.trans hu))))
    exact (mul_pos (mul_pos hc_pos h1) h2).le
  let E : ℝ → ℝ := fun s ↦
    1 - γ ^ 2 + γ ^ 2 * (1 + s) * Real.exp (-s) - (1 + γ * s) * Real.exp (-γ * s)
  have hE0 : E 0 = 0 := by simp [E]
  have hE_deriv : ∀ s : ℝ,
      HasDerivAt E (γ ^ 2 * s * (Real.exp (-γ * s) - Real.exp (-s))) s := by
    intro s
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - γ ^ 2) 0 s := hasDerivAt_const s _
    have hd2 : HasDerivAt (fun x : ℝ ↦ γ ^ 2 * (1 + x) * Real.exp (-x))
        (γ ^ 2 * 1 * Real.exp (-s) + γ ^ 2 * (1 + s) * (-Real.exp (-s))) s := by
      have ha : HasDerivAt (fun x : ℝ ↦ γ ^ 2 * (1 + x)) (γ ^ 2 * 1) s :=
        ((hasDerivAt_id' s).const_add 1).const_mul (γ ^ 2)
      have hb : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
        convert (hasDerivAt_neg s).exp using 1
        ring
      exact ha.mul hb
    have hd3 : HasDerivAt (fun x : ℝ ↦ (1 + γ * x) * Real.exp (-γ * x))
        (γ * Real.exp (-γ * s) + (1 + γ * s) * (-γ * Real.exp (-γ * s))) s := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 + γ * x) γ s := by
        simpa using ((hasDerivAt_id' s).const_mul γ).const_add 1
      have hb : HasDerivAt (fun x : ℝ ↦ Real.exp (-γ * x)) (-γ * Real.exp (-γ * s)) s := by
        have hl : HasDerivAt (fun x : ℝ ↦ -γ * x) (-γ) s := by
          simpa using (hasDerivAt_id' s).const_mul (-γ)
        convert hl.exp using 1
        ring
      exact ha.mul hb
    convert (hd1.add hd2).sub hd3 using 1
    ring
  have hE_mono : StrictMonoOn E (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun s _ ↦ (hE_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := hs
    rw [(hE_deriv s).deriv]
    have hexp : Real.exp (-s) < Real.exp (-γ * s) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact mul_pos (mul_pos (sq_pos_of_pos hγ0) hs_pos) (sub_pos.mpr hexp)
  have hEt_pos : 0 < E t := by
    rw [← hE0]
    exact hE_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  have hEt_eq : γ ^ 2 * Real.exp (-t) * dVal γ t Λ t = E t := by
    dsimp [dVal, E]
    rw [hΛ, Real.exp_neg]
    field_simp [hγ0.ne', (Real.exp_pos t).ne']
    ring
  have hdVal_t_pos : 0 < dVal γ t Λ t := by
    have hpref : 0 < γ ^ 2 * Real.exp (-t) := mul_pos (sq_pos_of_pos hγ0) (Real.exp_pos _)
    nlinarith
  rcases le_or_gt v v₁ with hv1 | hv1
  · rw [← dVal_zero γ t Λ]
    exact hmono1 (mem_Icc.mpr ⟨le_rfl, hv₁_pos.le⟩) (mem_Icc.mpr ⟨hv.le, hv1⟩) hv
  · rcases le_or_gt v t with hvt | hvt
    · exact hdVal_t_pos.trans_le
        (hanti2 (mem_Icc.mpr ⟨hv1.le, hvt⟩) (mem_Icc.mpr ⟨hv₁_lt.le, le_rfl⟩) hvt)
    · exact hdVal_t_pos.trans_le
        (hmono3 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hvt.le) hvt.le)

private lemma dVal_algebraic_identity {γ t Λ v : ℝ} (hγ : γ ≠ 0)
    (hden : Real.exp v + Λ ≠ 0) :
    1 / 2 * (v * (Real.exp v - Λ) / (Real.exp v + Λ) - 1) =
      1 / 2 * (v - 1 / γ) - (1 / γ + t) * (1 / 2 - Real.exp (-γ * v)) -
        (1 + t) * ((Λ + 1) / (Λ + Real.exp v) - 1 / 2) +
        dVal γ t Λ v / (Real.exp v + Λ) := by
  dsimp [dVal]
  have hden' : Λ + Real.exp v ≠ 0 := by rwa [add_comm]
  field_simp [hγ, hden, hden']
  ring

/-- Strict negativity of the profile $\beta$-score (`eq:master`) on $(\beta_C, \infty)$ when
$\beta_0 \le \beta_C$. -/
theorem profileScoreBeta_neg_of_le_betaCrit {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (h0 : betaZero X ≤ betaCrit X) {β : ℝ} (hβ : betaCrit X < β) :
    profileScoreBeta X β < 0 := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hβc_pos : 0 < betaCrit X := betaCrit_pos hN hX
  have hβ₀_pos : 0 < betaZero X := betaZero_pos hN hX
  have hβ_pos : 0 < β := hβc_pos.trans hβ
  let γ : ℝ := betaCrit X / β
  have hγ_pos : 0 < γ := div_pos hβc_pos hβ_pos
  have hγ_lt : γ < 1 := (div_lt_one hβ_pos).mpr hβ
  let Λ : ℝ := profileLambda X β
  have hΛ_pos : 0 < Λ := profileLambda_pos hN hX hβ
  have hΛ_gt : (1 - γ) / γ < Λ := one_sub_gamma_div_gamma_lt_profileLambda hN hX hβ
  have hratio_gt : 1 < (γ / (1 - γ)) * Λ := by
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt
    have hmul := mul_lt_mul_of_pos_left hΛ_gt (div_pos hγ_pos h1γ)
    have hcancel : (γ / (1 - γ)) * ((1 - γ) / γ) = 1 := by
      field_simp [hγ_pos.ne', h1γ.ne']
    linarith
  let t : ℝ := Real.log ((γ / (1 - γ)) * Λ)
  have ht_pos : 0 < t := Real.log_pos hratio_gt
  have hΛ_eq : Λ = ((1 - γ) / γ) * Real.exp t := by
    have hexp : Real.exp t = (γ / (1 - γ)) * Λ := Real.exp_log (by linarith)
    rw [hexp]
    have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ_lt).ne'
    field_simp [hγ_pos.ne', h1γ]
  let v : Fin N → ℝ := fun i ↦ β * Real.log (X i)
  have hv_pos : ∀ i : Fin N, 0 < v i := fun i ↦ mul_pos hβ_pos (Real.log_pos (hX i))
  have hdVal_pos : ∀ i : Fin N, 0 < dVal γ t Λ (v i) :=
    fun i ↦ dVal_pos hγ_pos hγ_lt ht_pos hΛ_eq (hv_pos i)
  have hterm_pos : ∀ i : Fin N, 0 < dVal γ t Λ (v i) / (Real.exp (v i) + Λ) :=
    fun i ↦ div_pos (hdVal_pos i) (add_pos (Real.exp_pos _) hΛ_pos)
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hsum_dVal_pos : 0 < 2 * ∑ i : Fin N, dVal γ t Λ (v i) / (Real.exp (v i) + Λ) :=
    mul_pos two_pos (Finset.sum_pos (fun i _ ↦ hterm_pos i) Finset.univ_nonempty)
  have hid_sum :
      ∑ i : Fin N, (v i * (Real.exp (v i) - Λ) / (Real.exp (v i) + Λ) - 1) =
        ∑ i : Fin N, (v i - 1 / γ) -
          2 * (1 / γ + t) * ∑ i : Fin N, (1 / 2 - Real.exp (-γ * v i)) -
          2 * (1 + t) * ∑ i : Fin N, ((Λ + 1) / (Λ + Real.exp (v i)) - 1 / 2) +
          2 * ∑ i : Fin N, dVal γ t Λ (v i) / (Real.exp (v i) + Λ) := by
    have hterm : ∀ i : Fin N,
        v i * (Real.exp (v i) - Λ) / (Real.exp (v i) + Λ) - 1 =
          (v i - 1 / γ) - 2 * (1 / γ + t) * (1 / 2 - Real.exp (-γ * v i)) -
            2 * (1 + t) * ((Λ + 1) / (Λ + Real.exp (v i)) - 1 / 2) +
            2 * (dVal γ t Λ (v i) / (Real.exp (v i) + Λ)) := by
      intro i
      have hden : Real.exp (v i) + Λ ≠ 0 := (add_pos (Real.exp_pos _) hΛ_pos).ne'
      linarith [dVal_algebraic_identity (t := t) hγ_pos.ne' hden]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hzero1 : ∑ i : Fin N, (1 / 2 - Real.exp (-γ * v i)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_exp_neg_gamma_mul_eq hN hX hβ]
    ring
  have hzero2 : ∑ i : Fin N, ((Λ + 1) / (Λ + Real.exp (v i)) - 1 / 2) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_lambda_add_one_div_eq hN hX hβ]
    ring
  have hv_sum_nonneg : 0 ≤ ∑ i : Fin N, (v i - 1 / γ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hS : sampleLogSum X = (N : ℝ) / betaZero X := by
      rw [betaZero_def]
      have hS_pos : 0 < sampleLogSum X := sampleLogSum_pos hN hX
      field_simp [hS_pos.ne']
    have hv_sum : ∑ i : Fin N, v i = β * ((N : ℝ) / betaZero X) := by
      simp_rw [v, ← Finset.mul_sum, ← sampleLogSum_def, hS]
    have hγ_sum : (N : ℝ) * (1 / γ) = β * ((N : ℝ) / betaCrit X) := by
      dsimp [γ]
      field_simp [hβ_pos.ne', hβc_pos.ne']
    rw [hv_sum, hγ_sum]
    have hdiv_le : (N : ℝ) / betaCrit X ≤ (N : ℝ) / betaZero X :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) hβ₀_pos h0
    nlinarith
  have hlhs_eq :
      ∑ i : Fin N, (v i * (Real.exp (v i) - Λ) / (Real.exp (v i) + Λ) - 1) =
        -(β * profileScoreBeta X β) := by
    have hexp : ∀ i : Fin N, Real.exp (v i) = (X i) ^ β := fun i ↦ by
      dsimp [v]
      rw [mul_comm, ← Real.rpow_def_of_pos (hXpos i) β]
    have hterm : ∀ i : Fin N,
        v i * ((X i) ^ β - Λ) / ((X i) ^ β + Λ) - 1 =
          -1 - v i + 2 * (((X i) ^ β * v i) / (Λ + (X i) ^ β)) := by
      intro i
      have hden1 : (X i) ^ β + Λ ≠ 0 := (add_pos (Real.rpow_pos_of_pos (hXpos i) β) hΛ_pos).ne'
      have hden2 : Λ + (X i) ^ β ≠ 0 := by rwa [add_comm]
      field_simp [hden1, hden2]
      ring
    simp only [hexp, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [profileScoreBeta_apply]
    have hmul_sum : ∑ i : Fin N, ((X i) ^ β * v i) / (Λ + (X i) ^ β) =
        β * ∑ i : Fin N, ((X i) ^ β * Real.log (X i)) / (Λ + (X i) ^ β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [v]
      ring
    have hv_sum : ∑ i : Fin N, v i = β * ∑ i : Fin N, Real.log (X i) := by
      simp_rw [v, ← Finset.mul_sum]
    rw [hmul_sum, hv_sum]
    field_simp [hβ_pos.ne']
    ring
  rw [hlhs_eq, hzero1, hzero2, mul_zero, sub_zero, mul_zero, sub_zero] at hid_sum
  have hneg : 0 < -(β * profileScoreBeta X β) := by linarith
  nlinarith

/-- Strict decrease of the profile likelihood $\tilde{\varphi}(\beta)$ above $\beta_C$ when
$\beta_0 \le \beta_C$: $\tilde{\varphi}(\beta) < \tilde{\varphi}(\beta_C)$ for all
$\beta > \beta_C$. -/
theorem profilePhi_lt_betaCrit_of_le_betaCrit {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (h0 : betaZero X ≤ betaCrit X) {β : ℝ} (hβ : betaCrit X < β) :
    profilePhi X β < profilePhi X (betaCrit X) := by
  have hβc_pos : 0 < betaCrit X := betaCrit_pos hN hX
  have hcont : ContinuousOn (profilePhi X) (Ici (betaCrit X)) :=
    (continuousOn_profilePhi hN hX).mono fun _ hb ↦ hβc_pos.trans_le hb
  have hanti : StrictAntiOn (profilePhi X) (Ici (betaCrit X)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (betaCrit X)) hcont fun b hb ↦ ?_
    rw [interior_Ici] at hb
    rw [(hasDerivAt_profilePhi_of_betaCrit_lt hN hX hb).deriv]
    exact profileScoreBeta_neg_of_le_betaCrit hN hX h0 hb
  exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hβ.le) hβ

/-! ### Boundary Profile Optimality and Theorem `thm:exist` (1)–(2) -/

private lemma objectivePhi_zero_lt_betaZero {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : 0 < β) (hne : β ≠ betaZero X) :
    objectivePhi X 0 β < objectivePhi X 0 (betaZero X) := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hβ₀ : 0 < betaZero X := betaZero_pos hN hX
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcont : ContinuousOn (fun b ↦ objectivePhi X 0 b) (Ioi 0) :=
    (continuousOn_objectivePhi hXpos).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hb ↦ ⟨le_rfl, hb⟩
  rcases hne.lt_or_gt with hlt | hgt
  · have hmono : StrictMonoOn (fun b ↦ objectivePhi X 0 b) (Ioc 0 (betaZero X)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (betaZero X))
        (hcont.mono Ioc_subset_Ioi_self) fun b hb ↦ ?_
      rw [interior_Ioc] at hb
      rw [(hasDerivAt_objectivePhi_zero_beta hb.1).deriv]
      exact mul_pos hNpos (sub_pos.mpr ((inv_lt_inv₀ hβ₀ hb.1).mpr hb.2))
    exact hmono ⟨hβ, hlt.le⟩ ⟨hβ₀, le_rfl⟩ hlt
  · have hanti : StrictAntiOn (fun b ↦ objectivePhi X 0 b) (Ici (betaZero X)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici (betaZero X))
        (hcont.mono fun _ hb ↦ hβ₀.trans_le hb) fun b hb ↦ ?_
      rw [interior_Ici] at hb
      rw [(hasDerivAt_objectivePhi_zero_beta (hβ₀.trans hb)).deriv]
      exact mul_neg_of_pos_of_neg hNpos (sub_neg.mpr ((inv_lt_inv₀ (hβ₀.trans hb) hβ₀).mpr hb))
    exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

private lemma objectivePhi_zero_le_betaZero {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : 0 < β) :
    objectivePhi X 0 β ≤ objectivePhi X 0 (betaZero X) := by
  by_cases hne : β = betaZero X
  · rw [hne]
  · exact (objectivePhi_zero_lt_betaZero hN hX hβ hne).le

/-- **Theorem `thm:exist` (1)**: when $\beta_C < \beta_0$ and at least two observations are
distinct, $\varphi(\lambda, \beta)$ attains a global maximum on $[0, \infty) \times (0, \infty)$
at an interior point $(\hat{\lambda}, \hat{\beta}) \in (0, \infty)^2$ with
$\hat{\beta} > \beta_C$, $\hat{\lambda} = \Lambda(\hat{\beta})$, vanishing MLE scores,
vanishing profile score, and global maximization of $\ln L_{LT}(X \mid \cdot, \cdot; 1)$ on
$(0, \infty)^2$. -/
theorem exists_global_max_objectivePhi_of_betaCrit_lt_betaZero {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (hdiff : ∃ i j : Fin N, X i ≠ X j)
    (hcrit : betaCrit X < betaZero X) :
    ∃ lam_hat β_hat : ℝ, 0 < lam_hat ∧ 0 < β_hat ∧
      betaCrit X < β_hat ∧ lam_hat = profileLambda X β_hat ∧
      mleScoreLambda X 1 lam_hat β_hat = 0 ∧
      mleScoreBeta X 1 lam_hat β_hat = 0 ∧
      profileScoreBeta X β_hat = 0 ∧
      IsMaxOn (fun p : ℝ × ℝ ↦ objectivePhi X p.1 p.2) (Ici 0 ×ˢ Ioi 0) (lam_hat, β_hat) ∧
      IsMaxOn (fun p : ℝ × ℝ ↦ logLikLT X 1 p.1 p.2) (Ioi 0 ×ˢ Ioi 0) (lam_hat, β_hat) := by
  have hN : 0 < N := pos_of_exists_ne hdiff
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hβ₀_pos : 0 < betaZero X := betaZero_pos hN hX
  obtain ⟨lam₀, hlam₀, hgt_zero⟩ :=
    exists_objectivePhi_gt_zero_of_betaCrit_lt hN hX hcrit
  let lam_w : ℝ := lam₀ / 2
  have hlam_w_pos : 0 < lam_w := half_pos hlam₀
  have hphi_w : objectivePhi X 0 (betaZero X) < objectivePhi X lam_w (betaZero X) :=
    hgt_zero lam_w ⟨hlam_w_pos, half_lt_self hlam₀⟩
  obtain ⟨β₁, β₂, lam₁, hβ₁, _, hlam₁, hbox⟩ :=
    exists_compact_box_objectivePhi_lt hX hdiff (-(objectivePhi X 0 (betaZero X)))
  let K : Set (ℝ × ℝ) := Icc 0 lam₁ ×ˢ Icc β₁ β₂
  have hK_w : (lam_w, betaZero X) ∈ K := by
    by_contra hnot
    have := hbox lam_w hlam_w_pos.le (betaZero X) hβ₀_pos hnot
    linarith
  have hK_sub : K ⊆ Ici 0 ×ˢ Ioi 0 :=
    Set.prod_mono Icc_subset_Ici_self fun _ hb ↦ hβ₁.trans_le hb.1
  obtain ⟨p_hat, hp_mem, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(lam_w, betaZero X), hK_w⟩ ((continuousOn_objectivePhi hXpos).mono hK_sub)
  let lam_hat : ℝ := p_hat.1
  let β_hat : ℝ := p_hat.2
  have hlam_nonneg : 0 ≤ lam_hat := hp_mem.1.1
  have hβ_pos : 0 < β_hat := hβ₁.trans_le hp_mem.2.1
  have hhat_gt_zero : objectivePhi X 0 (betaZero X) < objectivePhi X lam_hat β_hat :=
    hphi_w.trans_le (hp_max hK_w)
  have hglobal : IsMaxOn (fun p : ℝ × ℝ ↦ objectivePhi X p.1 p.2) (Ici 0 ×ˢ Ioi 0)
      (lam_hat, β_hat) := by
    intro p hp
    change objectivePhi X p.1 p.2 ≤ objectivePhi X lam_hat β_hat
    by_cases hpK : p ∈ K
    · exact hp_max hpK
    · have hlt := hbox p.1 (mem_Ici.mp hp.1) p.2 (mem_Ioi.mp hp.2) hpK
      linarith
  have hcrit_lt : betaCrit X < β_hat := by
    by_contra hle
    push Not at hle
    have h1 : objectivePhi X lam_hat β_hat ≤ profilePhi X β_hat :=
      objectivePhi_le_profilePhi hN hX hlam_nonneg hβ_pos
    rw [profilePhi_of_le_betaCrit X hle, ← objectivePhi_zero] at h1
    have h2 : objectivePhi X 0 β_hat ≤ objectivePhi X 0 (betaZero X) :=
      objectivePhi_zero_le_betaZero hN hX hβ_pos
    linarith
  have hlam_eq : lam_hat = profileLambda X β_hat := by
    by_contra hne
    have hlt := objectivePhi_lt_profilePhi_of_ne hN hX hlam_nonneg hβ_pos hne
    rw [profilePhi_apply] at hlt
    have hmem : (profileLambda X β_hat, β_hat) ∈ Ici 0 ×ˢ Ioi 0 :=
      mem_prod.mpr ⟨mem_Ici.mpr (profileLambda_nonneg hN hX β_hat), mem_Ioi.mpr hβ_pos⟩
    have hle : objectivePhi X (profileLambda X β_hat) β_hat ≤ objectivePhi X lam_hat β_hat :=
      hglobal hmem
    linarith
  have hlam_pos : 0 < lam_hat := by
    rw [hlam_eq]
    exact profileLambda_pos hN hX hcrit_lt
  have hscore_lam : mleScoreLambda X 1 lam_hat β_hat = 0 := by
    rw [hlam_eq]
    exact mleScoreLambda_profileLambda hN hX hcrit_lt
  have hlocal_beta : IsLocalMax (fun b ↦ objectivePhi X lam_hat b) β_hat := by
    refine Filter.Eventually.mono (Ioi_mem_nhds hβ_pos) fun b hb ↦ ?_
    have hmem : (lam_hat, b) ∈ Ici 0 ×ˢ Ioi 0 := mem_prod.mpr ⟨mem_Ici.mpr hlam_nonneg, hb⟩
    exact hglobal hmem
  have hscore_beta : mleScoreBeta X 1 lam_hat β_hat = 0 := by
    have hderiv_zero : deriv (fun b ↦ objectivePhi X lam_hat b) β_hat = 0 :=
      hlocal_beta.deriv_eq_zero
    rw [(hasDerivAt_objectivePhi_beta hN hXpos hlam_pos hβ_pos).deriv, mul_eq_zero] at hderiv_zero
    exact hderiv_zero.resolve_left (Nat.cast_ne_zero.mpr hN.ne')
  have hprofile_score : profileScoreBeta X β_hat = 0 := by
    rw [profileScoreBeta_eq_mul_mleScoreBeta hN hX hcrit_lt, ← hlam_eq, hscore_beta, mul_zero]
  have hmax_loglik :
      IsMaxOn (fun p : ℝ × ℝ ↦ logLikLT X 1 p.1 p.2) (Ioi 0 ×ˢ Ioi 0) (lam_hat, β_hat) := by
    intro p hp
    have hsub : p ∈ Ici 0 ×ˢ Ioi 0 := mem_prod.mpr ⟨mem_Ici.mpr (mem_Ioi.mp hp.1).le, hp.2⟩
    have hle : objectivePhi X p.1 p.2 ≤ objectivePhi X lam_hat β_hat := hglobal hsub
    rw [objectivePhi_eq_logLikLT_add X (mem_Ioi.mp hp.1) p.2,
      objectivePhi_eq_logLikLT_add X hlam_pos β_hat] at hle
    change logLikLT X 1 p.1 p.2 ≤ logLikLT X 1 lam_hat β_hat
    linarith
  exact ⟨lam_hat, β_hat, hlam_pos, hβ_pos, hcrit_lt, hlam_eq, hscore_lam, hscore_beta,
    hprofile_score, hglobal, hmax_loglik⟩

/-- **Theorem `thm:exist` (2), strict global optimality**: when $\beta_0 \le \beta_C$, the
boundary point $(0, \beta_0)$ is the unique strict global maximizer of $\varphi(\lambda, \beta)$
on $[0, \infty) \times (0, \infty)$. -/
theorem objectivePhi_strict_global_max_zero_betaZero_of_le_betaCrit {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) (h0 : betaZero X ≤ betaCrit X) :
    (∀ lam ≥ 0, ∀ β > 0, (lam, β) ≠ (0, betaZero X) →
      objectivePhi X lam β < objectivePhi X 0 (betaZero X)) ∧
      IsMaxOn (fun p : ℝ × ℝ ↦ objectivePhi X p.1 p.2) (Ici 0 ×ˢ Ioi 0) (0, betaZero X) := by
  have hprofile_lt_of_gt : ∀ {β : ℝ}, betaCrit X < β →
      profilePhi X β < objectivePhi X 0 (betaZero X) := fun {β} hgt ↦ calc
    profilePhi X β < profilePhi X (betaCrit X) :=
      profilePhi_lt_betaCrit_of_le_betaCrit hN hX h0 hgt
    _ = objectivePhi X 0 (betaCrit X) := by
      rw [profilePhi_of_le_betaCrit X le_rfl, objectivePhi_zero]
    _ ≤ objectivePhi X 0 (betaZero X) :=
      objectivePhi_zero_le_betaZero hN hX (betaCrit_pos hN hX)
  have hprofile_le : ∀ β > 0, profilePhi X β ≤ objectivePhi X 0 (betaZero X) := by
    intro β hβ
    rcases le_or_gt β (betaCrit X) with hle | hgt
    · rw [profilePhi_of_le_betaCrit X hle, ← objectivePhi_zero]
      exact objectivePhi_zero_le_betaZero hN hX hβ
    · exact (hprofile_lt_of_gt hgt).le
  have hstrict : ∀ lam ≥ 0, ∀ β > 0, (lam, β) ≠ (0, betaZero X) →
      objectivePhi X lam β < objectivePhi X 0 (betaZero X) := by
    intro lam hlam β hβ hne
    by_cases hlam_eq : lam = profileLambda X β
    · have hβ_ne : β ≠ betaZero X := by
        rintro rfl
        rw [profileLambda_of_le_betaCrit X h0] at hlam_eq
        exact hne (Prod.ext hlam_eq rfl)
      rw [hlam_eq, ← profilePhi_apply]
      rcases le_or_gt β (betaCrit X) with hle | hgt
      · rw [profilePhi_of_le_betaCrit X hle, ← objectivePhi_zero]
        exact objectivePhi_zero_lt_betaZero hN hX hβ hβ_ne
      · exact hprofile_lt_of_gt hgt
    · exact (objectivePhi_lt_profilePhi_of_ne hN hX hlam hβ hlam_eq).trans_le
        (hprofile_le β hβ)
  refine ⟨hstrict, fun p hp ↦ ?_⟩
  change objectivePhi X p.1 p.2 ≤ objectivePhi X 0 (betaZero X)
  by_cases hpeq : p = (0, betaZero X)
  · rw [hpeq]
  · exact (hstrict p.1 (mem_Ici.mp hp.1) p.2 (mem_Ioi.mp hp.2) hpeq).le

/-- **Theorem `thm:exist` (2), local boundary maximum**: when $\beta_0 \le \beta_C$, there exist
$\varepsilon \in (0, \beta_0)$ and $\lambda_0 > 0$ such that
$\varphi(\lambda, \beta) \le \varphi(0, \beta_0)$ on $[0, \lambda_0] \times
[\beta_0 - \varepsilon, \beta_0 + \varepsilon]$. -/
theorem exists_local_max_zero_betaZero_of_le_betaCrit {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (h0 : betaZero X ≤ betaCrit X) :
    ∃ eps lam₀ : ℝ, 0 < eps ∧ eps < betaZero X ∧ 0 < lam₀ ∧
      ∀ lam ∈ Icc 0 lam₀, ∀ β ∈ Icc (betaZero X - eps) (betaZero X + eps),
        objectivePhi X lam β ≤ objectivePhi X 0 (betaZero X) := by
  have hβ₀ : 0 < betaZero X := betaZero_pos hN hX
  have hmax := (objectivePhi_strict_global_max_zero_betaZero_of_le_betaCrit hN hX h0).2
  refine ⟨betaZero X / 2, 1, half_pos hβ₀, half_lt_self hβ₀, zero_lt_one, fun lam hlam β hβ ↦ ?_⟩
  have hβ_pos : 0 < β := by linarith [hβ.1]
  have hmem : (lam, β) ∈ Ici 0 ×ˢ Ioi 0 := mem_prod.mpr ⟨mem_Ici.mpr hlam.1, mem_Ioi.mpr hβ_pos⟩
  exact hmax hmem

/-! ### Corollary `thm:master` (1)–(2), Profile Reduction, and Pareto Degeneration -/

/-- Profile reduction (Eq. `eq:master`): for $(\lambda, \beta) \in (0, \infty)^2$, the
two-dimensional first-order MLE system vanishes at $(\lambda, \beta)$ if and only if
$\beta > \beta_C$, $\lambda = \Lambda(\beta)$, and `profileScoreBeta X β = 0`. -/
theorem mle_solution_iff_profileScoreBeta_eq_zero {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    (mleScoreLambda X 1 lam β = 0 ∧ mleScoreBeta X 1 lam β = 0) ↔
      (betaCrit X < β ∧ lam = profileLambda X β ∧ profileScoreBeta X β = 0) := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · rintro ⟨hs_lam, hs_beta⟩
    rw [mleScoreLambda_eq_lambdaRHSRational_sub hXpos hlam β, sub_eq_zero] at hs_lam
    have hlam_eq : lam = profileLambda X β := profileLambda_unique hN hX hβ hlam hs_lam
    have hcrit : betaCrit X < β := by
      by_contra hle
      push Not at hle
      rw [profileLambda_of_le_betaCrit X hle] at hlam_eq
      linarith
    have hps : profileScoreBeta X β = 0 := by
      rw [profileScoreBeta_eq_mul_mleScoreBeta hN hX hcrit, ← hlam_eq, hs_beta, mul_zero]
    exact ⟨hcrit, hlam_eq, hps⟩
  · rintro ⟨hcrit, hlam_eq, hps⟩
    have hs_lam : mleScoreLambda X 1 lam β = 0 := by
      rw [hlam_eq]
      exact mleScoreLambda_profileLambda hN hX hcrit
    have hs_beta : mleScoreBeta X 1 lam β = 0 := by
      rw [profileScoreBeta_eq_mul_mleScoreBeta hN hX hcrit, ← hlam_eq, mul_eq_zero] at hps
      exact hps.resolve_left hN0
    exact ⟨hs_lam, hs_beta⟩

/-- **Corollary `thm:master` (1)**: when $X_i > 1$ for all $i$ and at least two observations are
distinct, the first-order MLE equations possess a solution $(\hat{\lambda}, \hat{\beta}) \in
(0, \infty)^2$ if and only if $\beta_C < \beta_0$. -/
theorem exists_mle_solution_iff_betaCrit_lt_betaZero {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (hdiff : ∃ i j : Fin N, X i ≠ X j) :
    (∃ lam β : ℝ, 0 < lam ∧ 0 < β ∧
        mleScoreLambda X 1 lam β = 0 ∧ mleScoreBeta X 1 lam β = 0) ↔
      betaCrit X < betaZero X := by
  have hN : 0 < N := pos_of_exists_ne hdiff
  constructor
  · rintro ⟨lam, β, hlam, hβ, hs_lam, hs_beta⟩
    obtain ⟨hcrit, _, hps⟩ :=
      (mle_solution_iff_profileScoreBeta_eq_zero hN hX hlam hβ).mp ⟨hs_lam, hs_beta⟩
    by_contra hle
    push Not at hle
    exact (profileScoreBeta_neg_of_le_betaCrit hN hX hle hcrit).ne hps
  · intro hcrit
    obtain ⟨lam_hat, β_hat, hlam, hβ, _, _, hs_lam, hs_beta, _⟩ :=
      exists_global_max_objectivePhi_of_betaCrit_lt_betaZero hX hdiff hcrit
    exact ⟨lam_hat, β_hat, hlam, hβ, hs_lam, hs_beta⟩

/-- **Corollary `thm:master` (2), non-existence characterization**: when $X_i > 1$ for all $i$
and at least two observations are distinct, the first-order MLE equations have no solution in
$(0, \infty)^2$ if and only if $\beta_0 \le \beta_C$. -/
theorem not_exists_mle_solution_iff_betaZero_le_betaCrit {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (hdiff : ∃ i j : Fin N, X i ≠ X j) :
    (¬ ∃ lam β : ℝ, 0 < lam ∧ 0 < β ∧
        mleScoreLambda X 1 lam β = 0 ∧ mleScoreBeta X 1 lam β = 0) ↔
      betaZero X ≤ betaCrit X := by
  rw [exists_mle_solution_iff_betaCrit_lt_betaZero hX hdiff, not_lt]

/-- **Corollary `thm:master` (2), Pareto boundary degeneration**: when $\beta_0 \le \beta_C$, the
objective is globally maximized on $[0, \infty) \times (0, \infty)$ at $(0, \beta_0)$, the
reparametrized density converges in $L^1(\mathbb{R})$ as $\lambda \to 0^+$ to the Pareto
density $g(x \mid \beta_0) = \beta_0 / x^{1 + \beta_0}$ (Eq. `eq:Pareto_beta0`), and the
limiting Pareto MLE equation identifies $\beta = \beta_0$. -/
theorem pareto_degeneration_of_betaZero_le_betaCrit {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (h0 : betaZero X ≤ betaCrit X) :
    IsMaxOn (fun p : ℝ × ℝ ↦ objectivePhi X p.1 p.2) (Ici 0 ×ˢ Ioi 0) (0, betaZero X) ∧
      Tendsto (fun lam ↦
        ∫ x, |leftTruncLogLogisticLambdaPDFReal lam (betaZero X) 1 x -
          ProbabilityTheory.paretoPDFReal 1 (betaZero X) x|)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ x : ℝ, 1 < x →
        ProbabilityTheory.paretoPDFReal 1 (betaZero X) x =
          betaZero X / x ^ (1 + betaZero X)) ∧
      (∀ β : ℝ,
        β⁻¹ - (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i / 1) = 0 ↔ β = betaZero X) := by
  have hβ₀ : 0 < betaZero X := betaZero_pos hN hX
  refine ⟨(objectivePhi_strict_global_max_zero_betaZero_of_le_betaCrit hN hX h0).2,
    tendsto_integral_abs_sub_paretoPDFReal_lambda zero_lt_one hβ₀,
    fun x hx ↦ ?_, pareto_mle_limit_one_iff hN hX⟩
  rw [paretoPDFReal_eq_formula zero_lt_one hx, div_one, div_one,
    Real.rpow_neg (zero_lt_one.trans hx).le, div_eq_mul_inv]

/-! ### Non-Vacuity Witnesses for Both Regimes -/

/-- Non-vacuity witness for the interior-MLE regime $\beta_C < \beta_0$: the distinct sample
$X = (2, 4)$ satisfies $X_i > 1$ and $\beta_C(X) < \beta_0(X)$. -/
theorem exists_sample_betaCrit_lt_betaZero :
    let X : Fin 2 → ℝ := ![2, 4]
    (∀ i, 1 < X i) ∧ (∃ i j, X i ≠ X j) ∧ betaCrit X < betaZero X := by
  intro X
  have hX : ∀ i, 1 < X i := fun i ↦ by fin_cases i <;> norm_num [X]
  have hdiff : ∃ i j, X i ≠ X j := ⟨0, 1, by norm_num [X]⟩
  have hS : sampleLogSum X = 3 * Real.log 2 := by
    rw [sampleLogSum_def, Fin.sum_univ_two]
    dsimp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hβ₀ : betaZero X = 2 / (3 * Real.log 2) := by
    rw [betaZero_def, hS]
    norm_num
  have hsum_le := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) 4
  have hexp_ge : 157 / 81 ≤ Real.exp (2 / 3) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      at hsum_le
    norm_num at hsum_le
    exact hsum_le
  have hexp_lt1 : Real.exp (-2 / 3) < 9 / 17 := by
    rw [show (-2 / 3 : ℝ) = -(2 / 3) by ring, Real.exp_neg]
    calc
      (Real.exp (2 / 3))⁻¹ ≤ (157 / 81 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hexp_ge
      _ < 9 / 17 := by norm_num
  have hexp_lt2 : Real.exp (-4 / 3) < 81 / 289 := by
    have h43 : Real.exp (-4 / 3) = Real.exp (-2 / 3) * Real.exp (-2 / 3) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h43]
    have hpos : 0 ≤ Real.exp (-2 / 3) := (Real.exp_pos _).le
    nlinarith
  have hpow2 : (2 : ℝ) ^ (-betaZero X) = Real.exp (-2 / 3) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hβ₀]
    congr 1
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    field_simp [hlog2]
  have hpow4 : (4 : ℝ) ^ (-betaZero X) = Real.exp (-4 / 3) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), hβ₀,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    congr 1
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    field_simp [hlog2]
  have hq : sampleInvPowerMean X (betaZero X) < 1 / 2 := by
    rw [sampleInvPowerMean_def, Fin.sum_univ_two]
    dsimp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hpow2, hpow4]
    linarith
  exact ⟨hX, hdiff, (betaCrit_lt_iff (by norm_num) hX (betaZero X)).mpr hq⟩

/-- Non-vacuity witness for the Pareto-boundary regime $\beta_0 \le \beta_C$: the distinct
sample $X = (e^{1/10}, e^{1/10}, e^{10})$ satisfies $X_i > 1$ and $\beta_0(X) < \beta_C(X)$. -/
theorem exists_sample_betaZero_le_betaCrit :
    let X : Fin 3 → ℝ := ![Real.exp (1 / 10), Real.exp (1 / 10), Real.exp 10]
    (∀ i, 1 < X i) ∧ (∃ i j, X i ≠ X j) ∧ betaZero X < betaCrit X := by
  intro X
  have hX : ∀ i, 1 < X i := fun i ↦ by
    fin_cases i
    · exact Real.one_lt_exp_iff.mpr (by norm_num)
    · exact Real.one_lt_exp_iff.mpr (by norm_num)
    · exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hdiff : ∃ i j, X i ≠ X j := ⟨0, 2, fun h ↦ by
    have heq := Real.exp_injective h
    norm_num at heq⟩
  have hX0 : X 0 = Real.exp (1 / 10) := rfl
  have hX1 : X 1 = Real.exp (1 / 10) := rfl
  have hX2 : X 2 = Real.exp 10 := rfl
  have hS : sampleLogSum X = 51 / 5 := by
    rw [sampleLogSum_def, Fin.sum_univ_three, hX0, hX1, hX2]
    simp_rw [Real.log_exp]
    norm_num
  have hβ₀ : betaZero X = 5 / 17 := by
    rw [betaZero_def, hS]
    norm_num
  have hpow1 : (Real.exp (1 / 10)) ^ (-betaZero X) = Real.exp (-1 / 34) := by
    rw [← Real.exp_mul, hβ₀]
    congr 1
    norm_num
  have hexp_ge : 33 / 34 ≤ Real.exp (-1 / 34) := by
    have h := Real.add_one_le_exp (-1 / 34 : ℝ)
    linarith
  have hpow3 : 0 < (Real.exp 10) ^ (-betaZero X) :=
    Real.rpow_pos_of_pos (Real.exp_pos 10) _
  have hq : 1 / 2 < sampleInvPowerMean X (betaZero X) := by
    rw [sampleInvPowerMean_def, Fin.sum_univ_three, hX0, hX1, hX2, hpow1]
    linarith
  exact ⟨hX, hdiff, (lt_betaCrit_iff (by norm_num) hX (betaZero X)).mpr hq⟩

end

end Papers.arxiv_2210_15155
