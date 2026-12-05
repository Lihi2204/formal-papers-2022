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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2210_15155.ProfileLambda

/-!
# Profile Likelihood Function, Loci of Critical Points, and Profile Score

Formalizes Theorem `thm:profile` (1)–(2), Eq. (`eq:min_lambda`), Eq. (`eq:profilelikelihood`),
and Eq. (`eq:master`) of Kreer, Kizilersu, Guscott, Schmitz, and Thomas (`arXiv:2210.15155v1`),
including the boundary-derivative discrepancy in Theorem `thm:profile` (2) and its sharp repair.

## Main declarations

- `deriv_objectivePhi_lambda_eq_zero_iff`,
  `existsUnique_deriv_objectivePhi_lambda_eq_zero_of_betaCrit_lt`,
  `deriv_objectivePhi_lambda_pos_of_lt`, `deriv_objectivePhi_lambda_neg_of_gt`,
  `hasDerivAt_deriv_objectivePhi_lambda_profileLambda`,
  `second_deriv_objectivePhi_lambda_profileLambda_lt_zero`,
  `iteratedDeriv_two_objectivePhi_lambda_profileLambda_lt_zero`,
  `objectivePhi_lt_profileLambda_of_ne_of_betaCrit_lt`: Theorem `thm:profile` (1) and
  Eq. (`eq:min_lambda`).
- `deriv_objectivePhi_lambda_neg_of_le_betaCrit`, `derivWithin_objectivePhi_zero_eq`,
  `derivWithin_objectivePhi_zero_neg_of_lt_betaCrit`,
  `derivWithin_objectivePhi_zero_eq_zero_of_eq_betaCrit`,
  `derivWithin_objectivePhi_zero_neg_example`,
  `strictAntiOn_objectivePhi_lambda_of_le_betaCrit`, `objectivePhi_lt_zero_of_le_betaCrit`,
  `clearedMleScore_eq_zero_iff_of_le_betaCrit`: Case 1 counterexample and sharp repair for
  Theorem `thm:profile` (2).
- `profilePhi`, `profilePhi_of_le_betaCrit`, `profilePhi_of_betaCrit_lt`,
  `profilePhi_eq_log_one_add`, `objectivePhi_le_profilePhi`, `objectivePhi_lt_profilePhi_of_ne`,
  `continuousAt_profilePhi`, `continuousOn_profilePhi`: profile likelihood function
  $\tilde{\varphi}(\beta) = \varphi(\Lambda(\beta), \beta)$ (Eq. `eq:profilelikelihood`).
- `profileScoreBeta`, `profileScoreBeta_of_le_betaCrit`, `profileScoreBeta_eq_mul_mleScoreBeta`,
  `hasDerivAt_profilePhi_of_lt_betaCrit`, `hasDerivAt_profilePhi_of_betaCrit_lt`,
  `hasDerivAt_profilePhi_of_ne_betaCrit`, `continuousAt_profileScoreBeta`,
  `tendsto_profileScoreBeta_betaCrit_right`: profile score (Eq. `eq:master`) and
  differentiability.

## Source correspondence

- `loglogistic_paper_final.tex`, Section 2.3 (`thm:profile`,
  Eqs. `eq:min_lambda`, `eq:Lambda_beta`, `eq:profilelikelihood`, `eq:master`), lines 247–336,
  and Section 5.1, lines 1006–1017.
- Note on distinctness: `thm:profile` assumes "at least two observations are different", but as
  with `thm:Lambda`, every part holds without distinctness, so that unused hypothesis is omitted.

## Formalization Notes

- `loglogistic_paper_final.tex`, lines 273–280 (`thm:profile` (2)): claims
  $(\partial_\lambda \varphi)(\lambda, \beta)\vert_{\lambda=\hat{\lambda}} = 0$ has the unique
  solution $\hat{\lambda} = 0$ for $0 < \beta \le \beta_C$. For $0 < \beta < \beta_C$, however,
  the right-hand derivative at $\lambda = 0$ is $N(1 - 2q(\beta)) < 0 \neq 0$ (witnessed by
  `derivWithin_objectivePhi_zero_neg_example`), and $\partial_\lambda \varphi(\lambda, \beta) < 0$
  for all $\lambda > 0$. It is the cleared equation $k(\lambda) - \ell(\lambda) = 0$
  (Eq. `eq:lambda_new`) whose unique solution on $[0, \infty)$ is $\lambda = 0$, while
  $\lambda \mapsto \varphi(\lambda, \beta)$ is strictly decreasing on $[0, \infty)$ and uniquely
  maximized at $\lambda = 0$.
-/

namespace Papers.arxiv_2210_15155

open Filter Set Topology

public section

/-! ### Theorem `thm:profile` (1) and Second-Derivative Condition (Eq. `eq:min_lambda`) -/

/-- Critical-point characterization of $\lambda \mapsto \varphi(\lambda, \beta)$ on $(0, \infty)$
for $\beta > \beta_C$ (Theorem `thm:profile` (1)). -/
theorem deriv_objectivePhi_lambda_eq_zero_iff {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ : betaCrit X < β) (hlam : 0 < lam) :
    deriv (fun l ↦ objectivePhi X l β) lam = 0 ↔ lam = profileLambda X β := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  rw [(hasDerivAt_objectivePhi_lambda hN hXpos hlam β).deriv, mul_eq_zero]
  have hpref : (N : ℝ) / lam ≠ 0 := (div_pos (Nat.cast_pos.mpr hN) hlam).ne'
  simp only [hpref, false_or]
  constructor
  · intro hscore
    rcases lt_trichotomy lam (profileLambda X β) with hlt | rfl | hgt
    · exact absurd hscore (mleScoreLambda_pos_of_lt_profileLambda hN hX hβ hlam hlt).ne'
    · rfl
    · exact absurd hscore (mleScoreLambda_neg_of_profileLambda_lt hN hX hβ hgt).ne
  · rintro rfl
    exact mleScoreLambda_profileLambda hN hX hβ

/-- Unique positive zero of $\partial_\lambda \varphi(\cdot, \beta)$ for $\beta > \beta_C$
(Theorem `thm:profile` (1)). -/
theorem existsUnique_deriv_objectivePhi_lambda_eq_zero_of_betaCrit_lt {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    ∃! lam : ℝ, 0 < lam ∧ deriv (fun l ↦ objectivePhi X l β) lam = 0 := by
  refine ⟨profileLambda X β, ⟨profileLambda_pos hN hX hβ, ?_⟩, fun lam ⟨hlam, hderiv⟩ ↦ ?_⟩
  · exact (deriv_objectivePhi_lambda_eq_zero_iff hN hX hβ (profileLambda_pos hN hX hβ)).mpr rfl
  · exact (deriv_objectivePhi_lambda_eq_zero_iff hN hX hβ hlam).mp hderiv

/-- Vanishing of $\partial_\lambda \varphi(\lambda, \beta)$ at $\lambda = \Lambda(\beta)$
for $\beta > \beta_C$. -/
theorem deriv_objectivePhi_lambda_profileLambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    deriv (fun l ↦ objectivePhi X l β) (profileLambda X β) = 0 :=
  (deriv_objectivePhi_lambda_eq_zero_iff hN hX hβ (profileLambda_pos hN hX hβ)).mpr rfl

/-- Positivity of $\partial_\lambda \varphi(\lambda, \beta)$ on $(0, \Lambda(\beta))$ for
$\beta > \beta_C$ (Theorem `thm:profile` (1)). -/
theorem deriv_objectivePhi_lambda_pos_of_lt {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ : betaCrit X < β) (hlam0 : 0 < lam)
    (hlam : lam < profileLambda X β) :
    0 < deriv (fun l ↦ objectivePhi X l β) lam := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  rw [(hasDerivAt_objectivePhi_lambda hN hXpos hlam0 β).deriv]
  exact mul_pos (div_pos (Nat.cast_pos.mpr hN) hlam0)
    (mleScoreLambda_pos_of_lt_profileLambda hN hX hβ hlam0 hlam)

/-- Negativity of $\partial_\lambda \varphi(\lambda, \beta)$ on $(\Lambda(\beta), \infty)$
for $\beta > \beta_C$ (Theorem `thm:profile` (1)). -/
theorem deriv_objectivePhi_lambda_neg_of_gt {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ : betaCrit X < β)
    (hlam : profileLambda X β < lam) :
    deriv (fun l ↦ objectivePhi X l β) lam < 0 := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hlam0 : 0 < lam := (profileLambda_pos hN hX hβ).trans hlam
  rw [(hasDerivAt_objectivePhi_lambda hN hXpos hlam0 β).deriv]
  exact mul_neg_of_pos_of_neg (div_pos (Nat.cast_pos.mpr hN) hlam0)
    (mleScoreLambda_neg_of_profileLambda_lt hN hX hβ hlam)

/-- Exact derivative of $\lambda \mapsto \partial_\lambda \varphi(\lambda, \beta)$ at the
critical locus $\Lambda(\beta)$ for $\beta > \beta_C$ (Eq. `eq:min_lambda`). -/
theorem hasDerivAt_deriv_objectivePhi_lambda_profileLambda {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    HasDerivAt (fun l ↦ deriv (fun t ↦ objectivePhi X t β) l)
      ((N : ℝ) / profileLambda X β *
        deriv (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l) (profileLambda X β))
      (profileLambda X β) := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  let Λ : ℝ := profileLambda X β
  have hΛ : 0 < Λ := profileLambda_pos hN hX hβ
  have hd1 : HasDerivAt (fun l : ℝ ↦ (N : ℝ) / l) (-(N : ℝ) / Λ ^ 2) Λ := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hΛ.ne').const_mul (N : ℝ)
  have hd2_raw := hasDerivAt_lambdaRHSRational_sub_lambdaLHSRational hXpos β hΛ.le
  have hd2 : HasDerivAt (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l)
      (deriv (fun l ↦ lambdaRHSRational X β l - lambdaLHSRational l) Λ) Λ := by
    rw [hd2_raw.deriv]
    exact hd2_raw
  have hmul := hd1.fun_mul hd2
  have hroot : lambdaRHSRational X β Λ - lambdaLHSRational Λ = 0 :=
    sub_eq_zero.mpr (lambdaRHSRational_profileLambda hN hX β)
  rw [hroot, mul_zero, zero_add] at hmul
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hΛ] with l hl
  rw [(hasDerivAt_objectivePhi_lambda hN hXpos hl β).deriv,
    mleScoreLambda_eq_lambdaRHSRational_sub hXpos hl β]

/-- Negativity of the second derivative $\partial_\lambda^2 \varphi(\lambda, \beta)$ at
$\lambda = \Lambda(\beta)$ for $\beta > \beta_C$ (Eq. `eq:min_lambda`). -/
theorem second_deriv_objectivePhi_lambda_profileLambda_lt_zero {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    deriv (fun l ↦ deriv (fun t ↦ objectivePhi X t β) l) (profileLambda X β) < 0 := by
  rw [(hasDerivAt_deriv_objectivePhi_lambda_profileLambda hN hX hβ).deriv]
  exact mul_neg_of_pos_of_neg
    (div_pos (Nat.cast_pos.mpr hN) (profileLambda_pos hN hX hβ))
    (deriv_lambdaRHSRational_sub_lambdaLHSRational_neg hN hX hβ)

/-- Iterated second derivative form of Eq. (`eq:min_lambda`):
$\partial_\lambda^2 \varphi(\Lambda(\beta), \beta) < 0$ for $\beta > \beta_C$. -/
theorem iteratedDeriv_two_objectivePhi_lambda_profileLambda_lt_zero {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    iteratedDeriv 2 (fun l ↦ objectivePhi X l β) (profileLambda X β) < 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact second_deriv_objectivePhi_lambda_profileLambda_lt_zero hN hX hβ

private lemma continuousOn_objectivePhi_lambda {N : ℕ} {X : Fin N → ℝ}
    (hX : ∀ i, 0 < X i) {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun l ↦ objectivePhi X l β) (Ici 0) :=
  (continuousOn_objectivePhi hX).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hl ↦ ⟨hl, hβ⟩

/-- Strict global maximization of $\lambda \mapsto \varphi(\lambda, \beta)$ on $[0, \infty)$
at $\Lambda(\beta)$ when $\beta > \beta_C$. -/
theorem objectivePhi_lt_profileLambda_of_ne_of_betaCrit_lt {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ : betaCrit X < β)
    (hlam0 : 0 ≤ lam) (hne : lam ≠ profileLambda X β) :
    objectivePhi X lam β < objectivePhi X (profileLambda X β) β := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hβpos : 0 < β := (betaCrit_pos hN hX).trans hβ
  have hΛ : 0 < profileLambda X β := profileLambda_pos hN hX hβ
  have hcont := continuousOn_objectivePhi_lambda hXpos hβpos
  rcases hne.lt_or_gt with hlt | hgt
  · have hmono : StrictMonoOn (fun l ↦ objectivePhi X l β) (Icc 0 (profileLambda X β)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (profileLambda X β))
        (hcont.mono Icc_subset_Ici_self) fun l hl ↦ ?_
      rw [interior_Icc] at hl
      exact deriv_objectivePhi_lambda_pos_of_lt hN hX hβ hl.1 hl.2
    exact hmono ⟨hlam0, hlt.le⟩ ⟨hΛ.le, le_rfl⟩ hlt
  · have hanti : StrictAntiOn (fun l ↦ objectivePhi X l β) (Ici (profileLambda X β)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici (profileLambda X β))
        (hcont.mono (Ici_subset_Ici.mpr hΛ.le)) fun l hl ↦ ?_
      rw [interior_Ici] at hl
      exact deriv_objectivePhi_lambda_neg_of_gt hN hX hβ hl
    exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-! ### Theorem `thm:profile` (2): Case 1 Counterexample and Sharp Repair -/

/-- For $0 < \beta \le \beta_C$, $\partial_\lambda \varphi(\lambda, \beta) < 0$ for every
$\lambda > 0$. -/
theorem deriv_objectivePhi_lambda_neg_of_le_betaCrit {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ₀ : 0 < β) (hβ : β ≤ betaCrit X) (hlam : 0 < lam) :
    deriv (fun l ↦ objectivePhi X l β) lam < 0 := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  rw [(hasDerivAt_objectivePhi_lambda hN hXpos hlam β).deriv,
    mleScoreLambda_eq_lambdaRHSRational_sub hXpos hlam β]
  exact mul_neg_of_pos_of_neg (div_pos (Nat.cast_pos.mpr hN) hlam)
    (sub_neg.mpr (lambdaRHSRational_lt_lambdaLHSRational_of_le_betaCrit hN hX hβ₀ hβ hlam))

/-- Right-hand derivative of $\lambda \mapsto \varphi(\lambda, \beta)$ at $\lambda = 0$ on
$[0, \infty)$. -/
theorem derivWithin_objectivePhi_zero_eq {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    (β : ℝ) :
    derivWithin (fun l ↦ objectivePhi X l β) (Ici 0) 0 =
      (N : ℝ) * (1 - 2 * sampleInvPowerMean X β) :=
  (hasDerivWithinAt_objectivePhi_lambda_zero hX β).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- For $\beta < \beta_C$, the right-hand derivative of $\varphi(\cdot, \beta)$ at
$\lambda = 0$ is strictly negative (not zero). -/
theorem derivWithin_objectivePhi_zero_neg_of_lt_betaCrit {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : β < betaCrit X) :
    derivWithin (fun l ↦ objectivePhi X l β) (Ici 0) 0 < 0 := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  rw [derivWithin_objectivePhi_zero_eq hXpos β]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hN)
    (by linarith [(lt_betaCrit_iff hN hX β).mp hβ])

/-- At $\beta = \beta_C$, the right-hand derivative of $\varphi(\cdot, \beta_C)$ at
$\lambda = 0$ vanishes. -/
theorem derivWithin_objectivePhi_zero_eq_zero_of_eq_betaCrit {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : β = betaCrit X) :
    derivWithin (fun l ↦ objectivePhi X l β) (Ici 0) 0 = 0 := by
  subst hβ
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  rw [derivWithin_objectivePhi_zero_eq hXpos (betaCrit X), sampleInvPowerMean_betaCrit hN hX]
  ring

/-- Counterexample to the literal equation in Theorem `thm:profile` (2) for
$0 < \beta < \beta_C$: for $X = (2, 4)$ and $\beta = 1/2$, we have $\beta < \beta_C$, yet
the derivative within $[0, \infty)$ is strictly negative at every $\lambda \in [0, \infty)$, so
$\partial_\lambda \varphi(\lambda, \beta) = 0$ has no solution in $[0, \infty)$. -/
theorem derivWithin_objectivePhi_zero_neg_example :
    let X : Fin 2 → ℝ := ![2, 4]
    let β : ℝ := 1 / 2
    (∀ i, 1 < X i) ∧ (∃ i j, X i ≠ X j) ∧ 0 < β ∧ β < betaCrit X ∧
      derivWithin (fun lam ↦ objectivePhi X lam β) (Ici 0) 0 < 0 ∧
      (∀ lam ∈ Ici (0 : ℝ), derivWithin (fun l ↦ objectivePhi X l β) (Ici 0) lam < 0) ∧
      (¬ ∃ lam ∈ Ici (0 : ℝ), derivWithin (fun l ↦ objectivePhi X l β) (Ici 0) lam = 0) := by
  intro X β
  have hX : ∀ i, 1 < X i := fun i ↦ by fin_cases i <;> norm_num [X]
  have hdiff : ∃ i j, X i ≠ X j := ⟨0, 1, by norm_num [X]⟩
  have hβ₀ : 0 < β := by norm_num [β]
  have h2lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  have h2pow : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by norm_num) _) h2lt
  have h4pow : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have hq : 1 / 2 < sampleInvPowerMean X β := by
    rw [sampleInvPowerMean_def, Fin.sum_univ_two]
    dsimp only [X, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hβ : β < betaCrit X := (lt_betaCrit_iff (by norm_num) hX β).mpr hq
  have h0 : derivWithin (fun lam ↦ objectivePhi X lam β) (Ici 0) 0 < 0 :=
    derivWithin_objectivePhi_zero_neg_of_lt_betaCrit (by norm_num) hX hβ
  have hall :
      ∀ lam ∈ Ici (0 : ℝ), derivWithin (fun l ↦ objectivePhi X l β) (Ici 0) lam < 0 := by
    intro lam hlam
    rcases hlam.eq_or_lt with rfl | hpos
    · exact h0
    · rw [derivWithin_of_mem_nhds (Ici_mem_nhds hpos)]
      exact deriv_objectivePhi_lambda_neg_of_le_betaCrit (by norm_num) hX hβ₀ hβ.le hpos
  exact ⟨hX, hdiff, hβ₀, hβ, h0, hall, fun ⟨lam, hlam, heq⟩ ↦ (hall lam hlam).ne heq⟩

/-- Sharp repair of Theorem `thm:profile` (2): for $0 < \beta \le \beta_C$, the function
$\lambda \mapsto \varphi(\lambda, \beta)$ is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_objectivePhi_lambda_of_le_betaCrit {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) {β : ℝ} (hβ₀ : 0 < β) (hβ : β ≤ betaCrit X) :
    StrictAntiOn (fun lam ↦ objectivePhi X lam β) (Ici 0) := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuousOn_objectivePhi_lambda hXpos hβ₀)
    fun lam hlam ↦ ?_
  rw [interior_Ici] at hlam
  exact deriv_objectivePhi_lambda_neg_of_le_betaCrit hN hX hβ₀ hβ hlam

/-- For $0 < \beta \le \beta_C$, $\varphi(\lambda, \beta) < \varphi(0, \beta)$ for all
$\lambda > 0$. -/
theorem objectivePhi_lt_zero_of_le_betaCrit {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ₀ : 0 < β) (hβ : β ≤ betaCrit X) (hlam : 0 < lam) :
    objectivePhi X lam β < objectivePhi X 0 β :=
  strictAntiOn_objectivePhi_lambda_of_le_betaCrit hN hX hβ₀ hβ (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr hlam.le) hlam

/-- For $0 < \beta \le \beta_C$, the cleared equation $k(\lambda) = \ell(\lambda)$
(Eq. `eq:lambda_new`) on $[0, \infty)$ has $\lambda = 0$ as its unique solution. -/
theorem clearedMleScore_eq_zero_iff_of_le_betaCrit {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β lam : ℝ} (hβ₀ : 0 < β) (hβ : β ≤ betaCrit X) (hlam : 0 ≤ lam) :
    lambdaRHSRational X β lam = lambdaLHSRational lam ↔ lam = 0 :=
  ⟨eq_zero_of_lambdaRHSRational_eq_of_le_betaCrit hN hX hβ₀ hβ hlam, by
    rintro rfl
    rw [lambdaRHSRational_zero hN (fun i ↦ zero_lt_one.trans (hX i)) β,
      lambdaLHSRational_zero]⟩

/-! ### Profile Likelihood Function `profilePhi` (Eq. `eq:profilelikelihood`) -/

/-- Profile likelihood function $\tilde{\varphi}(\beta) = \varphi(\Lambda(\beta), \beta)$
(Eq. `eq:profilelikelihood`). -/
noncomputable def profilePhi {N : ℕ} (X : Fin N → ℝ) (β : ℝ) : ℝ :=
  objectivePhi X (profileLambda X β) β

/-- Definitional equation for `profilePhi`. -/
theorem profilePhi_def {N : ℕ} (X : Fin N → ℝ) :
    profilePhi X = fun β ↦ objectivePhi X (profileLambda X β) β := by
  ext β
  unfold profilePhi
  rfl

/-- Evaluation equation for `profilePhi`. -/
@[simp]
theorem profilePhi_apply {N : ℕ} (X : Fin N → ℝ) (β : ℝ) :
    profilePhi X β = objectivePhi X (profileLambda X β) β := by
  rw [profilePhi_def]

/-- Boundary branch of Eq. (`eq:profilelikelihood`): for $\beta \le \beta_C$,
$\tilde{\varphi}(\beta) = N \ln \beta - \beta S$. -/
theorem profilePhi_of_le_betaCrit {N : ℕ} (X : Fin N → ℝ) {β : ℝ} (hβ : β ≤ betaCrit X) :
    profilePhi X β = (N : ℝ) * Real.log β - β * sampleLogSum X := by
  rw [profilePhi_apply, profileLambda_of_le_betaCrit X hβ, objectivePhi_zero]

/-- Value of the profile likelihood at the critical threshold $\beta = \beta_C$. -/
theorem profilePhi_betaCrit {N : ℕ} (X : Fin N → ℝ) :
    profilePhi X (betaCrit X) = (N : ℝ) * Real.log (betaCrit X) - betaCrit X * sampleLogSum X :=
  profilePhi_of_le_betaCrit X le_rfl

/-- Interior branch of Eq. (`eq:profilelikelihood`): for $\beta > \beta_C$,
$\tilde{\varphi}(\beta) = \varphi(\Lambda(\beta), \beta)$ in log-ratio form. -/
theorem profilePhi_of_betaCrit_lt {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i)
    {β : ℝ} (hβ : betaCrit X < β) :
    profilePhi X β =
      (N : ℝ) * Real.log (1 + 1 / profileLambda X β) + (N : ℝ) * Real.log β -
        (N : ℝ) * Real.log (profileLambda X β) + β * sampleLogSum X -
        2 * ∑ i : Fin N, Real.log (1 + (X i) ^ β / profileLambda X β) := by
  rw [profilePhi_apply, objectivePhi_of_pos X (profileLambda_pos hN hX hβ) β]

/-- Singularity-free representation of `profilePhi X β` valid for all $\beta \in \mathbb{R}$. -/
theorem profilePhi_eq_log_one_add {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i)
    (β : ℝ) :
    profilePhi X β =
      (N : ℝ) * Real.log (1 + profileLambda X β) + (N : ℝ) * Real.log β +
        β * sampleLogSum X - 2 * ∑ i : Fin N, Real.log (profileLambda X β + (X i) ^ β) := by
  rw [profilePhi_apply]
  exact objectivePhi_eq_log_one_add (fun i ↦ zero_lt_one.trans (hX i))
    (profileLambda_nonneg hN hX β) β

/-- Strict maximization property of `profilePhi` in $\lambda \in [0, \infty)$ for all
$\beta > 0$: $\varphi(\lambda, \beta) < \tilde{\varphi}(\beta)$ whenever
$\lambda \ne \Lambda(\beta)$. -/
theorem objectivePhi_lt_profilePhi_of_ne {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    (hne : lam ≠ profileLambda X β) :
    objectivePhi X lam β < profilePhi X β := by
  rw [profilePhi_apply]
  rcases lt_or_ge (betaCrit X) β with hcrit | hle
  · exact objectivePhi_lt_profileLambda_of_ne_of_betaCrit_lt hN hX hcrit hlam hne
  · rw [profileLambda_of_le_betaCrit X hle] at hne ⊢
    exact objectivePhi_lt_zero_of_le_betaCrit hN hX hβ hle (lt_of_le_of_ne hlam hne.symm)

/-- Global maximization property of `profilePhi` in $\lambda \in [0, \infty)$ for all
$\beta > 0$: $\varphi(\lambda, \beta) \le \tilde{\varphi}(\beta)$. -/
theorem objectivePhi_le_profilePhi {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) :
    objectivePhi X lam β ≤ profilePhi X β := by
  by_cases hne : lam = profileLambda X β
  · rw [hne, profilePhi_apply]
  · exact (objectivePhi_lt_profilePhi_of_ne hN hX hlam hβ hne).le

/-- Continuity of $\beta \mapsto \tilde{\varphi}(\beta)$ at any $\beta > 0$. -/
theorem continuousAt_profilePhi {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i)
    {β : ℝ} (hβ : 0 < β) :
    ContinuousAt (profilePhi X) β := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hg : Tendsto (fun b ↦ (profileLambda X b, b)) (𝓝 β)
      (𝓝[Ici 0 ×ˢ Ioi 0] (profileLambda X β, β)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_profileLambda hN hX hβ).prodMk continuousAt_id)
      (Eventually.mono (Ioi_mem_nhds hβ) fun b hb ↦ ⟨profileLambda_nonneg hN hX b, hb⟩)
  rw [profilePhi_def]
  exact (continuousWithinAt_objectivePhi hXpos (profileLambda_nonneg hN hX β) hβ).tendsto.comp hg

/-- Continuity of $\beta \mapsto \tilde{\varphi}(\beta)$ on $(0, \infty)$. -/
theorem continuousOn_profilePhi {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) :
    ContinuousOn (profilePhi X) (Ioi 0) :=
  fun _ hβ ↦ (continuousAt_profilePhi hN hX hβ).continuousWithinAt

/-! ### Profile Score `profileScoreBeta` and Derivative of `profilePhi` (Eq. `eq:master`) -/

/-- Profile $\beta$-score expression
$\frac{N}{\beta} + \sum_{i=1}^N \ln X_i -
  2 \sum_{i=1}^N \frac{X_i^\beta \ln X_i}{\Lambda(\beta) + X_i^\beta}$
(Eq. `eq:master`). -/
noncomputable def profileScoreBeta {N : ℕ} (X : Fin N → ℝ) (β : ℝ) : ℝ :=
  (N : ℝ) / β + ∑ i : Fin N, Real.log (X i) -
    2 * ∑ i : Fin N, ((X i) ^ β * Real.log (X i)) / (profileLambda X β + (X i) ^ β)

/-- Definitional equation for `profileScoreBeta`. -/
theorem profileScoreBeta_def {N : ℕ} (X : Fin N → ℝ) :
    profileScoreBeta X = fun β ↦
      (N : ℝ) / β + ∑ i : Fin N, Real.log (X i) -
        2 * ∑ i : Fin N, ((X i) ^ β * Real.log (X i)) / (profileLambda X β + (X i) ^ β) := by
  ext β
  unfold profileScoreBeta
  rfl

/-- Evaluation equation for `profileScoreBeta`. -/
@[simp]
theorem profileScoreBeta_apply {N : ℕ} (X : Fin N → ℝ) (β : ℝ) :
    profileScoreBeta X β =
      (N : ℝ) / β + ∑ i : Fin N, Real.log (X i) -
        2 * ∑ i : Fin N, ((X i) ^ β * Real.log (X i)) / (profileLambda X β + (X i) ^ β) := by
  rw [profileScoreBeta_def]

/-- For $\beta \le \beta_C$, `profileScoreBeta X β` reduces to
$N (\beta^{-1} - \beta_0^{-1})$. -/
theorem profileScoreBeta_of_le_betaCrit {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    {β : ℝ} (hβ : β ≤ betaCrit X) :
    profileScoreBeta X β = (N : ℝ) * (β⁻¹ - (betaZero X)⁻¹) := by
  rw [profileScoreBeta_apply, profileLambda_of_le_betaCrit X hβ, inv_betaZero_eq]
  have hsum : ∑ i : Fin N, ((X i) ^ β * Real.log (X i)) / (0 + (X i) ^ β) =
      ∑ i : Fin N, Real.log (X i) := Finset.sum_congr rfl fun i _ ↦ by
    have hpos : (X i) ^ β ≠ 0 := (Real.rpow_pos_of_pos (hX i) β).ne'
    rw [zero_add, mul_div_cancel_left₀ _ hpos]
  rw [hsum]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp [hN0]
    ring

/-- For $\beta > \beta_C$, `profileScoreBeta X β` equals
`N * mleScoreBeta X 1 (profileLambda X β) β`. -/
theorem profileScoreBeta_eq_mul_mleScoreBeta {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    profileScoreBeta X β = (N : ℝ) * mleScoreBeta X 1 (profileLambda X β) β := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hΛ : 0 < profileLambda X β := profileLambda_pos hN hX hβ
  rw [profileScoreBeta_apply, mleScoreBeta_def, Real.log_one, mul_zero, zero_div, zero_add]
  have hsum : ∑ i : Fin N, (((X i) ^ β / profileLambda X β) /
      (1 + (X i) ^ β / profileLambda X β)) * Real.log (X i) =
      ∑ i : Fin N, ((X i) ^ β * Real.log (X i)) / (profileLambda X β + (X i) ^ β) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hpos : 0 < (X i) ^ β := Real.rpow_pos_of_pos (hXpos i) β
      have h1 : 1 + (X i) ^ β / profileLambda X β ≠ 0 := by positivity
      have h2 : profileLambda X β + (X i) ^ β ≠ 0 := by positivity
      field_simp [hΛ.ne', h1, h2]
  rw [hsum]
  field_simp [hN0]

/-- Derivative of $\tilde{\varphi}(\beta)$ on $(0, \beta_C)$. -/
theorem hasDerivAt_profilePhi_of_lt_betaCrit {N : ℕ} {X : Fin N → ℝ} {β : ℝ}
    (hβ₀ : 0 < β) (hβ : β < betaCrit X) :
    HasDerivAt (profilePhi X) ((N : ℝ) * (β⁻¹ - (betaZero X)⁻¹)) β := by
  refine (hasDerivAt_objectivePhi_zero_beta hβ₀).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hβ] with b hb
  rw [profilePhi_apply, profileLambda_of_le_betaCrit X hb.le]

/-- Derivative of $\tilde{\varphi}(\beta)$ on $(\beta_C, \infty)$, equal to
`profileScoreBeta X β` (Eq. `eq:master`). -/
theorem hasDerivAt_profilePhi_of_betaCrit_lt {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : betaCrit X < β) :
    HasDerivAt (profilePhi X) (profileScoreBeta X β) β := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hβpos : 0 < β := (betaCrit_pos hN hX).trans hβ
  let Λ : ℝ := profileLambda X β
  have hΛ : 0 < Λ := profileLambda_pos hN hX hβ
  have hΛ_diff : DifferentiableAt ℝ (profileLambda X) β :=
    (analyticOnNhd_profileLambda hN hX β hβ).differentiableAt
  let Λ' : ℝ := deriv (profileLambda X) β
  have hΛ_deriv : HasDerivAt (profileLambda X) Λ' β := hΛ_diff.hasDerivAt
  have hd1 : HasDerivAt (fun b ↦ (N : ℝ) * Real.log (1 + profileLambda X b))
      ((N : ℝ) * (Λ' / (1 + Λ))) β :=
    ((hΛ_deriv.const_add 1).log (by linarith)).const_mul (N : ℝ)
  have hd2 : HasDerivAt (fun b ↦ (N : ℝ) * Real.log b) ((N : ℝ) * β⁻¹) β :=
    (Real.hasDerivAt_log hβpos.ne').const_mul (N : ℝ)
  have hd3 : HasDerivAt (fun b ↦ b * sampleLogSum X) (sampleLogSum X) β := by
    simpa only [one_mul] using (hasDerivAt_id' β).mul_const (sampleLogSum X)
  have hd4 : HasDerivAt (fun b ↦ 2 * ∑ i : Fin N, Real.log (profileLambda X b + (X i) ^ b))
      (2 * ∑ i : Fin N, (Λ' + (X i) ^ β * Real.log (X i)) / (Λ + (X i) ^ β)) β := by
    refine (HasDerivAt.fun_sum fun i _ ↦ ?_).const_mul 2
    have hrpow : HasDerivAt (fun b : ℝ ↦ (X i) ^ b) ((X i) ^ β * Real.log (X i)) β := by
      convert (hasDerivAt_id' β).const_rpow (hXpos i) using 1
      ring
    have hden : Λ + (X i) ^ β ≠ 0 := (add_pos hΛ (Real.rpow_pos_of_pos (hXpos i) β)).ne'
    exact (hΛ_deriv.add hrpow).log hden
  have hcomb := (((hd1.fun_add hd2).fun_add hd3).fun_sub hd4).congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ profilePhi_eq_log_one_add hN hX b)
  have hvanish :
      (N : ℝ) * (Λ' / (1 + Λ)) - 2 * ∑ i : Fin N, Λ' / (Λ + (X i) ^ β) = 0 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hΛ1 : Λ + 1 ≠ 0 := by linarith
    have hscore : lambdaRHSRational X β Λ = lambdaLHSRational Λ :=
      lambdaRHSRational_profileLambda hN hX β
    rw [lambdaRHSRational_def, lambdaLHSRational_def] at hscore
    have hpart : Λ * ∑ i : Fin N, 1 / (Λ + (X i) ^ β) =
        (N : ℝ) - ∑ i : Fin N, (X i) ^ β / (Λ + (X i) ^ β) := by
      rw [Finset.mul_sum, show (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) by simp,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hden : Λ + (X i) ^ β ≠ 0 := (add_pos hΛ (Real.rpow_pos_of_pos (hXpos i) β)).ne'
      field_simp [hden]; ring
    have hsum_eq : 2 * ∑ i : Fin N, 1 / (Λ + (X i) ^ β) = (N : ℝ) / (1 + Λ) := by
      have hsub : ∑ i : Fin N, (X i) ^ β / (Λ + (X i) ^ β) =
          (N : ℝ) - Λ * ∑ i : Fin N, 1 / (Λ + (X i) ^ β) := by linarith
      rw [hsub] at hscore
      have h1 : 1 + Λ ≠ 0 := by linarith
      field_simp [hN0, hΛ1] at hscore
      have hmul : Λ * ((2 * ∑ i : Fin N, 1 / (Λ + (X i) ^ β)) * (1 + Λ)) = Λ * (N : ℝ) := by
        linear_combination -hscore
      rw [eq_div_iff h1]
      exact mul_left_cancel₀ hΛ.ne' hmul
    have hsum_L : ∑ i : Fin N, Λ' / (Λ + (X i) ^ β) = Λ' * ∑ i : Fin N, 1 / (Λ + (X i) ^ β) := by
      simp_rw [div_eq_mul_inv, one_mul, Finset.mul_sum]
    rw [hsum_L]
    linear_combination -Λ' * hsum_eq
  refine hcomb.congr_deriv ?_
  rw [profileScoreBeta_apply, sampleLogSum_def]
  have hsplit : ∑ i : Fin N, (Λ' + (X i) ^ β * Real.log (X i)) / (Λ + (X i) ^ β) =
      ∑ i : Fin N, Λ' / (Λ + (X i) ^ β) +
        ∑ i : Fin N, ((X i) ^ β * Real.log (X i)) / (Λ + (X i) ^ β) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, mul_add]
  dsimp only [Λ] at hvanish ⊢
  simp only [div_eq_mul_inv] at hvanish ⊢
  linarith

/-- Unified derivative formula for $\tilde{\varphi}(\beta)$ on $(0, \infty) \setminus
\{\beta_C\}$. -/
theorem hasDerivAt_profilePhi_of_ne_betaCrit {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ₀ : 0 < β) (hne : β ≠ betaCrit X) :
    HasDerivAt (profilePhi X) (profileScoreBeta X β) β := by
  rcases hne.lt_or_gt with hlt | hgt
  · rw [profileScoreBeta_of_le_betaCrit (fun i ↦ zero_lt_one.trans (hX i)) hlt.le]
    exact hasDerivAt_profilePhi_of_lt_betaCrit hβ₀ hlt
  · exact hasDerivAt_profilePhi_of_betaCrit_lt hN hX hgt

/-- Continuity of the profile score $\beta \mapsto \mathrm{profileScoreBeta}\, X\, \beta$ on
$(0, \infty)$. -/
theorem continuousAt_profileScoreBeta {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) {β : ℝ} (hβ : 0 < β) :
    ContinuousAt (profileScoreBeta X) β := by
  have hXpos : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  have hsum : ContinuousAt (fun b ↦
      ∑ i : Fin N, ((X i) ^ b * Real.log (X i)) / (profileLambda X b + (X i) ^ b)) β := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hrpow : ContinuousAt (fun b : ℝ ↦ (X i) ^ b) β :=
      continuousAt_const.rpow continuousAt_id (Or.inl (hXpos i).ne')
    have hden : profileLambda X β + (X i) ^ β ≠ 0 :=
      (add_pos_of_nonneg_of_pos (profileLambda_nonneg hN hX β)
        (Real.rpow_pos_of_pos (hXpos i) β)).ne'
    exact (hrpow.mul continuousAt_const).div
      ((continuousAt_profileLambda hN hX hβ).add hrpow) hden
  simp_rw [profileScoreBeta_def]
  exact ((continuousAt_const.div continuousAt_id hβ.ne').add continuousAt_const).sub
    (continuousAt_const.mul hsum)

/-- Right-hand limit of `profileScoreBeta` at the critical threshold $\beta_C$. -/
theorem tendsto_profileScoreBeta_betaCrit_right {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) :
    Tendsto (profileScoreBeta X) (𝓝[>] (betaCrit X))
      (𝓝 ((N : ℝ) * ((betaCrit X)⁻¹ - (betaZero X)⁻¹))) := by
  rw [← profileScoreBeta_of_le_betaCrit (fun i ↦ zero_lt_one.trans (hX i)) le_rfl]
  exact (continuousAt_profileScoreBeta hN hX (betaCrit_pos hN hX)).mono_left nhdsWithin_le_nhds

end

end Papers.arxiv_2210_15155
