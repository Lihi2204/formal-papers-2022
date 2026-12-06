module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer,
   "Transcendental solution to linear coefficient non-homogeneous second order recurrence
   relation with constant non-homogenity", arXiv:2204.12136v3 (submitted 2022-04-26, updated
   2022-08-17), https://arxiv.org/abs/2204.12136v3.
   Original paper copyright (c) 2022 Jens Walter Fischer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2204_12136.MinimalSolution
public import Papers.arxiv_2204_12136.SimulationTrajectories

/-!
# Parameter Transcendence, Rationality Exclusion, and Minimal-Solution Transcendence

Transcendence over `ℚ` of the critical initial value `Papers.arxiv_2204_12136.criticalInit`,
mutual exclusion between simultaneous rationality of the recurrence parameters `(γ, lam, μ, xi)`
and rationality of `criticalInit`, transcendence of all positive-index terms of the minimal
positive solution, joint intended-domain verification on the simulation benchmark parameters, and
standing-assumption-compliant counterexamples documenting statement boundaries in Section 4 of
Jens Walter Fischer, *Transcendental solution to linear coefficient non-homogeneous second order
recurrence relation with constant non-homogenity* (`arXiv:2204.12136v3`).

## Main declarations

* `Papers.arxiv_2204_12136.transcendental_rat_criticalInit`: transcendence over `ℚ` of
  `criticalInit n γ lam μ xi` whenever `0 < n`, `0 < γ, lam, μ, xi`, and `γ, lam, μ, xi` are
  algebraic over `ℚ`.
* `Papers.arxiv_2204_12136.not_rat_criticalInit_of_rat`: irrationality of
  `criticalInit n γ lam μ xi` when `0 < n`, `0 < γ, lam, μ, xi`, and `γ, lam, μ, xi` are rational.
* `Papers.arxiv_2204_12136.exclusion_rational_of_both`,
  `Papers.arxiv_2204_12136.exclusion_rational_of_both_minimalPositiveMainSol`: impossibility of
  simultaneously having `γ, lam, μ ∈ ℚ` and `criticalInit n γ lam μ xi ∈ ℚ` (or `seq 1 ∈ ℚ` for
  a minimal positive solution `seq`) under `0 < n` and positive rational `xi`.
* `Papers.arxiv_2204_12136.transcendental_rat_minimal_solution_terms`,
  `Papers.arxiv_2204_12136.transcendental_rat_minimalPositiveMainSol`: transcendence over `ℚ` of
  every positive-index term `seq i` (`1 ≤ i`) of the minimal positive solution under positive
  `ℚ`-algebraic (in particular, rational) parameters `γ, lam, μ, xi`.
* `Papers.arxiv_2204_12136.fig1CriticalInit_transcendental`: joint intended-domain verification on
  the benchmark parameters `n = 5`, `γ = 3 / 20`, `lam = 1 / 20`, `μ = 3 / 100`, `xi = 1`,
  combining positivity, the enclosure `(924 / 1000, 925 / 1000)`, transcendence of `criticalInit`,
  and transcendence, strict positivity, and `O(i⁻¹)` decay of the minimal positive solution.
* `Papers.arxiv_2204_12136.rat_criticalInit_at_xi_zero`,
  `Papers.arxiv_2204_12136.rat_criticalInit_with_irrational_xi`,
  `Papers.arxiv_2204_12136.neither_rat_params_nor_rat_criticalInit`: standing-assumption-compliant
  counterexamples certifying the `xi > 0` and `xi ∈ ℚ` domain hypotheses and the "not both"
  (rather than exclusive-or) logical form of rationality exclusion in Section 4.

## Source correspondence

Corresponds to `Publication_transcendental_positive_sol_Recurrence_order_2.tex` (Abstract
`125–128`, Theorem 2.1 `176–183`, and Section 4 `430–473`):
- Theorem 2.1 (`176–183`, proof `446–463`):
  `transcendental_rat_criticalInit`, `not_rat_criticalInit_of_rat`,
  `exclusion_rational_of_both`, `exclusion_rational_of_both_minimalPositiveMainSol`.
- Abstract (`125–128`) and concluding synthesis (`464–473`):
  `transcendental_rat_minimal_solution_terms`, `transcendental_rat_minimalPositiveMainSol`.
- Figure 1 (`465–470`) and `Expected_value_recurrence_simulation_attempts.tex`:
  `fig1CriticalInit_transcendental`.
- Theorem 2.1 (`176–183`): `rat_criticalInit_at_xi_zero`,
  `rat_criticalInit_with_irrational_xi`, `neither_rat_params_nor_rat_criticalInit`.

## Formalization Notes

- Theorem 2.1 (`176–183`) omits `0 < n`, `0 < xi`, and `xi ∈ ℚ` from its local statement (line
  `460` also drops `\xi` in
  `\lambda \hat{a} = \sum_{i=1}^\infty (\underline{a})^i / (i + \mathfrak{n})`):
  `rat_criticalInit_at_xi_zero` shows at `xi = 0` that both `γ, lam, μ ∈ ℚ` and
  `criticalInit 1 1 1 1 0 = 0 ∈ ℚ` hold, and `rat_criticalInit_with_irrational_xi` exhibits an
  explicit `xi > 0` with `γ = lam = μ = 1 ∈ ℚ` and `criticalInit 1 1 1 1 xi = 1 ∈ ℚ`.
- Theorem 2.1 (`182`) phrases its conclusion as "either ... or ... but not both", whereas
  `neither_rat_params_nor_rat_criticalInit` exhibits `n = 1`, `γ = √2`, `lam = 1`, `μ = 1`,
  `xi = 1` where all standing hypotheses hold yet neither `(γ, lam, μ) ∈ ℚ³` nor
  `criticalInit ∈ ℚ` holds.
-/

public section

namespace Papers.arxiv_2204_12136

/-! ### Transcendence of the critical initial value and rationality exclusion -/

section ParameterTranscendence

private lemma isAlgebraic_div_of_ne_zero {x y : ℝ}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) (hy0 : y ≠ 0) :
    IsAlgebraic ℚ (x / y) := by
  let A := Subalgebra.algebraicClosure ℚ ℝ
  change x / y ∈ A
  have hy_inv : y⁻¹ ∈ A := by
    have hinvOf := @IsAlgebraic.invOf ℚ ℝ _ _ _ y (invertibleOfNonzero hy0) hy
    rwa [invOf_eq_inv] at hinvOf
  rw [div_eq_mul_inv]
  exact A.mul_mem hx hy_inv

/-- For `0 < n` and positive parameters `γ`, `lam`, `μ`, `xi` that are algebraic over `ℚ`, the
critical initial value `Papers.arxiv_2204_12136.criticalInit n γ lam μ xi` is transcendental
over `ℚ`. -/
theorem transcendental_rat_criticalInit {n : ℕ} {γ lam μ xi : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 < xi)
    (hγ_alg : IsAlgebraic ℚ γ) (hlam_alg : IsAlgebraic ℚ lam)
    (hμ_alg : IsAlgebraic ℚ μ) (hxi_alg : IsAlgebraic ℚ xi) :
    Transcendental ℚ (criticalInit n γ lam μ xi) := by
  have hr₀ : 0 < lowerCharRoot γ lam μ := lowerCharRoot_pos hγ.le hlam hμ
  have hr₁ : lowerCharRoot γ lam μ < 1 := lowerCharRoot_lt_one hγ hlam.le hμ
  have hr_alg : IsAlgebraic ℚ (lowerCharRoot γ lam μ) :=
    isAlgebraic_lowerCharRoot hγ_alg hlam_alg hμ_alg hμ.ne'
  have hphi_tr : Transcendental ℚ (lerchPhi n (lowerCharRoot γ lam μ) - (n : ℝ)⁻¹) :=
    transcendental_rat_lerchPhi_sub_inv hn hr₀ hr₁ hr_alg
  have hfac_alg : IsAlgebraic ℚ (xi / lam) :=
    isAlgebraic_div_of_ne_zero hxi_alg hlam_alg hlam.ne'
  have hfac_ne : xi / lam ≠ 0 := div_ne_zero hxi.ne' hlam.ne'
  intro hcrit_alg
  apply hphi_tr
  let A := Subalgebra.algebraicClosure ℚ ℝ
  change lerchPhi n (lowerCharRoot γ lam μ) - (n : ℝ)⁻¹ ∈ A
  have hinv_alg : (xi / lam)⁻¹ ∈ A := by
    have hinvOf := @IsAlgebraic.invOf ℚ ℝ _ _ _ (xi / lam) (invertibleOfNonzero hfac_ne) hfac_alg
    rwa [invOf_eq_inv] at hinvOf
  have heq : lerchPhi n (lowerCharRoot γ lam μ) - (n : ℝ)⁻¹ =
      (xi / lam)⁻¹ * criticalInit n γ lam μ xi := by
    rw [criticalInit_def, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
  rw [heq]
  exact A.mul_mem hinv_alg hcrit_alg

/-- For `0 < n` and positive rational parameters `γ`, `lam`, `μ`, `xi`, the critical initial value
`Papers.arxiv_2204_12136.criticalInit n γ lam μ xi` is irrational. -/
theorem not_rat_criticalInit_of_rat {n : ℕ} {γ lam μ xi : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 < xi)
    (hγ_rat : ∃ q : ℚ, (q : ℝ) = γ) (hlam_rat : ∃ q : ℚ, (q : ℝ) = lam)
    (hμ_rat : ∃ q : ℚ, (q : ℝ) = μ) (hxi_rat : ∃ q : ℚ, (q : ℝ) = xi) :
    ¬ ∃ q : ℚ, (q : ℝ) = criticalInit n γ lam μ xi := by
  rcases hγ_rat with ⟨qγ, rfl⟩
  rcases hlam_rat with ⟨qlam, rfl⟩
  rcases hμ_rat with ⟨qμ, rfl⟩
  rcases hxi_rat with ⟨qxi, rfl⟩
  have htr := transcendental_rat_criticalInit hn hγ hlam hμ hxi
    (isAlgebraic_ratCast ℚ qγ) (isAlgebraic_ratCast ℚ qlam)
    (isAlgebraic_ratCast ℚ qμ) (isAlgebraic_ratCast ℚ qxi)
  rintro ⟨q, hq⟩
  exact htr (hq ▸ isAlgebraic_ratCast ℚ q)

/-- Mutual exclusion between simultaneous rationality of `(γ, lam, μ)` and rationality of the
critical initial value `Papers.arxiv_2204_12136.criticalInit n γ lam μ xi` under `0 < n`,
`0 < γ, lam, μ`, and positive rational non-homogeneity `xi`. -/
theorem exclusion_rational_of_both {n : ℕ} {γ lam μ xi : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 < xi)
    (hxi_rat : ∃ q : ℚ, (q : ℝ) = xi) :
    ¬ ((∃ qγ : ℚ, (qγ : ℝ) = γ) ∧ (∃ qlam : ℚ, (qlam : ℝ) = lam) ∧
      (∃ qμ : ℚ, (qμ : ℝ) = μ) ∧ (∃ qa : ℚ, (qa : ℝ) = criticalInit n γ lam μ xi)) := by
  rintro ⟨hγ_rat, hlam_rat, hμ_rat, ha_rat⟩
  exact not_rat_criticalInit_of_rat hn hγ hlam hμ hxi hγ_rat hlam_rat hμ_rat hxi_rat ha_rat

/-- Under `0 < n` and positive `ℚ`-algebraic parameters `γ`, `lam`, `μ`, `xi`, every positive-index
term `seq i` (`1 ≤ i`) of the solution starting at `(0, criticalInit n γ lam μ xi)` is
transcendental over `ℚ`. -/
theorem transcendental_rat_minimal_solution_terms {n : ℕ} {γ lam μ xi : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 < xi)
    (hγ_alg : IsAlgebraic ℚ γ) (hlam_alg : IsAlgebraic ℚ lam)
    (hμ_alg : IsAlgebraic ℚ μ) (hxi_alg : IsAlgebraic ℚ xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi
      (criticalInit n γ lam μ xi) seq)
    {i : ℕ} (hi : 1 ≤ i) :
    Transcendental ℚ (seq i) :=
  transcendental_rat_mainRecSeq_of_transcendental_init hn hγ hlam hμ hγ_alg hlam_alg hμ_alg hxi_alg
    (transcendental_rat_criticalInit hn hγ hlam hμ hxi hγ_alg hlam_alg hμ_alg hxi_alg) hsol hi

/-- For `0 < n` and positive `ℚ`-algebraic parameters `γ`, `lam`, `μ`, `xi`, every positive-index
term `seq i` (`1 ≤ i`) of any minimal positive solution `seq` of the affine-rate recurrence is
transcendental over `ℚ`. -/
theorem transcendental_rat_minimalPositiveMainSol {n : ℕ} {γ lam μ xi : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 < xi)
    (hγ_alg : IsAlgebraic ℚ γ) (hlam_alg : IsAlgebraic ℚ lam)
    (hμ_alg : IsAlgebraic ℚ μ) (hxi_alg : IsAlgebraic ℚ xi)
    (hmin : IsMinimalPositiveMainSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi seq)
    {i : ℕ} (hi : 1 ≤ i) :
    Transcendental ℚ (seq i) := by
  have hsol_crit := (minimal_solution_result hn hγ hlam hμ hxi
    (mainRecSeq_isMainRecurrenceSol hlam.ne')).1
  have hseq_eq : seq = mainRecSeq n γ lam μ xi (criticalInit n γ lam μ xi) := by
    ext k
    have h1 := (isMinimalPositiveMainSol_def _ _ _ _ _).mp hmin
    have h2 := (isMinimalPositiveMainSol_def _ _ _ _ _).mp hsol_crit
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [h1.1.1, mainRecSeq_zero]
    · exact le_antisymm
        (h1.2.2 (criticalInit n γ lam μ xi) (mainRecSeq n γ lam μ xi (criticalInit n γ lam μ xi))
          (criticalInit_pos hn hγ hlam hμ hxi) h2.1 h2.2.1 k hk)
        (h2.2.2 (seq 1) seq (h1.2.1 1 le_rfl) h1.1 h1.2.1 k hk)
  rw [hseq_eq]
  exact transcendental_rat_minimal_solution_terms hn hγ hlam hμ hxi hγ_alg hlam_alg hμ_alg hxi_alg
    (mainRecSeq_isMainRecurrenceSol hlam.ne') hi

/-- Mutual exclusion between simultaneous rationality of `(γ, lam, μ)` and rationality of the
initial value `seq 1` of any minimal positive solution `seq` of the affine-rate recurrence under
`0 < n`, `0 < γ, lam, μ`, and positive rational `xi`. -/
theorem exclusion_rational_of_both_minimalPositiveMainSol {n : ℕ} {γ lam μ xi : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 < xi)
    (hxi_rat : ∃ q : ℚ, (q : ℝ) = xi)
    (hmin : IsMinimalPositiveMainSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi seq) :
    ¬ ((∃ qγ : ℚ, (qγ : ℝ) = γ) ∧ (∃ qlam : ℚ, (qlam : ℝ) = lam) ∧
      (∃ qμ : ℚ, (qμ : ℝ) = μ) ∧ (∃ qa : ℚ, (qa : ℝ) = seq 1)) := by
  rintro ⟨⟨qγ, rfl⟩, ⟨qlam, rfl⟩, ⟨qμ, rfl⟩, ⟨qa, hqa⟩⟩
  rcases hxi_rat with ⟨qxi, rfl⟩
  have htr : Transcendental ℚ (seq 1) :=
    transcendental_rat_minimalPositiveMainSol hn hγ hlam hμ hxi
      (isAlgebraic_ratCast ℚ qγ) (isAlgebraic_ratCast ℚ qlam)
      (isAlgebraic_ratCast ℚ qμ) (isAlgebraic_ratCast ℚ qxi) hmin le_rfl
  exact htr (hqa ▸ isAlgebraic_ratCast ℚ qa)

/-- Joint intended-domain benchmark witness on `n = 5`, `γ = 3 / 20`, `lam = 1 / 20`,
`μ = 3 / 100`, `xi = 1`: the critical initial value is positive, lies in `(924 / 1000, 925 / 1000)`,
and is transcendental over `ℚ`, while the resulting minimal positive solution is strictly
positive on `i ≥ 1`, decays at rate `O(i⁻¹)`, and has `ℚ`-transcendental terms for all `i ≥ 1`. -/
theorem fig1CriticalInit_transcendental :
    let aHat := criticalInit fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi
    let seq := mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi aHat
    0 < aHat ∧
      (924 / 1000 < aHat ∧ aHat < 925 / 1000) ∧
      Transcendental ℚ aHat ∧
      IsMinimalPositiveMainSol (affineRate fig1Lam fig1Shift) (affineRate fig1Mu fig1Shift)
        (affineRate fig1Gamma fig1Shift) fig1Xi seq ∧
      Asymptotics.IsBigO Filter.atTop seq (fun i : ℕ ↦ ((i : ℝ))⁻¹) ∧
      ∀ i ≥ 1, Transcendental ℚ (seq i) := by
  intro aHat seq
  have hn : 0 < fig1Shift := by rw [fig1Shift_def]; omega
  have hγ : 0 < fig1Gamma := by rw [fig1Gamma_def]; norm_num
  have hlam : 0 < fig1Lam := by rw [fig1Lam_def]; norm_num
  have hμ : 0 < fig1Mu := by rw [fig1Mu_def]; norm_num
  have hxi : 0 < fig1Xi := by rw [fig1Xi_def]; norm_num
  have hγ_alg : IsAlgebraic ℚ fig1Gamma := by
    rw [fig1Gamma_def]
    exact isAlgebraic_div_of_ne_zero (isAlgebraic_natCast 3) (isAlgebraic_natCast 20) (by norm_num)
  have hlam_alg : IsAlgebraic ℚ fig1Lam := by
    rw [fig1Lam_def]
    exact isAlgebraic_div_of_ne_zero isAlgebraic_one (isAlgebraic_natCast 20) (by norm_num)
  have hμ_alg : IsAlgebraic ℚ fig1Mu := by
    rw [fig1Mu_def]
    exact isAlgebraic_div_of_ne_zero (isAlgebraic_natCast 3) (isAlgebraic_natCast 100) (by norm_num)
  have hxi_alg : IsAlgebraic ℚ fig1Xi := by
    rw [fig1Xi_def]; exact isAlgebraic_one
  have hsol : IsMainRecurrenceSol (affineRate fig1Lam fig1Shift) (affineRate fig1Mu fig1Shift)
      (affineRate fig1Gamma fig1Shift) fig1Xi aHat seq :=
    mainRecSeq_isMainRecurrenceSol hlam.ne'
  refine ⟨criticalInit_pos hn hγ hlam hμ hxi, ?_,
    transcendental_rat_criticalInit hn hγ hlam hμ hxi hγ_alg hlam_alg hμ_alg hxi_alg,
    (minimal_solution_result hn hγ hlam hμ hxi hsol).1,
    isBigO_inv_of_criticalInit hn hγ hlam hμ hxi.le hsol,
    fun i hi ↦ transcendental_rat_minimal_solution_terms hn hγ hlam hμ hxi
      hγ_alg hlam_alg hμ_alg hxi_alg hsol hi⟩
  simpa only [aHat, criticalInit_def] using fig1Threshold_bounds

end ParameterTranscendence

/-! ### Standing-assumption-compliant boundary counterexamples -/

section BoundaryCounterexamples

/-- At `xi = 0` under `n = 1` and `γ = lam = μ = 1`, both `γ, lam, μ ∈ ℚ` and
`criticalInit 1 1 1 1 0 = 0 ∈ ℚ` hold simultaneously, certifying that `xi > 0` is required for
rationality exclusion. -/
theorem rat_criticalInit_at_xi_zero :
    ∃ (n : ℕ) (γ lam μ xi : ℝ),
      0 < n ∧ 0 < γ ∧ 0 < lam ∧ 0 < μ ∧ 0 ≤ xi ∧
      (∃ qγ : ℚ, (qγ : ℝ) = γ) ∧ (∃ qlam : ℚ, (qlam : ℝ) = lam) ∧
      (∃ qμ : ℚ, (qμ : ℝ) = μ) ∧ (∃ qa : ℚ, (qa : ℝ) = criticalInit n γ lam μ xi) := by
  refine ⟨1, 1, 1, 1, 0, Nat.one_pos, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl,
    ⟨1, Rat.cast_one⟩, ⟨1, Rat.cast_one⟩, ⟨1, Rat.cast_one⟩, ⟨0, ?_⟩⟩
  rw [criticalInit_zero_xi, Rat.cast_zero]

/-- When `xi > 0` is not required to be rational, choosing `n = 1`, `γ = lam = μ = 1 ∈ ℚ`, and
`xi = (lerchPhi 1 (lowerCharRoot 1 1 1) - 1)⁻¹ > 0` makes both `γ, lam, μ ∈ ℚ` and
`criticalInit 1 1 1 1 xi = 1 ∈ ℚ` hold simultaneously. -/
theorem rat_criticalInit_with_irrational_xi :
    ∃ (n : ℕ) (γ lam μ xi : ℝ),
      0 < n ∧ 0 < γ ∧ 0 < lam ∧ 0 < μ ∧ 0 < xi ∧
      (∃ qγ : ℚ, (qγ : ℝ) = γ) ∧ (∃ qlam : ℚ, (qlam : ℝ) = lam) ∧
      (∃ qμ : ℚ, (qμ : ℝ) = μ) ∧ (∃ qa : ℚ, (qa : ℝ) = criticalInit n γ lam μ xi) := by
  let r₁ := lowerCharRoot 1 1 1
  let d := lerchPhi 1 r₁ - (1 : ℝ)⁻¹
  have hr₁_pos : 0 < r₁ := lowerCharRoot_pos zero_le_one zero_lt_one zero_lt_one
  have hr₁_lt : r₁ < 1 := lowerCharRoot_lt_one zero_lt_one zero_le_one zero_lt_one
  have hd_pos : 0 < d := by
    simpa [d] using lerchPhi_sub_inv_pos Nat.one_pos hr₁_pos hr₁_lt
  refine ⟨1, 1, 1, 1, d⁻¹, Nat.one_pos, zero_lt_one, zero_lt_one, zero_lt_one, inv_pos.mpr hd_pos,
    ⟨1, Rat.cast_one⟩, ⟨1, Rat.cast_one⟩, ⟨1, Rat.cast_one⟩, ⟨1, ?_⟩⟩
  rw [Rat.cast_one, criticalInit_def, Nat.cast_one, div_one]
  exact (inv_mul_cancel₀ hd_pos.ne').symm

/-- At `n = 1`, `γ = √2`, `lam = 1`, `μ = 1`, `xi = 1`, all standing assumptions (including
`xi > 0` and `xi ∈ ℚ`) hold, yet neither `(γ, lam, μ) ∈ ℚ³` nor `criticalInit ∈ ℚ` holds,
certifying that Theorem 2.1 excludes simultaneous rationality ("not both") rather than asserting
literal exclusive-or. -/
theorem neither_rat_params_nor_rat_criticalInit :
    ∃ (n : ℕ) (γ lam μ xi : ℝ),
      0 < n ∧ 0 < γ ∧ 0 < lam ∧ 0 < μ ∧ 0 < xi ∧ (∃ qxi : ℚ, (qxi : ℝ) = xi) ∧
      ¬ ((∃ qγ : ℚ, (qγ : ℝ) = γ) ∧ (∃ qlam : ℚ, (qlam : ℝ) = lam) ∧
        (∃ qμ : ℚ, (qμ : ℝ) = μ)) ∧
      ¬ (∃ qa : ℚ, (qa : ℝ) = criticalInit n γ lam μ xi) := by
  have hγ_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hγ_alg : IsAlgebraic ℚ (Real.sqrt 2) :=
    IsIntegral.isAlgebraic ⟨Polynomial.X ^ 2 - Polynomial.C 2,
      Polynomial.monic_X_pow_sub_C _ (by decide), by simp [Real.sq_sqrt zero_le_two]⟩
  have htr : Transcendental ℚ (criticalInit 1 (Real.sqrt 2) 1 1 1) :=
    transcendental_rat_criticalInit Nat.one_pos hγ_pos zero_lt_one zero_lt_one zero_lt_one
      hγ_alg isAlgebraic_one isAlgebraic_one isAlgebraic_one
  refine ⟨1, Real.sqrt 2, 1, 1, 1, Nat.one_pos, hγ_pos, zero_lt_one, zero_lt_one, zero_lt_one,
    ⟨1, Rat.cast_one⟩, fun h ↦ irrational_sqrt_two h.1, ?_⟩
  rintro ⟨qa, hqa⟩
  exact htr (hqa ▸ isAlgebraic_ratCast ℚ qa)

end BoundaryCounterexamples

end Papers.arxiv_2204_12136
