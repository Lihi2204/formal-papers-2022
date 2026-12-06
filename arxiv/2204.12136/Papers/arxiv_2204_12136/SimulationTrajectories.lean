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

public import Papers.arxiv_2204_12136.LerchTranscendence
public import Papers.arxiv_2204_12136.Recurrence

/-!
# Algebraicity Propagation and Simulation Trajectories (`arXiv:2204.12136v3`)

Algebraicity and transcendence propagation along solutions of the affine-rate second-order
recurrence relation, together with certified rational enclosures and divergence trajectories for
the numerical simulation benchmark (`n = 5`, `γ = 3 / 20`, `λ = 1 / 20`, `μ = 3 / 100`, `ξ = 1`)
of Jens Walter Fischer, *Transcendental solution to linear coefficient non-homogeneous second order
recurrence relation with constant non-homogenity* (`arXiv:2204.12136v3`).

## Main declarations

* `Papers.arxiv_2204_12136.isAlgebraic_mainRecSeq`: preservation of `ℚ`-algebraicity across all
  indices of `Papers.arxiv_2204_12136.mainRecSeq` when `0 < n` and `lam ≠ 0`.
* `Papers.arxiv_2204_12136.transcendental_rat_mainRecSeq_of_transcendental_init`: propagation of
  `ℚ`-transcendence from a transcendental initial value `a` to every positive-index term `seq i`
  (`1 ≤ i`) under algebraic parameters `γ, lam, μ, xi` with `0 < n` and `0 < γ, lam, μ`.
* `Papers.arxiv_2204_12136.fig1Shift`, `Papers.arxiv_2204_12136.fig1Shift_def`,
  `Papers.arxiv_2204_12136.fig1Gamma`, `Papers.arxiv_2204_12136.fig1Gamma_def`,
  `Papers.arxiv_2204_12136.fig1Lam`, `Papers.arxiv_2204_12136.fig1Lam_def`,
  `Papers.arxiv_2204_12136.fig1Mu`, `Papers.arxiv_2204_12136.fig1Mu_def`,
  `Papers.arxiv_2204_12136.fig1Xi`, `Papers.arxiv_2204_12136.fig1Xi_def`:
  exact rational benchmark parameters for the simulated recurrence trajectories.
* `Papers.arxiv_2204_12136.fig1LowerCharRoot_bounds`,
  `Papers.arxiv_2204_12136.fig1Threshold_bounds`: tight rational enclosures for the smaller
  characteristic root and for the Lerch threshold expression
  `(fig1Xi / fig1Lam) * (lerchPhi fig1Shift (lowerCharRoot fig1Gamma fig1Lam fig1Mu) -`
  `(fig1Shift : ℝ)⁻¹)` inside `(924 / 1000, 925 / 1000)`.
* `Papers.arxiv_2204_12136.fig1Subcritical_tendsto_atBot`,
  `Papers.arxiv_2204_12136.fig1LowestCurve_step9_lt_neg1500`: divergence to `-∞` for all
  subcritical initial values `a ≤ 924 / 1000` and explicit step-`9` bound `seq 9 < -1500` for
  `a ≤ 914789 / 1000000`.
* `Papers.arxiv_2204_12136.fig1Supercritical_tendsto_atTop`,
  `Papers.arxiv_2204_12136.fig1HighestCurve_step9_gt_1500`: strict positivity on `i ≥ 1` and
  divergence to `+∞` for all supercritical initial values `925 / 1000 ≤ a`, together with the
  explicit step-`9` bound `1500 < seq 9` for `934789 / 1000000 ≤ a`.

## Source correspondence

- `Publication_transcendental_positive_sol_Recurrence_order_2.tex` (Abstract `125–128` and
  Section 4 `430–473`): `Papers.arxiv_2204_12136.isAlgebraic_mainRecSeq`,
  `Papers.arxiv_2204_12136.transcendental_rat_mainRecSeq_of_transcendental_init`.
- `Publication_transcendental_positive_sol_Recurrence_order_2.tex` (`465–470`) and
  `Expected_value_recurrence_simulation_attempts.tex` (`1–192`):
  `Papers.arxiv_2204_12136.fig1Shift`, `Papers.arxiv_2204_12136.fig1Gamma`,
  `Papers.arxiv_2204_12136.fig1Lam`,
  `Papers.arxiv_2204_12136.fig1Mu`, `Papers.arxiv_2204_12136.fig1Xi`,
  `Papers.arxiv_2204_12136.fig1LowerCharRoot_bounds`,
  `Papers.arxiv_2204_12136.fig1Threshold_bounds`,
  `Papers.arxiv_2204_12136.fig1Subcritical_tendsto_atBot`,
  `Papers.arxiv_2204_12136.fig1LowestCurve_step9_lt_neg1500`,
  `Papers.arxiv_2204_12136.fig1Supercritical_tendsto_atTop`,
  `Papers.arxiv_2204_12136.fig1HighestCurve_step9_gt_1500`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12136

/-! ### Algebraicity and transcendence propagation along `mainRecSeq` -/

/-- If `0 < n`, `lam ≠ 0`, and `γ`, `lam`, `μ`, `xi`, `a` are algebraic over `ℚ`, then every term
`Papers.arxiv_2204_12136.mainRecSeq n γ lam μ xi a i` is algebraic over `ℚ`. -/
theorem isAlgebraic_mainRecSeq {n : ℕ} {γ lam μ xi a : ℝ} (hn : 0 < n) (hlam : lam ≠ 0)
    (hγ : IsAlgebraic ℚ γ) (hlam_alg : IsAlgebraic ℚ lam) (hμ : IsAlgebraic ℚ μ)
    (hxi : IsAlgebraic ℚ xi) (ha : IsAlgebraic ℚ a) (i : ℕ) :
    IsAlgebraic ℚ (mainRecSeq n γ lam μ xi a i) := by
  let A := Subalgebra.algebraicClosure ℚ ℝ
  change mainRecSeq n γ lam μ xi a i ∈ A
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 =>
      rw [mainRecSeq_zero]
      exact A.zero_mem
    | 1 =>
      rw [mainRecSeq_one]
      exact ha
    | k + 2 =>
      rw [mainRecSeq_add_two, affineRate_apply, affineRate_apply, affineRate_apply, div_eq_mul_inv]
      have hm : ((k + 1 + n : ℕ) : ℝ) ∈ A := isAlgebraic_natCast (k + 1 + n)
      have hrate_lam : lam * ((k + 1 + n : ℕ) : ℝ) ∈ A := A.mul_mem hlam_alg hm
      have hrate_mu : μ * ((k + 1 + n : ℕ) : ℝ) ∈ A := A.mul_mem hμ hm
      have hrate_gam : γ * ((k + 1 + n : ℕ) : ℝ) ∈ A := A.mul_mem hγ hm
      have hnum : -xi + (lam * ((k + 1 + n : ℕ) : ℝ) + μ * ((k + 1 + n : ℕ) : ℝ) +
          γ * ((k + 1 + n : ℕ) : ℝ)) * mainRecSeq n γ lam μ xi a (k + 1) -
          μ * ((k + 1 + n : ℕ) : ℝ) * mainRecSeq n γ lam μ xi a k ∈ A :=
        A.sub_mem (A.add_mem (A.neg_mem hxi)
          (A.mul_mem (A.add_mem (A.add_mem hrate_lam hrate_mu) hrate_gam)
            (ih (k + 1) (by omega))))
          (A.mul_mem hrate_mu (ih k (by omega)))
      have hden_ne : lam * ((k + 1 + n : ℕ) : ℝ) ≠ 0 :=
        mul_ne_zero hlam (Nat.cast_pos.mpr (Nat.add_pos_right (k + 1) hn)).ne'
      have hinv : (lam * ((k + 1 + n : ℕ) : ℝ))⁻¹ ∈ A := by
        have hinvOf := @IsAlgebraic.invOf ℚ ℝ _ _ _ (lam * ((k + 1 + n : ℕ) : ℝ))
          (invertibleOfNonzero hden_ne) hrate_lam
        rwa [invOf_eq_inv] at hinvOf
      exact A.mul_mem hnum hinv

/-- For positive `n` and positive `ℚ`-algebraic parameters `γ`, `lam`, `μ` together with a
`ℚ`-algebraic non-homogeneity `xi`, any solution `seq` of the affine-rate main recurrence starting
from a `ℚ`-transcendental initial value `a` has `ℚ`-transcendental terms `seq i` for all
`1 ≤ i`. -/
theorem transcendental_rat_mainRecSeq_of_transcendental_init {n : ℕ} {γ lam μ xi a : ℝ}
    {seq : ℕ → ℝ} (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hγ_alg : IsAlgebraic ℚ γ) (hlam_alg : IsAlgebraic ℚ lam) (hμ_alg : IsAlgebraic ℚ μ)
    (hxi_alg : IsAlgebraic ℚ xi) (ha_tr : Transcendental ℚ a)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    {i : ℕ} (hi : 1 ≤ i) :
    Transcendental ℚ (seq i) := by
  intro hseq_alg
  apply ha_tr
  let A := Subalgebra.algebraicClosure ℚ ℝ
  change a ∈ A
  have hseq_eq : seq i =
      mainRecSeq n γ lam μ 0 1 i * a + mainRecSeq n γ lam μ xi 0 i := by
    rw [eq_mainRecSeq_of_isMainRecurrenceSol hlam.ne' hsol, mainRecSeq_affine_decomp]
  let h_i := mainRecSeq n γ lam μ 0 1 i
  let p_i := mainRecSeq n γ lam μ xi 0 i
  have hh_alg : h_i ∈ A :=
    isAlgebraic_mainRecSeq hn hlam.ne' hγ_alg hlam_alg hμ_alg isAlgebraic_zero isAlgebraic_one i
  have hp_alg : p_i ∈ A :=
    isAlgebraic_mainRecSeq hn hlam.ne' hγ_alg hlam_alg hμ_alg hxi_alg isAlgebraic_zero i
  have hh_ge : 1 ≤ h_i :=
    initial_le_of_xi_zero hn hγ hlam hμ zero_lt_one (mainRecSeq_isMainRecurrenceSol hlam.ne') hi
  have hh_ne : h_i ≠ 0 := (lt_of_lt_of_le zero_lt_one hh_ge).ne'
  have hh_inv : h_i⁻¹ ∈ A := by
    have hinvOf := @IsAlgebraic.invOf ℚ ℝ _ _ _ h_i (invertibleOfNonzero hh_ne) hh_alg
    rwa [invOf_eq_inv] at hinvOf
  have ha_eq : a = (seq i - p_i) * h_i⁻¹ := by
    have hlin : seq i = h_i * a + p_i := hseq_eq
    field_simp [hh_ne]
    linarith
  rw [ha_eq]
  exact A.mul_mem (A.sub_mem hseq_alg hp_alg) hh_inv

/-! ### Benchmark simulation parameters and threshold enclosures -/

/-- Benchmark shift parameter `5` for the simulated affine-rate recurrence trajectories. -/
@[expose, nolint defsWithUnderscore] def fig1Shift : ℕ := 5

/-- Definitional value of `Papers.arxiv_2204_12136.fig1Shift`. -/
theorem fig1Shift_def : fig1Shift = 5 := rfl

/-- Benchmark excess-drift parameter `3 / 20` (`0.15`) for the simulated affine-rate recurrence
trajectories. -/
@[expose, nolint defsWithUnderscore] noncomputable def fig1Gamma : ℝ := 3 / 20

/-- Definitional value of `Papers.arxiv_2204_12136.fig1Gamma`. -/
theorem fig1Gamma_def : fig1Gamma = 3 / 20 := rfl

/-- Benchmark forward-rate parameter `1 / 20` (`0.05`) for the simulated affine-rate recurrence
trajectories. -/
@[expose, nolint defsWithUnderscore] noncomputable def fig1Lam : ℝ := 1 / 20

/-- Definitional value of `Papers.arxiv_2204_12136.fig1Lam`. -/
theorem fig1Lam_def : fig1Lam = 1 / 20 := rfl

/-- Benchmark backward-rate parameter `3 / 100` (`0.03`) for the simulated affine-rate recurrence
trajectories. -/
@[expose, nolint defsWithUnderscore] noncomputable def fig1Mu : ℝ := 3 / 100

/-- Definitional value of `Papers.arxiv_2204_12136.fig1Mu`. -/
theorem fig1Mu_def : fig1Mu = 3 / 100 := rfl

/-- Benchmark constant non-homogeneity parameter `1` for the simulated affine-rate recurrence
trajectories. -/
@[expose, nolint defsWithUnderscore] def fig1Xi : ℝ := 1

/-- Definitional value of `Papers.arxiv_2204_12136.fig1Xi`. -/
theorem fig1Xi_def : fig1Xi = 1 := rfl

/-- Rational enclosure `[223916 / 1000000, 223967 / 1000000]` for the smaller characteristic root
at the benchmark parameters `(fig1Gamma, fig1Lam, fig1Mu)`. -/
theorem fig1LowerCharRoot_bounds :
    223916 / 1000000 ≤ lowerCharRoot fig1Gamma fig1Lam fig1Mu ∧
      lowerCharRoot fig1Gamma fig1Lam fig1Mu ≤ 223967 / 1000000 := by
  rw [lowerCharRoot_def, charDiscriminant_def, fig1Gamma_def, fig1Lam_def, fig1Mu_def]
  have hdisc : (1 / 20 + 3 / 100 + 3 / 20 : ℝ) ^ 2 - 4 * (1 / 20) * (3 / 100) = 469 / 10000 := by
    norm_num
  rw [hdisc]
  have hlin : (1 / 20 + 3 / 100 + 3 / 20 - Real.sqrt (469 / 10000)) / (2 * (3 / 100)) =
      (23 / 6 : ℝ) - (50 / 3 : ℝ) * Real.sqrt (469 / 10000) := by ring
  rw [hlin]
  have hsqrt_lo : (21656198 / 100000000 : ℝ) ≤ Real.sqrt (469 / 10000) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt_hi : Real.sqrt (469 / 10000) ≤ 21656504 / 100000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  constructor <;> linarith

/-- Strict rational enclosure `(924 / 1000, 925 / 1000)` for the Lerch critical initial-value
expression at the benchmark parameters `(fig1Shift, fig1Gamma, fig1Lam, fig1Mu, fig1Xi)`. -/
theorem fig1Threshold_bounds :
    924 / 1000 <
        (fig1Xi / fig1Lam) *
          (lerchPhi fig1Shift (lowerCharRoot fig1Gamma fig1Lam fig1Mu) - (fig1Shift : ℝ)⁻¹) ∧
      (fig1Xi / fig1Lam) *
          (lerchPhi fig1Shift (lowerCharRoot fig1Gamma fig1Lam fig1Mu) - (fig1Shift : ℝ)⁻¹) <
        925 / 1000 := by
  obtain ⟨hlo, hhi⟩ := fig1LowerCharRoot_bounds
  have hphi := lerchPhi_five_sub_inv_bounds hlo hhi
  have hratio : fig1Xi / fig1Lam = 20 := by
    rw [fig1Xi_def, fig1Lam_def]; norm_num
  rw [hratio, fig1Shift_def, Nat.cast_ofNat]
  constructor <;> linarith [hphi.1, hphi.2]

/-! ### Explicit step evaluations and subcritical/supercritical trajectory divergence -/

private lemma fig1Shift_pos : 0 < fig1Shift := by rw [fig1Shift_def]; omega
private lemma fig1Gamma_pos : 0 < fig1Gamma := by rw [fig1Gamma_def]; norm_num
private lemma fig1Lam_pos : 0 < fig1Lam := by rw [fig1Lam_def]; norm_num
private lemma fig1Mu_pos : 0 < fig1Mu := by rw [fig1Mu_def]; norm_num
private lemma fig1Xi_nonneg : 0 ≤ fig1Xi := by rw [fig1Xi_def]; norm_num

private lemma fig1_mainRecSeq_add_two (xi a : ℝ) (k : ℕ) :
    mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu xi a (k + 2) =
      -20 * xi / ((k + 6 : ℕ) : ℝ) +
        (23 / 5 : ℝ) * mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu xi a (k + 1) -
        (3 / 5 : ℝ) * mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu xi a k := by
  rw [mainRecSeq_add_two, affineRate_apply, affineRate_apply, affineRate_apply,
    fig1Shift_def, fig1Gamma_def, fig1Lam_def, fig1Mu_def]
  have hk : (k + 1 + 5 : ℕ) = k + 6 := by omega
  rw [hk]
  have hpos : ((k + 6 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]
  ring

private lemma fig1_step_eval {xi a s₀ s₁ : ℝ} {k m : ℕ} (hm : m = k + 2)
    (h₀ : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu xi a k = s₀)
    (h₁ : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu xi a (k + 1) = s₁) :
    mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu xi a m =
      -20 * xi / ((k + 6 : ℕ) : ℝ) + (23 / 5 : ℝ) * s₁ - (3 / 5 : ℝ) * s₀ := by
  rw [hm, fig1_mainRecSeq_add_two, h₀, h₁]

private lemma fig1_eval_at {a h_k p_k : ℝ} {k : ℕ}
    (hh : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 k = h_k)
    (hp : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 k = p_k) :
    mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi a k = h_k * a + p_k := by
  rw [mainRecSeq_affine_decomp, hh, hp]

private lemma fig1_hom_eval :
    mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 0 = 0 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 1 = 1 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 2 = 23 / 5 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 3 = 514 / 25 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 4 = 11477 / 125 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 5 = 256261 / 625 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 6 = 5721848 / 3125 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 7 = 127758589 / 15625 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 8 = 2852619827 / 78125 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 9 = 63693877186 / 390625 := by
  have h0 := mainRecSeq_zero fig1Shift fig1Gamma fig1Lam fig1Mu 0 1
  have h1 := mainRecSeq_one fig1Shift fig1Gamma fig1Lam fig1Mu 0 1
  have h2 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 2 = 23 / 5 := by
    rw [fig1_step_eval rfl h0 h1]; norm_num
  have h3 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 3 = 514 / 25 := by
    rw [fig1_step_eval rfl h1 h2]; norm_num
  have h4 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 4 = 11477 / 125 := by
    rw [fig1_step_eval rfl h2 h3]; norm_num
  have h5 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 5 = 256261 / 625 := by
    rw [fig1_step_eval rfl h3 h4]; norm_num
  have h6 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 6 = 5721848 / 3125 := by
    rw [fig1_step_eval rfl h4 h5]; norm_num
  have h7 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 7 = 127758589 / 15625 := by
    rw [fig1_step_eval rfl h5 h6]; norm_num
  have h8 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 8 = 2852619827 / 78125 := by
    rw [fig1_step_eval rfl h6 h7]; norm_num
  have h9 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu 0 1 9 = 63693877186 / 390625 := by
    rw [fig1_step_eval rfl h7 h8]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private lemma fig1_part_eval :
    mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 0 = 0 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 1 = 0 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 2 = -10 / 3 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 3 = -382 / 21 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 4 = -17677 / 210 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 5 = -1192333 / 3150 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 6 = -13329847 / 7875 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 7 = -6549742637 / 866250 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 8 = -146252449891 / 4331250 ∧
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 9 = -3032336844871 / 20109375 := by
  have p0 := mainRecSeq_zero fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0
  have p1 := mainRecSeq_one fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0
  have p2 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 2 = -10 / 3 := by
    rw [fig1_step_eval rfl p0 p1, fig1Xi_def]; norm_num
  have p3 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 3 = -382 / 21 := by
    rw [fig1_step_eval rfl p1 p2, fig1Xi_def]; norm_num
  have p4 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 4 = -17677 / 210 := by
    rw [fig1_step_eval rfl p2 p3, fig1Xi_def]; norm_num
  have p5 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 5 = -1192333 / 3150 := by
    rw [fig1_step_eval rfl p3 p4, fig1Xi_def]; norm_num
  have p6 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 6 = -13329847 / 7875 := by
    rw [fig1_step_eval rfl p4 p5, fig1Xi_def]; norm_num
  have p7 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 7 = -6549742637 / 866250 := by
    rw [fig1_step_eval rfl p5 p6, fig1Xi_def]; norm_num
  have p8 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 8 = -146252449891 / 4331250 := by
    rw [fig1_step_eval rfl p6 p7, fig1Xi_def]; norm_num
  have p9 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi 0 9 =
      -3032336844871 / 20109375 := by
    rw [fig1_step_eval rfl p7 p8, fig1Xi_def]; norm_num
  exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩

private lemma fig1_step9_eq {a : ℝ} {seq : ℕ → ℝ}
    (hsol : IsMainRecurrenceSol (affineRate fig1Lam fig1Shift) (affineRate fig1Mu fig1Shift)
      (affineRate fig1Gamma fig1Shift) fig1Xi a seq) :
    seq 9 = (63693877186 / 390625 : ℝ) * a + (-3032336844871 / 20109375) := by
  rw [eq_mainRecSeq_of_isMainRecurrenceSol fig1Lam_pos.ne' hsol,
    fig1_eval_at fig1_hom_eval.2.2.2.2.2.2.2.2.2 fig1_part_eval.2.2.2.2.2.2.2.2.2]

/-- Every solution of the benchmark affine-rate recurrence with initial value `a ≤ 924 / 1000`
diverges to `-∞`. -/
theorem fig1Subcritical_tendsto_atBot {a : ℝ} {seq : ℕ → ℝ} (ha : a ≤ 924 / 1000)
    (hsol : IsMainRecurrenceSol (affineRate fig1Lam fig1Shift) (affineRate fig1Mu fig1Shift)
      (affineRate fig1Gamma fig1Shift) fig1Xi a seq) :
    Filter.Tendsto seq Filter.atTop Filter.atBot := by
  have h7 : seq 7 = (127758589 / 15625 : ℝ) * a + (-6549742637 / 866250) := by
    rw [eq_mainRecSeq_of_isMainRecurrenceSol fig1Lam_pos.ne' hsol,
      fig1_eval_at fig1_hom_eval.2.2.2.2.2.2.2.1 fig1_part_eval.2.2.2.2.2.2.2.1]
  have hneg7 : seq 7 < 0 := by linarith
  exact tendsto_atBot_of_exists_neg fig1Shift_pos fig1Gamma_pos fig1Lam_pos fig1Mu_pos
    fig1Xi_nonneg hsol ⟨7, hneg7⟩

/-- Every solution of the benchmark affine-rate recurrence with initial value
`a ≤ 914789 / 1000000` falls strictly below `-1500` by step `9`. -/
theorem fig1LowestCurve_step9_lt_neg1500 {a : ℝ} {seq : ℕ → ℝ} (ha : a ≤ 914789 / 1000000)
    (hsol : IsMainRecurrenceSol (affineRate fig1Lam fig1Shift) (affineRate fig1Mu fig1Shift)
      (affineRate fig1Gamma fig1Shift) fig1Xi a seq) :
    seq 9 < -1500 := by
  have h9 := fig1_step9_eq hsol
  linarith

private lemma pos_and_tendsto_atTop_of_cert {n i₀ : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 ≤ xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    (hi₀ : 1 ≤ i₀) (hinit_pos : ∀ j, 1 ≤ j → j ≤ i₀ → 0 < seq j)
    (hprev : seq (i₀ - 1) ≤ seq i₀) (hguard : xi < affineRate γ n i₀ * seq i₀) :
    (∀ i ≥ 1, 0 < seq i) ∧ Filter.Tendsto seq Filter.atTop Filter.atTop := by
  have hrec := (isMainRecurrenceSol_def _ _ _ _ _ _).mp hsol |>.2.2
  have hi₀n_pos : (0 : ℝ) < ((i₀ + n : ℕ) : ℝ) := by positivity
  have hden_pos : 0 < affineRate lam n i₀ := by
    rw [affineRate_apply]; exact mul_pos hlam hi₀n_pos
  let δ : ℝ := (affineRate γ n i₀ * seq i₀ - xi) / affineRate lam n i₀
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hguard) hden_pos
  have hδ_mul : lam * ((i₀ + n : ℕ) : ℝ) * δ = γ * ((i₀ + n : ℕ) : ℝ) * seq i₀ - xi := by
    have hmul : affineRate lam n i₀ * δ = affineRate γ n i₀ * seq i₀ - xi :=
      mul_div_cancel₀ _ hden_pos.ne'
    simpa only [affineRate_apply] using hmul
  have hδ_slope : lam * δ ≤ γ * seq i₀ := by
    have hle : ((i₀ + n : ℕ) : ℝ) * (lam * δ) ≤ ((i₀ + n : ℕ) : ℝ) * (γ * seq i₀) := by linarith
    exact le_of_mul_le_mul_left hle hi₀n_pos
  have hchain : ∀ m : ℕ, seq i₀ + (m : ℝ) * δ ≤ seq (i₀ + m) ∧
      seq (i₀ + m - 1) ≤ seq (i₀ + m) := by
    intro m
    induction m with
    | zero =>
      simpa using hprev
    | succ m ih =>
      have hj1 : 1 ≤ i₀ + m := by omega
      have hjn_pos : (0 : ℝ) < ((i₀ + m + n : ℕ) : ℝ) := by positivity
      have hlam_jn : 0 < lam * ((i₀ + m + n : ℕ) : ℝ) := mul_pos hlam hjn_pos
      have hstep_rec := hrec (i₀ + m) hj1
      rw [affineRate_apply, affineRate_apply, affineRate_apply] at hstep_rec
      have hsi₀_le : seq i₀ ≤ seq (i₀ + m) := by
        have hm0 : 0 ≤ (m : ℝ) * δ := by positivity
        linarith [ih.1]
      have hmu_nonneg : 0 ≤ μ * ((i₀ + m + n : ℕ) : ℝ) * (seq (i₀ + m) - seq (i₀ + m - 1)) :=
        mul_nonneg (mul_pos hμ hjn_pos).le (sub_nonneg.mpr ih.2)
      have hgam_le : γ * ((i₀ + m + n : ℕ) : ℝ) * seq i₀ ≤
          γ * ((i₀ + m + n : ℕ) : ℝ) * seq (i₀ + m) :=
        mul_le_mul_of_nonneg_left hsi₀_le (mul_pos hγ hjn_pos).le
      have hcast : ((i₀ + m + n : ℕ) : ℝ) = ((i₀ + n : ℕ) : ℝ) + (m : ℝ) := by
        push_cast; ring
      have hm_slope : (m : ℝ) * (lam * δ) ≤ (m : ℝ) * (γ * seq i₀) :=
        mul_le_mul_of_nonneg_left hδ_slope (Nat.cast_nonneg m)
      have hmul_step : lam * ((i₀ + m + n : ℕ) : ℝ) * δ ≤
          lam * ((i₀ + m + n : ℕ) : ℝ) * (seq (i₀ + m + 1) - seq (i₀ + m)) := by
        calc
          lam * ((i₀ + m + n : ℕ) : ℝ) * δ
              = lam * ((i₀ + n : ℕ) : ℝ) * δ + (m : ℝ) * (lam * δ) := by rw [hcast]; ring
          _ ≤ (γ * ((i₀ + n : ℕ) : ℝ) * seq i₀ - xi) + (m : ℝ) * (γ * seq i₀) := by
                linarith [hδ_mul, hm_slope]
          _ = γ * ((i₀ + m + n : ℕ) : ℝ) * seq i₀ - xi := by rw [hcast]; ring
          _ ≤ μ * ((i₀ + m + n : ℕ) : ℝ) * (seq (i₀ + m) - seq (i₀ + m - 1)) +
                γ * ((i₀ + m + n : ℕ) : ℝ) * seq (i₀ + m) - xi := by linarith
          _ = lam * ((i₀ + m + n : ℕ) : ℝ) * (seq (i₀ + m + 1) - seq (i₀ + m)) := by
                linarith [hstep_rec]
      have hdiff : δ ≤ seq (i₀ + m + 1) - seq (i₀ + m) :=
        le_of_mul_le_mul_left hmul_step hlam_jn
      refine ⟨?_, ?_⟩
      · rw [← Nat.add_assoc]
        push_cast
        linarith [ih.1, hdiff]
      · have hsub_eq : i₀ + (m + 1) - 1 = i₀ + m := by omega
        rw [hsub_eq, ← Nat.add_assoc]
        linarith [hdiff]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · by_cases hle : i ≤ i₀
    · exact hinit_pos i hi hle
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hle)
      have hpos_i₀ : 0 < seq i₀ := hinit_pos i₀ hi₀ le_rfl
      have hm0 : 0 ≤ (m : ℝ) * δ := by positivity
      linarith [(hchain m).1]
  · have htend_lin : Filter.Tendsto (fun m : ℕ ↦ seq i₀ + (m : ℝ) * δ)
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop (seq i₀)
        (tendsto_natCast_atTop_atTop.atTop_mul_const hδ_pos)
    have htend_shift : Filter.Tendsto (fun m : ℕ ↦ seq (m + i₀)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun m ↦ ?_) htend_lin
      simpa only [Nat.add_comm] using (hchain m).1
    exact (Filter.tendsto_add_atTop_iff_nat i₀).mp htend_shift

/-- Every solution of the benchmark affine-rate recurrence with initial value `925 / 1000 ≤ a` is
strictly positive on all indices `i ≥ 1` and diverges to `+∞`. -/
theorem fig1Supercritical_tendsto_atTop {a : ℝ} {seq : ℕ → ℝ} (ha : 925 / 1000 ≤ a)
    (hsol : IsMainRecurrenceSol (affineRate fig1Lam fig1Shift) (affineRate fig1Mu fig1Shift)
      (affineRate fig1Gamma fig1Shift) fig1Xi a seq) :
    (∀ i ≥ 1, 0 < seq i) ∧ Filter.Tendsto seq Filter.atTop Filter.atTop := by
  have hsol₀ : IsMainRecurrenceSol (affineRate fig1Lam fig1Shift) (affineRate fig1Mu fig1Shift)
      (affineRate fig1Gamma fig1Shift) fig1Xi (925 / 1000)
      (mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000)) :=
    mainRecSeq_isMainRecurrenceSol fig1Lam_pos.ne'
  obtain ⟨_, h1, h2, h3, h4, h5, h6, _, _, _⟩ := fig1_hom_eval
  obtain ⟨_, p1, p2, p3, p4, p5, p6, _, _, _⟩ := fig1_part_eval
  have hs1 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) 1 = 37 / 40 := by
    rw [fig1_eval_at h1 p1]; norm_num
  have hs2 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) 2 = 553 / 600 := by
    rw [fig1_eval_at h2 p2]; norm_num
  have hs3 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) 3 =
      8689 / 10500 := by
    rw [fig1_eval_at h3 p3]; norm_num
  have hs4 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) 4 =
      79129 / 105000 := by
    rw [fig1_eval_at h4 p4]; norm_num
  have hs5 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) 5 =
      1177891 / 1575000 := by
    rw [fig1_eval_at h5 p5]; norm_num
  have hs6 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) 6 =
      972586 / 984375 := by
    rw [fig1_eval_at h6 p6]; norm_num
  have hinit_pos : ∀ j, 1 ≤ j → j ≤ 6 →
      0 < mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) j := by
    intro j hj1 hj6
    interval_cases j <;>
      (first | rw [hs1] | rw [hs2] | rw [hs3] | rw [hs4] | rw [hs5] | rw [hs6]) <;>
      norm_num
  have hprev6 : mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) (6 - 1) ≤
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) 6 := by
    change mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) 5 ≤
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) 6
    rw [hs5, hs6]
    norm_num
  have hguard6 : fig1Xi < affineRate fig1Gamma fig1Shift 6 *
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) 6 := by
    rw [hs6, fig1Xi_def, affineRate_apply, fig1Gamma_def, fig1Shift_def]
    norm_num
  obtain ⟨hpos₀, htend₀⟩ := pos_and_tendsto_atTop_of_cert fig1Gamma_pos fig1Lam_pos fig1Mu_pos
    fig1Xi_nonneg hsol₀ (by omega : 1 ≤ 6) hinit_pos hprev6 hguard6
  have hseq_eq := eq_mainRecSeq_of_isMainRecurrenceSol fig1Lam_pos.ne' hsol
  have hle_all : ∀ i : ℕ,
      mainRecSeq fig1Shift fig1Gamma fig1Lam fig1Mu fig1Xi (925 / 1000) i ≤ seq i := by
    intro i
    match i with
    | 0 =>
      rw [hseq_eq, mainRecSeq_zero, mainRecSeq_zero]
    | k + 1 =>
      rcases ha.eq_or_lt with rfl | hlt
      · rw [hseq_eq]
      · rw [hseq_eq]
        exact (mainRecSeq_strictMono_of_pos fig1Shift_pos fig1Gamma_pos fig1Lam_pos fig1Mu_pos
          hlt (Nat.succ_pos k)).le
  exact ⟨fun i hi ↦ lt_of_lt_of_le (hpos₀ i hi) (hle_all i),
    Filter.tendsto_atTop_mono hle_all htend₀⟩

/-- Every solution of the benchmark affine-rate recurrence with initial value
`934789 / 1000000 ≤ a` exceeds `1500` by step `9`. -/
theorem fig1HighestCurve_step9_gt_1500 {a : ℝ} {seq : ℕ → ℝ} (ha : 934789 / 1000000 ≤ a)
    (hsol : IsMainRecurrenceSol (affineRate fig1Lam fig1Shift) (affineRate fig1Mu fig1Shift)
      (affineRate fig1Gamma fig1Shift) fig1Xi a seq) :
    1500 < seq 9 := by
  have h9 := fig1_step9_eq hsol
  linarith

end Papers.arxiv_2204_12136
