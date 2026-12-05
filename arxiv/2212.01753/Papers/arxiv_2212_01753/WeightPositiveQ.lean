module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Ergodicity of a generalized probabilistic cellular automaton with
   parity-based neighbourhoods", arXiv:2212.01753, https://arxiv.org/abs/2212.01753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01753.Basic
public import Papers.arxiv_2212_01753.Cylinders
public import Papers.arxiv_2212_01753.CylinderCalculus
public import Papers.arxiv_2212_01753.PolynomialRegions

/-!
# Weight Functions for the Positive-`q` Regime

Weight functions `w₀` and `w₁` for the envelope GPCA `Ê_{p,q}` in the positive-`q` regime
(`p ≥ 0`, `q > max { (-√(p² + 2) - p + 2)/2, 0 }`, `p + q ≤ 1`), together with exact drift
identities and counterexamples to four printed slips in Section 4.1 (`mainTCS.tex:912, 919, 948,
966, 972–979`).

## Main declarations

- `Papers.arxiv_2212_01753.w0PosQ`, `Papers.arxiv_2212_01753.w1PosQ`: weight functionals `w₀`
  and `w₁` for the positive-`q` regime.
- `Papers.arxiv_2212_01753.w0PosQ_diff`, `Papers.arxiv_2212_01753.w1PosQ_diff`: exact drift
  identities for `w₀` and `w₁`.
- `Papers.arxiv_2212_01753.no_stationary_qmark_of_part2`: no symmetric stationary distribution
  of `Ê_{p,q}` assigns positive probability to `?` across the entire Part (ii) region, including
  the boundary lines `p = 0` and `p + q = 1`.
- `Papers.arxiv_2212_01753.erratum_w0PosQ_eq_counterexample`,
  `Papers.arxiv_2212_01753.erratum_envPush_1q1_counterexample`,
  `Papers.arxiv_2212_01753.erratum_w1PosQ_diff_00ss_counterexample`,
  `Papers.arxiv_2212_01753.erratum_part2_lower_bound_vanishes_at_boundary`: counterexamples to
  the source slips in `mainTCS.tex:912, 919, 948, 966, 979`.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Section 4.1, lines 886–995):
  - Weight functions `w₀`, `w₁`: `w0PosQ`, `w1PosQ`, `w0PosQ_diff`, `w1PosQ_diff`.
  - Part (ii) `?`-free stationarity: `no_stationary_qmark_of_part2`.

## Formalization Notes

- `mainTCS.tex:912, 918–919` conflates `μ(0?)₀` with `μ(?0)₁` and consequently prints `- μ(0?0)₀`
  rather than `- μ(0??)₀` (`erratum_w0PosQ_eq_counterexample`), while the subsequent cancellation
  leading to lines 922–923 (`w0PosQ_diff`) is exact.
- `mainTCS.tex:948` misprints the coefficient of `μ(00⋆⋆)₀` in `Ê_{p,q} μ(1?1)₀` as `(1 - p)² r`
  instead of `(1 - p) r q` (`erratum_envPush_1q1_counterexample`).
- `mainTCS.tex:966` drops factors of `2` from `(1 - p) p r` and `(1 - p) r q` in the `μ(00⋆⋆)₀`
  coefficient of `w₁(μ) - w₁(Ê_{p,q} μ)` (`erratum_w1PosQ_diff_00ss_counterexample`), and
  `mainTCS.tex:952` omits `+` before `p q r μ(⋆⋆⋆⋆)₀`.
- `mainTCS.tex:972–979` relaxes the strictly positive `μ(00⋆⋆)₀` and `μ(⋆⋆⋆⋆)₀` coefficients to
  `r p q` and `r² p q`, which vanish on the boundaries `p = 0` and `p + q = 1`
  (`erratum_part2_lower_bound_vanishes_at_boundary`); using the exact coefficients from
  `w1PosQ_diff` recovers the full Part (ii) region.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2212_01753

/-! ### Weight Functions `w₀`, `w₁` and Exact One-Step Identities -/

section PositiveQWeights

/-- Initial weight function `w₀(μ) = μ(??)₁ + μ(1?)₁ + μ(?1)₁ + μ(0?)₁ + μ(?0)₁` for the
positive-`q` regime. -/
noncomputable def w0PosQ (μ : ProbabilityMeasure (ℤ → EnvSymbol)) : ℝ :=
  cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] +
  cylProb μ 1 ![EnvSymbol.zero, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero]

theorem w0PosQ_def (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    w0PosQ μ = cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] +
      cylProb μ 1 ![EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero] := by rfl

/-- Updated weight function `w₁(μ)` for the positive-`q` regime. -/
noncomputable def w1PosQ (μ : ProbabilityMeasure (ℤ → EnvSymbol)) : ℝ :=
  w0PosQ μ -
  cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] -
  cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] -
  cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] -
  2 * cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.one] -
  2 * cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] -
  cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
  cylProb μ 1 ![EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
  cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark]

theorem w1PosQ_def (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    w1PosQ μ = w0PosQ μ -
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] -
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] -
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] -
      2 * cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.one] -
      2 * cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] -
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 1 ![EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] := by rfl

private lemma pairCylProb_starStar_even0_symm {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hsym : IsSymmetricEnvMeasure μ) :
    pairCylProb μ 0 ![PairClass.starStar] =
      2 * cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark] := by
  have hset : pairCyl 0 ![PairClass.starStar] =
      cyl 0 ![EnvSymbol.zero, EnvSymbol.qmark] ∪
      (cyl 0 ![EnvSymbol.qmark, EnvSymbol.zero] ∪ cyl 0 ![EnvSymbol.qmark, EnvSymbol.qmark]) := by
    ext η
    simp only [mem_pairCyl_iff, Fin.forall_fin_one, Set.mem_union, mem_cyl_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, mul_zero, zero_add]
    rcases η 0 with _ | _ | _ <;> rcases η 1 with _ | _ | _ <;> simp [PairClass.ofPair_def]
  have hd1 : Disjoint (cyl 0 ![EnvSymbol.zero, EnvSymbol.qmark])
      (cyl 0 ![EnvSymbol.qmark, EnvSymbol.zero] ∪ cyl 0 ![EnvSymbol.qmark, EnvSymbol.qmark]) := by
    rw [Set.disjoint_left]; intro η h1 h2
    have e1 := h1 0
    rcases h2 with h2 | h2
    · exact absurd (e1.symm.trans (h2 0)) (by decide)
    · exact absurd (e1.symm.trans (h2 0)) (by decide)
  have hd2 : Disjoint (cyl 0 ![EnvSymbol.qmark, EnvSymbol.zero])
      (cyl 0 ![EnvSymbol.qmark, EnvSymbol.qmark]) := by
    rw [Set.disjoint_left]; intro η h1 h2
    exact absurd ((h1 1).symm.trans (h2 1)) (by decide)
  have hswap : cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.zero] =
      cylProb μ 0 ![EnvSymbol.zero, EnvSymbol.qmark] := by
    simp only [cylProb_def, hsym.cyl2_swap 0 EnvSymbol.qmark EnvSymbol.zero]
  rw [pairCylProb_def, hset,
    measure_union hd1 ((measurableSet_cyl 0 _).union (measurableSet_cyl 0 _)),
    measure_union hd2 (measurableSet_cyl 0 _),
    ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← cylProb_def, ← cylProb_def, ← cylProb_def]
  linarith

private lemma cylProb_extend_left_shift {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hsym : IsSymmetricEnvMeasure μ) {k : ℕ} (b : Fin k → EnvSymbol) :
    cylProb μ 0 b = cylProb μ 1 (Fin.cons EnvSymbol.zero b) +
      cylProb μ 1 (Fin.cons EnvSymbol.qmark b) +
      cylProb μ 1 (Fin.cons EnvSymbol.one b) := by
  have h := cylProb_extend_left μ 0 b
  rw [show (0 : ℤ) - 1 = 1 - 2 by ring, hsym.cylProb_shift_two_neg 1,
    hsym.cylProb_shift_two_neg 1, hsym.cylProb_shift_two_neg 1] at h
  exact h

theorem envPush_w0PosQ {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ) :
    w0PosQ (kernelPush (envKernel p q hp hq hpq) μ) =
      (1 - (p + q) ^ 2) * pairCylProb μ 0 ![PairClass.starStar] := by
  rw [w0PosQ_def,
    hsym.envPush_cylProb_odd2 hp hq hpq EnvSymbol.qmark EnvSymbol.qmark,
    hsym.envPush_cylProb_odd2 hp hq hpq EnvSymbol.one EnvSymbol.qmark,
    hsym.envPush_cylProb_odd2 hp hq hpq EnvSymbol.qmark EnvSymbol.one,
    hsym.envPush_cylProb_odd2 hp hq hpq EnvSymbol.zero EnvSymbol.qmark,
    hsym.envPush_cylProb_odd2 hp hq hpq EnvSymbol.qmark EnvSymbol.zero]
  simp only [PairClass.rule_def]; ring

/-- Exact one-step drift identity for `w₀(μ) - w₀(Ê_{p,q} μ)` on symmetric measures. -/
theorem w0PosQ_diff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ) :
    w0PosQ μ - w0PosQ (kernelPush (envKernel p q hp hq hpq) μ) =
      (p + q) ^ 2 * pairCylProb μ 0 ![PairClass.starStar] +
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] +
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] +
      2 * cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.one] +
      2 * cylProb μ 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] +
      cylProb μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] -
      cylProb μ 1 ![EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] -
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] := by
  have he := envPush_w0PosQ hp hq hpq hsym
  have h1q : cylProb μ 1 ![EnvSymbol.one, EnvSymbol.qmark] =
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.one] := by
    simp only [cylProb_def, hsym.cyl2_swap 1 EnvSymbol.one EnvSymbol.qmark]
  have h0q : cylProb μ 1 ![EnvSymbol.zero, EnvSymbol.qmark] =
      cylProb μ 1 ![EnvSymbol.qmark, EnvSymbol.zero] := by
    simp only [cylProb_def, hsym.cyl2_swap 1 EnvSymbol.zero EnvSymbol.qmark]
  have hlqq := cylProb_extend_left μ 1 ![EnvSymbol.qmark, EnvSymbol.qmark]
  have hlq1 := cylProb_extend_left μ 1 ![EnvSymbol.qmark, EnvSymbol.one]
  have hlq0 := cylProb_extend_left μ 1 ![EnvSymbol.qmark, EnvSymbol.zero]
  simp only [show (1 : ℤ) - 1 = 0 by ring] at hlqq hlq1 hlq0
  have hr0q := cylProb_extend_right μ 0 ![EnvSymbol.zero, EnvSymbol.qmark]
  have hrqq := cylProb_extend_right μ 0 ![EnvSymbol.qmark, EnvSymbol.qmark]
  have hss := pairCylProb_starStar_even0_symm hsym
  have hl1qq := cylProb_extend_left_shift hsym ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark]
  have hl0qq := cylProb_extend_left_shift hsym ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark]
  have hsw : cylProb μ 1 ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] =
      cylProb μ 1 ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] := by
    have h := hsym.cylProb_swap_adj 1 0 (by decide) (by decide)
      ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark]
    rw [show (![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] : Fin 4 → _) ∘
        Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ =
        ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] from by
          ext j; fin_cases j <;> rfl] at h
    exact h.symm
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl] at hlqq
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.qmark, EnvSymbol.one] =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.qmark, EnvSymbol.one] =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.qmark, EnvSymbol.one] =
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl] at hlq1
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.qmark, EnvSymbol.zero] =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.qmark, EnvSymbol.zero] =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.qmark, EnvSymbol.zero] =
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl] at hlq0
  rw [show Fin.snoc ![EnvSymbol.zero, EnvSymbol.qmark] EnvSymbol.zero =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.snoc ![EnvSymbol.zero, EnvSymbol.qmark] EnvSymbol.qmark =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.snoc ![EnvSymbol.zero, EnvSymbol.qmark] EnvSymbol.one =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl] at hr0q
  rw [show Fin.snoc ![EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.zero =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.snoc ![EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.qmark =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.snoc ![EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.one =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl] at hrqq
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.zero, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] from by
        ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] from by
        ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] from by
        ext j; fin_cases j <;> rfl] at hl1qq
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] from by
        ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] from by
        ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.one, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] from by
        ext j; fin_cases j <;> rfl] at hl0qq
  rw [he, w0PosQ_def]
  have hsum : (1 - (p + q) ^ 2) * pairCylProb μ 0 ![PairClass.starStar] +
      (p + q) ^ 2 * pairCylProb μ 0 ![PairClass.starStar] =
      pairCylProb μ 0 ![PairClass.starStar] := by ring
  linarith

theorem envPush_11qq_1 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 1
      ![EnvSymbol.one, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] =
      (1 - p) ^ 2 * openProb p q ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] +
      q ^ 2 * openProb p q ^ 2 * pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] +
      q ^ 2 * openProb p q ^ 2 * pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] := by
  rw [hsym.envPush_cylProb_odd4 hp hq hpq, openProb_eq]
  simp only [PairClass.sum_univ, PairClass.rule_def]; ring

theorem envPush_q1qq_1 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 1
      ![EnvSymbol.qmark, EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] =
      q * openProb p q ^ 3 * pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] := by
  rw [hsym.envPush_cylProb_odd4 hp hq hpq, openProb_eq]
  simp only [PairClass.sum_univ, PairClass.rule_def]; ring

theorem envPush_qq1_0 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 0
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] =
      q * openProb p q ^ 2 * pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] := by
  rw [envPush_cylProb_even3 hp hq hpq, openProb_eq]
  simp only [PairClass.sum_univ, PairClass.rule_def]; ring

/-- Exact one-step transition formula for `Ê_{p,q} μ(1?1)₀`. -/
theorem envPush_1q1_0 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 0
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.one] =
      (1 - p) * openProb p q * q * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] +
      openProb p q * q ^ 2 * pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] +
      openProb p q * q ^ 2 * pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] := by
  rw [envPush_cylProb_even3 hp hq hpq, openProb_eq]
  simp only [PairClass.sum_univ, PairClass.rule_def]; ring

theorem envPush_1q0_0_posQ {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 0
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] =
      (1 - p) * p * openProb p q * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] +
      p * q * openProb p q * pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] +
      p * q * openProb p q * pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] := by
  rw [envPush_cylProb_even3 hp hq hpq, openProb_eq]
  simp only [PairClass.sum_univ, PairClass.rule_def]; ring

theorem envPush_qq0_0_posQ {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 0
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] =
      p * openProb p q ^ 2 * pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] := by
  rw [envPush_cylProb_even3 hp hq hpq, openProb_eq]
  simp only [PairClass.sum_univ, PairClass.rule_def]; ring

theorem envPush_00qq_1 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 1
      ![EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] =
      p ^ 2 * openProb p q ^ 2 * pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] +
      (1 - q) ^ 2 * openProb p q ^ 2 * pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] +
      p ^ 2 * openProb p q ^ 2 * pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] := by
  rw [hsym.envPush_cylProb_odd4 hp hq hpq, openProb_eq]
  simp only [PairClass.sum_univ, PairClass.rule_def]; ring

theorem envPush_q0qq_1 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 1
      ![EnvSymbol.qmark, EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] =
      p * openProb p q ^ 3 * pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] := by
  rw [hsym.envPush_cylProb_odd4 hp hq hpq, openProb_eq]
  simp only [PairClass.sum_univ, PairClass.rule_def]; ring

private lemma pairCylProb_starStar_split_left {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hsym : IsSymmetricEnvMeasure μ) :
    pairCylProb μ 0 ![PairClass.starStar] =
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] +
      pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] +
      pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] := by
  have h := hsym.pairCylProb_extend_left_self 0 ![PairClass.starStar]
  simpa only [show Fin.cons PairClass.zeroZero ![PairClass.starStar] =
      ![PairClass.zeroZero, PairClass.starStar] from by ext j; fin_cases j <;> rfl,
    show Fin.cons PairClass.starStar ![PairClass.starStar] =
      ![PairClass.starStar, PairClass.starStar] from by ext j; fin_cases j <;> rfl,
    show Fin.cons PairClass.oneStar ![PairClass.starStar] =
      ![PairClass.oneStar, PairClass.starStar] from by ext j; fin_cases j <;> rfl] using h

/-- Exact one-step drift identity for `w₁(μ) - w₁(Ê_{p,q} μ)` on symmetric measures. -/
theorem w1PosQ_diff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hsym : IsSymmetricEnvMeasure μ) :
    w1PosQ μ - w1PosQ (kernelPush (envKernel p q hp hq hpq) μ) =
      (2 * p ^ 2 + 2 * p * q - 2 * p + 1) *
        pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] +
      (-2 * q ^ 2 + 2 * q * (2 - p) + 2 * p - 1) *
        pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] +
      (p ^ 2 - q ^ 2 + 2 * q) *
        pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] := by
  have hw0 := w0PosQ_diff hp hq hpq hsym
  have h11qq := envPush_11qq_1 hp hq hpq hsym
  have hq1qq := envPush_q1qq_1 hp hq hpq hsym
  have hqq1 := envPush_qq1_0 hp hq hpq μ
  have h1q1 := envPush_1q1_0 hp hq hpq μ
  have h1q0 := envPush_1q0_0_posQ hp hq hpq μ
  have hqq0 := envPush_qq0_0_posQ hp hq hpq μ
  have h00qq := envPush_00qq_1 hp hq hpq hsym
  have hq0qq := envPush_q0qq_1 hp hq hpq hsym
  have hss := pairCylProb_starStar_split_left hsym
  simp only [openProb_eq] at h11qq hq1qq hqq1 h1q1 h1q0 hqq0 h00qq hq0qq
  rw [w1PosQ_def, w1PosQ_def]
  linear_combination hw0 + h11qq + hq1qq + hqq1 + 2 * h1q1 + 2 * h1q0 + hqq0 - h00qq - hq0qq +
    (p + q) ^ 2 * hss

theorem part2Bound_eq_zero_of_half_le {p : ℝ} (hp : 1 / 2 ≤ p) : part2Bound p = 0 := by
  rw [part2Bound_def]
  have hs : (3 / 2 : ℝ) ≤ Real.sqrt (p ^ 2 + 2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
  exact max_eq_right (by linarith)

theorem part2Bound_eq_of_le_half {p : ℝ} (hp : p ≤ 1 / 2) :
    part2Bound p = (-Real.sqrt (p ^ 2 + 2) - p + 2) / 2 := by
  rw [part2Bound_def]
  have hs : Real.sqrt (p ^ 2 + 2) ≤ 2 - p :=
    (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith⟩
  exact max_eq_left (by linarith)

/-- For `p ≥ 0`, `q > part2Bound p`, and `p + q ≤ 1`, no symmetric stationary distribution of
`Ê_{p,q}` assigns positive probability to `?` at any site. -/
theorem no_stationary_qmark_of_part2 {p q : ℝ} (hp : 0 ≤ p) (hpq : p + q ≤ 1)
    (hq_bound : part2Bound p < q) {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hstat : IsStationary (envKernel p q hp (pos_of_part2Bound_lt hq_bound).le hpq) μ)
    (hsym : IsSymmetricEnvMeasure μ) :
    ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
  have hq_pos : 0 < q := pos_of_part2Bound_lt hq_bound
  have hq1 : q ≤ 1 := by linarith
  have hc00 := part2_coeff00_pos hp hq_pos.le
  have hc1S := part2_coeff1S_pos hp hpq hq_bound
  have hcSS := part2_coeffSS_pos (p := p) hq_pos hq1
  have hdiff := w1PosQ_diff hp hq_pos.le hpq hsym
  rw [hstat, sub_self] at hdiff
  have ht1 : 0 ≤ (2 * p ^ 2 + 2 * p * q - 2 * p + 1) *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] :=
    mul_nonneg hc00.le (pairCylProb_nonneg _ _ _)
  have ht2 : 0 ≤ (-2 * q ^ 2 + 2 * q * (2 - p) + 2 * p - 1) *
      pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] :=
    mul_nonneg hc1S.le (pairCylProb_nonneg _ _ _)
  have ht3 : 0 ≤ (p ^ 2 - q ^ 2 + 2 * q) *
      pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] :=
    mul_nonneg hcSS.le (pairCylProb_nonneg _ _ _)
  have hm0 : (2 * p ^ 2 + 2 * p * q - 2 * p + 1) *
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] = 0 := by linarith
  have hm1 : (-2 * q ^ 2 + 2 * q * (2 - p) + 2 * p - 1) *
      pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] = 0 := by linarith
  have hm2 : (p ^ 2 - q ^ 2 + 2 * q) *
      pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] = 0 := by linarith
  have h00 : pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] = 0 :=
    (mul_eq_zero.1 hm0).resolve_left hc00.ne'
  have h1S : pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] = 0 :=
    (mul_eq_zero.1 hm1).resolve_left hc1S.ne'
  have hSS : pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] = 0 :=
    (mul_eq_zero.1 hm2).resolve_left hcSS.ne'
  have hstar0 : pairCylProb μ 0 ![PairClass.starStar] = 0 := by
    have h := pairCylProb_starStar_split_left hsym
    linarith
  have hq0 : cylProb μ 0 ![EnvSymbol.qmark] = 0 := by
    have he := envPush_cylProb_even1 hp hq_pos.le hpq μ EnvSymbol.qmark
    rw [hstat] at he
    simp only [PairClass.rule_zeroZero_qmark, zero_mul, PairClass.rule_starStar_qmark,
      PairClass.rule_oneStar_qmark, add_zero, hstar0, mul_zero] at he
    exact he
  have hqvec : ![EnvSymbol.qmark] = (fun _ : Fin 1 ↦ EnvSymbol.qmark) := by
    ext j; fin_cases j; rfl
  have hq0_meas : (μ : Measure (ℤ → EnvSymbol)) (cyl 0 (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
    have h0 := (cylProb_eq_zero_iff μ 0 ![EnvSymbol.qmark]).1 hq0
    rwa [hqvec] at h0
  have hq1_meas : (μ : Measure (ℤ → EnvSymbol)) (cyl 1 (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
    have h1 := hsym.cyl1_zero_eq_one EnvSymbol.qmark
    rw [hqvec] at h1
    rw [← h1]; exact hq0_meas
  intro x
  rcases Int.even_or_odd x with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [show (n + n : ℤ) = 0 + 2 * n by ring, hsym.shift_two_int 0 n]; exact hq0_meas
  · rw [show (2 * n + 1 : ℤ) = 1 + 2 * n by ring, hsym.shift_two_int 1 n]; exact hq1_meas

end PositiveQWeights

/-! ### Counterexamples to Intermediate Positive-`q` Formulas -/

section PositiveQErrata

private lemma pairCylProb_dirac_qmark (i : ℤ) {m : ℕ} (w : Fin m → PairClass) :
    pairCylProb (diracEnvPM (fun _ ↦ EnvSymbol.qmark)) i w =
      if w = (fun _ ↦ PairClass.starStar) then 1 else 0 := by
  classical
  have hqq : PairClass.ofPair EnvSymbol.qmark EnvSymbol.qmark = PairClass.starStar := by
    simp [PairClass.ofPair_def]
  rw [pairCylProb_def, coe_diracEnvPM, Measure.dirac_apply' _ (measurableSet_pairCyl i w)]
  split_ifs with h
  · subst h
    have hmem : (fun _ : ℤ ↦ EnvSymbol.qmark) ∈
        pairCyl i (fun _ : Fin m ↦ PairClass.starStar) := by
      rw [mem_pairCyl_iff]; intro _; exact hqq
    rw [Set.indicator_of_mem hmem]; simp
  · rw [Set.indicator_of_notMem (fun hm ↦ h (funext fun t ↦
      ((mem_pairCyl_iff.1 hm) t).symm.trans hqq))]
    simp

/-- One-step pushforward `Ê_{1/4,1/4} δ_{?^ℤ}` of the all-`?` Dirac measure at `p = q = 1/4`. -/
noncomputable def quarterStepDiracQmark : ProbabilityMeasure (ℤ → EnvSymbol) :=
  kernelPush (envKernel (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num))
    (diracEnvPM (fun _ ↦ EnvSymbol.qmark))

theorem quarterStepDiracQmark_def :
    quarterStepDiracQmark =
      kernelPush (envKernel (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num))
        (diracEnvPM (fun _ ↦ EnvSymbol.qmark)) := by rfl

theorem isSymmetricEnvMeasure_quarterStepDiracQmark :
    IsSymmetricEnvMeasure quarterStepDiracQmark :=
  lemma_suffice (by norm_num) (by norm_num) (by norm_num) isSymmetricEnvMeasure_dirac_qmark

private lemma pairCylProb3_dirac_qmark (c₀ c₁ c₂ : PairClass) :
    pairCylProb (diracEnvPM (fun _ ↦ EnvSymbol.qmark)) 0 ![c₀, c₁, c₂] =
      if c₀ = PairClass.starStar ∧ c₁ = PairClass.starStar ∧ c₂ = PairClass.starStar
      then 1 else 0 := by
  rw [pairCylProb_dirac_qmark]
  have h : (![c₀, c₁, c₂] = fun _ : Fin 3 ↦ PairClass.starStar) ↔
      c₀ = PairClass.starStar ∧ c₁ = PairClass.starStar ∧ c₂ = PairClass.starStar := by
    constructor
    · intro he
      exact ⟨by simpa using congrFun he 0, by simpa using congrFun he 1,
        by simpa using congrFun he 2⟩
    · rintro ⟨rfl, rfl, rfl⟩; ext j; fin_cases j <;> rfl
  simp [h]

private lemma cylProb_quarterStep_even4 (b₀ b₁ b₂ b₃ : EnvSymbol) :
    cylProb quarterStepDiracQmark 0 ![b₀, b₁, b₂, b₃] =
      PairClass.starStar.rule (1 / 4) (1 / 4) b₀ *
      PairClass.starStar.rule (1 / 4) (1 / 4) b₁ *
      PairClass.starStar.rule (1 / 4) (1 / 4) b₂ *
      PairClass.starStar.rule (1 / 4) (1 / 4) b₃ := by
  rw [quarterStepDiracQmark_def, envPush_cylProb_even4]
  simp only [PairClass.sum_univ, pairCylProb3_dirac_qmark]
  simp

private def fin4EnvEquiv :
    (Fin (2 * 2) → EnvSymbol) ≃ (EnvSymbol × EnvSymbol) × (EnvSymbol × EnvSymbol) where
  toFun a := ((a 0, a 1), (a 2, a 3))
  invFun x := ![x.1.1, x.1.2, x.2.1, x.2.2]
  left_inv a := by ext j; fin_cases j <;> rfl
  right_inv _ := rfl

private lemma quarterStep_pairCylProb (c₀ c₁ : PairClass) :
    pairCylProb quarterStepDiracQmark 0 ![c₀, c₁] =
      (∑ z₀ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₀.1 z₀.2 = c₀ then
        PairClass.starStar.rule (1 / 4) (1 / 4) z₀.1 *
        PairClass.starStar.rule (1 / 4) (1 / 4) z₀.2 else 0) *
      (∑ z₁ : EnvSymbol × EnvSymbol, if PairClass.ofPair z₁.1 z₁.2 = c₁ then
        PairClass.starStar.rule (1 / 4) (1 / 4) z₁.1 *
        PairClass.starStar.rule (1 / 4) (1 / 4) z₁.2 else 0) := by
  rw [pairCylProb_eq_sum_cylProb, Finset.sum_filter]
  rw [Fintype.sum_equiv fin4EnvEquiv _
    (fun x ↦ if PairClass.ofPair x.1.1 x.1.2 = c₀ ∧ PairClass.ofPair x.2.1 x.2.2 = c₁ then
      cylProb quarterStepDiracQmark 0 ![x.1.1, x.1.2, x.2.1, x.2.2] else 0)
    (fun a ↦ by
      have heq : blockPairClass a = ![c₀, c₁] ↔
          PairClass.ofPair (a 0) (a 1) = c₀ ∧ PairClass.ofPair (a 2) (a 3) = c₁ := by
        simp only [funext_iff, Fin.forall_fin_two, blockPairClass_apply]; rfl
      have h0 : (fin4EnvEquiv a).1.1 = a 0 := rfl
      have h1 : (fin4EnvEquiv a).1.2 = a 1 := rfl
      have h2 : (fin4EnvEquiv a).2.1 = a 2 := rfl
      have h3 : (fin4EnvEquiv a).2.2 = a 3 := rfl
      have ha : ![a 0, a 1, a 2, a 3] = a := by ext j; fin_cases j <;> rfl
      rw [h0, h1, h2, h3]
      simp only [heq, ha]),
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
  by_cases h0 : PairClass.ofPair z₀.1 z₀.2 = c₀ <;>
    by_cases h1 : PairClass.ofPair z₁.1 z₁.2 = c₁ <;>
    simp [h0, h1, cylProb_quarterStep_even4, mul_assoc]

private lemma quarterStep_00_starStar :
    pairCylProb quarterStepDiracQmark 0 ![PairClass.zeroZero, PairClass.starStar] = 1 / 32 := by
  rw [quarterStep_pairCylProb]
  simp only [Fintype.sum_prod_type, sum_envSymbol, PairClass.ofPair_def, PairClass.rule_def]
  norm_num

private lemma quarterStep_1S_starStar :
    pairCylProb quarterStepDiracQmark 0 ![PairClass.oneStar, PairClass.starStar] = 7 / 32 := by
  rw [quarterStep_pairCylProb]
  simp only [Fintype.sum_prod_type, sum_envSymbol, PairClass.ofPair_def, PairClass.rule_def]
  norm_num

private lemma quarterStep_SS_starStar :
    pairCylProb quarterStepDiracQmark 0 ![PairClass.starStar, PairClass.starStar] = 1 / 4 := by
  rw [quarterStep_pairCylProb]
  simp only [Fintype.sum_prod_type, sum_envSymbol, PairClass.ofPair_def, PairClass.rule_def]
  norm_num

/-- Two-step pushforward `Ê_{1/4,1/4}(Ê_{1/4,1/4} δ_{?^ℤ})` of the all-`?` Dirac measure at
`p = q = 1/4`. -/
noncomputable def twoStepQuarterDiracQmark : ProbabilityMeasure (ℤ → EnvSymbol) :=
  kernelPush (envKernel (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num))
    quarterStepDiracQmark

theorem twoStepQuarterDiracQmark_def :
    twoStepQuarterDiracQmark =
      kernelPush (envKernel (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num))
        quarterStepDiracQmark := by rfl

private lemma inParamSpace_quarter_quarter : InParamSpace (1 / 4) (1 / 4) := by
  rw [inParamSpace_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample showing that on the symmetric measure `μ = twoStepQuarterDiracQmark`,
`μ(0?)₀ = 15/128 ≠ 1/16 = μ(?0)₁` and `w₀(μ) - w₀(Ê_{1/4,1/4} μ)` differs from the intermediate
formula subtracting `μ(0?0)₀`. -/
theorem erratum_w0PosQ_eq_counterexample :
    ∃ (hp : (0 : ℝ) ≤ 1 / 4) (hq : (0 : ℝ) ≤ 1 / 4) (hpq : (1 / 4 : ℝ) + 1 / 4 ≤ 1),
      InParamSpace (1 / 4) (1 / 4) ∧
      IsSymmetricEnvMeasure twoStepQuarterDiracQmark ∧
      cylProb twoStepQuarterDiracQmark 0 ![EnvSymbol.zero, EnvSymbol.qmark] = 15 / 128 ∧
      cylProb twoStepQuarterDiracQmark 1 ![EnvSymbol.qmark, EnvSymbol.zero] = 1 / 16 ∧
      (15 / 128 : ℝ) ≠ 1 / 16 ∧
      w0PosQ twoStepQuarterDiracQmark -
          w0PosQ (kernelPush (envKernel (1 / 4) (1 / 4) hp hq hpq) twoStepQuarterDiracQmark) ≠
        (1 / 4 + 1 / 4) ^ 2 * pairCylProb twoStepQuarterDiracQmark 0 ![PairClass.starStar] +
          cylProb twoStepQuarterDiracQmark 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] +
          cylProb twoStepQuarterDiracQmark 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] +
          2 * cylProb twoStepQuarterDiracQmark 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.one] +
          2 * cylProb twoStepQuarterDiracQmark 0 ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] +
          cylProb twoStepQuarterDiracQmark 0 ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] -
          cylProb twoStepQuarterDiracQmark 0
            ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] := by
  have hparam := inParamSpace_quarter_quarter
  have hp := hparam.p_nonneg
  have hq := hparam.q_nonneg
  have hpq := hparam.add_le_one
  have hsym_μ : IsSymmetricEnvMeasure twoStepQuarterDiracQmark := by
    rw [twoStepQuarterDiracQmark_def]
    exact lemma_suffice hp hq hpq isSymmetricEnvMeasure_quarterStepDiracQmark
  have h0q : cylProb twoStepQuarterDiracQmark 0 ![EnvSymbol.zero, EnvSymbol.qmark] = 15 / 128 := by
    rw [twoStepQuarterDiracQmark_def,
      envPush_cylProb_eq_sum_pairClass hp hq hpq quarterStepDiracQmark 0
        ![EnvSymbol.zero, EnvSymbol.qmark] 0 2 ![0, 1]
        (fun j ↦ by fin_cases j <;> simp),
      sum_pairClass_fin2]
    simp only [PairClass.sum_univ, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, PairClass.rule_def,
      quarterStep_00_starStar, quarterStep_1S_starStar, quarterStep_SS_starStar]
    ring
  have hss_q : pairCylProb quarterStepDiracQmark 0 ![PairClass.starStar] = 1 / 2 := by
    have h' := pairCylProb_starStar_split_left isSymmetricEnvMeasure_quarterStepDiracQmark
    have hs := quarterStep_00_starStar
    have h1 := quarterStep_1S_starStar
    have h2 := quarterStep_SS_starStar
    linarith
  have hq0 : cylProb twoStepQuarterDiracQmark 1 ![EnvSymbol.qmark, EnvSymbol.zero] = 1 / 16 := by
    rw [twoStepQuarterDiracQmark_def,
      isSymmetricEnvMeasure_quarterStepDiracQmark.envPush_cylProb_odd2 hp hq hpq
        EnvSymbol.qmark EnvSymbol.zero]
    simp only [PairClass.rule_def, hss_q]; norm_num
  refine ⟨hp, hq, hpq, hparam, hsym_μ, h0q, hq0, by norm_num, ?_⟩
  have h1q : cylProb twoStepQuarterDiracQmark 1 ![EnvSymbol.one, EnvSymbol.qmark] =
      cylProb twoStepQuarterDiracQmark 1 ![EnvSymbol.qmark, EnvSymbol.one] := by
    rw [cylProb_def, cylProb_def, hsym_μ.cyl2_swap 1 EnvSymbol.one EnvSymbol.qmark]
  have h0q1 : cylProb twoStepQuarterDiracQmark 1 ![EnvSymbol.zero, EnvSymbol.qmark] =
      cylProb twoStepQuarterDiracQmark 1 ![EnvSymbol.qmark, EnvSymbol.zero] := by
    rw [cylProb_def, cylProb_def, hsym_μ.cyl2_swap 1 EnvSymbol.zero EnvSymbol.qmark]
  have hlqq := cylProb_extend_left twoStepQuarterDiracQmark 1 ![EnvSymbol.qmark, EnvSymbol.qmark]
  have hlq1 := cylProb_extend_left twoStepQuarterDiracQmark 1 ![EnvSymbol.qmark, EnvSymbol.one]
  have hlq0 := cylProb_extend_left twoStepQuarterDiracQmark 1 ![EnvSymbol.qmark, EnvSymbol.zero]
  simp only [show (1 : ℤ) - 1 = 0 by ring] at hlqq hlq1 hlq0
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.qmark, EnvSymbol.qmark] =
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl] at hlqq
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.qmark, EnvSymbol.one] =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.qmark, EnvSymbol.one] =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.qmark, EnvSymbol.one] =
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl] at hlq1
  rw [show Fin.cons EnvSymbol.zero ![EnvSymbol.qmark, EnvSymbol.zero] =
      ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.qmark ![EnvSymbol.qmark, EnvSymbol.zero] =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.cons EnvSymbol.one ![EnvSymbol.qmark, EnvSymbol.zero] =
      ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl] at hlq0
  have hrqq := cylProb_extend_right twoStepQuarterDiracQmark 0 ![EnvSymbol.qmark, EnvSymbol.qmark]
  rw [show Fin.snoc ![EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.zero =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.zero] from by ext j; fin_cases j <;> rfl,
    show Fin.snoc ![EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.qmark =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.qmark] from by ext j; fin_cases j <;> rfl,
    show Fin.snoc ![EnvSymbol.qmark, EnvSymbol.qmark] EnvSymbol.one =
      ![EnvSymbol.qmark, EnvSymbol.qmark, EnvSymbol.one] from by ext j; fin_cases j <;> rfl] at hrqq
  have hss_μ := pairCylProb_starStar_even0_symm hsym_μ
  have he_μ := envPush_w0PosQ hp hq hpq hsym_μ
  have h0qq_val :
      cylProb twoStepQuarterDiracQmark 0
        ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.qmark] = 15 / 256 := by
    rw [twoStepQuarterDiracQmark_def, envPush_cylProb_even3 hp hq hpq quarterStepDiracQmark]
    simp only [PairClass.sum_univ, PairClass.rule_def,
      quarterStep_00_starStar, quarterStep_1S_starStar, quarterStep_SS_starStar]
    ring
  have h0q0_val :
      cylProb twoStepQuarterDiracQmark 0
        ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.zero] = 15 / 512 := by
    rw [twoStepQuarterDiracQmark_def, envPush_cylProb_even3 hp hq hpq quarterStepDiracQmark]
    simp only [PairClass.sum_univ, PairClass.rule_def,
      quarterStep_00_starStar, quarterStep_1S_starStar, quarterStep_SS_starStar]
    ring
  have h0q1_val :
      cylProb twoStepQuarterDiracQmark 0
        ![EnvSymbol.zero, EnvSymbol.qmark, EnvSymbol.one] = 15 / 512 := by
    rw [twoStepQuarterDiracQmark_def, envPush_cylProb_even3 hp hq hpq quarterStepDiracQmark]
    simp only [PairClass.sum_univ, PairClass.rule_def,
      quarterStep_00_starStar, quarterStep_1S_starStar, quarterStep_SS_starStar]
    ring
  intro heq
  rw [w0PosQ_def, he_μ] at heq
  have hpow : (1 - ((1 / 4 : ℝ) + 1 / 4) ^ 2) *
        pairCylProb twoStepQuarterDiracQmark 0 ![PairClass.starStar] +
      ((1 / 4 : ℝ) + 1 / 4) ^ 2 *
        pairCylProb twoStepQuarterDiracQmark 0 ![PairClass.starStar] =
      pairCylProb twoStepQuarterDiracQmark 0 ![PairClass.starStar] := by ring
  linarith

/-- Counterexample showing that for `p = q = 1/4` (`r = 1/2`) and the symmetric measure
`μ = Ê_{1/4,1/4} δ_{?^ℤ}`, `Ê_{p,q} μ(1?1)₀ = 9/512`, whereas replacing `(1 - p) r q` by
`(1 - p)² r` in the `μ(00⋆⋆)₀` coefficient yields `3/128`. -/
theorem erratum_envPush_1q1_counterexample :
    ∃ (hp : (0 : ℝ) ≤ 1 / 4) (hq : (0 : ℝ) ≤ 1 / 4) (hpq : (1 / 4 : ℝ) + 1 / 4 ≤ 1),
      InParamSpace (1 / 4) (1 / 4) ∧
      IsSymmetricEnvMeasure quarterStepDiracQmark ∧
      cylProb (kernelPush (envKernel (1 / 4) (1 / 4) hp hq hpq) quarterStepDiracQmark) 0
        ![EnvSymbol.one, EnvSymbol.qmark, EnvSymbol.one] = 9 / 512 ∧
      ((1 - 1 / 4) ^ 2 * openProb (1 / 4) (1 / 4) *
          pairCylProb quarterStepDiracQmark 0 ![PairClass.zeroZero, PairClass.starStar] +
        openProb (1 / 4) (1 / 4) * (1 / 4) ^ 2 *
          pairCylProb quarterStepDiracQmark 0 ![PairClass.oneStar, PairClass.starStar] +
        openProb (1 / 4) (1 / 4) * (1 / 4) ^ 2 *
          pairCylProb quarterStepDiracQmark 0 ![PairClass.starStar, PairClass.starStar]) =
        3 / 128 ∧
      (9 / 512 : ℝ) ≠ 3 / 128 := by
  have h := inParamSpace_quarter_quarter
  refine ⟨h.p_nonneg, h.q_nonneg, h.add_le_one, h,
    isSymmetricEnvMeasure_quarterStepDiracQmark, ?_, ?_, by norm_num⟩
  · rw [envPush_1q1_0 h.p_nonneg h.q_nonneg h.add_le_one quarterStepDiracQmark,
      quarterStep_00_starStar, quarterStep_1S_starStar, quarterStep_SS_starStar, openProb_eq]
    norm_num
  · rw [quarterStep_00_starStar, quarterStep_1S_starStar, quarterStep_SS_starStar, openProb_eq]
    norm_num

/-- Counterexample showing that for `p = q = 1/4` (`r = 1/2`) and the symmetric measure
`μ = Ê_{1/4,1/4} δ_{?^ℤ}`, `w₁(μ) - w₁(Ê_{p,q} μ) = 13/64`, whereas omitting the factors of `2`
on `(1 - p) p r` and `(1 - p) r q` in the `μ(00⋆⋆)₀` coefficient yields `101/512`. -/
theorem erratum_w1PosQ_diff_00ss_counterexample :
    ∃ (hp : (0 : ℝ) ≤ 1 / 4) (hq : (0 : ℝ) ≤ 1 / 4) (hpq : (1 / 4 : ℝ) + 1 / 4 ≤ 1),
      InParamSpace (1 / 4) (1 / 4) ∧
      IsSymmetricEnvMeasure quarterStepDiracQmark ∧
      w1PosQ quarterStepDiracQmark -
        w1PosQ (kernelPush (envKernel (1 / 4) (1 / 4) hp hq hpq) quarterStepDiracQmark) =
        13 / 64 ∧
      (((1 / 4 + 1 / 4) ^ 2 + (1 - 1 / 4) ^ 2 * openProb (1 / 4) (1 / 4) ^ 2 +
          (1 - 1 / 4) * (1 / 4) * openProb (1 / 4) (1 / 4) +
          (1 - 1 / 4) * openProb (1 / 4) (1 / 4) * (1 / 4) -
          (1 / 4) ^ 2 * openProb (1 / 4) (1 / 4) ^ 2) *
          pairCylProb quarterStepDiracQmark 0 ![PairClass.zeroZero, PairClass.starStar] +
        (-2 * (1 / 4) ^ 2 + 2 * (1 / 4) * (2 - 1 / 4) + 2 * (1 / 4) - 1) *
          pairCylProb quarterStepDiracQmark 0 ![PairClass.oneStar, PairClass.starStar] +
        ((1 / 4) ^ 2 - (1 / 4) ^ 2 + 2 * (1 / 4)) *
          pairCylProb quarterStepDiracQmark 0 ![PairClass.starStar, PairClass.starStar]) =
        101 / 512 ∧
      (13 / 64 : ℝ) ≠ 101 / 512 := by
  have h := inParamSpace_quarter_quarter
  refine ⟨h.p_nonneg, h.q_nonneg, h.add_le_one, h,
    isSymmetricEnvMeasure_quarterStepDiracQmark, ?_, ?_, by norm_num⟩
  · rw [w1PosQ_diff h.p_nonneg h.q_nonneg h.add_le_one isSymmetricEnvMeasure_quarterStepDiracQmark,
      quarterStep_00_starStar, quarterStep_1S_starStar, quarterStep_SS_starStar]
    norm_num
  · rw [quarterStep_00_starStar, quarterStep_1S_starStar, quarterStep_SS_starStar, openProb_eq]
    norm_num

/-- Counterexample showing that the weakened lower-bound coefficients `r p q` and `r² p q` vanish
on the valid boundary parameter `(p, q) = (0, 1/2)` for `μ = δ_{?^ℤ}`, whereas the exact drift
`w₁(μ) - w₁(Ê_{0,1/2} μ)` equals `3/4 > 0`. -/
theorem erratum_part2_lower_bound_vanishes_at_boundary :
    ∃ (hp : (0 : ℝ) ≤ 0) (hq : (0 : ℝ) ≤ 1 / 2) (hpq : (0 : ℝ) + 1 / 2 ≤ 1),
      InParamSpace 0 (1 / 2) ∧
      part2Bound 0 < 1 / 2 ∧
      IsSymmetricEnvMeasure (diracEnvPM (fun _ ↦ EnvSymbol.qmark)) ∧
      w1PosQ (diracEnvPM (fun _ ↦ EnvSymbol.qmark)) -
          w1PosQ (kernelPush (envKernel 0 (1 / 2) hp hq hpq)
            (diracEnvPM (fun _ ↦ EnvSymbol.qmark))) = 3 / 4 ∧
      (openProb 0 (1 / 2) * 0 * (1 / 2) *
          pairCylProb (diracEnvPM (fun _ ↦ EnvSymbol.qmark)) 0
            ![PairClass.zeroZero, PairClass.starStar] +
        (-2 * (1 / 2) ^ 2 + 2 * (1 / 2) * (2 - 0) + 2 * 0 - 1) *
          pairCylProb (diracEnvPM (fun _ ↦ EnvSymbol.qmark)) 0
            ![PairClass.oneStar, PairClass.starStar] +
        openProb 0 (1 / 2) ^ 2 * 0 * (1 / 2) *
          pairCylProb (diracEnvPM (fun _ ↦ EnvSymbol.qmark)) 0
            ![PairClass.starStar, PairClass.starStar]) = 0 := by
  have hp : (0 : ℝ) ≤ 0 := le_rfl
  have hq : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hpq : (0 : ℝ) + 1 / 2 ≤ 1 := by norm_num
  have hparam : InParamSpace 0 (1 / 2) := by
    rw [inParamSpace_iff]; refine ⟨hp, by norm_num, hq, by norm_num, by norm_num, hpq⟩
  refine ⟨hp, hq, hpq, hparam, ?_, isSymmetricEnvMeasure_dirac_qmark, ?_, ?_⟩
  · rw [part2Bound_zero]
    exact lt_trans part2Bound_zero_approx.2 (by norm_num)
  · rw [w1PosQ_diff hp hq hpq isSymmetricEnvMeasure_dirac_qmark]
    simp only [pairCylProb_dirac_qmark]
    have h00 : ![PairClass.zeroZero, PairClass.starStar] ≠ fun _ ↦ PairClass.starStar := by
      intro h; have := congrFun h 0; contradiction
    have h1S : ![PairClass.oneStar, PairClass.starStar] ≠ fun _ ↦ PairClass.starStar := by
      intro h; have := congrFun h 0; contradiction
    have hSS : ![PairClass.starStar, PairClass.starStar] = fun _ ↦ PairClass.starStar := by
      ext j; fin_cases j <;> rfl
    simp [h00, h1S, hSS]; norm_num
  · simp only [pairCylProb_dirac_qmark, openProb_eq]
    have h1S : ![PairClass.oneStar, PairClass.starStar] ≠ fun _ ↦ PairClass.starStar := by
      intro h; have := congrFun h 0; contradiction
    simp [h1S]

end PositiveQErrata

end Papers.arxiv_2212_01753
