module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a problem of Romanoff
   type", arXiv:2201.12783, https://arxiv.org/abs/2201.12783, DOI:
   https://doi.org/10.4064/aa220207-14-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12783.Defs
public import Papers.arxiv_2201_12783.SchnirelmannBasis

import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2201_12783.SecondMoment

/-!
# Positive Lower Density and Eventual Additive Basis for Romanoff-Type Sets

Establishes under standard Lean axioms all main results of Section 1 of Yuchen Ding, *On a problem
of Romanoff type* (`arXiv:2201.12783v1`, `main.tex`), combining the
Cauchy–Schwarz and first-moment bounds of `Papers.arxiv_2201_12783.Defs`, the shifted eventual
Schnirelmann basis and density bridges of `Papers.arxiv_2201_12783.SchnirelmannBasis`, and the
linear second-moment estimate of `Papers.arxiv_2201_12783.SecondMoment`:

- **General base-$g$ Romanoff theorem** (Remark 1.1, lines 114–117): for every integer $g \ge 2$,
  $V_g(x) \gg_g x$ (`romanoffGenSetCount_linear_lower`) and
  $\underline{d}(V_g) > 0$ (`lowerAsymptoticDensity_romanoffGenSet_pos`), together with the
  positive-exponent variant $m_1, m_2 \ge 1$ (`romanoffGenPosSet_ncard_linear_lower`,
  `lowerAsymptoticDensity_romanoffGenPosSet_pos`).
- **Main Romanoff-type density theorem** (Theorem 1.1, , lines 112–113):
  $V(x) \gg x$ (`romanoffSetCount_linear_lower`) and $\underline{d}(V) > 0$
  (`lowerAsymptoticDensity_romanoffSet_pos`), as well as the positive-exponent version
  `romanoffPosSet_ncard_linear_lower` and `lowerAsymptoticDensity_romanoffPosSet_pos`.
- **Complete solution to the Chen–Yang problem** (Problem 1.1, , lines 107–111):
  exact characterization `lowerAsymptoticDensity_chenYangSet_pos_iff` ($\underline{d} > 0 \iff
  2 \le k$) and minimality `isLeast_chenYang_admissible` and
  `isLeast_chenYang_lowerAsymptoticDensity_pos` showing that $k = 2$ is the least admissible
  parameter.
- **Eventual Schnirelmann additive basis** (Corollary 1.2, , lines 121–124):
  existence of $s \ge 1$ such that every sufficiently large natural number is a sum of $s$ primes
  and $2 s$ powers $2^{m_j^2}$, proved both for $m_j \in \mathbb{N}$
  (`exists_s_eventually_sum_primes_and_two_pow_sq`) and for positive integers $m_j \ge 1$
  (`exists_s_eventually_sum_primes_and_two_pow_pos_sq`), plus the general base-$g$ versions
  (`exists_s_eventually_sum_primes_and_base_pow_sq`,
  `exists_s_eventually_sum_primes_and_base_pow_pos_sq`).

## Main declarations

- General base-$g$ density: `romanoffGenSetCount_linear_lower`,
  `lowerAsymptoticDensity_romanoffGenSet_pos`, `romanoffGenPosSet`,
  `romanoffGenPosSet_ncard_linear_lower`, `lowerAsymptoticDensity_romanoffGenPosSet_pos`.
- Base-$2$ density: `romanoffSetCount_linear_lower`, `lowerAsymptoticDensity_romanoffSet_pos`,
  `romanoffPosSet_ncard_linear_lower`, `lowerAsymptoticDensity_romanoffPosSet_pos`.
- Chen–Yang problem: `lowerAsymptoticDensity_chenYangSet_pos_of_two_le`,
  `lowerAsymptoticDensity_chenYangSet_pos_iff`, `exists_pos_chenYang_admissible`,
  `isLeast_chenYang_admissible`, `isLeast_chenYang_lowerAsymptoticDensity_pos`.
- Eventual basis corollaries: `exists_s_eventually_sum_primes_and_base_pow_sq`,
  `exists_s_eventually_sum_primes_and_base_pow_pos_sq`,
  `exists_s_eventually_sum_primes_and_two_pow_sq`,
  `exists_s_eventually_sum_primes_and_two_pow_pos_sq`.

## Source correspondence

Supports `main.tex` (`arXiv:2201.12783v1`, Section 1, lines 102–124):
- Problem 1.1 (, lines 107–111): `lowerAsymptoticDensity_chenYangSet_pos_of_two_le`,
  `lowerAsymptoticDensity_chenYangSet_pos_iff`, `exists_pos_chenYang_admissible`,
  `isLeast_chenYang_admissible`, `isLeast_chenYang_lowerAsymptoticDensity_pos`.
- Theorem 1.1 (, lines 112–113): `romanoffSetCount_linear_lower`,
  `lowerAsymptoticDensity_romanoffSet_pos`, `romanoffPosSet_ncard_linear_lower`,
  `lowerAsymptoticDensity_romanoffPosSet_pos`.
- Remark 1.1 (lines 114–117): `romanoffGenSetCount_linear_lower`,
  `lowerAsymptoticDensity_romanoffGenSet_pos`, `romanoffGenPosSet_ncard_linear_lower`,
  `lowerAsymptoticDensity_romanoffGenPosSet_pos`.
- Corollary 1.2 (, lines 121–124):
  `exists_s_eventually_sum_primes_and_two_pow_sq`,
  `exists_s_eventually_sum_primes_and_two_pow_pos_sq`,
  `exists_s_eventually_sum_primes_and_base_pow_sq`,
  `exists_s_eventually_sum_primes_and_base_pow_pos_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12783

open Finset Filter
open scoped Pointwise

/-! ### General Base-$g$ and Base-$2$ Positive Lower Density -/

/-- Linear lower bound $V_g(x) \gg_g x$ on the counting function of `romanoffGenSet g` for every
integer base $g \ge 2$. -/
theorem romanoffGenSetCount_linear_lower {g : ℕ} (hg : 2 ≤ g) :
    ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop, c * x ≤ (romanoffGenSetCount g x : ℝ) := by
  obtain ⟨c₁, hc₁, hev₁⟩ := exists_linear_lower_sum_repCountGen hg
  obtain ⟨C₂, hC₂, hev₂⟩ := exists_sum_sq_repCountGen_le hg
  refine ⟨c₁ ^ 2 / C₂, by positivity, ?_⟩
  filter_upwards [hev₁, hev₂, eventually_gt_atTop (0 : ℝ)] with x h1 h2 hx0
  have hsq : (c₁ * x) ^ 2 ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountGen g n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hcs := (hsq.trans (sq_sum_repCountGen_le hg x)).trans
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hC₂x_pos : 0 < C₂ * x := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hC₂]
  have hmul : c₁ ^ 2 * x * x ≤ (romanoffGenSetCount g x : ℝ) * C₂ * x := by
    calc c₁ ^ 2 * x * x = (c₁ * x) ^ 2 := by ring
      _ ≤ (romanoffGenSetCount g x : ℝ) * (C₂ * x) := hcs
      _ = (romanoffGenSetCount g x : ℝ) * C₂ * x := by ring
  exact le_of_mul_le_mul_right hmul hx0

/-- Positive lower asymptotic density $\underline{d}(V_g) > 0$ of `romanoffGenSet g` for every
integer base $g \ge 2$. -/
theorem lowerAsymptoticDensity_romanoffGenSet_pos {g : ℕ} (hg : 2 ≤ g) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (romanoffGenSet g) := by
  rw [lowerAsymptoticDensity_pos_iff_exists_linear_lower]
  obtain ⟨c, hc, hev⟩ := romanoffGenSetCount_linear_lower hg
  exact ⟨c, hc, hev.mono fun x hx ↦ by rwa [← romanoffGenSetCount_def]⟩

/-- Linear lower bound $V(x) \gg x$ on the counting function of `romanoffSet`. -/
theorem romanoffSetCount_linear_lower :
    ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop, c * x ≤ (romanoffSetCount x : ℝ) := by
  obtain ⟨c, hc, hev⟩ := romanoffGenSetCount_linear_lower (le_refl 2)
  exact ⟨c, hc, hev.mono fun x hx ↦ by rwa [romanoffSetCount_eq_romanoffGenSetCount_two]⟩

/-- Positive lower asymptotic density $\underline{d}(V) > 0$ of `romanoffSet`. -/
theorem lowerAsymptoticDensity_romanoffSet_pos :
    0 < ProbabilityTheory.lowerAsymptoticDensity romanoffSet := by
  rw [lowerAsymptoticDensity_pos_iff_exists_linear_lower]
  obtain ⟨c, hc, hev⟩ := romanoffSetCount_linear_lower
  exact ⟨c, hc, hev.mono fun x hx ↦ by rwa [← romanoffSetCount_def]⟩

/-- Linear lower bound on the counting function of the positive-exponent Romanoff set
`romanoffPosSet` ($m_1, m_2 \ge 1$). -/
theorem romanoffPosSet_ncard_linear_lower :
    ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop,
      c * x ≤ ((romanoffPosSet ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) := by
  obtain ⟨c₁, hc₁, hev₁⟩ := exists_linear_lower_sum_repPosCountGen (le_refl 2)
  obtain ⟨C₂, hC₂, hev₂⟩ := exists_sum_sq_repCount_le
  refine ⟨c₁ ^ 2 / C₂, by positivity, ?_⟩
  filter_upwards [hev₁, hev₂, eventually_gt_atTop (0 : ℝ)] with x h1 h2 hx0
  have hsq : (c₁ * x) ^ 2 ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repPosCountGen 2 n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hcs := (hsq.trans (sq_sum_repPosCountGen_two_le x)).trans
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div, div_le_iff₀ hC₂]
  have hmul : c₁ ^ 2 * x * x ≤ ((romanoffPosSet ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) * C₂ * x := by
    calc c₁ ^ 2 * x * x = (c₁ * x) ^ 2 := by ring
      _ ≤ ((romanoffPosSet ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) * (C₂ * x) := hcs
      _ = ((romanoffPosSet ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) * C₂ * x := by ring
  exact le_of_mul_le_mul_right hmul hx0

/-- Positive lower asymptotic density of `romanoffPosSet` ($m_1, m_2 \ge 1$). -/
theorem lowerAsymptoticDensity_romanoffPosSet_pos :
    0 < ProbabilityTheory.lowerAsymptoticDensity romanoffPosSet :=
  lowerAsymptoticDensity_pos_iff_exists_linear_lower.mpr romanoffPosSet_ncard_linear_lower

/-- General base-$g$ positive-exponent Romanoff set
$V_{g, +} = \{p + g^{m_1^2} + g^{m_2^2} : p \text{ prime},\; m_1, m_2 \ge 1\}$. -/
def romanoffGenPosSet (g : ℕ) : Set ℕ :=
  {n : ℕ | ∃ p m₁ m₂ : ℕ, p.Prime ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ n = p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2)}

/-- Membership characterization for `romanoffGenPosSet`. -/
@[simp]
theorem mem_romanoffGenPosSet_iff {g n : ℕ} :
    n ∈ romanoffGenPosSet g ↔
      ∃ p m₁ m₂ : ℕ, p.Prime ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ n = p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2) := by
  rfl

/-- Unapplied definitional unfolding of `romanoffGenPosSet`. -/
theorem romanoffGenPosSet_def (g : ℕ) :
    romanoffGenPosSet g =
      {n : ℕ | ∃ p m₁ m₂ : ℕ, p.Prime ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
        n = p + g ^ (m₁ ^ 2) + g ^ (m₂ ^ 2)} := by
  rfl

/-- At $g = 2$, `romanoffGenPosSet 2` coincides with `romanoffPosSet`. -/
theorem romanoffGenPosSet_two_eq_romanoffPosSet : romanoffGenPosSet 2 = romanoffPosSet := by
  rw [romanoffGenPosSet_def, romanoffPosSet_def]

/-- Consecutive elements $2 + 2 g$ and $3 + 2 g$ belong to `romanoffGenPosSet g`. -/
theorem two_add_two_mul_mem_romanoffGenPosSet (g : ℕ) : 2 + 2 * g ∈ romanoffGenPosSet g :=
  ⟨2, 1, 1, Nat.prime_two, le_rfl, le_rfl, by ring⟩

/-- Consecutive successor $3 + 2 g \in \mathrm{romanoffGenPosSet}(g)$. -/
theorem three_add_two_mul_mem_romanoffGenPosSet (g : ℕ) : 3 + 2 * g ∈ romanoffGenPosSet g :=
  ⟨3, 1, 1, Nat.prime_three, le_rfl, le_rfl, by ring⟩

/-- Sublinear bound on zero-exponent boundary elements in `romanoffGenSet g \ romanoffGenPosSet g`
for $g \ge 2$. -/
theorem romanoffGenSet_sdiff_pos_ncard_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      (((romanoffGenSet g \ romanoffGenPosSet g) ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) ≤
        C * (x / Real.sqrt (Real.log x)) := by
  refine ⟨12, by positivity, ?_⟩
  filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one,
    eventually_ge_atTop (3 : ℝ)] with x hpi hx3
  let M : ℕ := expCutoffGen g x
  let S : Finset ℕ := (Nat.primesLE ⌊x⌋₊ ×ˢ Finset.Icc 0 M).image
    fun pm : ℕ × ℕ ↦ pm.1 + 1 + g ^ (pm.2 ^ 2)
  have hx_pos : 0 < x := by linarith
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith))
  have hsub : (romanoffGenSet g \ romanoffGenPosSet g) ∩ Set.Icc 1 ⌊x⌋₊ ⊆ (S : Set ℕ) := by
    rintro n ⟨⟨hnV, hnot⟩, _, hnx⟩
    rcases mem_romanoffGenSet_iff.mp hnV with ⟨p, m₁, m₂, hp, rfl⟩
    have hp_le : p ≤ ⌊x⌋₊ := by omega
    have hm_bound : ∀ m : ℕ, g ^ (m ^ 2) ≤ ⌊x⌋₊ → m ≤ M := fun m hgm ↦ by
      have hpow_real : (g : ℝ) ^ (m ^ 2) ≤ x := by
        calc (g : ℝ) ^ (m ^ 2) = ((g ^ (m ^ 2) : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hgm
          _ ≤ x := Nat.floor_le hx_pos.le
      have hsq_le : (m : ℝ) ^ 2 ≤ Real.log x / Real.log (g : ℝ) := by
        rw [le_div_iff₀ hlogg_pos]
        have hlog := Real.log_le_log (pow_pos hg_pos _) hpow_real
        rwa [Real.log_pow, Nat.cast_pow] at hlog
      rw [show M = expCutoffGen g x from rfl, expCutoffGen_def]
      exact Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hsq_le)
    have hzero : m₁ = 0 ∨ m₂ = 0 := by
      by_contra hboth
      push Not at hboth
      exact hnot ⟨p, m₁, m₂, hp, by omega, by omega, rfl⟩
    rcases hzero with rfl | rfl
    · have hm₂ := hm_bound m₂ (by omega)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, m₂), Finset.mem_product.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm₂⟩⟩, by ring⟩)
    · have hm₁ := hm_bound m₁ (by omega)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, m₁), Finset.mem_product.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm₁⟩⟩, by ring⟩)
  have hcard : ((romanoffGenSet g \ romanoffGenPosSet g) ∩ Set.Icc 1 ⌊x⌋₊).ncard ≤
      Nat.primeCounting ⌊x⌋₊ * (M + 1) := by
    calc ((romanoffGenSet g \ romanoffGenPosSet g) ∩ Set.Icc 1 ⌊x⌋₊).ncard
        ≤ S.card := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub S.finite_toSet
      _ ≤ (Nat.primesLE ⌊x⌋₊ ×ˢ Finset.Icc 0 M).card := Finset.card_image_le
      _ = Nat.primeCounting ⌊x⌋₊ * (M + 1) := by
          rw [Finset.card_product, Nat.primesLE_card_eq_primeCounting, Nat.card_Icc, Nat.sub_zero]
  have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (Real.log x) := by
    have hM_le : (M : ℝ) ≤ Real.sqrt (Real.log x / Real.log (g : ℝ)) := by
      rw [show M = expCutoffGen g x from rfl, expCutoffGen_def]
      exact Nat.floor_le (Real.sqrt_nonneg _)
    have hlog2_le : Real.log 2 ≤ Real.log (g : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast hg)
    have hinv_le : (Real.log (g : ℝ))⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hlogg_pos (by norm_num)]
      linarith [Real.log_two_gt_d9]
    have hdiv_le : Real.log x / Real.log (g : ℝ) ≤ 4 * Real.log x := by
      rw [div_eq_mul_inv]; nlinarith
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_div : Real.sqrt (Real.log x / Real.log (g : ℝ)) ≤ 2 * Real.sqrt (Real.log x) := by
      calc Real.sqrt (Real.log x / Real.log (g : ℝ))
          ≤ Real.sqrt (4 * Real.log x) := Real.sqrt_le_sqrt hdiv_le
        _ = 2 * Real.sqrt (Real.log x) := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
    have hone_le : 1 ≤ Real.sqrt (Real.log x) := Real.one_le_sqrt.mpr hlogx1
    push_cast; linarith
  have hlog4 : Real.log 4 + 1 ≤ 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hpi4 : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 4 * x / Real.log x := hpi.trans (by gcongr)
  calc (((romanoffGenSet g \ romanoffGenPosSet g) ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ)
      ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (4 * x / Real.log x) * (3 * Real.sqrt (Real.log x)) :=
        mul_le_mul hpi4 hM1_le (by positivity) (by positivity)
    _ = 12 * (x / Real.sqrt (Real.log x)) := by
        set s := Real.sqrt (Real.log x)
        have hs_sq : s ^ 2 = Real.log x := Real.sq_sqrt hlogx_pos.le
        have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hlogx_pos).ne'
        rw [← hs_sq]; field_simp [hs_ne]; ring

/-- Linear lower bound on the counting function of `romanoffGenPosSet g` for every $g \ge 2$. -/
theorem romanoffGenPosSet_ncard_linear_lower {g : ℕ} (hg : 2 ≤ g) :
    ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop,
      c * x ≤ ((romanoffGenPosSet g ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) := by
  obtain ⟨c, hc, hev_low⟩ := romanoffGenSetCount_linear_lower hg
  obtain ⟨C, hC, hev_sdiff⟩ := romanoffGenSet_sdiff_pos_ncard_le hg
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hev_low, hev_sdiff,
    eventually_ge_atTop (max 2 (Real.exp ((2 * C / c) ^ 2)))] with x hlow hsdiff hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hexp : Real.exp ((2 * C / c) ^ 2) ≤ x := (le_max_right _ _).trans hx
  have hsq_log : (2 * C / c) ^ 2 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hsqrt_ge : 2 * C / c ≤ Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le hsq_log
  have hsqrt_pos : 0 < Real.sqrt (Real.log x) :=
    lt_of_lt_of_le (by positivity) hsqrt_ge
  have hsdiff_half : C * (x / Real.sqrt (Real.log x)) ≤ (c / 2) * x := by
    rw [mul_div_assoc', div_le_iff₀ hsqrt_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ (c / 2) * x)
    have hlhs : (c / 2) * x * (2 * C / c) = C * x := by field_simp [hc.ne']
    linarith
  have hunion : romanoffGenSet g ∩ Set.Icc 1 ⌊x⌋₊ ⊆
      (romanoffGenPosSet g ∩ Set.Icc 1 ⌊x⌋₊) ∪
        ((romanoffGenSet g \ romanoffGenPosSet g) ∩ Set.Icc 1 ⌊x⌋₊) := by
    intro n ⟨hnV, hnI⟩
    by_cases hnP : n ∈ romanoffGenPosSet g
    · exact Or.inl ⟨hnP, hnI⟩
    · exact Or.inr ⟨⟨hnV, hnP⟩, hnI⟩
  have hfin1 : (romanoffGenPosSet g ∩ Set.Icc 1 ⌊x⌋₊).Finite :=
    (Set.finite_Icc 1 ⌊x⌋₊).subset Set.inter_subset_right
  have hfin2 : ((romanoffGenSet g \ romanoffGenPosSet g) ∩ Set.Icc 1 ⌊x⌋₊).Finite :=
    (Set.finite_Icc 1 ⌊x⌋₊).subset Set.inter_subset_right
  have hncard : romanoffGenSetCount g x ≤
      (romanoffGenPosSet g ∩ Set.Icc 1 ⌊x⌋₊).ncard +
        ((romanoffGenSet g \ romanoffGenPosSet g) ∩ Set.Icc 1 ⌊x⌋₊).ncard := by
    rw [romanoffGenSetCount_def]
    exact (Set.ncard_le_ncard hunion (hfin1.union hfin2)).trans (Set.ncard_union_le _ _)
  have hncard_real : (romanoffGenSetCount g x : ℝ) ≤
      ((romanoffGenPosSet g ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) +
        (((romanoffGenSet g \ romanoffGenPosSet g) ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) := by
    exact_mod_cast hncard
  linarith

/-- Positive lower asymptotic density of `romanoffGenPosSet g` for every $g \ge 2$. -/
theorem lowerAsymptoticDensity_romanoffGenPosSet_pos {g : ℕ} (hg : 2 ≤ g) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (romanoffGenPosSet g) :=
  lowerAsymptoticDensity_pos_iff_exists_linear_lower.mpr (romanoffGenPosSet_ncard_linear_lower hg)

/-! ### Complete Answer to the Chen–Yang Problem -/

/-- For $k = 2$, `chenYangSet 2` has strictly positive lower asymptotic density. -/
theorem lowerAsymptoticDensity_chenYangSet_two_pos :
    0 < ProbabilityTheory.lowerAsymptoticDensity (chenYangSet 2) := by
  rw [chenYangSet_two_eq_romanoffSet]
  exact lowerAsymptoticDensity_romanoffSet_pos

/-- Shift embedding: for every $k \ge 2$ and $n \in \mathrm{romanoffSet}$, $n + (k - 2)$ belongs
to `chenYangSet k` (by padding with $k - 2$ copies of $2^{0^2} = 1$). -/
theorem add_sub_two_mem_chenYangSet_of_mem_romanoffSet {k n : ℕ} (hk : 2 ≤ k)
    (hn : n ∈ romanoffSet) :
    n + (k - 2) ∈ chenYangSet k := by
  rcases mem_romanoffSet_iff.mp hn with ⟨p, m₁, m₂, hp, rfl⟩
  rw [mem_chenYangSet_iff]
  let m : Fin k → ℕ := fun i ↦
    if i.1 = 0 then m₁ else if i.1 = 1 then m₂ else 0
  refine ⟨p, hp, m, ?_⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by intro h; exact absurd (congr_arg Fin.val h) (by simp [i₀, i₁])
  have hpair_sub : ({i₀, i₁} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hpair_sub, Finset.sum_pair hi₀₁]
  have hm₀ : m i₀ = m₁ := by simp [m, i₀]
  have hm₁ : m i₁ = m₂ := by simp [m, i₁]
  have hrest : ∑ i ∈ Finset.univ \ {i₀, i₁}, 2 ^ (m i ^ 2) = k - 2 := by
    trans ∑ _i ∈ Finset.univ \ {i₀, i₁}, 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_not : i ≠ i₀ ∧ i ≠ i₁ := by
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hi).2
      have hv0 : i.1 ≠ 0 := fun h0 ↦ hi_not.1 (Fin.ext h0)
      have hv1 : i.1 ≠ 1 := fun h1 ↦ hi_not.2 (Fin.ext h1)
      simp [m, hv0, hv1]
    · rw [Finset.sum_const, Finset.card_sdiff_of_subset hpair_sub, Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hi₀₁, smul_eq_mul, mul_one]
  rw [hm₀, hm₁, hrest]
  omega

/-- For every $k \ge 2$, `chenYangSet k` has strictly positive lower asymptotic density. -/
theorem lowerAsymptoticDensity_chenYangSet_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (chenYangSet k) := by
  rw [lowerAsymptoticDensity_pos_iff_exists_linear_lower]
  obtain ⟨c, hc, hev⟩ := romanoffSetCount_linear_lower
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  let t : ℕ := k - 2
  refine ⟨c / 2, by positivity,
    eventually_atTop.mpr ⟨max (X₀ + t) (2 * t), fun x hx ↦ ?_⟩⟩
  have hX₀_le : X₀ ≤ x - (t : ℝ) := by linarith [(le_max_left (X₀ + t) (2 * t)).trans hx]
  have h2t_le : 2 * (t : ℝ) ≤ x := (le_max_right (X₀ + t) (2 * t)).trans hx
  have hxt_nn : 0 ≤ x - (t : ℝ) := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hcount := hX₀ (x - (t : ℝ)) hX₀_le
  rw [romanoffSetCount_def] at hcount
  let f : ℕ → ℕ := (· + t)
  have hinj : Function.Injective f := fun _ _ h ↦ Nat.add_right_cancel h
  have himg_sub : f '' (romanoffSet ∩ Set.Icc 1 ⌊x - (t : ℝ)⌋₊) ⊆
      chenYangSet k ∩ Set.Icc 1 ⌊x⌋₊ := by
    rintro _ ⟨n, ⟨hnV, hn1, hn_le⟩, rfl⟩
    dsimp only [f]
    refine ⟨add_sub_two_mem_chenYangSet_of_mem_romanoffSet hk hnV, ⟨by omega, ?_⟩⟩
    have hn_real : (n : ℝ) ≤ x - (t : ℝ) :=
      (Nat.cast_le.mpr hn_le).trans (Nat.floor_le hxt_nn)
    exact Nat.le_floor (by push_cast; linarith)
  have hncard_le : (romanoffSet ∩ Set.Icc 1 ⌊x - (t : ℝ)⌋₊).ncard ≤
      (chenYangSet k ∩ Set.Icc 1 ⌊x⌋₊).ncard := by
    rw [← Set.ncard_image_of_injective _ hinj]
    exact Set.ncard_le_ncard himg_sub ((Set.finite_Icc 1 ⌊x⌋₊).subset Set.inter_subset_right)
  have hncard_real : ((romanoffSet ∩ Set.Icc 1 ⌊x - (t : ℝ)⌋₊).ncard : ℝ) ≤
      ((chenYangSet k ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) := by exact_mod_cast hncard_le
  have hx_half : x / 2 ≤ x - (t : ℝ) := by linarith
  calc (c / 2) * x = c * (x / 2) := by ring
    _ ≤ c * (x - (t : ℝ)) := mul_le_mul_of_nonneg_left hx_half hc.le
    _ ≤ ((romanoffSet ∩ Set.Icc 1 ⌊x - (t : ℝ)⌋₊).ncard : ℝ) := hcount
    _ ≤ ((chenYangSet k ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) := hncard_real

/-- Exact characterization of the Chen–Yang parameters $k \in \mathbb{N}$ whose representation set
has positive lower asymptotic density:
$\underline{d}(\mathrm{chenYangSet}(k)) > 0 \iff 2 \le k$. -/
theorem lowerAsymptoticDensity_chenYangSet_pos_iff {k : ℕ} :
    0 < ProbabilityTheory.lowerAsymptoticDensity (chenYangSet k) ↔ 2 ≤ k := by
  refine ⟨fun hpos ↦ ?_, lowerAsymptoticDensity_chenYangSet_pos_of_two_le⟩
  by_contra hk
  have hlt : k < 2 := not_le.mp hk
  interval_cases k
  · rw [lowerAsymptoticDensity_chenYangSet_zero] at hpos; exact lt_irrefl 0 hpos
  · rw [lowerAsymptoticDensity_chenYangSet_one] at hpos; exact lt_irrefl 0 hpos

/-- Affirmative answer to the existence question of Chen and Yang: there exists a positive integer
$k \ge 1$ such that `chenYangSet k` has positive lower asymptotic density. -/
theorem exists_pos_chenYang_admissible :
    ∃ k : ℕ, 1 ≤ k ∧ 0 < ProbabilityTheory.lowerAsymptoticDensity (chenYangSet k) :=
  ⟨2, by decide, lowerAsymptoticDensity_chenYangSet_two_pos⟩

/-- Complete answer to the Chen–Yang problem over positive integers: $2$ is the least positive
integer $k \ge 1$ for which `chenYangSet k` has positive lower asymptotic density. -/
theorem isLeast_chenYang_admissible :
    IsLeast {k : ℕ | 1 ≤ k ∧ 0 < ProbabilityTheory.lowerAsymptoticDensity (chenYangSet k)} 2 :=
  ⟨⟨by decide, lowerAsymptoticDensity_chenYangSet_two_pos⟩,
    fun _ hk ↦ lowerAsymptoticDensity_chenYangSet_pos_iff.mp hk.2⟩

/-- Unrestricted natural-number form of the Chen–Yang minimality theorem: $2$ is the least
$k \in \mathbb{N}$ for which `chenYangSet k` has positive lower asymptotic density. -/
theorem isLeast_chenYang_lowerAsymptoticDensity_pos :
    IsLeast {k : ℕ | 0 < ProbabilityTheory.lowerAsymptoticDensity (chenYangSet k)} 2 :=
  ⟨lowerAsymptoticDensity_chenYangSet_two_pos,
    fun _ hk ↦ lowerAsymptoticDensity_chenYangSet_pos_iff.mp hk⟩

/-! ### Eventual Schnirelmann Additive Basis Corollaries -/

private lemma combine_fin_two_mul_pow_sq (g s : ℕ) (a b : Fin s → ℕ) :
    ∃ m : Fin (2 * s) → ℕ,
      (∀ j, (∃ i, m j = a i) ∨ (∃ i, m j = b i)) ∧
        (∑ j : Fin (2 * s), g ^ (m j ^ 2)) =
          (∑ i : Fin s, g ^ (a i ^ 2)) + ∑ i : Fin s, g ^ (b i ^ 2) := by
  let e : Fin s ⊕ Fin s ≃ Fin (2 * s) :=
    finSumFinEquiv.trans (finCongr (two_mul s).symm)
  let m : Fin (2 * s) → ℕ := fun j ↦ Sum.elim a b (e.symm j)
  refine ⟨m, fun j ↦ ?_, ?_⟩
  · rcases h : e.symm j with i | i
    · exact Or.inl ⟨i, by simp [m, h]⟩
    · exact Or.inr ⟨i, by simp [m, h]⟩
  · have hsum := Equiv.sum_comp e.symm (fun x : Fin s ⊕ Fin s ↦ g ^ (Sum.elim a b x ^ 2))
    rw [Fintype.sum_sum_type] at hsum
    simpa only [m, Sum.elim_inl, Sum.elim_inr] using hsum

/-- Eventual additive basis in base $g \ge 2$ ($m_j \in \mathbb{N}$): there exists an integer
$s \ge 1$ such that every sufficiently large natural number is a sum of $s$ primes and $2 s$ powers
$g^{m_j^2}$. -/
theorem exists_s_eventually_sum_primes_and_base_pow_sq {g : ℕ} (hg : 2 ≤ g) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (p : Fin s → ℕ) (m : Fin (2 * s) → ℕ),
        (∀ i, (p i).Prime) ∧ n = (∑ i, p i) + ∑ j, g ^ (m j ^ 2) := by
  have hb₀ : 2 + 2 * g ∈ romanoffGenSet g := two_add_two_mul_mem_romanoffGenSet g
  have hb₁ : (2 + 2 * g) + 1 ∈ romanoffGenSet g := by
    rw [show (2 + 2 * g) + 1 = 3 + 2 * g by ring]
    exact three_add_two_mul_mem_romanoffGenSet g
  obtain ⟨s, hs, N₀, hN₀⟩ := eventually_mem_nsmul_of_mem_succ_of_lowerAsymptoticDensity_pos
    hb₀ hb₁ (lowerAsymptoticDensity_romanoffGenSet_pos hg)
  refine ⟨s, hs, N₀, fun n hn ↦ ?_⟩
  obtain ⟨f, hfV, hfsum⟩ := mem_nsmul_iff_exists_fin.mp (hN₀ n hn)
  have hex : ∀ i : Fin s, ∃ p a b : ℕ, p.Prime ∧ f i = p + g ^ (a ^ 2) + g ^ (b ^ 2) :=
    fun i ↦ mem_romanoffGenSet_iff.mp (hfV i)
  choose p a b hp hfeq using hex
  obtain ⟨m, _, hmsum⟩ := combine_fin_two_mul_pow_sq g s a b
  refine ⟨p, m, hp, ?_⟩
  calc n = ∑ i : Fin s, f i := hfsum.symm
    _ = ∑ i : Fin s, ((p i + g ^ (a i ^ 2)) + g ^ (b i ^ 2)) :=
        Finset.sum_congr rfl fun i _ ↦ hfeq i
    _ = (∑ i : Fin s, p i) + ((∑ i : Fin s, g ^ (a i ^ 2)) + ∑ i : Fin s, g ^ (b i ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
    _ = (∑ i : Fin s, p i) + ∑ j : Fin (2 * s), g ^ (m j ^ 2) := by rw [hmsum]

/-- Eventual additive basis in base $g \ge 2$ with strictly positive exponents $m_j \ge 1$. -/
theorem exists_s_eventually_sum_primes_and_base_pow_pos_sq {g : ℕ} (hg : 2 ≤ g) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (p : Fin s → ℕ) (m : Fin (2 * s) → ℕ),
        (∀ i, (p i).Prime) ∧ (∀ j, 1 ≤ m j) ∧ n = (∑ i, p i) + ∑ j, g ^ (m j ^ 2) := by
  have hb₀ : 2 + 2 * g ∈ romanoffGenPosSet g := two_add_two_mul_mem_romanoffGenPosSet g
  have hb₁ : (2 + 2 * g) + 1 ∈ romanoffGenPosSet g := by
    rw [show (2 + 2 * g) + 1 = 3 + 2 * g by ring]
    exact three_add_two_mul_mem_romanoffGenPosSet g
  obtain ⟨s, hs, N₀, hN₀⟩ := eventually_mem_nsmul_of_mem_succ_of_lowerAsymptoticDensity_pos
    hb₀ hb₁ (lowerAsymptoticDensity_romanoffGenPosSet_pos hg)
  refine ⟨s, hs, N₀, fun n hn ↦ ?_⟩
  obtain ⟨f, hfV, hfsum⟩ := mem_nsmul_iff_exists_fin.mp (hN₀ n hn)
  have hex : ∀ i : Fin s,
      ∃ p a b : ℕ, p.Prime ∧ 1 ≤ a ∧ 1 ≤ b ∧ f i = p + g ^ (a ^ 2) + g ^ (b ^ 2) :=
    fun i ↦ mem_romanoffGenPosSet_iff.mp (hfV i)
  choose p a b hp ha hb hfeq using hex
  obtain ⟨m, hm_mem, hmsum⟩ := combine_fin_two_mul_pow_sq g s a b
  refine ⟨p, m, hp, fun j ↦ ?_, ?_⟩
  · rcases hm_mem j with ⟨i, hmi⟩ | ⟨i, hmi⟩
    · exact hmi ▸ ha i
    · exact hmi ▸ hb i
  · calc n = ∑ i : Fin s, f i := hfsum.symm
      _ = ∑ i : Fin s, ((p i + g ^ (a i ^ 2)) + g ^ (b i ^ 2)) :=
          Finset.sum_congr rfl fun i _ ↦ hfeq i
      _ = (∑ i : Fin s, p i) + ((∑ i : Fin s, g ^ (a i ^ 2)) + ∑ i : Fin s, g ^ (b i ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
      _ = (∑ i : Fin s, p i) + ∑ j : Fin (2 * s), g ^ (m j ^ 2) := by rw [hmsum]

/-- Eventual Schnirelmann additive basis for powers of $2$ with square exponents ($m_j \in
\mathbb{N}$): there exists $s \ge 1$ such that every sufficiently large integer has the form
$p_1 + \dots + p_s + 2^{m_1^2} + \dots + 2^{m_{2 s}^2}$ with $p_i$ prime and $m_j \in \mathbb{N}$.
-/
theorem exists_s_eventually_sum_primes_and_two_pow_sq :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (p : Fin s → ℕ) (m : Fin (2 * s) → ℕ),
        (∀ i, (p i).Prime) ∧ n = (∑ i, p i) + ∑ j, 2 ^ (m j ^ 2) :=
  exists_s_eventually_sum_primes_and_base_pow_sq (le_refl 2)

/-- Eventual Schnirelmann additive basis for powers of $2$ with positive square exponents
($m_j \ge 1$): there exists $s \ge 1$ such that every sufficiently large integer has the form
$p_1 + \dots + p_s + 2^{m_1^2} + \dots + 2^{m_{2 s}^2}$ with $p_i$ prime and $m_j \ge 1$. -/
theorem exists_s_eventually_sum_primes_and_two_pow_pos_sq :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (p : Fin s → ℕ) (m : Fin (2 * s) → ℕ),
        (∀ i, (p i).Prime) ∧ (∀ j, 1 ≤ m j) ∧ n = (∑ i, p i) + ∑ j, 2 ^ (m j ^ 2) :=
  exists_s_eventually_sum_primes_and_base_pow_pos_sq (le_refl 2)

end Papers.arxiv_2201_12783
