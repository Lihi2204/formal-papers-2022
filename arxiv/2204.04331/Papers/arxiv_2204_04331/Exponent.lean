module

public import PaperLib.Analysis.DiscreteHarmonic.SymmCube

import Mathlib.Analysis.PSeries

/-!
# Variable Exponents on `ℤ`, Log-Hölder Continuity at Infinity, and Fractional Hölder Bounds

Formalization of the variable-exponent infrastructure, log-Hölder continuity at infinity
`LH_∞(ℤ)`, conjugate and fractional Sobolev exponent permanence, the fractional Hölder
interval estimate, and the pointwise/summable `LH_∞(ℤ)` decay comparison lemmas from
`arXiv:2204.04331` (`main.tex`).

## Main declarations

* Bounded variable exponents (`main.tex`, lines 347–363):
  `Papers.arxiv_2204_04331.IsBoundedExponent`, `Papers.arxiv_2204_04331.varExpInf`,
  `Papers.arxiv_2204_04331.varExpSup`, `Papers.arxiv_2204_04331.varExpConj`,
  `Papers.arxiv_2204_04331.varExpFracConj`, with infimum/supremum bounds, Hölder/Sobolev
  conjugate identities, and boundedness permanence.
* Log-Hölder continuity at infinity (Definition 2.2, `main.tex` lines 370–374):
  `Papers.arxiv_2204_04331.IsLogHolderInftyWith`, `Papers.arxiv_2204_04331.IsLogHolderInfty`,
  limit convergence and uniqueness (`Papers.arxiv_2204_04331.IsLogHolderInftyWith.tendsto`,
  `Papers.arxiv_2204_04331.IsLogHolderInftyWith.eq_limit`), and infimum/supremum limit bounds.
* Conjugate and fractional conjugate permanence (Lemmas 2.3–2.4, `main.tex` lines 381–390,
  430–432): `Papers.arxiv_2204_04331.limit_ge_varExpInf_of_conj`,
  `Papers.arxiv_2204_04331.isLogHolderInfty_iff_inv`,
  `Papers.arxiv_2204_04331.isLogHolderInfty_tfae_of_one_lt_inf`,
  `Papers.arxiv_2204_04331.IsLogHolderInfty.varExpFracConj`, and the `p_- = 1` separation
  witnesses `Papers.arxiv_2204_04331.sak_lem_LH_infty_counterexample_inf_one` and
  `Papers.arxiv_2204_04331.sak_lem_LH_infty_counterexample_inf_one_inv`.
* Fractional interval Hölder inequality (Lemma 2.5, `main.tex` lines 445–449):
  `Papers.arxiv_2204_04331.frac_holder_interval_le`.
* Pointwise `LH_∞(ℤ)` decay and comparison sums (Lemma 6.2, `main.tex` lines 927–936):
  `Papers.arxiv_2204_04331.logHolderDecay`,
  `Papers.arxiv_2204_04331.summable_logHolderDecay_rpow`,
  `Papers.arxiv_2204_04331.exists_nat_tsum_logHolderDecay_rpow_le_one`,
  `Papers.arxiv_2204_04331.rpow_varExp_le_of_isLogHolderInftyWith`,
  `Papers.arxiv_2204_04331.rpow_limit_le_of_isLogHolderInftyWith`,
  `Papers.arxiv_2204_04331.sak_lem1_cd5_ennreal`,
  `Papers.arxiv_2204_04331.sak_lem1_cd6_ennreal`, `Papers.arxiv_2204_04331.sak_lem1_cd5`,
  `Papers.arxiv_2204_04331.sak_lem1_cd6`, and the `(CD5)` constant-`1` counterexample
  `Papers.arxiv_2204_04331.sak_lem1_cd5_counterexample`.

## Source correspondence

* `main.tex` (up to `\end{document}` at line 1150):
  - Section 2 (lines 347–363): `IsBoundedExponent`, `varExpInf`, `varExpSup`, `varExpConj`,
    `varExpFracConj`, `one_le_varExpInf`, `varExpInf_le`, `le_varExpSup`,
    `varExpInf_le_varExpSup`, `one_le_p_of_isBoundedExponent`, `one_div_add_one_div_varExpConj`,
    `isBoundedExponent_varExpConj`, `one_div_sub_one_div_varExpFracConj`,
    `isBoundedExponent_varExpFracConj`, `varExpInf_le_varExpInf_varExpFracConj`,
    `one_lt_varExpInf_varExpFracConj`, `varExpSup_varExpFracConj_le`.
  - Definition 2.2 (lines 370–374): `IsLogHolderInftyWith`, `IsLogHolderInfty`,
    `IsLogHolderInftyWith.tendsto`, `IsLogHolderInftyWith.eq_limit`,
    `varExpInf_le_limit_of_isLogHolderInftyWith`, `limit_le_varExpSup_of_isLogHolderInftyWith`.
  - Lemma 2.3 (, lines 381–390): `isLogHolderInfty_iff_inv`,
    `isLogHolderInfty_tfae_of_one_lt_inf`, `IsLogHolderInftyWith.varExpFracConj`,
    `IsLogHolderInfty.varExpFracConj`, `sak_lem_LH_infty_counterexample_inf_one`,
    `sak_lem_LH_infty_counterexample_inf_one_inv`.
  - Lemma 2.4 (lines 430–432): `limit_ge_varExpInf_of_conj`,
    `varExpInf_le_limit_of_isLogHolderInftyWith`.
  - Lemma 2.5 (, lines 445–449): `frac_holder_interval_le`.
  - Lemma 6.2 (, lines 927–936): `logHolderDecay`,
    `summable_logHolderDecay_rpow`, `exists_nat_tsum_logHolderDecay_rpow_le_one`,
    `rpow_varExp_le_of_isLogHolderInftyWith`, `rpow_limit_le_of_isLogHolderInftyWith`,
    `sak_lem1_cd5_ennreal`, `sak_lem1_cd6_ennreal`, `sak_lem1_cd5`, `sak_lem1_cd6`,
    `sak_lem1_cd5_counterexample`.

## Formalization Notes

* Lemma 2.3 (, `main.tex` lines 381–390) asserts the four-way equivalence
  between `p(·) ∈ LH_∞(ℤ)`, `1/p(·) ∈ LH_∞(ℤ)`, `1/q(·) ∈ LH_∞(ℤ)`, and `q(·) ∈ LH_∞(ℤ)` under
  `1 ≤ p_- ≤ p(n) ≤ p_+ < ∞` and `1/p(n) + 1/q(n) = 1`. When `p_- = 1`, `p(·)` and `1/p(·)` may
  belong to `LH_∞(ℤ)` while both `1/q(·)` and `q(·)` fail `LH_∞(ℤ)`
  (`sak_lem_LH_infty_counterexample_inf_one_inv` and `sak_lem_LH_infty_counterexample_inf_one`);
  the full equivalence holds once `1 < p_-` (`isLogHolderInfty_tfae_of_one_lt_inf`).
* Lemma 6.2 (, `main.tex` lines 927–936, display `(CD5)`) omits the constant `C`
  multiplying `∑_E F(m)^{p_∞}` on the right-hand side; `sak_lem1_cd5_counterexample` exhibits an
  exponent `p ∈ LH_∞(ℤ)` with `p_∞ = 2` and `N = 1` violating the unscaled first-term inequality
  for every `C : ℝ`. Including `Real.exp (N * C)` on both terms gives the valid bounds
  `sak_lem1_cd5` and `sak_lem1_cd5_ennreal`.
-/

public section

namespace Papers.arxiv_2204_04331

open MeasureTheory Filter Finset Set Topology
open scoped BigOperators ENNReal

/-! ### 1. Bounded Exponent Class `𝒮`, Extrema `p_-`, `p_+`, and Conjugates -/

/-- A variable exponent `p : ℤ → ℝ` belongs to the bounded exponent class `𝒮` if `1 ≤ p n` for
all `n ∈ ℤ` and its range is bounded above (`p_+ < ∞`). -/
def IsBoundedExponent (p : ℤ → ℝ) : Prop :=
  (∀ n : ℤ, 1 ≤ p n) ∧ BddAbove (Set.range p)

theorem isBoundedExponent_def (p : ℤ → ℝ) :
    IsBoundedExponent p ↔ (∀ n : ℤ, 1 ≤ p n) ∧ BddAbove (Set.range p) :=
  Iff.rfl

@[simp, grind =] theorem isBoundedExponent_iff {p : ℤ → ℝ} :
    IsBoundedExponent p ↔ (∀ n : ℤ, 1 ≤ p n) ∧ BddAbove (Set.range p) :=
  Iff.rfl

/-- Every value of a bounded variable exponent `p ∈ 𝒮` satisfies `1 ≤ p n`. -/
theorem one_le_p_of_isBoundedExponent {p : ℤ → ℝ} (hp : IsBoundedExponent p) (n : ℤ) :
    1 ≤ p n :=
  hp.1 n

/-- The range of a bounded variable exponent is bounded above. -/
theorem IsBoundedExponent.bddAbove {p : ℤ → ℝ} (hp : IsBoundedExponent p) :
    BddAbove (Set.range p) :=
  hp.2

/-- The range of a bounded variable exponent is bounded below by `1`. -/
theorem IsBoundedExponent.bddBelow {p : ℤ → ℝ} (hp : IsBoundedExponent p) :
    BddBelow (Set.range p) :=
  ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ hp.1 n⟩

/-- Constant exponents `c ≥ 1` belong to `𝒮`. -/
theorem isBoundedExponent_const {c : ℝ} (hc : 1 ≤ c) : IsBoundedExponent (fun _ : ℤ ↦ c) :=
  ⟨fun _ ↦ hc, ⟨c, fun _ ⟨_, hx⟩ ↦ hx ▸ le_rfl⟩⟩

/-- Non-tautology witness: the zero exponent does not belong to `𝒮`. -/
theorem not_isBoundedExponent_zero : ¬ IsBoundedExponent (fun _ : ℤ ↦ (0 : ℝ)) :=
  fun h ↦ by linarith [h.1 0]

/-- Non-tautology witness: the unbounded exponent `n ↦ 1 + |n|` does not belong to `𝒮`. -/
theorem not_isBoundedExponent_one_add_abs :
    ¬ IsBoundedExponent (fun n : ℤ ↦ 1 + |(n : ℝ)|) := by
  rintro ⟨-, ⟨M, hM⟩⟩
  have hle : 1 + |((⌈M⌉ + 1 : ℤ) : ℝ)| ≤ M := hM ⟨⌈M⌉ + 1, rfl⟩
  have hceil : M ≤ (⌈M⌉ : ℝ) := Int.le_ceil M
  have hcast : ((⌈M⌉ + 1 : ℤ) : ℝ) = (⌈M⌉ : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hle
  have hnonneg : (0 : ℝ) ≤ (⌈M⌉ : ℝ) + 1 := by linarith [abs_nonneg ((⌈M⌉ : ℝ) + 1)]
  linarith [le_abs_self ((⌈M⌉ : ℝ) + 1)]

/-- Essential infimum `p_- = inf_{n ∈ ℤ} p(n)` of a variable exponent `p : ℤ → ℝ`. -/
noncomputable def varExpInf (p : ℤ → ℝ) : ℝ :=
  sInf (Set.range p)

theorem varExpInf_def (p : ℤ → ℝ) : varExpInf p = sInf (Set.range p) := by rfl

/-- Essential supremum `p_+ = sup_{n ∈ ℤ} p(n)` of a variable exponent `p : ℤ → ℝ`. -/
noncomputable def varExpSup (p : ℤ → ℝ) : ℝ :=
  sSup (Set.range p)

theorem varExpSup_def (p : ℤ → ℝ) : varExpSup p = sSup (Set.range p) := by rfl

/-- For `p ∈ 𝒮`, `1 ≤ p_-`. -/
theorem one_le_varExpInf {p : ℤ → ℝ} (hp : IsBoundedExponent p) : 1 ≤ varExpInf p :=
  le_csInf (Set.range_nonempty p) fun _ ⟨n, hn⟩ ↦ hn ▸ hp.1 n

/-- For `p ∈ 𝒮` and `n : ℤ`, `p_- ≤ p n`. -/
theorem varExpInf_le {p : ℤ → ℝ} (hp : IsBoundedExponent p) (n : ℤ) : varExpInf p ≤ p n :=
  csInf_le hp.bddBelow ⟨n, rfl⟩

/-- For `p ∈ 𝒮` and `n : ℤ`, `p n ≤ p_+`. -/
theorem le_varExpSup {p : ℤ → ℝ} (hp : IsBoundedExponent p) (n : ℤ) : p n ≤ varExpSup p :=
  le_csSup hp.bddAbove ⟨n, rfl⟩

/-- For `p ∈ 𝒮`, `p_- ≤ p_+`. -/
theorem varExpInf_le_varExpSup {p : ℤ → ℝ} (hp : IsBoundedExponent p) :
    varExpInf p ≤ varExpSup p :=
  (varExpInf_le hp 0).trans (le_varExpSup hp 0)

/-- Pointwise Hölder conjugate exponent `p'(n) = p(n) / (p(n) - 1)`. -/
noncomputable def varExpConj (p : ℤ → ℝ) (n : ℤ) : ℝ :=
  p n / (p n - 1)

theorem varExpConj_def (p : ℤ → ℝ) (n : ℤ) : varExpConj p n = p n / (p n - 1) := by rfl

/-- Conjugate exponent identity `(p n)⁻¹ + (varExpConj p n)⁻¹ = 1` when `1 < p n`. -/
theorem one_div_add_one_div_varExpConj {p : ℤ → ℝ} {n : ℤ} (hp : 1 < p n) :
    (p n)⁻¹ + (varExpConj p n)⁻¹ = 1 := by
  rw [varExpConj_def, inv_div]
  have hp0 : p n ≠ 0 := (zero_lt_one.trans hp).ne'
  field_simp
  ring

/-- If `p ∈ 𝒮` and `1 < p_-`, then the Hölder conjugate `varExpConj p` belongs to `𝒮`. -/
theorem isBoundedExponent_varExpConj {p : ℤ → ℝ} (hp : IsBoundedExponent p)
    (hinf : 1 < varExpInf p) : IsBoundedExponent (varExpConj p) := by
  refine ⟨fun n ↦ ?_, ⟨varExpInf p / (varExpInf p - 1), fun _ ⟨n, hn⟩ ↦ ?_⟩⟩
  · have hpn : 1 < p n := hinf.trans_le (varExpInf_le hp n)
    have hpm : 0 < p n - 1 := sub_pos.mpr hpn
    rw [varExpConj_def, one_le_div hpm]
    linarith
  · rw [← hn, varExpConj_def]
    have hle : varExpInf p ≤ p n := varExpInf_le hp n
    have hinf_m : 0 < varExpInf p - 1 := sub_pos.mpr hinf
    have hpn_m : 0 < p n - 1 := sub_pos.mpr (hinf.trans_le hle)
    rw [div_le_div_iff₀ hpn_m hinf_m]
    nlinarith

/-- Pointwise fractional Sobolev conjugate exponent `q(n) = p(n) / (1 - α * p(n))`. -/
noncomputable def varExpFracConj (α : ℝ) (p : ℤ → ℝ) (n : ℤ) : ℝ :=
  p n / (1 - α * p n)

theorem varExpFracConj_def (α : ℝ) (p : ℤ → ℝ) (n : ℤ) :
    varExpFracConj α p n = p n / (1 - α * p n) := by rfl

@[simp] theorem varExpFracConj_const (α c : ℝ) (n : ℤ) :
    varExpFracConj α (fun _ : ℤ ↦ c) n = c / (1 - α * c) := by rfl

/-- Fractional Sobolev conjugate identity `(p n)⁻¹ - (varExpFracConj α p n)⁻¹ = α` when
`α * p n < 1` and `0 < p n`. -/
theorem one_div_sub_one_div_varExpFracConj {α : ℝ} {p : ℤ → ℝ} {n : ℤ}
    (hα : α * p n < 1) (hp : 0 < p n) :
    (p n)⁻¹ - (varExpFracConj α p n)⁻¹ = α := by
  rw [varExpFracConj_def, inv_div]
  have hp0 : p n ≠ 0 := hp.ne'
  have hden : 1 - α * p n ≠ 0 := (sub_pos.mpr hα).ne'
  field_simp
  ring

private lemma varExpFracConj_mono {α x y : ℝ} (hα : 0 ≤ α) (hxy : x ≤ y) (hy : α * y < 1) :
    x / (1 - α * x) ≤ y / (1 - α * y) := by
  have hx1 : 0 < 1 - α * x := by nlinarith
  have hy1 : 0 < 1 - α * y := sub_pos.mpr hy
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith

private lemma lt_one_of_nonneg_of_mul_varExpSup_lt_one {α : ℝ} {p : ℤ → ℝ}
    (hα0 : 0 ≤ α) (hp : IsBoundedExponent p) (hsup : α * varExpSup p < 1) : α < 1 := by
  have h1 : 1 ≤ varExpSup p := (one_le_varExpInf hp).trans (varExpInf_le_varExpSup hp)
  have hle : α ≤ α * varExpSup p := by nlinarith
  exact hle.trans_lt hsup

/-- If `0 ≤ α`, `p ∈ 𝒮`, and `α * p_+ < 1`, then `varExpFracConj α p ∈ 𝒮`. -/
theorem isBoundedExponent_varExpFracConj {α : ℝ} {p : ℤ → ℝ} (hα0 : 0 ≤ α)
    (hp : IsBoundedExponent p) (hsup : α * varExpSup p < 1) :
    IsBoundedExponent (varExpFracConj α p) := by
  refine ⟨fun n ↦ ?_, ⟨varExpSup p / (1 - α * varExpSup p), fun _ ⟨n, hn⟩ ↦ ?_⟩⟩
  · have hpn : 1 ≤ p n := hp.1 n
    have hpsup : p n ≤ varExpSup p := le_varExpSup hp n
    have hden : 0 < 1 - α * p n := by nlinarith
    have hle1 : 1 - α * p n ≤ 1 := by nlinarith
    rw [varExpFracConj_def, one_le_div hden]
    linarith
  · rw [← hn, varExpFracConj_def]
    exact varExpFracConj_mono hα0 (le_varExpSup hp n) hsup

/-- Pointwise and infimum comparison `p_- ≤ (varExpFracConj α p)_-` under `0 ≤ α`, `p ∈ 𝒮`,
and `α * p_+ < 1`. -/
theorem varExpInf_le_varExpInf_varExpFracConj {α : ℝ} {p : ℤ → ℝ} (hα0 : 0 ≤ α)
    (hp : IsBoundedExponent p) (hsup : α * varExpSup p < 1) :
    varExpInf p ≤ varExpInf (varExpFracConj α p) := by
  refine le_csInf (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ ?_
  rw [← hn, varExpFracConj_def]
  have hpn : 1 ≤ p n := hp.1 n
  have hpsup : p n ≤ varExpSup p := le_varExpSup hp n
  have hden : 0 < 1 - α * p n := by nlinarith
  have hle1 : 1 - α * p n ≤ 1 := by nlinarith
  refine (varExpInf_le hp n).trans ?_
  rw [le_div_iff₀ hden]
  nlinarith

/-- For strictly positive `0 < α`, `p ∈ 𝒮`, and `α * p_+ < 1`, the fractional conjugate has
infimum strictly greater than `1`. -/
theorem one_lt_varExpInf_varExpFracConj {α : ℝ} {p : ℤ → ℝ} (hα0 : 0 < α)
    (hp : IsBoundedExponent p) (hsup : α * varExpSup p < 1) :
    1 < varExpInf (varExpFracConj α p) := by
  have hα1 : α < 1 := lt_one_of_nonneg_of_mul_varExpSup_lt_one hα0.le hp hsup
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hlt : 1 < (1 - α)⁻¹ := by
    rw [one_lt_inv₀ h1a]
    linarith
  refine lt_of_lt_of_le hlt (le_csInf (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ ?_)
  rw [← hn, varExpFracConj_def]
  have hpn : 1 ≤ p n := hp.1 n
  have hpsup : p n ≤ varExpSup p := le_varExpSup hp n
  have hden : 0 < 1 - α * p n := by nlinarith
  rw [inv_eq_one_div, div_le_div_iff₀ h1a hden]
  nlinarith

/-- When `0 ≤ α`, `p ∈ 𝒮`, `1 < p_-`, and `α * p_+ < 1`, the fractional conjugate also has
infimum strictly greater than `1`. -/
theorem one_lt_varExpInf_varExpFracConj_of_one_lt_varExpInf {α : ℝ} {p : ℤ → ℝ}
    (hα0 : 0 ≤ α) (hp : IsBoundedExponent p) (hinf : 1 < varExpInf p)
    (hsup : α * varExpSup p < 1) :
    1 < varExpInf (varExpFracConj α p) :=
  hinf.trans_le (varExpInf_le_varExpInf_varExpFracConj hα0 hp hsup)

/-- Supremum bound `(varExpFracConj α p)_+ ≤ p_+ / (1 - α * p_+)` when `0 ≤ α`, `p ∈ 𝒮`,
and `α * p_+ < 1`. -/
theorem varExpSup_varExpFracConj_le {α : ℝ} {p : ℤ → ℝ} (hα0 : 0 ≤ α)
    (hp : IsBoundedExponent p) (hsup : α * varExpSup p < 1) :
    varExpSup (varExpFracConj α p) ≤ varExpSup p / (1 - α * varExpSup p) := by
  refine csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ ?_
  rw [← hn, varExpFracConj_def]
  exact varExpFracConj_mono hα0 (le_varExpSup hp n) hsup

/-! ### 2. Log-Hölder Continuity at Infinity `LH_∞(ℤ)` -/

private lemma one_le_log_exp_add_abs (n : ℤ) :
    1 ≤ Real.log (Real.exp 1 + |(n : ℝ)|) := by
  nth_rw 1 [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (abs_nonneg _))

private lemma log_exp_add_abs_pos (n : ℤ) :
    0 < Real.log (Real.exp 1 + |(n : ℝ)|) :=
  zero_lt_one.trans_le (one_le_log_exp_add_abs n)

/-- A sequence `r : ℤ → ℝ` satisfies log-Hölder continuity at infinity with constant `C > 0`
and limit `rInf > 0` if `|r n - rInf| ≤ C / log(e + |n|)` for every `n ∈ ℤ`. -/
def IsLogHolderInftyWith (r : ℤ → ℝ) (C rInf : ℝ) : Prop :=
  0 < C ∧ 0 < rInf ∧ ∀ n : ℤ, |r n - rInf| ≤ C / Real.log (Real.exp 1 + |(n : ℝ)|)

theorem isLogHolderInftyWith_def (r : ℤ → ℝ) (C rInf : ℝ) :
    IsLogHolderInftyWith r C rInf ↔
      0 < C ∧ 0 < rInf ∧ ∀ n : ℤ, |r n - rInf| ≤ C / Real.log (Real.exp 1 + |(n : ℝ)|) :=
  Iff.rfl

@[simp, grind =] theorem isLogHolderInftyWith_iff {r : ℤ → ℝ} {C rInf : ℝ} :
    IsLogHolderInftyWith r C rInf ↔
      0 < C ∧ 0 < rInf ∧ ∀ n : ℤ, |r n - rInf| ≤ C / Real.log (Real.exp 1 + |(n : ℝ)|) :=
  Iff.rfl

/-- A sequence `r : ℤ → ℝ` belongs to `LH_∞(ℤ)` if it satisfies `IsLogHolderInftyWith r C rInf`
for some `C > 0` and `rInf > 0`. -/
def IsLogHolderInfty (r : ℤ → ℝ) : Prop :=
  ∃ C rInf : ℝ, IsLogHolderInftyWith r C rInf

theorem isLogHolderInfty_def (r : ℤ → ℝ) :
    IsLogHolderInfty r ↔ ∃ C rInf : ℝ, IsLogHolderInftyWith r C rInf :=
  Iff.rfl

@[simp, grind =] theorem isLogHolderInfty_iff {r : ℤ → ℝ} :
    IsLogHolderInfty r ↔ ∃ C rInf : ℝ, IsLogHolderInftyWith r C rInf :=
  Iff.rfl

theorem IsLogHolderInftyWith.pos_const {r : ℤ → ℝ} {C rInf : ℝ}
    (h : IsLogHolderInftyWith r C rInf) : 0 < C :=
  h.1

theorem IsLogHolderInftyWith.pos_limit {r : ℤ → ℝ} {C rInf : ℝ}
    (h : IsLogHolderInftyWith r C rInf) : 0 < rInf :=
  h.2.1

theorem IsLogHolderInftyWith.bound {r : ℤ → ℝ} {C rInf : ℝ}
    (h : IsLogHolderInftyWith r C rInf) (n : ℤ) :
    |r n - rInf| ≤ C / Real.log (Real.exp 1 + |(n : ℝ)|) :=
  h.2.2 n

theorem IsLogHolderInftyWith.isLogHolderInfty {r : ℤ → ℝ} {C rInf : ℝ}
    (h : IsLogHolderInftyWith r C rInf) : IsLogHolderInfty r :=
  ⟨C, rInf, h⟩

private lemma IsLogHolderInftyWith.bddBelow {r : ℤ → ℝ} {C rInf : ℝ}
    (h : IsLogHolderInftyWith r C rInf) : BddBelow (Set.range r) := by
  refine ⟨rInf - C, fun _ ⟨n, hn⟩ ↦ ?_⟩
  rw [← hn]
  have h1 : |r n - rInf| ≤ C :=
    (h.bound n).trans (div_le_self h.pos_const.le (one_le_log_exp_add_abs n))
  linarith [(abs_le.mp h1).1]

private lemma IsLogHolderInftyWith.bddAbove {r : ℤ → ℝ} {C rInf : ℝ}
    (h : IsLogHolderInftyWith r C rInf) : BddAbove (Set.range r) := by
  refine ⟨rInf + C, fun _ ⟨n, hn⟩ ↦ ?_⟩
  rw [← hn]
  have h1 : |r n - rInf| ≤ C :=
    (h.bound n).trans (div_le_self h.pos_const.le (one_le_log_exp_add_abs n))
  linarith [(abs_le.mp h1).2]

/-- A sequence satisfying `IsLogHolderInftyWith r C rInf` converges to `rInf` along the
cofinite filter on `ℤ`. -/
theorem IsLogHolderInftyWith.tendsto {r : ℤ → ℝ} {C rInf : ℝ}
    (h : IsLogHolderInftyWith r C rInf) :
    Tendsto r Filter.cofinite (𝓝 rInf) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  set M : ℝ := Real.exp (C / ε)
  refine (Finset.Icc (-⌈M⌉) ⌈M⌉).finite_toSet.subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  have hlt_abs : M < |(n : ℝ)| := by
    have hceil : M ≤ (⌈M⌉ : ℝ) := Int.le_ceil M
    rcases lt_or_ge n (-⌈M⌉) with hneg | hge
    · have : (⌈M⌉ : ℝ) < -(n : ℝ) := by exact_mod_cast (by omega : ⌈M⌉ < -n)
      exact lt_of_le_of_lt hceil (this.trans_le (neg_le_abs _))
    · have hgt : ⌈M⌉ < n := by omega
      have : (⌈M⌉ : ℝ) < (n : ℝ) := by exact_mod_cast hgt
      exact lt_of_le_of_lt hceil (this.trans_le (le_abs_self _))
  have hlog : C / ε < Real.log (Real.exp 1 + |(n : ℝ)|) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact hlt_abs.trans (lt_add_of_pos_left _ (Real.exp_pos 1))
  have hdist : dist (r n) rInf < ε := by
    rw [Real.dist_eq]
    refine (h.bound n).trans_lt ?_
    rw [div_lt_iff₀ (log_exp_add_abs_pos n)]
    have : C < ε * Real.log (Real.exp 1 + |(n : ℝ)|) := by
      rwa [div_lt_iff₀ hε, mul_comm] at hlog
    linarith
  exact hn hdist

/-- Uniqueness of the `LH_∞(ℤ)` limit: two `IsLogHolderInftyWith` witnesses for the same
sequence share the same limit `rInf₁ = rInf₂`. -/
theorem IsLogHolderInftyWith.eq_limit {r : ℤ → ℝ} {C₁ rInf₁ C₂ rInf₂ : ℝ}
    (h₁ : IsLogHolderInftyWith r C₁ rInf₁) (h₂ : IsLogHolderInftyWith r C₂ rInf₂) :
    rInf₁ = rInf₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- For any `r` satisfying `IsLogHolderInftyWith r C rInf`, `varExpInf r ≤ rInf`. -/
theorem varExpInf_le_limit_of_isLogHolderInftyWith {r : ℤ → ℝ} {C rInf : ℝ}
    (hr : IsLogHolderInftyWith r C rInf) : varExpInf r ≤ rInf :=
  ge_of_tendsto hr.tendsto
    (Eventually.of_forall fun n ↦ csInf_le hr.bddBelow (Set.mem_range_self n))

/-- For any `r` satisfying `IsLogHolderInftyWith r C rInf`, `rInf ≤ varExpSup r`. -/
theorem limit_le_varExpSup_of_isLogHolderInftyWith {r : ℤ → ℝ} {C rInf : ℝ}
    (hr : IsLogHolderInftyWith r C rInf) : rInf ≤ varExpSup r :=
  le_of_tendsto hr.tendsto
    (Eventually.of_forall fun n ↦ le_csSup hr.bddAbove (Set.mem_range_self n))

/-! ### 3. Conjugate Permanence (`sak_lem_LH_infty`), Lemma 2.4, and Erratum 1 -/

/-- Explicit `IsLogHolderInftyWith` transfer from `p` to `n ↦ (p n)⁻¹` when `p ∈ 𝒮`. -/
theorem IsLogHolderInftyWith.inv_of_isBoundedExponent {p : ℤ → ℝ} {C pInf : ℝ}
    (hp : IsBoundedExponent p) (hlh : IsLogHolderInftyWith p C pInf) :
    IsLogHolderInftyWith (fun n ↦ (p n)⁻¹) (C / (varExpInf p * pInf)) pInf⁻¹ := by
  have hinf : 1 ≤ varExpInf p := one_le_varExpInf hp
  have hinf_pos : 0 < varExpInf p := zero_lt_one.trans_le hinf
  have hden_pos : 0 < varExpInf p * pInf := mul_pos hinf_pos hlh.pos_limit
  refine ⟨div_pos hlh.pos_const hden_pos, inv_pos.mpr hlh.pos_limit, fun n ↦ ?_⟩
  have hpn : 0 < p n := zero_lt_one.trans_le (hp.1 n)
  have hdiff : |(p n)⁻¹ - pInf⁻¹| = |p n - pInf| / (p n * pInf) := by
    rw [inv_sub_inv hpn.ne' hlh.pos_limit.ne', abs_div, abs_sub_comm,
      abs_of_pos (mul_pos hpn hlh.pos_limit)]
  dsimp only
  rw [hdiff]
  calc
    |p n - pInf| / (p n * pInf)
      ≤ (C / Real.log (Real.exp 1 + |(n : ℝ)|)) / (p n * pInf) :=
        div_le_div_of_nonneg_right (hlh.bound n) (mul_pos hpn hlh.pos_limit).le
    _ = C / (Real.log (Real.exp 1 + |(n : ℝ)|) * (p n * pInf)) := div_div _ _ _
    _ ≤ C / (Real.log (Real.exp 1 + |(n : ℝ)|) * (varExpInf p * pInf)) :=
        div_le_div_of_nonneg_left hlh.pos_const.le
          (mul_pos (log_exp_add_abs_pos n) hden_pos)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (varExpInf_le hp n) hlh.pos_limit.le)
            (log_exp_add_abs_pos n).le)
    _ = C / (varExpInf p * pInf) / Real.log (Real.exp 1 + |(n : ℝ)|) := by
        rw [div_div, mul_comm (varExpInf p * pInf)]

/-- For `p ∈ 𝒮` with a conjugate sequence `q` satisfying `1/p(n) + 1/q(n) = 1` and
`p ∈ LH_∞(ℤ)`, the asymptotic limit satisfies `p_- ≤ p_∞`. -/
theorem limit_ge_varExpInf_of_conj {p q : ℤ → ℝ} (hp : IsBoundedExponent p)
    (hq : ∀ n : ℤ, (p n)⁻¹ + (q n)⁻¹ = 1) {C pInf : ℝ} (hlh : IsLogHolderInftyWith p C pInf) :
    varExpInf p ≤ pInf := by
  have hp_inf_pos : 0 < varExpInf p := zero_lt_one.trans_le (one_le_varExpInf hp)
  have h_inv_le : ∀ n : ℤ, 1 - (q n)⁻¹ ≤ (varExpInf p)⁻¹ := fun n ↦ by
    rw [← eq_sub_of_add_eq (hq n)]
    exact inv_anti₀ hp_inf_pos (varExpInf_le hp n)
  have h_inv_tendsto : Tendsto (fun n ↦ 1 - (q n)⁻¹) Filter.cofinite (𝓝 pInf⁻¹) := by
    simpa only [← eq_sub_of_add_eq (hq _)] using (hlh.inv_of_isBoundedExponent hp).tendsto
  have hpInf_inv_le : pInf⁻¹ ≤ (varExpInf p)⁻¹ :=
    le_of_tendsto h_inv_tendsto (Eventually.of_forall h_inv_le)
  exact (inv_le_inv₀ hlh.pos_limit hp_inf_pos).mp hpInf_inv_le

/-- For `p ∈ 𝒮`, `p ∈ LH_∞(ℤ)` if and only if `1/p ∈ LH_∞(ℤ)`. -/
theorem isLogHolderInfty_iff_inv {p : ℤ → ℝ} (hp : IsBoundedExponent p) :
    IsLogHolderInfty p ↔ IsLogHolderInfty (fun n ↦ (p n)⁻¹) := by
  constructor
  · rintro ⟨C, pInf, hlh⟩
    exact (hlh.inv_of_isBoundedExponent hp).isLogHolderInfty
  · rintro ⟨C, rInf, hlh⟩
    refine ⟨varExpSup p * rInf⁻¹ * C, rInf⁻¹,
      mul_pos (mul_pos (zero_lt_one.trans_le ((hp.1 0).trans (le_varExpSup hp 0)))
        (inv_pos.mpr hlh.pos_limit)) hlh.pos_const,
      inv_pos.mpr hlh.pos_limit, fun n ↦ ?_⟩
    have hpn : 0 < p n := zero_lt_one.trans_le (hp.1 n)
    have hdiff : |p n - rInf⁻¹| = p n * rInf⁻¹ * |(p n)⁻¹ - rInf| := by
      have hmul : p n - rInf⁻¹ = p n * rInf⁻¹ * (rInf - (p n)⁻¹) := by
        have hr : rInf ≠ 0 := hlh.pos_limit.ne'
        have hpne : p n ≠ 0 := hpn.ne'
        field_simp
      rw [hmul, abs_mul, abs_of_pos (mul_pos hpn (inv_pos.mpr hlh.pos_limit)), abs_sub_comm]
    rw [hdiff, mul_div_assoc]
    have h1 : p n * rInf⁻¹ ≤ varExpSup p * rInf⁻¹ :=
      mul_le_mul_of_nonneg_right (le_varExpSup hp n) (inv_pos.mpr hlh.pos_limit).le
    have h2 : |(p n)⁻¹ - rInf| ≤ C / Real.log (Real.exp 1 + |(n : ℝ)|) := hlh.bound n
    exact mul_le_mul h1 h2 (abs_nonneg _)
      (mul_nonneg (zero_le_one.trans ((hp.1 0).trans (le_varExpSup hp 0)))
        (inv_pos.mpr hlh.pos_limit).le)

/-- Repaired four-way log-Hölder equivalence: when `p ∈ 𝒮`, `1 < p_-`, and
`1/p(n) + 1/q(n) = 1` for all `n ∈ ℤ`, membership in `LH_∞(ℤ)` is equivalent for `p`, `1/p`,
`1/q`, and `q`. -/
theorem isLogHolderInfty_tfae_of_one_lt_inf {p q : ℤ → ℝ} (hp : IsBoundedExponent p)
    (hinf : 1 < varExpInf p) (hq : ∀ n : ℤ, (p n)⁻¹ + (q n)⁻¹ = 1) :
    List.TFAE [IsLogHolderInfty p, IsLogHolderInfty (fun n ↦ (p n)⁻¹),
      IsLogHolderInfty (fun n ↦ (q n)⁻¹), IsLogHolderInfty q] := by
  have hp_sup_gt_one : 1 < varExpSup p := hinf.trans_le (varExpInf_le_varExpSup hp)
  have hq_inv : ∀ n : ℤ, (q n)⁻¹ = 1 - (p n)⁻¹ := fun n ↦ eq_sub_of_add_eq' (hq n)
  have hq_bdd : IsBoundedExponent q := by
    refine ⟨fun n ↦ ?_, ⟨(1 - (varExpInf p)⁻¹)⁻¹, fun _ ⟨n, hn⟩ ↦ ?_⟩⟩
    · have hpn : 1 < p n := hinf.trans_le (varExpInf_le hp n)
      have hinv_pos : 0 < (p n)⁻¹ := inv_pos.mpr (zero_lt_one.trans hpn)
      have hinv_lt : (p n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpn
      have hqinv_pos : 0 < (q n)⁻¹ := by rw [hq_inv n]; linarith
      have hqinv_le : (q n)⁻¹ ≤ 1 := by rw [hq_inv n]; linarith
      simpa only [inv_inv] using (one_le_inv₀ hqinv_pos).mpr hqinv_le
    · rw [← hn]
      have h1 : 0 < 1 - (varExpInf p)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hinf)
      have h2 : 1 - (varExpInf p)⁻¹ ≤ (q n)⁻¹ := by
        rw [hq_inv n]
        exact sub_le_sub_left (inv_anti₀ (zero_lt_one.trans hinf) (varExpInf_le hp n)) 1
      simpa only [inv_inv] using inv_anti₀ h1 h2
  have h_inv_iff :
      IsLogHolderInfty (fun n ↦ (p n)⁻¹) ↔ IsLogHolderInfty (fun n ↦ (q n)⁻¹) := by
    constructor
    · rintro ⟨C, rInf, hlh⟩
      have hrInf_lt : rInf < 1 := by
        have hle : ∀ n : ℤ, (p n)⁻¹ ≤ (varExpInf p)⁻¹ := fun n ↦
          inv_anti₀ (zero_lt_one.trans hinf) (varExpInf_le hp n)
        have : rInf ≤ (varExpInf p)⁻¹ :=
          le_of_tendsto hlh.tendsto (Eventually.of_forall hle)
        exact this.trans_lt (inv_lt_one_of_one_lt₀ hinf)
      refine ⟨C, 1 - rInf, hlh.pos_const, sub_pos.mpr hrInf_lt, fun n ↦ ?_⟩
      dsimp only
      rw [hq_inv n, show 1 - (p n)⁻¹ - (1 - rInf) = -((p n)⁻¹ - rInf) by ring, abs_neg]
      exact hlh.bound n
    · rintro ⟨C, sInf, hlh⟩
      have hsInf_lt : sInf < 1 := by
        have hle : ∀ n : ℤ, (q n)⁻¹ ≤ 1 - (varExpSup p)⁻¹ := fun n ↦ by
          rw [hq_inv n]
          exact sub_le_sub_left (inv_anti₀ (zero_lt_one.trans_le (hp.1 n)) (le_varExpSup hp n)) 1
        have : sInf ≤ 1 - (varExpSup p)⁻¹ :=
          le_of_tendsto hlh.tendsto (Eventually.of_forall hle)
        have hpos_sup : 0 < (varExpSup p)⁻¹ := inv_pos.mpr (zero_lt_one.trans hp_sup_gt_one)
        linarith
      refine ⟨C, 1 - sInf, hlh.pos_const, sub_pos.mpr hsInf_lt, fun n ↦ ?_⟩
      have hpi : (p n)⁻¹ = 1 - (q n)⁻¹ := eq_sub_of_add_eq (hq n)
      dsimp only
      rw [hpi, show 1 - (q n)⁻¹ - (1 - sInf) = -((q n)⁻¹ - sInf) by ring, abs_neg]
      exact hlh.bound n
  refine List.tfae_of_forall (b := IsLogHolderInfty (fun n ↦ (p n)⁻¹)) fun a ha ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact isLogHolderInfty_iff_inv hp
  · exact Iff.rfl
  · exact h_inv_iff.symm
  · exact (isLogHolderInfty_iff_inv hq_bdd).trans h_inv_iff.symm

/-- Explicit `IsLogHolderInftyWith` permanence under the fractional Sobolev conjugate
`varExpFracConj α p`, with limit `varExpFracConj α (fun _ ↦ pInf) 0`. -/
theorem IsLogHolderInftyWith.varExpFracConj {α : ℝ} {p : ℤ → ℝ} {C pInf : ℝ}
    (hlh : IsLogHolderInftyWith p C pInf) (hα0 : 0 ≤ α) (hp : IsBoundedExponent p)
    (hsup : α * varExpSup p < 1) :
    IsLogHolderInftyWith (Papers.arxiv_2204_04331.varExpFracConj α p)
      (C / (1 - α * varExpSup p) ^ 2)
      (Papers.arxiv_2204_04331.varExpFracConj α (fun _ ↦ pInf) 0) := by
  have hpInf_le : pInf ≤ varExpSup p := limit_le_varExpSup_of_isLogHolderInftyWith hlh
  have hden_sup : 0 < 1 - α * varExpSup p := sub_pos.mpr hsup
  have hden_inf : 0 < 1 - α * pInf := by nlinarith
  have hden_sup_le_inf : 1 - α * varExpSup p ≤ 1 - α * pInf := by nlinarith
  refine ⟨div_pos hlh.pos_const (sq_pos_of_pos hden_sup), ?_, fun n ↦ ?_⟩
  · rw [varExpFracConj_const]
    exact div_pos hlh.pos_limit hden_inf
  · have hpsup : p n ≤ varExpSup p := le_varExpSup hp n
    have hden_n : 0 < 1 - α * p n := by nlinarith
    have hden_sup_le_n : 1 - α * varExpSup p ≤ 1 - α * p n := by nlinarith
    have hdiff :
        Papers.arxiv_2204_04331.varExpFracConj α p n -
          Papers.arxiv_2204_04331.varExpFracConj α (fun _ ↦ pInf) 0 =
          (p n - pInf) / ((1 - α * p n) * (1 - α * pInf)) := by
      rw [varExpFracConj_def, varExpFracConj_const, div_sub_div _ _ hden_n.ne' hden_inf.ne']
      congr 1
      ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hden_n hden_inf)]
    have hprod : (1 - α * varExpSup p) ^ 2 ≤ (1 - α * p n) * (1 - α * pInf) := by
      rw [sq]
      exact mul_le_mul hden_sup_le_n hden_sup_le_inf hden_sup.le hden_n.le
    calc
      |p n - pInf| / ((1 - α * p n) * (1 - α * pInf))
        ≤ (C / Real.log (Real.exp 1 + |(n : ℝ)|)) / ((1 - α * p n) * (1 - α * pInf)) :=
          div_le_div_of_nonneg_right (hlh.bound n) (mul_pos hden_n hden_inf).le
      _ = C / (Real.log (Real.exp 1 + |(n : ℝ)|) * ((1 - α * p n) * (1 - α * pInf))) :=
          div_div _ _ _
      _ ≤ C / (Real.log (Real.exp 1 + |(n : ℝ)|) * (1 - α * varExpSup p) ^ 2) :=
          div_le_div_of_nonneg_left hlh.pos_const.le
            (mul_pos (log_exp_add_abs_pos n) (sq_pos_of_pos hden_sup))
            (mul_le_mul_of_nonneg_left hprod (log_exp_add_abs_pos n).le)
      _ = C / (1 - α * varExpSup p) ^ 2 / Real.log (Real.exp 1 + |(n : ℝ)|) := by
          rw [div_div, mul_comm ((1 - α * varExpSup p) ^ 2)]

/-- Permanence of `LH_∞(ℤ)` under the fractional Sobolev conjugate `varExpFracConj α p`. -/
theorem IsLogHolderInfty.varExpFracConj {α : ℝ} {p : ℤ → ℝ} (hlh : IsLogHolderInfty p)
    (hα0 : 0 ≤ α) (hp : IsBoundedExponent p) (hsup : α * varExpSup p < 1) :
    IsLogHolderInfty (Papers.arxiv_2204_04331.varExpFracConj α p) := by
  rcases hlh with ⟨C, pInf, h⟩
  exact (h.varExpFracConj hα0 hp hsup).isLogHolderInfty

/-- Separation witness at `p_- = 1`: `p n = 1 + (1 + |n|)⁻¹` satisfies `p ∈ 𝒮` and
`p ∈ LH_∞(ℤ)`, while its conjugate `q n = 2 + |n|` fails `q ∈ LH_∞(ℤ)`. -/
theorem sak_lem_LH_infty_counterexample_inf_one :
    let p : ℤ → ℝ := fun n ↦ 1 + (1 + |(n : ℝ)|)⁻¹
    let q : ℤ → ℝ := fun n ↦ 2 + |(n : ℝ)|
    IsBoundedExponent p ∧ varExpInf p = 1 ∧ (∀ n : ℤ, (p n)⁻¹ + (q n)⁻¹ = 1) ∧
      IsLogHolderInfty p ∧ ¬ IsLogHolderInfty q := by
  intro p q
  have hp_bdd : IsBoundedExponent p := by
    refine ⟨fun n ↦ ?_, ⟨2, fun _ ⟨n, hn⟩ ↦ ?_⟩⟩
    · exact le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))
    · rw [← hn]
      have h1 : (1 + |(n : ℝ)|)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
      dsimp only [p]
      linarith
  have hp_inf : varExpInf p = 1 := by
    refine le_antisymm ?_ (one_le_varExpInf hp_bdd)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set m : ℕ := Nat.ceil ε⁻¹ + 1
    have hm_gt : ε⁻¹ < (m : ℝ) := by
      have hceil : ε⁻¹ ≤ (Nat.ceil ε⁻¹ : ℝ) := Nat.le_ceil ε⁻¹
      have : (Nat.ceil ε⁻¹ : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self (Nat.ceil ε⁻¹)
      exact hceil.trans_lt this
    have hinv_lt : (1 + |((m : ℤ) : ℝ)|)⁻¹ < ε := by
      have hm_pos : (0 : ℝ) < 1 + |((m : ℤ) : ℝ)| := by positivity
      have hm_ge : (m : ℝ) < 1 + |((m : ℤ) : ℝ)| := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
        linarith
      rw [inv_lt_iff_one_lt_mul₀ hm_pos]
      have hmul : 1 < ε * (m : ℝ) := by
        rwa [← div_lt_iff₀' hε, one_div]
      nlinarith
    have hle : varExpInf p ≤ p (m : ℤ) := varExpInf_le hp_bdd (m : ℤ)
    have hpm : p (m : ℤ) < 1 + ε := by dsimp only [p]; linarith
    exact hle.trans_lt hpm
  have hpq : ∀ n : ℤ, (p n)⁻¹ + (q n)⁻¹ = 1 := fun n ↦ by
    dsimp only [p, q]
    have h1 : 1 + |(n : ℝ)| ≠ 0 := by positivity
    have h2 : 2 + |(n : ℝ)| ≠ 0 := by positivity
    field_simp
    ring
  have hp_lh : IsLogHolderInfty p := by
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun n ↦ ?_⟩
    dsimp only [p]
    rw [add_sub_cancel_left, abs_of_pos (inv_pos.mpr (by positivity)), one_div,
      inv_le_inv₀ (by positivity) (log_exp_add_abs_pos n)]
    have h1 : Real.exp 1 + |(n : ℝ)| ≤ Real.exp 1 * (1 + |(n : ℝ)|) := by
      have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith [abs_nonneg (n : ℝ)]
    have h2 : Real.log (Real.exp 1 + |(n : ℝ)|) ≤
        Real.log (Real.exp 1 * (1 + |(n : ℝ)|)) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (Real.exp 1 * (1 + |(n : ℝ)|)) = 1 + Real.log (1 + |(n : ℝ)|) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have h4 : Real.log (1 + |(n : ℝ)|) ≤ |(n : ℝ)| := by
      simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |(n : ℝ)|)
    linarith
  have hq_not_lh : ¬ IsLogHolderInfty q := by
    rintro ⟨C, qInf, hlh⟩
    obtain ⟨M, hM⟩ := hlh.bddAbove
    have hle : q (⌈M⌉ + 1) ≤ M := hM ⟨⌈M⌉ + 1, rfl⟩
    have hceil : M ≤ (⌈M⌉ : ℝ) := Int.le_ceil M
    dsimp only [q] at hle
    have hcast : ((⌈M⌉ + 1 : ℤ) : ℝ) = (⌈M⌉ : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hle
    have hnonneg : (0 : ℝ) ≤ (⌈M⌉ : ℝ) + 1 := by linarith [abs_nonneg ((⌈M⌉ : ℝ) + 1)]
    linarith [le_abs_self ((⌈M⌉ : ℝ) + 1)]
  exact ⟨hp_bdd, hp_inf, hpq, hp_lh, hq_not_lh⟩

/-- Companion separation witness at `p_- = 1`: for the same conjugate `q n = 2 + |n|`,
`(q n)⁻¹ → 0` along `cofinite` whereas `IsLogHolderInftyWith` requires a strictly positive limit
`0 < rInf`, so `1/q` also fails `LH_∞(ℤ)` (refuting both `(3)` and `(4)` of Lemma 2.3). -/
theorem sak_lem_LH_infty_counterexample_inf_one_inv :
    let q : ℤ → ℝ := fun n ↦ 2 + |(n : ℝ)|
    ¬ IsLogHolderInfty (fun n ↦ (q n)⁻¹) := by
  intro q
  rintro ⟨C, rInf, hlh⟩
  have htend0 : Tendsto (fun n : ℤ ↦ (q n)⁻¹) Filter.cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    set M : ℕ := Nat.ceil ε⁻¹ + 1
    refine (Finset.Icc (-(M : ℤ)) (M : ℤ)).finite_toSet.subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq] at hn
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot
    have hMn : (M : ℝ) < |(n : ℝ)| := by
      rcases lt_or_ge n (-(M : ℤ)) with hlt | hge
      · have : (M : ℝ) < -(n : ℝ) := by exact_mod_cast (by omega : (M : ℤ) < -n)
        exact this.trans_le (neg_le_abs _)
      · have hgt : (M : ℤ) < n := by omega
        have : (M : ℝ) < (n : ℝ) := by exact_mod_cast hgt
        exact this.trans_le (le_abs_self _)
    have hqn_pos : 0 < q n := by dsimp only [q]; positivity
    have hdist : dist (q n)⁻¹ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hqn_pos),
        inv_lt_iff_one_lt_mul₀ hqn_pos]
      have hceil : ε⁻¹ ≤ (Nat.ceil ε⁻¹ : ℝ) := Nat.le_ceil ε⁻¹
      have hsucc : (Nat.ceil ε⁻¹ : ℝ) < (M : ℝ) := by
        exact_mod_cast Nat.lt_succ_self (Nat.ceil ε⁻¹)
      have h1 : 1 < ε * (M : ℝ) := by
        rw [← div_lt_iff₀' hε, one_div]
        exact hceil.trans_lt hsucc
      have hMq : (M : ℝ) < q n := by
        dsimp only [q]
        linarith
      nlinarith
    exact hn hdist
  have hrInf0 : rInf = 0 := tendsto_nhds_unique hlh.tendsto htend0
  exact hlh.pos_limit.ne' hrInf0

/-! ### 4. Fractional Interval Hölder Inequality (Lemma 2.5) -/

/-- Fractional interval Hölder inequality: for `0 ≤ α`, `1 < p`, `α * p < 1`, `p⁻¹ - q⁻¹ = α`,
every discrete interval `I ⊂ ℤ`, and every nonnegative sequence `a` on `I`,
`|I|^{α - 1} ∑_{k ∈ I} a(k) ≤ (∑_{k ∈ I} a(k)^p)^{1/p - 1/q} (|I|⁻¹ ∑_{k ∈ I} a(k))^{p/q}`. -/
theorem frac_holder_interval_le {α p q : ℝ} (hα0 : 0 ≤ α) (hp : 1 < p) (hαp : α * p < 1)
    (hpq : p⁻¹ - q⁻¹ = α) {I : Finset ℤ} (hI : IsDiscreteInterval I) {a : ℤ → ℝ}
    (ha : ∀ k ∈ I, 0 ≤ a k) :
    (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, a k ≤
      (∑ k ∈ I, a k ^ p) ^ (1 / p - 1 / q) *
        ((∑ k ∈ I, a k) / (I.card : ℝ)) ^ (p / q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hcard_ne : (I.card : ℝ) ≠ 0 := hcard_pos.ne'
  set S : ℝ := ∑ k ∈ I, a k
  set Sp : ℝ := ∑ k ∈ I, a k ^ p
  have hS0 : 0 ≤ S := Finset.sum_nonneg ha
  have hSp0 : 0 ≤ Sp := Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (ha k hk) p
  have h1p1q : 1 / p - 1 / q = α := by simpa only [one_div] using hpq
  have hpq_eq : p / q = 1 - α * p := by
    have hqinv : q⁻¹ = p⁻¹ - α := by linarith
    rw [div_eq_mul_inv, hqinv, mul_sub, mul_inv_cancel₀ hp0.ne', mul_comm p α]
  have hmean : S / (I.card : ℝ) ≤ (Sp / (I.card : ℝ)) ^ (1 / p) := by
    have hm := Real.arith_mean_le_rpow_mean I (fun _ ↦ (I.card : ℝ)⁻¹) a
      (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne])
      ha hp.le
    simp only [inv_mul_eq_div] at hm
    rwa [← Finset.sum_div, ← Finset.sum_div] at hm
  have hholder : S ≤ Sp ^ (1 / p) * (I.card : ℝ) ^ (1 - 1 / p) := by
    have hm' : S / (I.card : ℝ) ≤ Sp ^ (1 / p) * (I.card : ℝ) ^ (-(1 / p)) := by
      refine hmean.trans_eq ?_
      rw [Real.div_rpow hSp0 hcard_pos.le, div_eq_mul_inv, ← Real.rpow_neg hcard_pos.le]
    calc
      S = (S / (I.card : ℝ)) * (I.card : ℝ) := (div_mul_cancel₀ S hcard_ne).symm
      _ ≤ (Sp ^ (1 / p) * (I.card : ℝ) ^ (-(1 / p))) * (I.card : ℝ) :=
        mul_le_mul_of_nonneg_right hm' hcard_pos.le
      _ = Sp ^ (1 / p) * ((I.card : ℝ) ^ (-(1 / p)) * (I.card : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one, mul_assoc]
      _ = Sp ^ (1 / p) * (I.card : ℝ) ^ (1 - 1 / p) := by
        rw [← Real.rpow_add hcard_pos, neg_add_eq_sub]
  have hS_ap : S ^ (α * p) ≤ Sp ^ α * (I.card : ℝ) ^ (α * p - α) := by
    have hpow := Real.rpow_le_rpow hS0 hholder (mul_nonneg hα0 hp0.le)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hSp0 _) (Real.rpow_nonneg hcard_pos.le _),
      ← Real.rpow_mul hSp0, ← Real.rpow_mul hcard_pos.le]
    have h1 : (1 / p) * (α * p) = α := by field_simp
    have h2 : (1 - 1 / p) * (α * p) = α * p - α := by field_simp
    rw [h1, h2]
  have hpq_pos : 0 < p / q := by rw [hpq_eq]; exact sub_pos.mpr hαp
  rcases eq_or_lt_of_le hS0 with hS_eq | hS_pos
  · rw [← hS_eq, mul_zero, zero_div, Real.zero_rpow hpq_pos.ne', mul_zero]
  · have hS_split : S = S ^ (α * p) * S ^ (p / q) := by
      rw [← Real.rpow_add hS_pos, hpq_eq, add_sub_cancel, Real.rpow_one]
    calc
      (I.card : ℝ) ^ (α - 1) * S
        = (I.card : ℝ) ^ (α - 1) * (S ^ (α * p) * S ^ (p / q)) := by
          nth_rw 1 [hS_split]
      _ ≤ (I.card : ℝ) ^ (α - 1) * ((Sp ^ α * (I.card : ℝ) ^ (α * p - α)) * S ^ (p / q)) := by
        gcongr
      _ = Sp ^ α * ((I.card : ℝ) ^ (α - 1) * (I.card : ℝ) ^ (α * p - α)) * S ^ (p / q) := by
        ring
      _ = Sp ^ α * (I.card : ℝ) ^ (-(p / q)) * S ^ (p / q) := by
        rw [← Real.rpow_add hcard_pos, hpq_eq]
        congr 3
        ring
      _ = Sp ^ (1 / p - 1 / q) * (S / (I.card : ℝ)) ^ (p / q) := by
        rw [h1p1q, mul_assoc, Real.div_rpow hS0 hcard_pos.le, Real.rpow_neg hcard_pos.le,
          inv_mul_eq_div]

/-! ### 5. Pointwise `LH_∞(ℤ)` Decay, Lemma 6.2 (`sak_lem1`), and Erratum 4 -/

/-- Logarithmic decay sequence `R(k) = (e + |k|)^{-N}` on `ℤ`. -/
noncomputable def logHolderDecay (N : ℝ) (k : ℤ) : ℝ :=
  (Real.exp 1 + |(k : ℝ)|) ^ (-N)

theorem logHolderDecay_def (N : ℝ) (k : ℤ) :
    logHolderDecay N k = (Real.exp 1 + |(k : ℝ)|) ^ (-N) := by rfl

theorem logHolderDecay_pos (N : ℝ) (k : ℤ) : 0 < logHolderDecay N k := by
  rw [logHolderDecay_def]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem logHolderDecay_nonneg (N : ℝ) (k : ℤ) : 0 ≤ logHolderDecay N k :=
  (logHolderDecay_pos N k).le

theorem logHolderDecay_le_one {N : ℝ} (hN : 0 ≤ N) (k : ℤ) : logHolderDecay N k ≤ 1 := by
  rw [logHolderDecay_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_le_of_nonneg (Real.one_le_exp zero_le_one) (abs_nonneg _)) (neg_nonpos.mpr hN)

theorem logHolderDecay_rpow (N r : ℝ) (k : ℤ) :
    logHolderDecay N k ^ r = (Real.exp 1 + |(k : ℝ)|) ^ (-N * r) := by
  rw [logHolderDecay_def, ← Real.rpow_mul (by positivity)]

private lemma pos_of_one_lt_mul_pos {N rInf : ℝ} (hr : 0 < rInf) (hNr : 1 < N * rInf) :
    0 < N := by
  by_contra hN
  rw [not_lt] at hN
  have : N * rInf ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hN hr.le
  linarith

/-- For `rInf > 0` and `1 < N * rInf`, `k ↦ (logHolderDecay N k) ^ rInf` is summable over `ℤ`. -/
theorem summable_logHolderDecay_rpow {N rInf : ℝ} (hr : 0 < rInf) (hNr : 1 < N * rInf) :
    Summable (fun k : ℤ ↦ logHolderDecay N k ^ rInf) := by
  have hN : 0 < N := pos_of_one_lt_mul_pos hr hNr
  refine Summable.of_norm_bounded_eventually
    (Real.summable_abs_int_rpow (b := N * rInf) hNr) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with k hk
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (logHolderDecay_nonneg N k) _), logHolderDecay_rpow,
    neg_mul]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (Int.cast_ne_zero.mpr hk))
    (le_add_of_nonneg_left (Real.exp_pos 1).le) (neg_nonpos.mpr (mul_nonneg hN.le hr.le))

/-- For any `rInf > 0`, there exists `N : ℕ` with `1 < N * rInf` and total `ℤ`-sum of
`(logHolderDecay N k) ^ rInf` at most `1`. -/
theorem exists_nat_tsum_logHolderDecay_rpow_le_one {rInf : ℝ} (hr : 0 < rInf) :
    ∃ N : ℕ, 1 < (N : ℝ) * rInf ∧ ∑' k : ℤ, logHolderDecay N k ^ rInf ≤ 1 := by
  set M : ℕ := Nat.ceil (2 / rInf) + 1
  have hM : 1 < (M : ℝ) * rInf := by
    have hceil : 2 / rInf ≤ (Nat.ceil (2 / rInf) : ℝ) := Nat.le_ceil (2 / rInf)
    have hsucc : (Nat.ceil (2 / rInf) : ℝ) < (M : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil (2 / rInf))
    have h2lt : 2 / rInf < (M : ℝ) := hceil.trans_lt hsucc
    have : 2 < (M : ℝ) * rInf := (div_lt_iff₀ hr).mp h2lt
    linarith
  have hsumM : Summable (fun k : ℤ ↦ logHolderDecay M k ^ rInf) :=
    summable_logHolderDecay_rpow hr hM
  set S : ℝ := ∑' k : ℤ, logHolderDecay M k ^ rInf
  set K : ℕ := Nat.ceil (S / rInf)
  have hKr : S ≤ (K : ℝ) * rInf := by
    have hceil : S / rInf ≤ (K : ℝ) := Nat.le_ceil (S / rInf)
    exact (div_le_iff₀ hr).mp hceil
  refine ⟨M + K, ?_, ?_⟩
  · have hMK : (M : ℝ) ≤ ((M + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M K
    exact hM.trans_le (mul_le_mul_of_nonneg_right hMK hr.le)
  · have hKr0 : 0 ≤ (K : ℝ) * rInf := mul_nonneg (Nat.cast_nonneg K) hr.le
    have hbound : ∀ k : ℤ,
        logHolderDecay ((M + K : ℕ) : ℝ) k ^ rInf ≤
          Real.exp (-((K : ℝ) * rInf)) * (logHolderDecay M k ^ rInf) := fun k ↦ by
      rw [logHolderDecay_rpow, logHolderDecay_rpow, Nat.cast_add]
      have hpos : 0 < Real.exp 1 + |(k : ℝ)| := by positivity
      have hexp_eq : -((M : ℝ) + (K : ℝ)) * rInf = -(K : ℝ) * rInf + -(M : ℝ) * rInf := by
        ring
      rw [hexp_eq, Real.rpow_add hpos]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpos.le _)
      have hle : (Real.exp 1 + |(k : ℝ)|) ^ (-(K : ℝ) * rInf) ≤
          (Real.exp 1) ^ (-(K : ℝ) * rInf) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos 1) (le_add_of_nonneg_right (abs_nonneg _))
          (by rw [neg_mul]; exact neg_nonpos.mpr hKr0)
      rw [Real.exp_one_rpow] at hle
      simpa only [neg_mul] using hle
    have hsumMK : Summable (fun k : ℤ ↦ logHolderDecay ((M + K : ℕ) : ℝ) k ^ rInf) := by
      have hMK_gt : 1 < (((M + K : ℕ) : ℝ)) * rInf := by
        have hMK : (M : ℝ) ≤ ((M + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M K
        exact hM.trans_le (mul_le_mul_of_nonneg_right hMK hr.le)
      exact summable_logHolderDecay_rpow hr hMK_gt
    calc
      ∑' k : ℤ, logHolderDecay ((M + K : ℕ) : ℝ) k ^ rInf
        ≤ ∑' k : ℤ, Real.exp (-((K : ℝ) * rInf)) * (logHolderDecay M k ^ rInf) :=
          hsumMK.tsum_le_tsum hbound (hsumM.mul_left _)
      _ = Real.exp (-((K : ℝ) * rInf)) * S := tsum_mul_left
      _ ≤ 1 := by
        rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
        have hexp_ge : 1 + (K : ℝ) * rInf ≤ Real.exp ((K : ℝ) * rInf) := by
          simpa [add_comm] using Real.add_one_le_exp ((K : ℝ) * rInf)
        linarith

private lemma rpow_decay_ratio_le {C N : ℝ} (hN : 0 < N) (m : ℤ) (s : ℝ)
    (hs : s ≤ C / Real.log (Real.exp 1 + |(m : ℝ)|)) :
    (logHolderDecay N m) ^ (-s) ≤ Real.exp (N * C) := by
  rw [logHolderDecay_def]
  have hpos : 0 < Real.exp 1 + |(m : ℝ)| := by positivity
  rw [← Real.rpow_mul hpos.le, neg_mul_neg, Real.rpow_def_of_pos hpos, Real.exp_le_exp]
  have hlog : 0 < Real.log (Real.exp 1 + |(m : ℝ)|) := log_exp_add_abs_pos m
  have hmul : s * Real.log (Real.exp 1 + |(m : ℝ)|) ≤ C := (le_div_iff₀ hlog).mp hs
  nlinarith

private lemma rpow_le_exp_mul_rpow_of_decay_lt {C N a b : ℝ} (hC : 0 ≤ C) (m : ℤ) {y : ℝ}
    (hy1 : y ≤ 1) (hRy : logHolderDecay N m < y)
    (hab : |a - b| ≤ C / Real.log (Real.exp 1 + |(m : ℝ)|)) :
    y ^ a ≤ Real.exp (N * C) * y ^ b := by
  have hypos : 0 < y := (logHolderDecay_pos N m).trans hRy
  have hylog_nonpos : Real.log y ≤ 0 := Real.log_nonpos hypos.le hy1
  have hlog_bound : -Real.log y ≤ N * Real.log (Real.exp 1 + |(m : ℝ)|) := by
    have hlog_lt : Real.log (logHolderDecay N m) < Real.log y :=
      Real.log_lt_log (logHolderDecay_pos N m) hRy
    have hlogR : Real.log (logHolderDecay N m) = -N * Real.log (Real.exp 1 + |(m : ℝ)|) := by
      rw [logHolderDecay_def, Real.log_rpow (by positivity)]
    linarith
  have hdiff : (a - b) * Real.log y ≤ N * C := by
    have h1 : |a - b| * (-Real.log y) ≤
        (C / Real.log (Real.exp 1 + |(m : ℝ)|)) * (N * Real.log (Real.exp 1 + |(m : ℝ)|)) :=
      mul_le_mul hab hlog_bound (neg_nonneg.mpr hylog_nonpos)
        (div_nonneg hC (log_exp_add_abs_pos m).le)
    have h2 : (C / Real.log (Real.exp 1 + |(m : ℝ)|)) *
        (N * Real.log (Real.exp 1 + |(m : ℝ)|)) = N * C := by
      have hne : Real.log (Real.exp 1 + |(m : ℝ)|) ≠ 0 := (log_exp_add_abs_pos m).ne'
      field_simp
    have h3 : (a - b) * Real.log y ≤ |(a - b) * Real.log y| := le_abs_self _
    rw [abs_mul, abs_of_nonpos hylog_nonpos] at h3
    exact h3.trans (h1.trans_eq h2)
  have hpow : y ^ a = y ^ (a - b) * y ^ b := by
    rw [← Real.rpow_add hypos]
    congr 1
    ring
  rw [hpow, Real.rpow_def_of_pos hypos]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hypos.le _)
  rw [Real.exp_le_exp, mul_comm (Real.log y) (a - b)]
  exact hdiff

/-- Pointwise `LH_∞(ℤ)` bound: if `r ∈ LH_∞(ℤ)` with constant `C` and limit `rInf`, `r ≥ 0`,
`N > 0`, and `0 ≤ y ≤ 1`, then
`y ^ r m ≤ exp(N * C) * y ^ rInf + exp(N * C) * (logHolderDecay N m) ^ rInf`. -/
theorem rpow_varExp_le_of_isLogHolderInftyWith {r : ℤ → ℝ} {C rInf N : ℝ}
    (hr : IsLogHolderInftyWith r C rInf) (hr0 : ∀ m : ℤ, 0 ≤ r m) (hN : 0 < N) (m : ℤ)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y ^ r m ≤ Real.exp (N * C) * y ^ rInf + Real.exp (N * C) * logHolderDecay N m ^ rInf := by
  set R : ℝ := logHolderDecay N m
  have hRpos : 0 < R := logHolderDecay_pos N m
  rcases le_or_gt y R with hyR | hRy
  · have hy_le_R : y ^ r m ≤ R ^ r m := Real.rpow_le_rpow hy0 hyR (hr0 m)
    have hs : rInf - r m ≤ C / Real.log (Real.exp 1 + |(m : ℝ)|) :=
      (le_abs_self _).trans (by rw [abs_sub_comm]; exact hr.bound m)
    have hratio : R ^ (-(rInf - r m)) ≤ Real.exp (N * C) := rpow_decay_ratio_le hN m _ hs
    have hR_le : R ^ r m ≤ Real.exp (N * C) * R ^ rInf := by
      have hpow : R ^ r m = R ^ (-(rInf - r m)) * R ^ rInf := by
        rw [← Real.rpow_add hRpos]
        congr 1
        ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hRpos.le _)
    have hfirst : 0 ≤ Real.exp (N * C) * y ^ rInf :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy0 _)
    exact (hy_le_R.trans hR_le).trans (le_add_of_nonneg_left hfirst)
  · have hy_le : y ^ r m ≤ Real.exp (N * C) * y ^ rInf :=
      rpow_le_exp_mul_rpow_of_decay_lt hr.pos_const.le m hy1 hRy (hr.bound m)
    have hsecond : 0 ≤ Real.exp (N * C) * R ^ rInf :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hRpos.le _)
    exact hy_le.trans (le_add_of_nonneg_right hsecond)

/-- Pointwise `LH_∞(ℤ)` reverse bound: if `r ∈ LH_∞(ℤ)` with constant `C` and limit `rInf`,
`N > 0`, and `0 ≤ y ≤ 1`, then
`y ^ rInf ≤ exp(N * C) * y ^ r m + exp(N * C) * (logHolderDecay N m) ^ rInf`. -/
theorem rpow_limit_le_of_isLogHolderInftyWith {r : ℤ → ℝ} {C rInf N : ℝ}
    (hr : IsLogHolderInftyWith r C rInf) (hN : 0 < N) (m : ℤ)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y ^ rInf ≤ Real.exp (N * C) * y ^ r m + Real.exp (N * C) * logHolderDecay N m ^ rInf := by
  set R : ℝ := logHolderDecay N m
  have hRpos : 0 < R := logHolderDecay_pos N m
  have hNC : 0 ≤ N * C := mul_nonneg hN.le hr.pos_const.le
  rcases le_or_gt y R with hyR | hRy
  · have hy_le_R : y ^ rInf ≤ R ^ rInf := Real.rpow_le_rpow hy0 hyR hr.pos_limit.le
    have hexp1 : 1 ≤ Real.exp (N * C) := Real.one_le_exp hNC
    have hR_le : R ^ rInf ≤ Real.exp (N * C) * R ^ rInf :=
      le_mul_of_one_le_left (Real.rpow_nonneg hRpos.le _) hexp1
    have hfirst : 0 ≤ Real.exp (N * C) * y ^ r m :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy0 _)
    exact (hy_le_R.trans hR_le).trans (le_add_of_nonneg_left hfirst)
  · have hy_le : y ^ rInf ≤ Real.exp (N * C) * y ^ r m :=
      rpow_le_exp_mul_rpow_of_decay_lt hr.pos_const.le m hy1 hRy
        (by rw [abs_sub_comm]; exact hr.bound m)
    have hsecond : 0 ≤ Real.exp (N * C) * R ^ rInf :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hRpos.le _)
    exact hy_le.trans (le_add_of_nonneg_right hsecond)

/-- `ℝ≥0∞`-valued log-Hölder sum comparison: for any `E : Set ℤ` and `0 ≤ F ≤ 1` on `E`,
`∑' k : E, ofReal (F k ^ r k) ≤ ofReal (exp(N * C)) * ∑' k : E, ofReal (F k ^ rInf) +
  ofReal (exp(N * C)) * ∑' k : E, ofReal ((logHolderDecay N k) ^ rInf)`. -/
theorem sak_lem1_cd5_ennreal {r : ℤ → ℝ} {C rInf N : ℝ} (hr : IsLogHolderInftyWith r C rInf)
    (hr0 : ∀ m : ℤ, 0 ≤ r m) (hN : 0 < N) (E : Set ℤ) {F : ℤ → ℝ}
    (hF0 : ∀ y ∈ E, 0 ≤ F y) (hF1 : ∀ y ∈ E, F y ≤ 1) :
    ∑' k : E, ENNReal.ofReal (F k.1 ^ r k.1) ≤
      ENNReal.ofReal (Real.exp (N * C)) * ∑' k : E, ENNReal.ofReal (F k.1 ^ rInf) +
        ENNReal.ofReal (Real.exp (N * C)) *
          ∑' k : E, ENNReal.ofReal (logHolderDecay N k.1 ^ rInf) := by
  have hpt : ∀ k : E, ENNReal.ofReal (F k.1 ^ r k.1) ≤
      ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (F k.1 ^ rInf) +
        ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (logHolderDecay N k.1 ^ rInf) := by
    intro k
    have hle := rpow_varExp_le_of_isLogHolderInftyWith hr hr0 hN k.1 (hF0 k.1 k.2) (hF1 k.1 k.2)
    have h1 : 0 ≤ Real.exp (N * C) * F k.1 ^ rInf :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hF0 k.1 k.2) _)
    have h2 : 0 ≤ Real.exp (N * C) * logHolderDecay N k.1 ^ rInf :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (logHolderDecay_nonneg N k.1) _)
    calc
      ENNReal.ofReal (F k.1 ^ r k.1)
        ≤ ENNReal.ofReal (Real.exp (N * C) * F k.1 ^ rInf +
            Real.exp (N * C) * logHolderDecay N k.1 ^ rInf) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (Real.exp (N * C) * F k.1 ^ rInf) +
            ENNReal.ofReal (Real.exp (N * C) * logHolderDecay N k.1 ^ rInf) :=
          ENNReal.ofReal_add h1 h2
      _ = ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (F k.1 ^ rInf) +
            ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (logHolderDecay N k.1 ^ rInf) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc
    ∑' k : E, ENNReal.ofReal (F k.1 ^ r k.1)
      ≤ ∑' k : E,
          (ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (F k.1 ^ rInf) +
            ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (logHolderDecay N k.1 ^ rInf)) :=
        tsum_le_tsum hpt
    _ = (∑' k : E, ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (F k.1 ^ rInf)) +
          ∑' k : E,
            ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (logHolderDecay N k.1 ^ rInf) :=
        tsum_add
    _ = ENNReal.ofReal (Real.exp (N * C)) * ∑' k : E, ENNReal.ofReal (F k.1 ^ rInf) +
          ENNReal.ofReal (Real.exp (N * C)) *
            ∑' k : E, ENNReal.ofReal (logHolderDecay N k.1 ^ rInf) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

/-- `ℝ≥0∞`-valued reverse log-Hölder sum comparison: for any `E : Set ℤ` and `0 ≤ F ≤ 1` on `E`,
`∑' k : E, ofReal (F k ^ rInf) ≤ ofReal (exp(N * C)) * ∑' k : E, ofReal (F k ^ r k) +
  ofReal (exp(N * C)) * ∑' k : E, ofReal ((logHolderDecay N k) ^ rInf)`. -/
theorem sak_lem1_cd6_ennreal {r : ℤ → ℝ} {C rInf N : ℝ} (hr : IsLogHolderInftyWith r C rInf)
    (hN : 0 < N) (E : Set ℤ) {F : ℤ → ℝ}
    (hF0 : ∀ y ∈ E, 0 ≤ F y) (hF1 : ∀ y ∈ E, F y ≤ 1) :
    ∑' k : E, ENNReal.ofReal (F k.1 ^ rInf) ≤
      ENNReal.ofReal (Real.exp (N * C)) * ∑' k : E, ENNReal.ofReal (F k.1 ^ r k.1) +
        ENNReal.ofReal (Real.exp (N * C)) *
          ∑' k : E, ENNReal.ofReal (logHolderDecay N k.1 ^ rInf) := by
  have hpt : ∀ k : E, ENNReal.ofReal (F k.1 ^ rInf) ≤
      ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (F k.1 ^ r k.1) +
        ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (logHolderDecay N k.1 ^ rInf) := by
    intro k
    have hle := rpow_limit_le_of_isLogHolderInftyWith hr hN k.1 (hF0 k.1 k.2) (hF1 k.1 k.2)
    have h1 : 0 ≤ Real.exp (N * C) * F k.1 ^ r k.1 :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hF0 k.1 k.2) _)
    have h2 : 0 ≤ Real.exp (N * C) * logHolderDecay N k.1 ^ rInf :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (logHolderDecay_nonneg N k.1) _)
    calc
      ENNReal.ofReal (F k.1 ^ rInf)
        ≤ ENNReal.ofReal (Real.exp (N * C) * F k.1 ^ r k.1 +
            Real.exp (N * C) * logHolderDecay N k.1 ^ rInf) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (Real.exp (N * C) * F k.1 ^ r k.1) +
            ENNReal.ofReal (Real.exp (N * C) * logHolderDecay N k.1 ^ rInf) :=
          ENNReal.ofReal_add h1 h2
      _ = ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (F k.1 ^ r k.1) +
            ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (logHolderDecay N k.1 ^ rInf) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc
    ∑' k : E, ENNReal.ofReal (F k.1 ^ rInf)
      ≤ ∑' k : E,
          (ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (F k.1 ^ r k.1) +
            ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (logHolderDecay N k.1 ^ rInf)) :=
        tsum_le_tsum hpt
    _ = (∑' k : E, ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (F k.1 ^ r k.1)) +
          ∑' k : E,
            ENNReal.ofReal (Real.exp (N * C)) * ENNReal.ofReal (logHolderDecay N k.1 ^ rInf) :=
        tsum_add
    _ = ENNReal.ofReal (Real.exp (N * C)) * ∑' k : E, ENNReal.ofReal (F k.1 ^ r k.1) +
          ENNReal.ofReal (Real.exp (N * C)) *
            ∑' k : E, ENNReal.ofReal (logHolderDecay N k.1 ^ rInf) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

/-- Summability transfer for `(F k ^ r k)` from summability of `(F k ^ rInf)` on `E : Set ℤ`. -/
theorem summable_rpow_varExp_of_summable_limit {r : ℤ → ℝ} {C rInf N : ℝ}
    (hr : IsLogHolderInftyWith r C rInf) (hr0 : ∀ m : ℤ, 0 ≤ r m) (hNr : 1 < N * rInf)
    (E : Set ℤ) {F : ℤ → ℝ} (hF0 : ∀ y ∈ E, 0 ≤ F y) (hF1 : ∀ y ∈ E, F y ≤ 1)
    (hFsum : Summable (fun k : E ↦ F k.1 ^ rInf)) :
    Summable (fun k : E ↦ F k.1 ^ r k.1) := by
  have hN : 0 < N := pos_of_one_lt_mul_pos hr.pos_limit hNr
  have hRsum : Summable (fun k : E ↦ logHolderDecay N k.1 ^ rInf) :=
    (summable_logHolderDecay_rpow hr.pos_limit hNr).comp_injective Subtype.coe_injective
  exact Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (hF0 k.1 k.2) _)
    (fun k ↦ rpow_varExp_le_of_isLogHolderInftyWith hr hr0 hN k.1 (hF0 k.1 k.2) (hF1 k.1 k.2))
    ((hFsum.mul_left _).add (hRsum.mul_left _))

/-- Summability transfer for `(F k ^ rInf)` from summability of `(F k ^ r k)` on `E : Set ℤ`. -/
theorem summable_rpow_limit_of_summable_varExp {r : ℤ → ℝ} {C rInf N : ℝ}
    (hr : IsLogHolderInftyWith r C rInf) (hNr : 1 < N * rInf)
    (E : Set ℤ) {F : ℤ → ℝ} (hF0 : ∀ y ∈ E, 0 ≤ F y) (hF1 : ∀ y ∈ E, F y ≤ 1)
    (hFsum : Summable (fun k : E ↦ F k.1 ^ r k.1)) :
    Summable (fun k : E ↦ F k.1 ^ rInf) := by
  have hN : 0 < N := pos_of_one_lt_mul_pos hr.pos_limit hNr
  have hRsum : Summable (fun k : E ↦ logHolderDecay N k.1 ^ rInf) :=
    (summable_logHolderDecay_rpow hr.pos_limit hNr).comp_injective Subtype.coe_injective
  exact Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (hF0 k.1 k.2) _)
    (fun k ↦ rpow_limit_le_of_isLogHolderInftyWith hr hN k.1 (hF0 k.1 k.2) (hF1 k.1 k.2))
    ((hFsum.mul_left _).add (hRsum.mul_left _))

/-- Real-valued log-Hölder sum comparison: for `1 < N * rInf`, any `E : Set ℤ`, and `0 ≤ F ≤ 1`
on `E` with `k ↦ F k ^ rInf` summable on `E`,
`∑' k : E, F k ^ r k ≤ exp(N * C) * ∑' k : E, F k ^ rInf +
  exp(N * C) * ∑' k : E, (logHolderDecay N k) ^ rInf`. -/
theorem sak_lem1_cd5 {r : ℤ → ℝ} {C rInf N : ℝ} (hr : IsLogHolderInftyWith r C rInf)
    (hr0 : ∀ m : ℤ, 0 ≤ r m) (hNr : 1 < N * rInf) (E : Set ℤ) {F : ℤ → ℝ}
    (hF0 : ∀ y ∈ E, 0 ≤ F y) (hF1 : ∀ y ∈ E, F y ≤ 1)
    (hFsum : Summable (fun k : E ↦ F k.1 ^ rInf)) :
    ∑' k : E, F k.1 ^ r k.1 ≤
      Real.exp (N * C) * ∑' k : E, F k.1 ^ rInf +
        Real.exp (N * C) * ∑' k : E, logHolderDecay N k.1 ^ rInf := by
  have hN : 0 < N := pos_of_one_lt_mul_pos hr.pos_limit hNr
  have hRsum : Summable (fun k : E ↦ logHolderDecay N k.1 ^ rInf) :=
    (summable_logHolderDecay_rpow hr.pos_limit hNr).comp_injective Subtype.coe_injective
  have hsumL : Summable (fun k : E ↦ F k.1 ^ r k.1) :=
    summable_rpow_varExp_of_summable_limit hr hr0 hNr E hF0 hF1 hFsum
  have hsum1 : Summable (fun k : E ↦ Real.exp (N * C) * F k.1 ^ rInf) := hFsum.mul_left _
  have hsum2 : Summable (fun k : E ↦ Real.exp (N * C) * logHolderDecay N k.1 ^ rInf) :=
    hRsum.mul_left _
  calc
    ∑' k : E, F k.1 ^ r k.1
      ≤ ∑' k : E,
          (Real.exp (N * C) * F k.1 ^ rInf + Real.exp (N * C) * logHolderDecay N k.1 ^ rInf) :=
        hsumL.tsum_le_tsum
          (fun k ↦ rpow_varExp_le_of_isLogHolderInftyWith hr hr0 hN k.1 (hF0 k.1 k.2) (hF1 k.1 k.2))
          (hsum1.add hsum2)
    _ = (∑' k : E, Real.exp (N * C) * F k.1 ^ rInf) +
          ∑' k : E, Real.exp (N * C) * logHolderDecay N k.1 ^ rInf := hsum1.tsum_add hsum2
    _ = Real.exp (N * C) * ∑' k : E, F k.1 ^ rInf +
          Real.exp (N * C) * ∑' k : E, logHolderDecay N k.1 ^ rInf := by
        rw [tsum_mul_left, tsum_mul_left]

/-- Real-valued reverse log-Hölder sum comparison: for `1 < N * rInf`, any `E : Set ℤ`, and
`0 ≤ F ≤ 1` on `E` with `k ↦ F k ^ r k` summable on `E`,
`∑' k : E, F k ^ rInf ≤ exp(N * C) * ∑' k : E, F k ^ r k +
  exp(N * C) * ∑' k : E, (logHolderDecay N k) ^ rInf`. -/
theorem sak_lem1_cd6 {r : ℤ → ℝ} {C rInf N : ℝ} (hr : IsLogHolderInftyWith r C rInf)
    (hNr : 1 < N * rInf) (E : Set ℤ) {F : ℤ → ℝ}
    (hF0 : ∀ y ∈ E, 0 ≤ F y) (hF1 : ∀ y ∈ E, F y ≤ 1)
    (hFsum : Summable (fun k : E ↦ F k.1 ^ r k.1)) :
    ∑' k : E, F k.1 ^ rInf ≤
      Real.exp (N * C) * ∑' k : E, F k.1 ^ r k.1 +
        Real.exp (N * C) * ∑' k : E, logHolderDecay N k.1 ^ rInf := by
  have hN : 0 < N := pos_of_one_lt_mul_pos hr.pos_limit hNr
  have hRsum : Summable (fun k : E ↦ logHolderDecay N k.1 ^ rInf) :=
    (summable_logHolderDecay_rpow hr.pos_limit hNr).comp_injective Subtype.coe_injective
  have hsumL : Summable (fun k : E ↦ F k.1 ^ rInf) :=
    summable_rpow_limit_of_summable_varExp hr hNr E hF0 hF1 hFsum
  have hsum1 : Summable (fun k : E ↦ Real.exp (N * C) * F k.1 ^ r k.1) := hFsum.mul_left _
  have hsum2 : Summable (fun k : E ↦ Real.exp (N * C) * logHolderDecay N k.1 ^ rInf) :=
    hRsum.mul_left _
  calc
    ∑' k : E, F k.1 ^ rInf
      ≤ ∑' k : E,
          (Real.exp (N * C) * F k.1 ^ r k.1 + Real.exp (N * C) * logHolderDecay N k.1 ^ rInf) :=
        hsumL.tsum_le_tsum
          (fun k ↦ rpow_limit_le_of_isLogHolderInftyWith hr hN k.1 (hF0 k.1 k.2) (hF1 k.1 k.2))
          (hsum1.add hsum2)
    _ = (∑' k : E, Real.exp (N * C) * F k.1 ^ r k.1) +
          ∑' k : E, Real.exp (N * C) * logHolderDecay N k.1 ^ rInf := hsum1.tsum_add hsum2
    _ = Real.exp (N * C) * ∑' k : E, F k.1 ^ r k.1 +
          Real.exp (N * C) * ∑' k : E, logHolderDecay N k.1 ^ rInf := by
        rw [tsum_mul_left, tsum_mul_left]

/-- Separation witness showing that the first term in the log-Hölder sum comparison requires a
scaling constant: for `p m = 2 - (log(e + |m|))⁻¹` (which satisfies `p ∈ 𝒮` and
`IsLogHolderInftyWith p 1 2`) and `N = 1 > 1/2`, the unscaled inequality
`∑_E F(m)^{p(m)} ≤ ∑_E F(m)^2 + C ∑_E R(m)^2` fails for every `C : ℝ` on a singleton `E = {m}`
with `F ≡ 1/2`. -/
theorem sak_lem1_cd5_counterexample :
    let p : ℤ → ℝ := fun m ↦ 2 - (Real.log (Real.exp 1 + |(m : ℝ)|))⁻¹
    IsBoundedExponent p ∧ IsLogHolderInftyWith p 1 2 ∧
      ∀ C : ℝ, ∃ m : ℤ,
        let E : Set ℤ := {m}
        let F : ℤ → ℝ := fun _ ↦ 1 / 2
        (∀ y ∈ E, 0 ≤ F y ∧ F y ≤ 1) ∧
          ∑' k : E, F k.1 ^ p k.1 >
            ∑' k : E, F k.1 ^ (2 : ℝ) + C * ∑' k : E, logHolderDecay 1 k.1 ^ (2 : ℝ) := by
  intro p
  have hp_bdd : IsBoundedExponent p := by
    refine ⟨fun m ↦ ?_, ⟨2, fun _ ⟨m, hm⟩ ↦ ?_⟩⟩
    · have hlog : 1 ≤ Real.log (Real.exp 1 + |(m : ℝ)|) := one_le_log_exp_add_abs m
      have hinv : (Real.log (Real.exp 1 + |(m : ℝ)|))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog
      dsimp only [p]
      linarith
    · rw [← hm]
      have hinv : 0 ≤ (Real.log (Real.exp 1 + |(m : ℝ)|))⁻¹ :=
        inv_nonneg.mpr (log_exp_add_abs_pos m).le
      dsimp only [p]
      linarith
  have hp_lh : IsLogHolderInftyWith p 1 2 := by
    refine ⟨zero_lt_one, zero_lt_two, fun m ↦ ?_⟩
    dsimp only [p]
    rw [show 2 - (Real.log (Real.exp 1 + |(m : ℝ)|))⁻¹ - 2 =
        -(Real.log (Real.exp 1 + |(m : ℝ)|))⁻¹ by ring,
      abs_neg, abs_of_pos (inv_pos.mpr (log_exp_add_abs_pos m)), one_div]
  refine ⟨hp_bdd, hp_lh, fun C ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set n : ℕ := Nat.ceil (4 * max C 0 / Real.log 2) + 1
  refine ⟨(n : ℤ), fun _ _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  dsimp only
  rw [tsum_singleton (n : ℤ) (fun k ↦ (1 / 2 : ℝ) ^ p k),
    tsum_singleton (n : ℤ) (fun _ ↦ (1 / 2 : ℝ) ^ (2 : ℝ)),
    tsum_singleton (n : ℤ) (fun k ↦ logHolderDecay 1 k ^ (2 : ℝ))]
  dsimp only [p]
  set x : ℝ := Real.exp 1 + |((n : ℤ) : ℝ)|
  have hx_pos : 0 < x := by positivity
  have hlogx_pos : 0 < Real.log x := log_exp_add_abs_pos (n : ℤ)
  have hlogx_lt : Real.log x < x := by
    have h := Real.log_le_sub_one_of_pos hx_pos
    linarith
  have hhalf_sq : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by norm_num
  have hhalf_lhs :
      (1 / 2 : ℝ) ^ (2 - (Real.log x)⁻¹) = (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.log x)⁻¹ := by
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    rw [sub_eq_add_neg, Real.rpow_add hhalf_pos, hhalf_sq, Real.rpow_neg hhalf_pos.le,
      ← Real.inv_rpow hhalf_pos.le, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  have h2pow : 1 + (Real.log x)⁻¹ * Real.log 2 ≤ (2 : ℝ) ^ (Real.log x)⁻¹ := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
    simpa [add_comm] using Real.add_one_le_exp ((Real.log x)⁻¹ * Real.log 2)
  have hlhs_ge :
      (1 / 4 : ℝ) + (Real.log 2 / 4) / Real.log x ≤ (1 / 2 : ℝ) ^ (2 - (Real.log x)⁻¹) := by
    rw [hhalf_lhs]
    have hmul : (1 / 4 : ℝ) * (1 + (Real.log x)⁻¹ * Real.log 2) ≤
        (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.log x)⁻¹ :=
      mul_le_mul_of_nonneg_left h2pow (by norm_num)
    refine le_trans ?_ hmul
    rw [inv_eq_one_div]
    linarith [show (1 / 4 : ℝ) * (1 + 1 / Real.log x * Real.log 2) =
      1 / 4 + Real.log 2 / 4 / Real.log x by ring]
  have hdec : logHolderDecay 1 (n : ℤ) ^ (2 : ℝ) = x⁻¹ * x⁻¹ := by
    rw [logHolderDecay_rpow, show (-1 : ℝ) * 2 = -2 by norm_num, Real.rpow_neg hx_pos.le,
      Real.rpow_two, sq, mul_inv]
  have hdiv_gt : C / (x * x) < (Real.log 2 / 4) / x := by
    have hceil : 4 * max C 0 / Real.log 2 ≤ (Nat.ceil (4 * max C 0 / Real.log 2) : ℝ) :=
      Nat.le_ceil _
    have hsucc : (Nat.ceil (4 * max C 0 / Real.log 2) : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil (4 * max C 0 / Real.log 2))
    have hn_gt : 4 * max C 0 / Real.log 2 < (n : ℝ) := hceil.trans_lt hsucc
    have hx_gt : (n : ℝ) < x := by
      have : |((n : ℤ) : ℝ)| = (n : ℝ) := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
      dsimp only [x]
      linarith [Real.exp_pos 1]
    have h4C : 4 * max C 0 / Real.log 2 < x := hn_gt.trans hx_gt
    have hCx : C < (Real.log 2 / 4) * x := by
      have hmax : max C 0 < (Real.log 2 / 4) * x := by
        have : 4 * max C 0 < x * Real.log 2 := (div_lt_iff₀ hlog2).mp h4C
        linarith
      exact (le_max_left C 0).trans_lt hmax
    rw [div_lt_div_iff₀ (mul_pos hx_pos hx_pos) hx_pos]
    nlinarith
  have hlog_inv : (Real.log 2 / 4) / x < (Real.log 2 / 4) / Real.log x :=
    div_lt_div_of_pos_left (by positivity) hlogx_pos hlogx_lt
  rw [hhalf_sq, hdec, gt_iff_lt]
  have hrhs_eq : 1 / 4 + C * (x⁻¹ * x⁻¹) = 1 / 4 + C / (x * x) := by
    field_simp
  rw [hrhs_eq]
  linarith

end Papers.arxiv_2204_04331
