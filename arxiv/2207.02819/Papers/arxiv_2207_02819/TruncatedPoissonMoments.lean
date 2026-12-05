module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ilmun Kim,
"Comments on \"Testing Conditional Independence of Discrete Distributions\"",
arXiv:2207.02819 (v1), https://arxiv.org/abs/2207.02819.
Original paper copyright (c) 2022 Ilmun Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Poisson.Basic

import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Truncated Poisson Observables, Moment Bounds, and Variance Symmetrization

This module develops the truncated Poisson observables, moment bounds, counterexample to uniform
linear variance-to-mean domination, and independent-copy variance symmetrization needed to analyze
Poissonized conditional-independence test statistics, all inside `Papers.arxiv_2207_02819`:

- `poissonTruncId`: the indicator-truncated linear observable
  $x \mapsto x \mathbf{1}_{x \ge 4}$ on $\mathbb{N}$, together with its measurability, `MemLp` and
  integrability properties under `poissonMeasure r`, and the linear variance-to-expectation bound
  `Var[poissonTruncId; Po(r)] ≤ 7 * ∫ x, poissonTruncId x ∂Po(r)`.
- `poissonTruncWeight`: the nonlinearly capped truncated Poisson observable
  $X_{a,b}(x) = x \sqrt{\min(x, a) \min(x, b)} \, \mathbf{1}_{x \ge 4}$, together with its
  symmetry, measurability, scaling laws for $a, b \le 4$ and $0 \le a \le 2$, `MemLp` and
  integrability properties under `poissonMeasure r`, and `HasLaw` transfer lemmas.
- Refutation of a parameter-free linear variance bound
  (`not_exists_const_variance_poissonTruncWeight_le_expectation` and
  `not_exists_const_variance_poissonTruncWeight_hasLaw_le`): no absolute constant
  $C > 0$ satisfies $\mathrm{Var}[X_{a,b}] \le C \, \mathbb{E}[X_{a,b}]$ uniformly over all
  Poisson rates $r \ge 0$ and truncation thresholds $a, b \ge 0$.
- Uniform expectation lower bound (`expectation_poissonTruncWeight_ge`): for all
  $r \ge 0$ and $a, b \ge 2$, $\mathbb{E}[X_{a,b}]$ dominates
  $\min(r \sqrt{\min(r, a)\min(r, b)}, r^4)$ up to an explicit positive constant.
- Independent-copy variance symmetrization (`poissonVarTermI`,
  `poissonVarTermII`, `poissonVarTermIII`,
  `two_mul_variance_poissonTruncWeight_eq_add_terms`), exact fourth raw moment
  `∫ x, (x : ℝ) ^ 4 ∂Po(r) = r ^ 4 + 6 * r ^ 3 + 7 * r ^ 2 + r`, and explicit upper bounds on the
  boundary cross terms $(\mathrm{II})$ and $(\mathrm{III})$ for $a, b \ge 2$.

## Main declarations

- `poissonTruncId`, `poissonTruncId_def`, `poissonTruncId_of_lt`, `poissonTruncId_of_ge`,
  `poissonTruncId_nonneg`, `measurable_poissonTruncId`, `memLp_poissonTruncId_poissonMeasure`,
  `integrable_poissonTruncId_poissonMeasure`, `integrable_sq_poissonTruncId_poissonMeasure`.
- `poissonTruncWeight`, `poissonTruncWeight_def`, `poissonTruncWeight_of_lt`,
  `poissonTruncWeight_of_ge`, `poissonTruncWeight_nonneg`, `poissonTruncWeight_comm`,
  `measurable_poissonTruncWeight`, `poissonTruncWeight_eq_sqrt_mul_poissonTruncId`,
  `sqrt_two_mul_poissonTruncWeight_eq`, `poissonTruncWeight_eq_div_sqrt_two_mul`,
  `poissonTruncId_le_poissonTruncWeight`, `memLp_poissonTruncWeight_poissonMeasure`,
  `integrable_poissonTruncWeight_poissonMeasure`, `integrable_sq_poissonTruncWeight_poissonMeasure`.
- `not_exists_const_variance_poissonTruncWeight_le_expectation`,
  `not_exists_const_variance_poissonTruncWeight_hasLaw_le`.
- `variance_poissonTruncId_poissonMeasure_le`, `variance_poissonTruncId_of_hasLaw_le`,
  `exists_const_variance_poissonTruncId_le`, `exists_const_variance_poissonTruncId_hasLaw_le`.
- `expectation_poissonTruncWeight_ge`, `expectation_poissonTruncWeight_natCast_ge`,
  `expectation_poissonTruncWeight_of_hasLaw_ge`, `exists_const_expectation_poissonTruncWeight_ge`.
- `two_mul_variance_eq_integral_prod_sub_sq`, `poissonVarTermI`, `poissonVarTermII`,
  `poissonVarTermIII`, `two_mul_variance_poissonTruncWeight_eq_add_terms`,
  `integral_prod_Ici_four_sub_sq_le_two_mul_variance_poissonTruncId`,
  `poissonVarTermI_le_of_pointwise`, `integral_pow_four_poissonMeasure`,
  `poissonVarTermII_le_of_one_le`, `poissonVarTermII_le_of_lt_one`,
  `poissonVarTermII_le`, `poissonVarTermIII_le`.

## Source correspondence

Formalizes the definitions, counterexample, auxiliary moment claims, variance symmetrization, and
cross-term analysis of `arXiv:2207.02819v1`:

- Section 1, refutation of Claim 2.2 of Canonne, Diakonikolas, Kane, and
  Stewart (2018): `not_exists_const_variance_poissonTruncWeight_le_expectation`,
  `not_exists_const_variance_poissonTruncWeight_hasLaw_le`.
- Section 3, observable notation $X_{a,b}$ and $X \mathbf{1}(X \ge 4)$:
  `poissonTruncWeight`, `poissonTruncId`.
- Section 3, Claim 2.1 of Canonne et al. (2018):
  `variance_poissonTruncId_poissonMeasure_le`, `variance_poissonTruncId_of_hasLaw_le`,
  `exists_const_variance_poissonTruncId_le`, `exists_const_variance_poissonTruncId_hasLaw_le`.
- Section 3, Claim 2.3 of Canonne et al. (2018):
  `expectation_poissonTruncWeight_ge`, `expectation_poissonTruncWeight_natCast_ge`,
  `expectation_poissonTruncWeight_of_hasLaw_ge`, `exists_const_expectation_poissonTruncWeight_ge`.
- Section 3.1, variance decomposition
  $2\mathrm{Var}[X_{a,b}] = (\mathrm{I}) + (\mathrm{II}) + (\mathrm{III})$, Poisson fourth moment,
  and bounds on $(\mathrm{II})$ and $(\mathrm{III})$:
  `two_mul_variance_eq_integral_prod_sub_sq`, `poissonVarTermI`, `poissonVarTermII`,
  `poissonVarTermIII`, `two_mul_variance_poissonTruncWeight_eq_add_terms`,
  `integral_prod_Ici_four_sub_sq_le_two_mul_variance_poissonTruncId`,
  `poissonVarTermI_le_of_pointwise`, `integral_pow_four_poissonMeasure`,
  `poissonVarTermII_le_of_one_le`, `poissonVarTermII_le_of_lt_one`,
  `poissonVarTermII_le`, `poissonVarTermIII_le`.
- Section 3.2, scaling identities for $0 \le a \le 2$ and $0 \le a, b \le 4$:
  `sqrt_two_mul_poissonTruncWeight_eq`, `poissonTruncWeight_eq_div_sqrt_two_mul`,
  `integral_poissonTruncWeight_of_le_two`, `variance_poissonTruncWeight_of_le_two`,
  `poissonTruncWeight_eq_sqrt_mul_poissonTruncId`, `integral_poissonTruncWeight_of_le_four`,
  `variance_poissonTruncWeight_of_le_four`.

## Formalization notes

- Claim 2.3 is recalled in Section 3 for integer parameters $a, b \ge 2$
  and subsequently applied in Section 3.1 to real parameters $a, b \ge 2$; here
  `expectation_poissonTruncWeight_ge` is proved directly for all real $a, b \ge 2$
  (and specialized to $a, b : \mathbb{N}$ in `expectation_poissonTruncWeight_natCast_ge`),
  including $\lambda = 0$.
-/

public section

namespace Papers.arxiv_2207_02819

open MeasureTheory ProbabilityTheory Real
open scoped NNReal Nat

noncomputable section

/-! ### Truncated Poisson observables and scaling laws -/

/-- The indicator-truncated count observable $x \mapsto x \mathbf{1}_{x \ge 4}$ on $\mathbb{N}$. -/
def poissonTruncId (x : ℕ) : ℝ :=
  if 4 ≤ x then (x : ℝ) else 0

/-- Definitional unfolding of `poissonTruncId`. -/
theorem poissonTruncId_def (x : ℕ) :
    poissonTruncId x = if 4 ≤ x then (x : ℝ) else 0 := by
  rfl

@[simp, grind =]
theorem poissonTruncId_of_lt {x : ℕ} (hx : x < 4) : poissonTruncId x = 0 := by
  simp [poissonTruncId_def, not_le.mpr hx]

@[simp, grind =]
theorem poissonTruncId_of_ge {x : ℕ} (hx : 4 ≤ x) : poissonTruncId x = (x : ℝ) := by
  simp [poissonTruncId_def, hx]

/-- The truncated count observable `poissonTruncId` is pointwise nonnegative. -/
theorem poissonTruncId_nonneg (x : ℕ) : 0 ≤ poissonTruncId x := by
  rw [poissonTruncId_def]; split_ifs <;> positivity

/-- The truncated count observable `poissonTruncId x` never exceeds `(x : ℝ)`. -/
theorem poissonTruncId_le_natCast (x : ℕ) : poissonTruncId x ≤ (x : ℝ) := by
  rw [poissonTruncId_def]; split_ifs <;> [exact le_rfl; positivity]

/-- Measurability of `poissonTruncId` on the discrete measurable space `ℕ`. -/
@[fun_prop]
theorem measurable_poissonTruncId : Measurable poissonTruncId := .of_discrete

/-- The nonlinearly capped truncated count observable
$x \mapsto x \sqrt{\min(x, a) \min(x, b)} \, \mathbf{1}_{x \ge 4}$ on $\mathbb{N}$. -/
def poissonTruncWeight (a b : ℝ) (x : ℕ) : ℝ :=
  if 4 ≤ x then (x : ℝ) * √(min (x : ℝ) a * min (x : ℝ) b) else 0

/-- Definitional unfolding of `poissonTruncWeight`. -/
theorem poissonTruncWeight_def (a b : ℝ) (x : ℕ) :
    poissonTruncWeight a b x =
      if 4 ≤ x then (x : ℝ) * √(min (x : ℝ) a * min (x : ℝ) b) else 0 := by
  rfl

@[simp, grind =]
theorem poissonTruncWeight_of_lt {a b : ℝ} {x : ℕ} (hx : x < 4) :
    poissonTruncWeight a b x = 0 := by
  simp [poissonTruncWeight_def, not_le.mpr hx]

@[simp, grind =]
theorem poissonTruncWeight_of_ge {a b : ℝ} {x : ℕ} (hx : 4 ≤ x) :
    poissonTruncWeight a b x = (x : ℝ) * √(min (x : ℝ) a * min (x : ℝ) b) := by
  simp [poissonTruncWeight_def, hx]

/-- The observable `poissonTruncWeight a b` is pointwise nonnegative. -/
theorem poissonTruncWeight_nonneg (a b : ℝ) (x : ℕ) : 0 ≤ poissonTruncWeight a b x := by
  rw [poissonTruncWeight_def]; split_ifs <;> positivity

/-- Symmetry of `poissonTruncWeight a b` in the cap parameters `a` and `b`. -/
theorem poissonTruncWeight_comm (a b : ℝ) (x : ℕ) :
    poissonTruncWeight a b x = poissonTruncWeight b a x := by
  rw [poissonTruncWeight_def, poissonTruncWeight_def]
  split_ifs <;> [rw [mul_comm (min (x : ℝ) a) (min (x : ℝ) b)]; rfl]

/-- Measurability of `poissonTruncWeight a b` on `ℕ`. -/
@[fun_prop]
theorem measurable_poissonTruncWeight (a b : ℝ) : Measurable (poissonTruncWeight a b) :=
  .of_discrete

/-- When `a ≤ 4` and `b ≤ 4`, the capped weight `poissonTruncWeight a b` factors as
`√(a * b) * poissonTruncId`. -/
theorem poissonTruncWeight_eq_sqrt_mul_poissonTruncId {a b : ℝ} (ha : a ≤ 4) (hb : b ≤ 4)
    (x : ℕ) :
    poissonTruncWeight a b x = √(a * b) * poissonTruncId x := by
  by_cases hx : 4 ≤ x
  · rw [poissonTruncWeight_of_ge hx, poissonTruncId_of_ge hx,
      min_eq_right (ha.trans (by exact_mod_cast hx)),
      min_eq_right (hb.trans (by exact_mod_cast hx)), mul_comm]
  · rw [poissonTruncWeight_of_lt (not_le.mp hx), poissonTruncId_of_lt (not_le.mp hx), mul_zero]

/-- When `0 ≤ a ≤ 2` and `0 ≤ b`, scaling `poissonTruncWeight a b` by `√2` matches scaling
`poissonTruncWeight 2 b` by `√a`. -/
theorem sqrt_two_mul_poissonTruncWeight_eq {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 2) (hb₀ : 0 ≤ b)
    (x : ℕ) :
    √2 * poissonTruncWeight a b x = √a * poissonTruncWeight 2 b x := by
  by_cases hx : 4 ≤ x
  · have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_trans (by decide : 2 ≤ 4) hx
    have hminb : 0 ≤ min (x : ℝ) b := le_min (Nat.cast_nonneg x) hb₀
    refine (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (poissonTruncWeight_nonneg a b x))
      (mul_nonneg (Real.sqrt_nonneg _) (poissonTruncWeight_nonneg 2 b x))).mp ?_
    rw [poissonTruncWeight_of_ge hx, poissonTruncWeight_of_ge hx, min_eq_right (ha.trans hx2),
      min_eq_right hx2, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt ha₀, Real.sq_sqrt (mul_nonneg ha₀ hminb),
      Real.sq_sqrt (mul_nonneg zero_le_two hminb)]
    ring
  · rw [poissonTruncWeight_of_lt (not_le.mp hx), poissonTruncWeight_of_lt (not_le.mp hx),
      mul_zero, mul_zero]

/-- Explicit rescaling of `poissonTruncWeight a b` to `poissonTruncWeight 2 b` for `0 ≤ a ≤ 2` and
`0 ≤ b`. -/
theorem poissonTruncWeight_eq_div_sqrt_two_mul {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 2) (hb₀ : 0 ≤ b)
    (x : ℕ) :
    poissonTruncWeight a b x = (√a / √2) * poissonTruncWeight 2 b x := by
  have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
  rw [← mul_div_cancel_left₀ (poissonTruncWeight a b x) hsqrt2,
    sqrt_two_mul_poissonTruncWeight_eq ha₀ ha hb₀ x, mul_div_right_comm]

/-- When `1 ≤ a` and `1 ≤ b`, `poissonTruncId` is pointwise dominated by
`poissonTruncWeight a b`. -/
theorem poissonTruncId_le_poissonTruncWeight {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℕ) :
    poissonTruncId x ≤ poissonTruncWeight a b x := by
  by_cases hx : 4 ≤ x
  · rw [poissonTruncId_of_ge hx, poissonTruncWeight_of_ge hx]
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 4) hx
    have hprod : (1 : ℝ) ≤ min (x : ℝ) a * min (x : ℝ) b := by
      nlinarith [le_min hx1 ha, le_min hx1 hb]
    have hsqrt : (1 : ℝ) ≤ √(min (x : ℝ) a * min (x : ℝ) b) := by
      simpa using Real.sqrt_le_sqrt hprod
    nlinarith [Nat.cast_nonneg (α := ℝ) x]
  · rw [poissonTruncId_of_lt (not_le.mp hx), poissonTruncWeight_of_lt (not_le.mp hx)]

/-! ### `MemLp`, integrability, and `HasLaw` transfer under Poisson laws -/

private lemma memLp_natCast_poissonMeasure (r : ℝ≥0) (p : ℝ≥0) :
    MemLp (fun x : ℕ ↦ (x : ℝ)) p Po(r) := by
  by_cases hp : p = 0
  · subst hp
    exact memLp_zero_iff_aestronglyMeasurable.mpr Measurable.of_discrete.aestronglyMeasurable
  · rw [← integrable_norm_rpow_iff Measurable.of_discrete.aestronglyMeasurable
      (ENNReal.coe_ne_zero.mpr hp) ENNReal.coe_ne_top]
    simpa [ENNReal.coe_toReal, Real.norm_of_nonneg (Nat.cast_nonneg _)] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r p.coe_nonneg

private lemma memLp_natCast_sq_poissonMeasure (r : ℝ≥0) (p : ℝ≥0) :
    MemLp (fun x : ℕ ↦ (x : ℝ) ^ 2) p Po(r) := by
  by_cases hp : p = 0
  · subst hp
    exact memLp_zero_iff_aestronglyMeasurable.mpr Measurable.of_discrete.aestronglyMeasurable
  · rw [← integrable_norm_rpow_iff Measurable.of_discrete.aestronglyMeasurable
      (ENNReal.coe_ne_zero.mpr hp) ENNReal.coe_ne_top]
    refine (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r
      (mul_nonneg zero_le_two p.coe_nonneg)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.coe_toReal, Real.norm_of_nonneg (sq_nonneg _),
      ← Real.rpow_natCast (x : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg x)]
    simp

private lemma poissonTruncWeight_le_sq_add_linear (a b : ℝ) (x : ℕ) :
    poissonTruncWeight a b x ≤ (x : ℝ) ^ 2 + √(a * b) * (x : ℝ) := by
  by_cases hx : 4 ≤ x
  · rw [poissonTruncWeight_of_ge hx]
    have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    by_cases hma : 0 ≤ min (x : ℝ) a
    · by_cases hmb : 0 ≤ min (x : ℝ) b
      · have hprod : min (x : ℝ) a * min (x : ℝ) b ≤ (x : ℝ) ^ 2 := by
          nlinarith [min_le_left (x : ℝ) a, min_le_left (x : ℝ) b]
        have hsqrt : √(min (x : ℝ) a * min (x : ℝ) b) ≤ (x : ℝ) :=
          (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq hx0)
        nlinarith [mul_nonneg (Real.sqrt_nonneg (a * b)) hx0]
      · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hma (le_of_not_ge hmb)),
          mul_zero]
        positivity
    · by_cases hmb : 0 ≤ min (x : ℝ) b
      · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hma) hmb),
          mul_zero]
        positivity
      · have ha' : a ≤ (x : ℝ) := by
          by_contra hc; exact hma (le_min hx0 (hx0.trans (le_of_not_ge hc)))
        have hb' : b ≤ (x : ℝ) := by
          by_contra hc; exact hmb (le_min hx0 (hx0.trans (le_of_not_ge hc)))
        rw [min_eq_right ha', min_eq_right hb', mul_comm]
        linarith [sq_nonneg (x : ℝ)]
  · rw [poissonTruncWeight_of_lt (not_le.mp hx)]; positivity

/-- For every rate `r : ℝ≥0` and exponent `p : ℝ≥0`, `poissonTruncId` belongs to `L^p(Po(r))`. -/
theorem memLp_poissonTruncId_poissonMeasure (r : ℝ≥0) (p : ℝ≥0) :
    MemLp poissonTruncId p Po(r) := by
  refine (memLp_natCast_poissonMeasure r p).mono' Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (poissonTruncId_nonneg x)]
  exact poissonTruncId_le_natCast x

/-- Integrability of `poissonTruncId` under `poissonMeasure r`. -/
theorem integrable_poissonTruncId_poissonMeasure (r : ℝ≥0) :
    Integrable poissonTruncId Po(r) :=
  (memLp_poissonTruncId_poissonMeasure r 1).integrable le_rfl

/-- Square-integrability of `poissonTruncId` under `poissonMeasure r`. -/
theorem integrable_sq_poissonTruncId_poissonMeasure (r : ℝ≥0) :
    Integrable (fun x ↦ poissonTruncId x ^ 2) Po(r) :=
  (memLp_poissonTruncId_poissonMeasure r 2).integrable_sq

/-- For every rate `r : ℝ≥0`, parameters `a, b : ℝ`, and exponent `p : ℝ≥0`,
`poissonTruncWeight a b` belongs to `L^p(Po(r))`. -/
theorem memLp_poissonTruncWeight_poissonMeasure (r : ℝ≥0) (a b : ℝ) (p : ℝ≥0) :
    MemLp (poissonTruncWeight a b) p Po(r) := by
  have hdom : MemLp (fun x : ℕ ↦ (x : ℝ) ^ 2 + √(a * b) * (x : ℝ)) p Po(r) :=
    (memLp_natCast_sq_poissonMeasure r p).add
      ((memLp_natCast_poissonMeasure r p).const_mul √(a * b))
  refine hdom.mono' Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (poissonTruncWeight_nonneg a b x)]
  exact poissonTruncWeight_le_sq_add_linear a b x

/-- Integrability of `poissonTruncWeight a b` under `poissonMeasure r`. -/
theorem integrable_poissonTruncWeight_poissonMeasure (r : ℝ≥0) (a b : ℝ) :
    Integrable (poissonTruncWeight a b) Po(r) :=
  (memLp_poissonTruncWeight_poissonMeasure r a b 1).integrable le_rfl

/-- Square-integrability of `poissonTruncWeight a b` under `poissonMeasure r`. -/
theorem integrable_sq_poissonTruncWeight_poissonMeasure (r : ℝ≥0) (a b : ℝ) :
    Integrable (fun x ↦ poissonTruncWeight a b x ^ 2) Po(r) :=
  (memLp_poissonTruncWeight_poissonMeasure r a b 2).integrable_sq

section HasLawTransfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0}

/-- If `X` has law `poissonMeasure r` under `P`, then `ω ↦ poissonTruncId (X ω)` belongs to
`L^p(P)` for every `p : ℝ≥0`. -/
theorem memLp_poissonTruncId_of_hasLaw (hX : HasLaw X Po(r) P) (p : ℝ≥0) :
    MemLp (fun ω ↦ poissonTruncId (X ω)) p P :=
  hX.memLp_fun_comp (memLp_poissonTruncId_poissonMeasure r p)

/-- If `X` has law `poissonMeasure r` under `P`, then `ω ↦ poissonTruncId (X ω)` is integrable
under `P`. -/
theorem integrable_poissonTruncId_of_hasLaw (hX : HasLaw X Po(r) P) :
    Integrable (fun ω ↦ poissonTruncId (X ω)) P :=
  hX.integrable_fun_comp (integrable_poissonTruncId_poissonMeasure r)

/-- If `X` has law `poissonMeasure r` under `P`, then `ω ↦ poissonTruncWeight a b (X ω)` belongs
to `L^p(P)` for every `p : ℝ≥0`. -/
theorem memLp_poissonTruncWeight_of_hasLaw (hX : HasLaw X Po(r) P) (a b : ℝ) (p : ℝ≥0) :
    MemLp (fun ω ↦ poissonTruncWeight a b (X ω)) p P :=
  hX.memLp_fun_comp (memLp_poissonTruncWeight_poissonMeasure r a b p)

/-- If `X` has law `poissonMeasure r` under `P`, then `ω ↦ poissonTruncWeight a b (X ω)` is
integrable under `P`. -/
theorem integrable_poissonTruncWeight_of_hasLaw (hX : HasLaw X Po(r) P) (a b : ℝ) :
    Integrable (fun ω ↦ poissonTruncWeight a b (X ω)) P :=
  hX.integrable_fun_comp (integrable_poissonTruncWeight_poissonMeasure r a b)

/-- Law-invariance of the expectation of `poissonTruncId` for a Poisson random variable. -/
theorem integral_poissonTruncId_of_hasLaw (hX : HasLaw X Po(r) P) :
    ∫ ω, poissonTruncId (X ω) ∂P = ∫ x, poissonTruncId x ∂Po(r) :=
  hX.integral_comp measurable_poissonTruncId.aestronglyMeasurable

/-- Law-invariance of the variance of `poissonTruncId` for a Poisson random variable. -/
theorem variance_poissonTruncId_of_hasLaw (hX : HasLaw X Po(r) P) :
    Var[fun ω ↦ poissonTruncId (X ω); P] = Var[poissonTruncId; Po(r)] := by
  rw [← hX.map_eq, ← Function.comp_def,
    variance_map measurable_poissonTruncId.aemeasurable hX.aemeasurable]

/-- Law-invariance of the expectation of `poissonTruncWeight a b` for a Poisson random variable. -/
theorem integral_poissonTruncWeight_of_hasLaw (hX : HasLaw X Po(r) P) (a b : ℝ) :
    ∫ ω, poissonTruncWeight a b (X ω) ∂P = ∫ x, poissonTruncWeight a b x ∂Po(r) :=
  hX.integral_comp (measurable_poissonTruncWeight a b).aestronglyMeasurable

/-- Law-invariance of the variance of `poissonTruncWeight a b` for a Poisson random variable. -/
theorem variance_poissonTruncWeight_of_hasLaw (hX : HasLaw X Po(r) P) (a b : ℝ) :
    Var[fun ω ↦ poissonTruncWeight a b (X ω); P] = Var[poissonTruncWeight a b; Po(r)] := by
  rw [← hX.map_eq, ← Function.comp_def,
    variance_map (measurable_poissonTruncWeight a b).aemeasurable hX.aemeasurable]

end HasLawTransfer

/-- Expectation factoring for `poissonTruncWeight a b` when `a ≤ 4` and `b ≤ 4`. -/
theorem integral_poissonTruncWeight_of_le_four (r : ℝ≥0) {a b : ℝ} (ha : a ≤ 4) (hb : b ≤ 4) :
    ∫ x, poissonTruncWeight a b x ∂Po(r) = √(a * b) * ∫ x, poissonTruncId x ∂Po(r) := by
  simp_rw [poissonTruncWeight_eq_sqrt_mul_poissonTruncId ha hb, integral_const_mul]

/-- Variance factoring for `poissonTruncWeight a b` when `0 ≤ a ≤ 4` and `0 ≤ b ≤ 4`. -/
theorem variance_poissonTruncWeight_of_le_four (r : ℝ≥0) {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 4)
    (hb₀ : 0 ≤ b) (hb : b ≤ 4) :
    Var[poissonTruncWeight a b; Po(r)] = a * b * Var[poissonTruncId; Po(r)] := by
  have hfun : poissonTruncWeight a b = fun x ↦ √(a * b) * poissonTruncId x :=
    funext (poissonTruncWeight_eq_sqrt_mul_poissonTruncId ha hb)
  rw [hfun, variance_const_mul, Real.sq_sqrt (mul_nonneg ha₀ hb₀)]

/-- Expectation rescaling from `poissonTruncWeight a b` to `poissonTruncWeight 2 b` when
`0 ≤ a ≤ 2` and `0 ≤ b`. -/
theorem integral_poissonTruncWeight_of_le_two (r : ℝ≥0) {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 2)
    (hb₀ : 0 ≤ b) :
    ∫ x, poissonTruncWeight a b x ∂Po(r) =
      (√a / √2) * ∫ x, poissonTruncWeight 2 b x ∂Po(r) := by
  simp_rw [poissonTruncWeight_eq_div_sqrt_two_mul ha₀ ha hb₀, integral_const_mul]

/-- Variance rescaling from `poissonTruncWeight a b` to `poissonTruncWeight 2 b` when
`0 ≤ a ≤ 2` and `0 ≤ b`. -/
theorem variance_poissonTruncWeight_of_le_two (r : ℝ≥0) {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 2)
    (hb₀ : 0 ≤ b) :
    Var[poissonTruncWeight a b; Po(r)] = (a / 2) * Var[poissonTruncWeight 2 b; Po(r)] := by
  have hfun : poissonTruncWeight a b = fun x ↦ (√a / √2) * poissonTruncWeight 2 b x :=
    funext (poissonTruncWeight_eq_div_sqrt_two_mul ha₀ ha hb₀)
  rw [hfun, variance_const_mul, div_pow, Real.sq_sqrt ha₀, Real.sq_sqrt zero_le_two]

/-- When `1 ≤ a` and `1 ≤ b`, the expectation of `poissonTruncId` under `Po(r)` is at most that
of `poissonTruncWeight a b`. -/
theorem integral_poissonTruncId_le_integral_poissonTruncWeight (r : ℝ≥0) {a b : ℝ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    ∫ x, poissonTruncId x ∂Po(r) ≤ ∫ x, poissonTruncWeight a b x ∂Po(r) :=
  integral_mono (integrable_poissonTruncId_poissonMeasure r)
    (integrable_poissonTruncWeight_poissonMeasure r a b)
    (poissonTruncId_le_poissonTruncWeight ha hb)

/-! ### Counterexample to uniform linear variance domination -/

private lemma integral_natCast_sq_poissonMeasure (r : ℝ≥0) :
    ∫ x : ℕ, (x : ℝ) ^ 2 ∂Po(r) = (r : ℝ) ^ 2 + (r : ℝ) := by
  have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure r
  rwa [integral_map Measurable.of_discrete.aemeasurable
    (continuous_pow 2).aestronglyMeasurable] at h

/-- No positive constant `C` bounds `Var[poissonTruncWeight a b; Po(r)]` by
`C * ∫ x, poissonTruncWeight a b x ∂Po(r)` uniformly over all rates `r : ℝ≥0` and nonnegative
caps `a, b ≥ 0`. -/
theorem not_exists_const_variance_poissonTruncWeight_le_expectation :
    ¬ ∃ C > (0 : ℝ), ∀ (r : ℝ≥0) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      Var[poissonTruncWeight a b; Po(r)] ≤ C * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  rintro ⟨C, hC, hbound⟩
  let k : ℕ := max 4 (Nat.floor (2 * C) + 1)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hCk : 2 * C < (k : ℝ) := by
    have hlt : 2 * C < (Nat.floor (2 * C) : ℝ) + 1 := Nat.lt_floor_add_one (2 * C)
    have hle : ((Nat.floor (2 * C) + 1 : ℕ) : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at hle
    exact hlt.trans_le hle
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  let r : ℝ≥0 := 2 * (k : ℝ≥0) ^ 2
  have hr : (r : ℝ) = 2 * (k : ℝ) ^ 2 := by push_cast [r]; ring
  have hf_le (x : ℕ) : poissonTruncWeight (k : ℝ) (k : ℝ) x ≤ (k : ℝ) * (x : ℝ) := by
    by_cases hx : 4 ≤ x
    · rw [poissonTruncWeight_of_ge hx, Real.sqrt_mul_self (le_min (Nat.cast_nonneg x) hk0)]
      nlinarith [min_le_right (x : ℝ) (k : ℝ), Nat.cast_nonneg (α := ℝ) x]
    · rw [poissonTruncWeight_of_lt (not_le.mp hx)]; positivity
  have hf_sq_ge (x : ℕ) :
      (k : ℝ) ^ 2 * (x : ℝ) ^ 2 ≤
        poissonTruncWeight (k : ℝ) (k : ℝ) x ^ 2 + (k : ℝ) ^ 4 := by
    by_cases hxk : k ≤ x
    · rw [poissonTruncWeight_of_ge (hk4.trans hxk), min_eq_right (Nat.cast_le.mpr hxk),
        Real.sqrt_mul_self hk0]
      nlinarith [pow_nonneg hk0 4]
    · have hsq : (x : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg x) (Nat.cast_le.mpr (le_of_not_ge hxk)) 2
      nlinarith [sq_nonneg (poissonTruncWeight (k : ℝ) (k : ℝ) x)]
  have hmean_nonneg : 0 ≤ ∫ x, poissonTruncWeight (k : ℝ) (k : ℝ) x ∂Po(r) :=
    integral_nonneg (poissonTruncWeight_nonneg (k : ℝ) (k : ℝ))
  have hmean_le : ∫ x, poissonTruncWeight (k : ℝ) (k : ℝ) x ∂Po(r) ≤ (k : ℝ) * (r : ℝ) := by
    refine (integral_mono (integrable_poissonTruncWeight_poissonMeasure r k k)
      (((memLp_natCast_poissonMeasure r 1).integrable le_rfl).const_mul (k : ℝ)) hf_le).trans_eq ?_
    rw [integral_const_mul, TauCeti.Probability.integral_natCast_poissonMeasure]
  have hmean_sq_le :
      (∫ x, poissonTruncWeight (k : ℝ) (k : ℝ) x ∂Po(r)) ^ 2 ≤ (k : ℝ) ^ 2 * (r : ℝ) ^ 2 := by
    exact (pow_le_pow_left₀ hmean_nonneg hmean_le 2).trans_eq (by ring)
  have hmom2_ge :
      (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 + (r : ℝ)) ≤
        (∫ x, poissonTruncWeight (k : ℝ) (k : ℝ) x ^ 2 ∂Po(r)) + (k : ℝ) ^ 4 := by
    have hintL : Integrable (fun x : ℕ ↦ (k : ℝ) ^ 2 * (x : ℝ) ^ 2) Po(r) :=
      ((memLp_natCast_sq_poissonMeasure r 1).integrable le_rfl).const_mul ((k : ℝ) ^ 2)
    have hintR : Integrable
        (fun x : ℕ ↦ poissonTruncWeight (k : ℝ) (k : ℝ) x ^ 2 + (k : ℝ) ^ 4) Po(r) :=
      (integrable_sq_poissonTruncWeight_poissonMeasure r k k).add (integrable_const _)
    have hmono := integral_mono hintL hintR hf_sq_ge
    rwa [integral_const_mul, integral_natCast_sq_poissonMeasure,
      integral_add (integrable_sq_poissonTruncWeight_poissonMeasure r k k) (integrable_const _),
      integral_const, probReal_univ, one_smul] at hmono
  have hvar_ge : (k : ℝ) ^ 4 ≤ Var[poissonTruncWeight (k : ℝ) (k : ℝ); Po(r)] := by
    rw [variance_eq_sub (memLp_poissonTruncWeight_poissonMeasure r k k 2)]
    simp only [Pi.pow_apply]
    nlinarith [hr]
  have hspec := hbound r (k : ℝ) (k : ℝ) hk0 hk0
  have hmul : C * ∫ x, poissonTruncWeight (k : ℝ) (k : ℝ) x ∂Po(r) ≤ 2 * C * (k : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_left hmean_le hC.le).trans_eq (by rw [hr]; ring)
  have hCk4 : 2 * C * (k : ℝ) ^ 3 < (k : ℝ) ^ 4 := by
    have := mul_lt_mul_of_pos_right hCk (pow_pos hkpos 3)
    linarith [show (k : ℝ) * (k : ℝ) ^ 3 = (k : ℝ) ^ 4 by ring]
  linarith

/-- Random-variable (`HasLaw`) form of the refutation: no positive constant `C` bounds the variance
of `ω ↦ poissonTruncWeight a b (X ω)` by `C` times its expectation across all Poisson random
variables and nonnegative thresholds `a, b ≥ 0`. -/
theorem not_exists_const_variance_poissonTruncWeight_hasLaw_le :
    ¬ ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
      (r : ℝ≥0) (a b : ℝ), HasLaw X Po(r) P → 0 ≤ a → 0 ≤ b →
        Var[fun ω ↦ poissonTruncWeight a b (X ω); P] ≤
          C * ∫ ω, poissonTruncWeight a b (X ω) ∂P := by
  rintro ⟨C, hC, hbound⟩
  refine not_exists_const_variance_poissonTruncWeight_le_expectation ⟨C, hC, ?_⟩
  intro r a b ha hb
  let μ : Measure (ULift ℕ) := Po(r).map (ULift.up : ℕ → ULift ℕ)
  have hup : Measurable (ULift.up : ℕ → ULift ℕ) := .of_discrete
  have hdown : Measurable (ULift.down : ULift ℕ → ℕ) := .of_discrete
  have hlaw : HasLaw (ULift.down : ULift ℕ → ℕ) Po(r) μ :=
    { aemeasurable := hdown.aemeasurable
      map_eq := by rw [Measure.map_map hdown hup]; exact Measure.map_id }
  have h := hbound r a b hlaw ha hb
  rwa [variance_poissonTruncWeight_of_hasLaw hlaw,
    integral_poissonTruncWeight_of_hasLaw hlaw] at h

/-! ### Linear variance-to-expectation bound for `poissonTruncId` -/

/-- For every Poisson rate `r : ℝ≥0`, the variance of `poissonTruncId` under `Po(r)` is at most
`7` times its expectation. -/
theorem variance_poissonTruncId_poissonMeasure_le (r : ℝ≥0) :
    Var[poissonTruncId; Po(r)] ≤ 7 * ∫ x, poissonTruncId x ∂Po(r) := by
  let m : ℕ → ℝ := fun j ↦ exp (-(r : ℝ)) * (r : ℝ) ^ j / (j ! : ℝ)
  have hm_nonneg (j : ℕ) : 0 ≤ m j := by dsimp [m]; positivity
  have hm_sum : HasSum m 1 := hasSum_one_poissonMeasure r
  let q₃ : ℝ := 1 - ∑ j ∈ Finset.range 3, m j
  have hsum3 : HasSum (fun k : ℕ ↦ m (k + 3)) q₃ := (hasSum_nat_add_iff' 3).mpr hm_sum
  have hsum2 : HasSum (fun k : ℕ ↦ m (k + 2)) (q₃ + m 2) := by
    convert (hasSum_nat_add_iff' 2).mpr hm_sum using 1
    simp [q₃, Finset.sum_range_succ]; ring
  have hsum4 : HasSum (fun k : ℕ ↦ m (k + 4)) (q₃ - m 3) := by
    convert (hasSum_nat_add_iff' 4).mpr hm_sum using 1
    simp [q₃, Finset.sum_range_succ]; ring
  have hm3_le_q3 : m 3 ≤ q₃ := by
    have hnonneg : 0 ≤ q₃ - m 3 := by
      rw [← hsum4.tsum_eq]; exact tsum_nonneg fun k ↦ hm_nonneg (k + 4)
    linarith
  have hq3_nonneg : 0 ≤ q₃ := (hm_nonneg 3).trans hm3_le_q3
  have hmean : ∫ x, poissonTruncId x ∂Po(r) = (r : ℝ) * q₃ := by
    have hint := hasSum_integral_poissonMeasure (integrable_poissonTruncId_poissonMeasure r)
    simp only [smul_eq_mul] at hint
    have hshift : HasSum (fun k : ℕ ↦ m (k + 4) * poissonTruncId (k + 4)) ((r : ℝ) * q₃) := by
      convert hsum3.mul_left (r : ℝ) using 1
      ext k
      rw [poissonTruncId_of_ge (Nat.le_add_left 4 k)]
      dsimp [m]
      rw [Nat.factorial_succ (k + 3), pow_succ]
      push_cast
      have hne : ((k : ℝ) + 4) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hlow : ∑ j ∈ Finset.range 4, m j * poissonTruncId j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [poissonTruncId_of_lt (Finset.mem_range.mp hj), mul_zero]
    exact hint.unique ((hasSum_nat_add_iff' 4).mp (by rwa [hlow, sub_zero]))
  have hmom2 : ∫ x, poissonTruncId x ^ 2 ∂Po(r) =
      (r : ℝ) ^ 2 * (q₃ + m 2) + (r : ℝ) * q₃ := by
    have hint := hasSum_integral_poissonMeasure (integrable_sq_poissonTruncId_poissonMeasure r)
    simp only [smul_eq_mul] at hint
    have hshift : HasSum (fun k : ℕ ↦ m (k + 4) * poissonTruncId (k + 4) ^ 2)
        ((r : ℝ) ^ 2 * (q₃ + m 2) + (r : ℝ) * q₃) := by
      convert (hsum2.mul_left ((r : ℝ) ^ 2)).add (hsum3.mul_left (r : ℝ)) using 1
      ext k
      rw [poissonTruncId_of_ge (Nat.le_add_left 4 k)]
      dsimp [m]
      rw [Nat.factorial_succ (k + 3), Nat.factorial_succ (k + 2), pow_succ, pow_succ]
      push_cast
      have hne4 : ((k : ℝ) + 4) ≠ 0 := by positivity
      have hne3 : ((k : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hne4, hne3]; ring
    have hlow : ∑ j ∈ Finset.range 4, m j * poissonTruncId j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [poissonTruncId_of_lt (Finset.mem_range.mp hj), zero_pow (by decide), mul_zero]
    exact hint.unique ((hasSum_nat_add_iff' 4).mp (by rwa [hlow, sub_zero]))
  have hvar : Var[poissonTruncId; Po(r)] =
      (r : ℝ) ^ 2 * m 2 + (r : ℝ) * q₃ * ((r : ℝ) * (1 - q₃)) + (r : ℝ) * q₃ := by
    rw [variance_eq_sub (memLp_poissonTruncId_poissonMeasure r 2)]
    simp only [Pi.pow_apply, hmom2, hmean]
    ring
  have hterm1 : (r : ℝ) ^ 2 * m 2 ≤ 3 * ((r : ℝ) * q₃) := by
    have heq : (r : ℝ) ^ 2 * m 2 = 3 * ((r : ℝ) * m 3) := by
      dsimp [m]; norm_num [Nat.factorial]; ring
    rw [heq]; nlinarith [r.coe_nonneg]
  have h1_sub_q3 : (r : ℝ) * (1 - q₃) ≤ 3 := by
    have hexp := Real.sum_le_exp_of_nonneg r.coe_nonneg 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial, Nat.cast_one, div_one, zero_add, pow_one] at hexp
    have hpoly : (r : ℝ) + (r : ℝ) ^ 2 + (r : ℝ) ^ 3 / 2 ≤ 3 * exp (r : ℝ) := by
      norm_num at hexp; linarith [sq_nonneg (r : ℝ), r.coe_nonneg]
    have hrew : (r : ℝ) * (1 - q₃) =
        exp (-(r : ℝ)) * ((r : ℝ) + (r : ℝ) ^ 2 + (r : ℝ) ^ 3 / 2) := by
      simp only [q₃, m, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        pow_zero, pow_one, Nat.factorial]
      norm_num; ring
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left hpoly (exp_pos _).le).trans_eq ?_
    rw [← mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hterm2 : (r : ℝ) * q₃ * ((r : ℝ) * (1 - q₃)) ≤ 3 * ((r : ℝ) * q₃) := by
    nlinarith [mul_nonneg r.coe_nonneg hq3_nonneg]
  rw [hvar, hmean]; linarith

/-- For any Poisson random variable `X` of rate `r` under `P`, the variance of
`ω ↦ poissonTruncId (X ω)` is at most `7` times its expectation. -/
theorem variance_poissonTruncId_of_hasLaw_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X Po(r) P) :
    Var[fun ω ↦ poissonTruncId (X ω); P] ≤ 7 * ∫ ω, poissonTruncId (X ω) ∂P := by
  rw [variance_poissonTruncId_of_hasLaw hX, integral_poissonTruncId_of_hasLaw hX]
  exact variance_poissonTruncId_poissonMeasure_le r

/-- Existence of an absolute positive constant bounding `Var[poissonTruncId; Po(r)]` by a constant
multiple of `∫ x, poissonTruncId x ∂Po(r)` uniformly over all rates `r : ℝ≥0`. -/
theorem exists_const_variance_poissonTruncId_le :
    ∃ C > (0 : ℝ), ∀ r : ℝ≥0,
      Var[poissonTruncId; Po(r)] ≤ C * ∫ x, poissonTruncId x ∂Po(r) :=
  ⟨7, by norm_num, variance_poissonTruncId_poissonMeasure_le⟩

/-- Existence of an absolute positive constant bounding `Var[fun ω ↦ poissonTruncId (X ω); P]` by
a constant multiple of its expectation across all Poisson random variables. -/
theorem exists_const_variance_poissonTruncId_hasLaw_le :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0},
      HasLaw X Po(r) P →
        Var[fun ω ↦ poissonTruncId (X ω); P] ≤ C * ∫ ω, poissonTruncId (X ω) ∂P :=
  ⟨7, by norm_num, fun hX ↦ variance_poissonTruncId_of_hasLaw_le hX⟩

/-! ### Uniform expectation lower bound for `poissonTruncWeight` -/

private lemma mul_singleton_le_integral_poissonMeasure {r : ℝ≥0} {f : ℕ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f Po(r)) (k : ℕ) :
    (exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ)) * f k ≤ ∫ x, f x ∂Po(r) := by
  let g : ℕ → ℝ := fun x ↦ if x = k then f k else 0
  have hg_le (x : ℕ) : g x ≤ f x := by
    dsimp [g]; split_ifs with h <;> [exact h ▸ le_rfl; exact hf_nonneg x]
  have hg_int : Integrable g Po(r) := by
    refine hf_int.mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hg0 : 0 ≤ g x := by dsimp [g]; split_ifs <;> [exact hf_nonneg k; exact le_rfl]
    rw [Real.norm_of_nonneg hg0]; exact hg_le x
  refine (integral_mono hg_int hf_int hg_le).trans' (le_of_eq ?_)
  rw [integral_poissonMeasure]
  simp [g, smul_eq_mul, mul_ite, tsum_ite_eq]

private lemma poissonTruncWeight_ge_quarter_of_half_le {r : ℝ≥0} {a b : ℝ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) {x : ℕ} (hx4 : 4 ≤ x) (hxr : (r : ℝ) / 2 ≤ (x : ℝ)) :
    (1 / 4 : ℝ) * ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b)) ≤ poissonTruncWeight a b x := by
  rw [poissonTruncWeight_of_ge hx4]
  have hma : (1 / 2 : ℝ) * min (r : ℝ) a ≤ min (x : ℝ) a :=
    le_min (by linarith [min_le_left (r : ℝ) a]) (by linarith [min_le_right (r : ℝ) a])
  have hmb : (1 / 2 : ℝ) * min (r : ℝ) b ≤ min (x : ℝ) b :=
    le_min (by linarith [min_le_left (r : ℝ) b]) (by linarith [min_le_right (r : ℝ) b])
  have h0a : 0 ≤ min (r : ℝ) a := le_min r.coe_nonneg (by linarith)
  have h0b : 0 ≤ min (r : ℝ) b := le_min r.coe_nonneg (by linarith)
  have hprod : (1 / 4 : ℝ) * (min (r : ℝ) a * min (r : ℝ) b) ≤ min (x : ℝ) a * min (x : ℝ) b := by
    have hmul := mul_le_mul hma hmb (by positivity) (le_trans (by positivity) hma)
    linarith
  have hsqrt : (1 / 2 : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b) ≤ √(min (x : ℝ) a * min (x : ℝ) b) :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (mul_nonneg h0a h0b)]; linarith)
  have hmul := mul_le_mul hxr hsqrt (by positivity) (Nat.cast_nonneg x)
  linarith

/-- Uniform expectation lower bound for `poissonTruncWeight a b` under `poissonMeasure r` when
`2 ≤ a` and `2 ≤ b`: the expectation dominates
`(exp (-16) / 4) * min (r * √(min r a * min r b)) (r ^ 4)`. -/
theorem expectation_poissonTruncWeight_ge {r : ℝ≥0} {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (exp (-16) / 4) * min ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b)) ((r : ℝ) ^ 4) ≤
      ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  by_cases hr4 : (r : ℝ) ≤ 4
  · have hsing := mul_singleton_le_integral_poissonMeasure
      (poissonTruncWeight_nonneg a b) (integrable_poissonTruncWeight_poissonMeasure r a b) 4
    have hw4 : 8 ≤ poissonTruncWeight a b 4 := by
      rw [poissonTruncWeight_of_ge le_rfl]
      have hprod : (4 : ℝ) ≤ min (4 : ℝ) a * min (4 : ℝ) b := by
        nlinarith [le_min (by norm_num : (2 : ℝ) ≤ 4) ha, le_min (by norm_num : (2 : ℝ) ≤ 4) hb]
      have hsqrt : (2 : ℝ) ≤ √(min (4 : ℝ) a * min (4 : ℝ) b) :=
        Real.le_sqrt_of_sq_le (by linarith)
      norm_num; linarith
    have hexp_le : exp (-4 : ℝ) ≤ exp (-(r : ℝ)) := exp_le_exp.mpr (by linarith)
    have hexp16 : exp (-16 : ℝ) ≤ exp (-4 : ℝ) := exp_le_exp.mpr (by norm_num)
    have hrpow : 0 ≤ (r : ℝ) ^ 4 := pow_nonneg r.coe_nonneg 4
    have hc1 : (exp (-16) / 4) * (r : ℝ) ^ 4 ≤ (exp (-4) / 3) * (r : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith [exp_pos (-16 : ℝ)]) hrpow
    have hc2 : (exp (-4) / 3) * (r : ℝ) ^ 4 ≤ (exp (-(r : ℝ)) * (r : ℝ) ^ 4 / (4 ! : ℝ)) * 8 := by
      rw [show (4 ! : ℝ) = 24 by norm_num [Nat.factorial],
        show (exp (-(r : ℝ)) * (r : ℝ) ^ 4 / 24) * 8 = (exp (-(r : ℝ)) / 3) * (r : ℝ) ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) hrpow
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      (hc1.trans (hc2.trans ((mul_le_mul_of_nonneg_left hw4 (by positivity)).trans hsing)))
  · push Not at hr4
    by_cases hr16 : (r : ℝ) ≤ 16
    · have hsing := mul_singleton_le_integral_poissonMeasure
        (poissonTruncWeight_nonneg a b) (integrable_poissonTruncWeight_poissonMeasure r a b) 8
      have hw8 := poissonTruncWeight_ge_quarter_of_half_le (r := r) ha hb (x := 8) (by decide)
        (by norm_num; linarith)
      have hpmf : exp (-16 : ℝ) ≤ exp (-(r : ℝ)) * (r : ℝ) ^ 8 / (8 ! : ℝ) := by
        rw [show (8 ! : ℝ) = 40320 by norm_num [Nat.factorial]]
        have h1 : exp (-16 : ℝ) * (4 : ℝ) ^ 8 ≤ exp (-(r : ℝ)) * (r : ℝ) ^ 8 :=
          mul_le_mul (exp_le_exp.mpr (by linarith))
            (pow_le_pow_left₀ (by norm_num) hr4.le 8) (by positivity) (exp_pos _).le
        norm_num at h1
        linarith [exp_pos (-16 : ℝ)]
      calc
        (exp (-16) / 4) * min ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b)) ((r : ℝ) ^ 4)
            ≤ exp (-16) * ((1 / 4 : ℝ) * ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b))) :=
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by ring)
        _ ≤ (exp (-(r : ℝ)) * (r : ℝ) ^ 8 / (8 ! : ℝ)) * poissonTruncWeight a b 8 :=
              mul_le_mul hpmf hw8 (by positivity) (by positivity)
        _ ≤ ∫ x, poissonTruncWeight a b x ∂Po(r) := hsing
    · push Not at hr16
      let S : Set ℕ := {x : ℕ | (r : ℝ) / 2 ≤ (x : ℝ)}
      let M : ℝ := (1 / 4 : ℝ) * ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b))
      have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
      have hind_le (x : ℕ) : S.indicator (fun _ ↦ M) x ≤ poissonTruncWeight a b x := by
        by_cases hxS : x ∈ S
        · rw [Set.indicator_of_mem hxS]
          have hxr : (r : ℝ) / 2 ≤ (x : ℝ) := hxS
          exact poissonTruncWeight_ge_quarter_of_half_le ha hb
            (by exact_mod_cast (show (4 : ℝ) ≤ (x : ℝ) by linarith)) hxr
        · rw [Set.indicator_of_notMem hxS]; exact poissonTruncWeight_nonneg a b x
      have hint_ge : Po(r).real S * M ≤ ∫ x, poissonTruncWeight a b x ∂Po(r) := by
        rw [← smul_eq_mul, ← integral_indicator_const _ MeasurableSet.of_discrete]
        exact integral_mono ((integrable_const M).indicator MeasurableSet.of_discrete)
          (integrable_poissonTruncWeight_poissonMeasure r a b) hind_le
      have hcheb := meas_ge_le_variance_div_sq (memLp_natCast_poissonMeasure r 2)
        (show 0 < (r : ℝ) / 2 by linarith)
      rw [TauCeti.Probability.integral_natCast_poissonMeasure,
        TauCeti.Probability.variance_natCast_poissonMeasure] at hcheb
      have hsub : Sᶜ ⊆ {x : ℕ | (r : ℝ) / 2 ≤ |(x : ℝ) - (r : ℝ)|} := by
        intro x hx
        simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
        exact (by linarith : (r : ℝ) / 2 ≤ (r : ℝ) - (x : ℝ)).trans
          ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      have hcompl_enn : Po(r) Sᶜ ≤ ENNReal.ofReal (1 / 4) := by
        refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
        have hrpos : 0 < (r : ℝ) := by linarith
        rw [show (r : ℝ) / ((r : ℝ) / 2) ^ 2 = 4 / (r : ℝ) by field_simp; ring,
          div_le_div_iff₀ hrpos (by norm_num)]
        linarith
      have hcompl_real : Po(r).real Sᶜ ≤ 1 / 4 := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_enn).trans_eq
          (ENNReal.toReal_ofReal (by norm_num))
      have hS_real : (3 / 4 : ℝ) ≤ Po(r).real S := by
        linarith [probReal_compl_eq_one_sub (μ := Po(r)) (s := S) MeasurableSet.of_discrete]
      have hexp16_le : exp (-16 : ℝ) ≤ 3 / 4 := by
        have h1 : (17 : ℝ) ≤ exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
        have h2 : exp (-16 : ℝ) * exp (16 : ℝ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        nlinarith [exp_pos (-16 : ℝ)]
      calc
        (exp (-16) / 4) * min ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b)) ((r : ℝ) ^ 4)
            ≤ exp (-16) * M :=
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
                (by dsimp [M]; ring)
        _ ≤ Po(r).real S * M := mul_le_mul_of_nonneg_right (hexp16_le.trans hS_real) hM_nonneg
        _ ≤ ∫ x, poissonTruncWeight a b x ∂Po(r) := hint_ge

/-- Specialization of `expectation_poissonTruncWeight_ge` to integer thresholds `a, b : ℕ` with
`2 ≤ a` and `2 ≤ b`. -/
theorem expectation_poissonTruncWeight_natCast_ge (r : ℝ≥0) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (exp (-16) / 4) * min ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b)) ((r : ℝ) ^ 4) ≤
      ∫ x, poissonTruncWeight a b x ∂Po(r) :=
  expectation_poissonTruncWeight_ge (by exact_mod_cast ha) (by exact_mod_cast hb)

/-- Law-transferred uniform expectation lower bound for a Poisson random variable `X` under `P`
when `2 ≤ a` and `2 ≤ b`. -/
theorem expectation_poissonTruncWeight_of_hasLaw_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} {a b : ℝ} (hX : HasLaw X Po(r) P)
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (exp (-16) / 4) * min ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b)) ((r : ℝ) ^ 4) ≤
      ∫ ω, poissonTruncWeight a b (X ω) ∂P := by
  rw [integral_poissonTruncWeight_of_hasLaw hX]
  exact expectation_poissonTruncWeight_ge ha hb

/-- Existence of an absolute positive constant `c` such that
`c * min (r * √(min r a * min r b)) (r ^ 4) ≤ ∫ x, poissonTruncWeight a b x ∂Po(r)` for all
`r : ℝ≥0` and `a, b ≥ 2`. -/
theorem exists_const_expectation_poissonTruncWeight_ge :
    ∃ c > (0 : ℝ), ∀ (r : ℝ≥0) (a b : ℝ), 2 ≤ a → 2 ≤ b →
      c * min ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b)) ((r : ℝ) ^ 4) ≤
        ∫ x, poissonTruncWeight a b x ∂Po(r) :=
  ⟨exp (-16) / 4, by positivity, fun _ _ _ ha hb ↦ expectation_poissonTruncWeight_ge ha hb⟩

/-! ### Variance symmetrization, fourth moment, and cross-term bounds -/

/-- Twice the variance of any square-integrable observable `f : ℕ → ℝ` under `poissonMeasure r`
equals the product-measure integral of `(f z.1 - f z.2) ^ 2` over two independent copies. -/
theorem two_mul_variance_eq_integral_prod_sub_sq {r : ℝ≥0} {f : ℕ → ℝ} (hf : MemLp f 2 Po(r)) :
    2 * Var[f; Po(r)] = ∫ z, (f z.1 - f z.2) ^ 2 ∂Po(r).prod Po(r) := by
  have hprod := TauCeti.integral_norm_sub_sq_prod hf
  simp only [probReal_univ, one_mul, Real.norm_eq_abs, sq_abs] at hprod
  rw [variance_eq_sub hf]
  simpa only [Pi.pow_apply] using hprod.symm

/-- The interior double-tail variance term integrating `(X_{a,b}(x) - X_{a,b}(y))^2` over
`{x ≥ 4, y ≥ 4}` against `Po(r) ⊗ Po(r)`. -/
def poissonVarTermI (r : ℝ≥0) (a b : ℝ) : ℝ :=
  ∫ z : ℕ × ℕ,
    (if 4 ≤ z.1 ∧ 4 ≤ z.2 then
      (poissonTruncWeight a b z.1 - poissonTruncWeight a b z.2) ^ 2
    else 0) ∂Po(r).prod Po(r)

/-- Definitional unfolding of `poissonVarTermI`. -/
theorem poissonVarTermI_def (r : ℝ≥0) (a b : ℝ) :
    poissonVarTermI r a b =
      ∫ z : ℕ × ℕ,
        (if 4 ≤ z.1 ∧ 4 ≤ z.2 then
          (poissonTruncWeight a b z.1 - poissonTruncWeight a b z.2) ^ 2
        else 0) ∂Po(r).prod Po(r) := by
  rfl

/-- Nonnegativity of `poissonVarTermI`. -/
theorem poissonVarTermI_nonneg (r : ℝ≥0) (a b : ℝ) : 0 ≤ poissonVarTermI r a b := by
  rw [poissonVarTermI_def]
  exact integral_nonneg fun z ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]

/-- Symmetry of `poissonVarTermI` in `a` and `b`. -/
theorem poissonVarTermI_comm (r : ℝ≥0) (a b : ℝ) :
    poissonVarTermI r a b = poissonVarTermI r b a := by
  rw [poissonVarTermI_def, poissonVarTermI_def]
  congr with z
  rw [poissonTruncWeight_comm a b z.1, poissonTruncWeight_comm a b z.2]

/-- The first boundary cross term in the symmetrized variance expansion:
`(∫ x, poissonTruncWeight a b x ^ 2 ∂Po(r)) * ∑ y ∈ Finset.range 4, Po(r).real {y}`. -/
def poissonVarTermII (r : ℝ≥0) (a b : ℝ) : ℝ :=
  (∫ x, poissonTruncWeight a b x ^ 2 ∂Po(r)) * ∑ y ∈ Finset.range 4, Po(r).real {y}

/-- Definitional unfolding of `poissonVarTermII`. -/
theorem poissonVarTermII_def (r : ℝ≥0) (a b : ℝ) :
    poissonVarTermII r a b =
      (∫ x, poissonTruncWeight a b x ^ 2 ∂Po(r)) * ∑ y ∈ Finset.range 4, Po(r).real {y} := by
  rfl

/-- Nonnegativity of `poissonVarTermII`. -/
theorem poissonVarTermII_nonneg (r : ℝ≥0) (a b : ℝ) : 0 ≤ poissonVarTermII r a b := by
  rw [poissonVarTermII_def]
  exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- Symmetry of `poissonVarTermII` in `a` and `b`. -/
theorem poissonVarTermII_comm (r : ℝ≥0) (a b : ℝ) :
    poissonVarTermII r a b = poissonVarTermII r b a := by
  rw [poissonVarTermII_def, poissonVarTermII_def]
  congr 1; congr with x; rw [poissonTruncWeight_comm]

/-- The second boundary cross term in the symmetrized variance expansion:
`(∑ x ∈ Finset.range 4, Po(r).real {x}) * ∫ y, poissonTruncWeight a b y ^ 2 ∂Po(r)`. -/
def poissonVarTermIII (r : ℝ≥0) (a b : ℝ) : ℝ :=
  (∑ x ∈ Finset.range 4, Po(r).real {x}) * ∫ y, poissonTruncWeight a b y ^ 2 ∂Po(r)

/-- Definitional unfolding of `poissonVarTermIII`. -/
theorem poissonVarTermIII_def (r : ℝ≥0) (a b : ℝ) :
    poissonVarTermIII r a b =
      (∑ x ∈ Finset.range 4, Po(r).real {x}) * ∫ y, poissonTruncWeight a b y ^ 2 ∂Po(r) := by
  rfl

/-- Nonnegativity of `poissonVarTermIII`. -/
theorem poissonVarTermIII_nonneg (r : ℝ≥0) (a b : ℝ) : 0 ≤ poissonVarTermIII r a b := by
  rw [poissonVarTermIII_def]
  exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Symmetry of `poissonVarTermIII` in `a` and `b`. -/
theorem poissonVarTermIII_comm (r : ℝ≥0) (a b : ℝ) :
    poissonVarTermIII r a b = poissonVarTermIII r b a := by
  rw [poissonVarTermIII_def, poissonVarTermIII_def]
  congr 1; congr with y; rw [poissonTruncWeight_comm]

/-- Equality of the symmetric boundary cross terms `poissonVarTermIII` and `poissonVarTermII`. -/
theorem poissonVarTermIII_eq_poissonVarTermII (r : ℝ≥0) (a b : ℝ) :
    poissonVarTermIII r a b = poissonVarTermII r a b := by
  rw [poissonVarTermIII_def, poissonVarTermII_def, mul_comm]

private lemma integral_ite_lt_four_poissonMeasure (r : ℝ≥0) :
    ∫ y : ℕ, (if y < 4 then (1 : ℝ) else 0) ∂Po(r) = ∑ y ∈ Finset.range 4, Po(r).real {y} := by
  have heq : (fun y : ℕ ↦ if y < 4 then (1 : ℝ) else 0) =
      fun y : ℕ ↦ ∑ i ∈ Finset.range 4, ({i} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) y := by
    ext y; simp [Set.indicator_apply]
  rw [heq, integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator
    MeasurableSet.of_discrete]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]

private lemma two_mul_variance_eq_split_of_lt_four_eq_zero (r : ℝ≥0) {f : ℕ → ℝ}
    (hf : MemLp f 2 Po(r)) (h0 : ∀ x < 4, f x = 0) :
    2 * Var[f; Po(r)] =
      (∫ z : ℕ × ℕ, (if 4 ≤ z.1 ∧ 4 ≤ z.2 then (f z.1 - f z.2) ^ 2 else 0) ∂Po(r).prod Po(r)) +
        (∫ x, f x ^ 2 ∂Po(r)) * (∑ y ∈ Finset.range 4, Po(r).real {y}) +
        (∑ x ∈ Finset.range 4, Po(r).real {x}) * ∫ y, f y ^ 2 ∂Po(r) := by
  have hsub_int : Integrable (fun z : ℕ × ℕ ↦ (f z.1 - f z.2) ^ 2) (Po(r).prod Po(r)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_sub_sq_prod
  have hI_int : Integrable
      (fun z : ℕ × ℕ ↦ if 4 ≤ z.1 ∧ 4 ≤ z.2 then (f z.1 - f z.2) ^ 2 else 0)
      (Po(r).prod Po(r)) :=
    hsub_int.mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by split_ifs <;> simp [sq_nonneg])
  have hlt_int : Integrable (fun y : ℕ ↦ if y < 4 then (1 : ℝ) else 0) Po(r) :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by split_ifs <;> norm_num)
  have hII_int : Integrable
      (fun z : ℕ × ℕ ↦ f z.1 ^ 2 * (if z.2 < 4 then (1 : ℝ) else 0)) (Po(r).prod Po(r)) :=
    hf.integrable_sq.mul_prod hlt_int
  have hI_II_int : Integrable (fun z : ℕ × ℕ ↦
      (if 4 ≤ z.1 ∧ 4 ≤ z.2 then (f z.1 - f z.2) ^ 2 else 0) +
        f z.1 ^ 2 * (if z.2 < 4 then (1 : ℝ) else 0)) (Po(r).prod Po(r)) :=
    hI_int.add hII_int
  have hIII_int : Integrable
      (fun z : ℕ × ℕ ↦ (if z.1 < 4 then (1 : ℝ) else 0) * f z.2 ^ 2) (Po(r).prod Po(r)) :=
    hlt_int.mul_prod hf.integrable_sq
  have hpt : (fun z : ℕ × ℕ ↦ (f z.1 - f z.2) ^ 2) =
      fun z : ℕ × ℕ ↦
        ((if 4 ≤ z.1 ∧ 4 ≤ z.2 then (f z.1 - f z.2) ^ 2 else 0) +
          f z.1 ^ 2 * (if z.2 < 4 then (1 : ℝ) else 0)) +
          (if z.1 < 4 then (1 : ℝ) else 0) * f z.2 ^ 2 := by
    ext ⟨x, y⟩
    by_cases hx : 4 ≤ x <;> by_cases hy : 4 ≤ y
    · simp [hx, hy, not_lt.mpr hx, not_lt.mpr hy]
    · simp [hx, hy, not_lt.mpr hx, not_le.mp hy, h0 y (not_le.mp hy)]
    · simp [hx, hy, not_le.mp hx, not_lt.mpr hy, h0 x (not_le.mp hx)]
    · simp [hx, hy, not_le.mp hx, not_le.mp hy, h0 x (not_le.mp hx), h0 y (not_le.mp hy)]
  rw [two_mul_variance_eq_integral_prod_sub_sq hf, hpt,
    integral_add hI_II_int hIII_int, integral_add hI_int hII_int,
    integral_prod_mul (fun x ↦ f x ^ 2) (fun y ↦ if y < 4 then (1 : ℝ) else 0),
    integral_prod_mul (fun x ↦ if x < 4 then (1 : ℝ) else 0) (fun y ↦ f y ^ 2),
    integral_ite_lt_four_poissonMeasure]

/-- Exact symmetrized decomposition of `2 * Var[poissonTruncWeight a b; Po(r)]` into the interior
double-tail term `poissonVarTermI` and the two boundary cross terms `poissonVarTermII` and
`poissonVarTermIII`. -/
theorem two_mul_variance_poissonTruncWeight_eq_add_terms (r : ℝ≥0) (a b : ℝ) :
    2 * Var[poissonTruncWeight a b; Po(r)] =
      poissonVarTermI r a b + poissonVarTermII r a b + poissonVarTermIII r a b := by
  rw [poissonVarTermI_def, poissonVarTermII_def, poissonVarTermIII_def]
  exact two_mul_variance_eq_split_of_lt_four_eq_zero r
    (memLp_poissonTruncWeight_poissonMeasure r a b 2)
    (fun _ hx ↦ poissonTruncWeight_of_lt hx)

/-- The product-measure integral of `(x - y) ^ 2` over `{x ≥ 4, y ≥ 4}` under `Po(r) ⊗ Po(r)` is
at most `2 * Var[poissonTruncId; Po(r)]`. -/
theorem integral_prod_Ici_four_sub_sq_le_two_mul_variance_poissonTruncId (r : ℝ≥0) :
    ∫ z : ℕ × ℕ, (if 4 ≤ z.1 ∧ 4 ≤ z.2 then ((z.1 : ℝ) - (z.2 : ℝ)) ^ 2 else 0)
        ∂Po(r).prod Po(r) ≤
      2 * Var[poissonTruncId; Po(r)] := by
  have hsplit := two_mul_variance_eq_split_of_lt_four_eq_zero r
    (memLp_poissonTruncId_poissonMeasure r 2) (fun _ hx ↦ poissonTruncId_of_lt hx)
  have hcongr :
      (∫ z : ℕ × ℕ, (if 4 ≤ z.1 ∧ 4 ≤ z.2 then ((z.1 : ℝ) - (z.2 : ℝ)) ^ 2 else 0)
        ∂Po(r).prod Po(r)) =
      ∫ z : ℕ × ℕ,
        (if 4 ≤ z.1 ∧ 4 ≤ z.2 then (poissonTruncId z.1 - poissonTruncId z.2) ^ 2 else 0)
        ∂Po(r).prod Po(r) := by
    congr with z
    split_ifs with hz <;> [rw [poissonTruncId_of_ge hz.1, poissonTruncId_of_ge hz.2]; rfl]
  have hc1 : 0 ≤ (∫ x, poissonTruncId x ^ 2 ∂Po(r)) * ∑ y ∈ Finset.range 4, Po(r).real {y} :=
    mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  have hc2 : 0 ≤ (∑ x ∈ Finset.range 4, Po(r).real {x}) * ∫ y, poissonTruncId y ^ 2 ∂Po(r) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hcongr, hsplit]; linarith

/-- If `(poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 ≤ K * (x - y) ^ 2` holds
pointwise for all `x ≥ 4` and `y ≥ 4` with `0 ≤ K`, then `poissonVarTermI r a b` is at most
`K * (2 * Var[poissonTruncId; Po(r)])`. -/
theorem poissonVarTermI_le_of_pointwise {r : ℝ≥0} {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x y : ℕ, 4 ≤ x → 4 ≤ y →
      (poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 ≤
        K * ((x : ℝ) - (y : ℝ)) ^ 2) :
    poissonVarTermI r a b ≤ K * (2 * Var[poissonTruncId; Po(r)]) := by
  have hsubW : Integrable
      (fun z : ℕ × ℕ ↦ (poissonTruncWeight a b z.1 - poissonTruncWeight a b z.2) ^ 2)
      (Po(r).prod Po(r)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_poissonTruncWeight_poissonMeasure r a b 2).integrable_norm_sub_sq_prod
  have hintL : Integrable
      (fun z : ℕ × ℕ ↦ if 4 ≤ z.1 ∧ 4 ≤ z.2 then
        (poissonTruncWeight a b z.1 - poissonTruncWeight a b z.2) ^ 2 else 0)
      (Po(r).prod Po(r)) :=
    hsubW.mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by split_ifs <;> simp [sq_nonneg])
  have hsubN : Integrable (fun z : ℕ × ℕ ↦ ((z.1 : ℝ) - (z.2 : ℝ)) ^ 2) (Po(r).prod Po(r)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_natCast_poissonMeasure r 2).integrable_norm_sub_sq_prod
  have hintR : Integrable
      (fun z : ℕ × ℕ ↦ if 4 ≤ z.1 ∧ 4 ≤ z.2 then ((z.1 : ℝ) - (z.2 : ℝ)) ^ 2 else 0)
      (Po(r).prod Po(r)) :=
    hsubN.mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by split_ifs <;> simp [sq_nonneg])
  rw [poissonVarTermI_def]
  refine (integral_mono hintL (hintR.const_mul K) fun z ↦ ?_).trans ?_
  · split_ifs with hz <;> [exact h z.1 z.2 hz.1 hz.2; simp]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_prod_Ici_four_sub_sq_le_two_mul_variance_poissonTruncId r) hK

private lemma natCast_pow_four_eq_descFactorial (k : ℕ) :
    (k : ℝ) ^ 4 =
      (k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
        7 * (k.descFactorial 2 : ℝ) + (k.descFactorial 1 : ℝ) := by
  by_cases hk : k < 4
  · interval_cases k <;> norm_num [Nat.descFactorial]
  · have hk4 : 4 ≤ k := not_lt.mp hk
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, tsub_zero]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
      Nat.cast_sub (by omega : 3 ≤ k)]
    push_cast; ring

/-- The fourth raw moment of `poissonMeasure r` equals `r ^ 4 + 6 * r ^ 3 + 7 * r ^ 2 + r`. -/
theorem integral_pow_four_poissonMeasure (r : ℝ≥0) :
    ∫ x : ℕ, (x : ℝ) ^ 4 ∂Po(r) =
      (r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ) := by
  have h4 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 4
  have h3 := (TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 3).mul_left 6
  have h2 := (TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 2).mul_left 7
  have h1 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
  have hcomb : HasSum (fun k : ℕ ↦ exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) * (k : ℝ) ^ 4)
      ((r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ)) := by
    convert ((h4.add h3).add h2).add h1 using 1
    · ext k; rw [natCast_pow_four_eq_descFactorial k]; ring
    · rw [pow_one]
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact hcomb.tsum_eq

/-- Upper bound on the cross term `poissonVarTermII` in the large-rate regime `1 ≤ (r : ℝ)` for
`2 ≤ a` and `2 ≤ b`. -/
theorem poissonVarTermII_le_of_one_le {r : ℝ≥0} {a b : ℝ} (hr : 1 ≤ (r : ℝ)) (ha : 2 ≤ a)
    (hb : 2 ≤ b) :
    poissonVarTermII r a b ≤
      (115200 * exp 16) * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  have hw_le_four (x : ℕ) : poissonTruncWeight a b x ^ 2 ≤ (x : ℝ) ^ 4 := by
    by_cases hx : 4 ≤ x
    · rw [poissonTruncWeight_of_ge hx, mul_pow]
      have h0a : 0 ≤ min (x : ℝ) a := le_min (Nat.cast_nonneg x) (by linarith)
      have h0b : 0 ≤ min (x : ℝ) b := le_min (Nat.cast_nonneg x) (by linarith)
      rw [Real.sq_sqrt (mul_nonneg h0a h0b)]
      have hprod : min (x : ℝ) a * min (x : ℝ) b ≤ (x : ℝ) ^ 2 := by
        nlinarith [min_le_left (x : ℝ) a, min_le_left (x : ℝ) b]
      nlinarith [sq_nonneg (x : ℝ)]
    · rw [poissonTruncWeight_of_lt (not_le.mp hx), zero_pow (by decide)]; positivity
  have hint4 : Integrable (fun x : ℕ ↦ (x : ℝ) ^ 4) Po(r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r
      (by norm_num : (0 : ℝ) ≤ 4)
  have hmom_le : ∫ x, poissonTruncWeight a b x ^ 2 ∂Po(r) ≤ 15 * (r : ℝ) ^ 4 := by
    have h1 : ∫ x, poissonTruncWeight a b x ^ 2 ∂Po(r) ≤
        (r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ) :=
      (integral_mono (integrable_sq_poissonTruncWeight_poissonMeasure r a b) hint4
        hw_le_four).trans_eq (integral_pow_four_poissonMeasure r)
    have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have hr3 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hsum4 : ∑ y ∈ Finset.range 4, Po(r).real {y} =
      (1 + (r : ℝ) + (r : ℝ) ^ 2 / 2 + (r : ℝ) ^ 3 / 6) * exp (-(r : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      poissonMeasure_real_singleton, pow_zero, pow_one, Nat.factorial]
    norm_num; ring
  have hpoly2 : 1 + (r : ℝ) + (r : ℝ) ^ 2 / 2 + (r : ℝ) ^ 3 / 6 ≤
      (8 / 3 : ℝ) * (r : ℝ) ^ 3 := by
    have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have hr3 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by nlinarith
    linarith
  have hr6_exp : (r : ℝ) ^ 6 * exp (-(r : ℝ)) ≤ 720 := by
    have hsum := Real.sum_le_exp_of_nonneg r.coe_nonneg 7
    have hterm : (r : ℝ) ^ 6 / (6 ! : ℝ) ≤ ∑ i ∈ Finset.range 7, (r : ℝ) ^ i / (i ! : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (r : ℝ) ^ i / (i ! : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
    have hle : (r : ℝ) ^ 6 / 720 ≤ exp (r : ℝ) := by
      simpa [show (6 ! : ℝ) = 720 by norm_num [Nat.factorial]] using hterm.trans hsum
    have hmul := mul_le_mul_of_nonneg_right hle (exp_pos (-(r : ℝ))).le
    have hexp_cancel : exp (r : ℝ) * exp (-(r : ℝ)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    linarith
  have hII_le_r : poissonVarTermII r a b ≤ 28800 * (r : ℝ) := by
    rw [poissonVarTermII_def, hsum4]
    calc
      (∫ x, poissonTruncWeight a b x ^ 2 ∂Po(r)) *
          ((1 + (r : ℝ) + (r : ℝ) ^ 2 / 2 + (r : ℝ) ^ 3 / 6) * exp (-(r : ℝ)))
          ≤ (15 * (r : ℝ) ^ 4) * (((8 / 3 : ℝ) * (r : ℝ) ^ 3) * exp (-(r : ℝ))) :=
        mul_le_mul hmom_le (mul_le_mul_of_nonneg_right hpoly2 (exp_pos _).le)
          (by positivity) (by positivity)
      _ = 40 * (r : ℝ) * ((r : ℝ) ^ 6 * exp (-(r : ℝ))) := by ring
      _ ≤ 40 * (r : ℝ) * 720 := mul_le_mul_of_nonneg_left hr6_exp (by positivity)
      _ = 28800 * (r : ℝ) := by ring
  have hmin_ge_r :
      (r : ℝ) ≤ min ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b)) ((r : ℝ) ^ 4) := by
    refine le_min ?_ ?_
    · have hprod : (1 : ℝ) ≤ min (r : ℝ) a * min (r : ℝ) b := by
        nlinarith [le_min hr (by linarith : (1 : ℝ) ≤ a), le_min hr (by linarith : (1 : ℝ) ≤ b)]
      have hsqrt : (1 : ℝ) ≤ √(min (r : ℝ) a * min (r : ℝ) b) := by
        simpa using Real.sqrt_le_sqrt hprod
      nlinarith
    · have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      nlinarith
  have hr_le_exp : (exp (-16) / 4) * (r : ℝ) ≤ ∫ x, poissonTruncWeight a b x ∂Po(r) :=
    (mul_le_mul_of_nonneg_left hmin_ge_r (by positivity)).trans
      (expectation_poissonTruncWeight_ge ha hb)
  have hexp_inv : exp (-16 : ℝ) * exp (16 : ℝ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hmul := mul_le_mul_of_nonneg_left hr_le_exp (show 0 ≤ 115200 * exp (16 : ℝ) by positivity)
  exact hII_le_r.trans ((by linear_combination -28800 * (r : ℝ) * hexp_inv :
    28800 * (r : ℝ) = (115200 * exp 16) * ((exp (-16) / 4) * (r : ℝ))).trans_le hmul)

private lemma truncWeight_step_le_four_mul {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) {k : ℕ}
    (hk : 3 ≤ k) :
    ((k + 1 : ℕ) : ℝ) * √(min ((k + 1 : ℕ) : ℝ) a * min ((k + 1 : ℕ) : ℝ) b) ≤
      4 * ((k : ℝ) * √(min (k : ℝ) a * min (k : ℝ) b)) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
  have hma : min ((k + 1 : ℕ) : ℝ) a ≤ 2 * min (k : ℝ) a := by
    rw [mul_min_of_nonneg _ _ zero_le_two]
    exact min_le_min hk1 (by linarith)
  have hmb : min ((k + 1 : ℕ) : ℝ) b ≤ 2 * min (k : ℝ) b := by
    rw [mul_min_of_nonneg _ _ zero_le_two]
    exact min_le_min hk1 (by linarith)
  have h0ma : 0 ≤ min ((k + 1 : ℕ) : ℝ) a := le_min (Nat.cast_nonneg _) ha0
  have h0mb : 0 ≤ min ((k + 1 : ℕ) : ℝ) b := le_min (Nat.cast_nonneg _) hb0
  have hprod : min ((k + 1 : ℕ) : ℝ) a * min ((k + 1 : ℕ) : ℝ) b ≤
      4 * (min (k : ℝ) a * min (k : ℝ) b) := by
    have hmul := mul_le_mul hma hmb h0mb (h0ma.trans hma)
    linarith
  have hsqrt : √(min ((k + 1 : ℕ) : ℝ) a * min ((k + 1 : ℕ) : ℝ) b) ≤
      2 * √(min (k : ℝ) a * min (k : ℝ) b) := by
    refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
  have hmul := mul_le_mul hk1 hsqrt (Real.sqrt_nonneg _) (by positivity)
  linarith

/-- Upper bound on the cross term `poissonVarTermII` in the small-rate regime `(r : ℝ) < 1` for
`2 ≤ a` and `2 ≤ b`. -/
theorem poissonVarTermII_le_of_lt_one {r : ℝ≥0} {a b : ℝ} (hr : (r : ℝ) < 1) (ha : 2 ≤ a)
    (hb : 2 ≤ b) :
    poissonVarTermII r a b ≤
      (24 * exp 16 + 4) * √(a * b) * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsum_le_one : ∑ y ∈ Finset.range 4, Po(r).real {y} ≤ 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.range 4 : Set ℕ) (fun y : ℕ ↦ ({y} : Set ℕ)) :=
      fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
    rw [← measureReal_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.of_discrete]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hII_le_mom2 : poissonVarTermII r a b ≤ ∫ x, poissonTruncWeight a b x ^ 2 ∂Po(r) := by
    rw [poissonVarTermII_def]
    exact mul_le_of_le_one_right (integral_nonneg fun _ ↦ sq_nonneg _) hsum_le_one
  let m : ℕ → ℝ := fun j ↦ exp (-(r : ℝ)) * (r : ℝ) ^ j / (j ! : ℝ)
  let w : ℕ → ℝ := fun k ↦ (k : ℝ) * √(min (k : ℝ) a * min (k : ℝ) b)
  have hw_step (k : ℕ) (hk : 3 ≤ k) : w (k + 1) ≤ 4 * w k :=
    truncWeight_step_le_four_mul ha0 hb0 hk
  have hsq_term (k : ℕ) :
      m (k + 4) * poissonTruncWeight a b (k + 4) ^ 2 ≤
        4 * √(a * b) * (r : ℝ) * (m (k + 3) * w (k + 3)) := by
    rw [poissonTruncWeight_of_ge (Nat.le_add_left 4 k), mul_pow]
    have h0ma : 0 ≤ min ((k + 4 : ℕ) : ℝ) a := le_min (Nat.cast_nonneg _) ha0
    have h0mb : 0 ≤ min ((k + 4 : ℕ) : ℝ) b := le_min (Nat.cast_nonneg _) hb0
    rw [Real.sq_sqrt (mul_nonneg h0ma h0mb)]
    have hsqrt_ab : √(min ((k + 4 : ℕ) : ℝ) a * min ((k + 4 : ℕ) : ℝ) b) ≤ √(a * b) :=
      Real.sqrt_le_sqrt (mul_le_mul (min_le_right _ _) (min_le_right _ _) h0mb ha0)
    have hfactor : min ((k + 4 : ℕ) : ℝ) a * min ((k + 4 : ℕ) : ℝ) b ≤
        √(a * b) * √(min ((k + 4 : ℕ) : ℝ) a * min ((k + 4 : ℕ) : ℝ) b) := by
      conv_lhs => rw [← Real.mul_self_sqrt (mul_nonneg h0ma h0mb)]
      exact mul_le_mul_of_nonneg_right hsqrt_ab (Real.sqrt_nonneg _)
    have hshift_eq : m (k + 4) * (((k + 4 : ℕ) : ℝ) ^ 2 *
        √(min ((k + 4 : ℕ) : ℝ) a * min ((k + 4 : ℕ) : ℝ) b)) =
        (r : ℝ) * (m (k + 3) * w (k + 4)) := by
      dsimp [m, w]
      rw [Nat.factorial_succ (k + 3), pow_succ]
      push_cast
      have hne : ((k : ℝ) + 4) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hw_k : w (k + 4) ≤ 4 * w (k + 3) := hw_step (k + 3) (Nat.le_add_left 3 k)
    have hm4_nonneg : 0 ≤ m (k + 4) := by dsimp [m]; positivity
    have hm3_nonneg : 0 ≤ m (k + 3) := by dsimp [m]; positivity
    calc
      m (k + 4) * (((k + 4 : ℕ) : ℝ) ^ 2 * (min ((k + 4 : ℕ) : ℝ) a * min ((k + 4 : ℕ) : ℝ) b))
          ≤ √(a * b) * (m (k + 4) * (((k + 4 : ℕ) : ℝ) ^ 2 *
              √(min ((k + 4 : ℕ) : ℝ) a * min ((k + 4 : ℕ) : ℝ) b))) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfactor (sq_nonneg _))
              hm4_nonneg).trans_eq (by ring)
      _ = √(a * b) * ((r : ℝ) * (m (k + 3) * w (k + 4))) := by rw [hshift_eq]
      _ ≤ 4 * √(a * b) * (r : ℝ) * (m (k + 3) * w (k + 3)) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hw_k hm3_nonneg) r.coe_nonneg)
              (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hsumL : HasSum (fun k : ℕ ↦ m (k + 4) * poissonTruncWeight a b (k + 4) ^ 2)
      (∫ x, poissonTruncWeight a b x ^ 2 ∂Po(r)) := by
    have hint := hasSum_integral_poissonMeasure
      (integrable_sq_poissonTruncWeight_poissonMeasure r a b)
    simp only [smul_eq_mul] at hint
    have hlow : ∑ j ∈ Finset.range 4, m j * poissonTruncWeight a b j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [poissonTruncWeight_of_lt (Finset.mem_range.mp hj), zero_pow (by decide), mul_zero]
    have hshift := (hasSum_nat_add_iff' 4).mpr hint
    rwa [hlow, sub_zero] at hshift
  have hsumW3 : HasSum (fun k : ℕ ↦ m (k + 3) * w (k + 3))
      (m 3 * w 3 + ∫ x, poissonTruncWeight a b x ∂Po(r)) := by
    have hint := hasSum_integral_poissonMeasure
      (integrable_poissonTruncWeight_poissonMeasure r a b)
    simp only [smul_eq_mul] at hint
    have hlow : ∑ j ∈ Finset.range 4, m j * poissonTruncWeight a b j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [poissonTruncWeight_of_lt (Finset.mem_range.mp hj), mul_zero]
    have hshift := (hasSum_nat_add_iff' 4).mpr hint
    rw [hlow, sub_zero] at hshift
    let u : ℕ → ℝ := fun k ↦ m (k + 3) * w (k + 3)
    have hu1 : HasSum (fun k : ℕ ↦ u (k + 1))
        ((m 3 * w 3 + ∫ x, poissonTruncWeight a b x ∂Po(r)) - ∑ i ∈ Finset.range 1, u i) := by
      convert hshift using 1
      · ext k; dsimp [u]
        rw [show k + 1 + 3 = k + 4 by omega, poissonTruncWeight_of_ge (Nat.le_add_left 4 k)]
      · simp [u]
    exact (hasSum_nat_add_iff' 1).mp hu1
  have hmom2_le := hasSum_le hsq_term hsumL (hsumW3.mul_left (4 * √(a * b) * (r : ℝ)))
  have hm3w3 : 4 * (r : ℝ) * (m 3 * w 3) ≤ 6 * (r : ℝ) ^ 4 := by
    dsimp [m, w]
    have hprod3 : min (3 : ℝ) a * min (3 : ℝ) b ≤ 9 := by
      nlinarith [min_le_left (3 : ℝ) a, min_le_left (3 : ℝ) b,
        le_min (by norm_num : (0 : ℝ) ≤ 3) ha0, le_min (by norm_num : (0 : ℝ) ≤ 3) hb0]
    have hsqrt3 : √(min (3 : ℝ) a * min (3 : ℝ) b) ≤ 3 :=
      (Real.sqrt_le_sqrt hprod3).trans_eq
        (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; norm_num)
    have h1 : exp (-(r : ℝ)) * √(min (3 : ℝ) a * min (3 : ℝ) b) ≤ 1 * 3 :=
      mul_le_mul (exp_le_one_iff.mpr (by linarith [r.coe_nonneg])) hsqrt3
        (Real.sqrt_nonneg _) zero_le_one
    rw [show (3 ! : ℝ) = 6 by norm_num [Nat.factorial]]
    have hr4 : 0 ≤ (r : ℝ) ^ 4 := pow_nonneg r.coe_nonneg 4
    calc
      4 * (r : ℝ) * (exp (-(r : ℝ)) * (r : ℝ) ^ 3 / 6 *
          ((3 : ℝ) * √(min (3 : ℝ) a * min (3 : ℝ) b)))
          = 2 * (exp (-(r : ℝ)) * √(min (3 : ℝ) a * min (3 : ℝ) b)) * (r : ℝ) ^ 4 := by ring
      _ ≤ 6 * (r : ℝ) ^ 4 := by nlinarith
  have hr4_le_min :
      (r : ℝ) ^ 4 ≤ min ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b)) ((r : ℝ) ^ 4) := by
    refine le_min ?_ le_rfl
    rw [min_eq_left (by linarith), min_eq_left (by linarith), Real.sqrt_mul_self r.coe_nonneg]
    have hr2 : (r : ℝ) ^ 2 ≤ (r : ℝ) := by nlinarith [r.coe_nonneg]
    nlinarith [sq_nonneg (r : ℝ)]
  have hr4_le_exp : (r : ℝ) ^ 4 ≤ (4 * exp 16) * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
    have hle := (mul_le_mul_of_nonneg_left hr4_le_min (by positivity : 0 ≤ exp (-16) / 4)).trans
      (expectation_poissonTruncWeight_ge ha hb)
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * exp (16 : ℝ) by positivity)
    have hexp_inv : exp (-16 : ℝ) * exp (16 : ℝ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    exact (by linear_combination -(r : ℝ) ^ 4 * hexp_inv :
      (r : ℝ) ^ 4 = (4 * exp 16) * ((exp (-16) / 4) * (r : ℝ) ^ 4)).trans_le hmul
  have hint_nonneg : 0 ≤ ∫ x, poissonTruncWeight a b x ∂Po(r) :=
    integral_nonneg (poissonTruncWeight_nonneg a b)
  calc
    poissonVarTermII r a b
        ≤ √(a * b) * (4 * (r : ℝ) * (m 3 * w 3)) +
            4 * √(a * b) * (r : ℝ) * ∫ x, poissonTruncWeight a b x ∂Po(r) :=
          (hII_le_mom2.trans hmom2_le).trans_eq (by ring)
    _ ≤ √(a * b) * (6 * ((4 * exp 16) * ∫ x, poissonTruncWeight a b x ∂Po(r))) +
          4 * √(a * b) * 1 * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left
            (hm3w3.trans (mul_le_mul_of_nonneg_left hr4_le_exp (by norm_num)))
            (Real.sqrt_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr.le (by positivity)) hint_nonneg
    _ = (24 * exp 16 + 4) * √(a * b) * ∫ x, poissonTruncWeight a b x ∂Po(r) := by ring

/-- Unified upper bound on the boundary cross term `poissonVarTermII r a b` for all rates
`r : ℝ≥0` and parameters `a, b ≥ 2`. -/
theorem poissonVarTermII_le {r : ℝ≥0} {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    poissonVarTermII r a b ≤
      (115200 * exp 16) * √(a * b) * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  have hint_nonneg : 0 ≤ ∫ x, poissonTruncWeight a b x ∂Po(r) :=
    integral_nonneg (poissonTruncWeight_nonneg a b)
  by_cases hr : 1 ≤ (r : ℝ)
  · have hsqrt_ge_one : 1 ≤ √(a * b) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ a * b by nlinarith)
    exact (poissonVarTermII_le_of_one_le hr ha hb).trans
      ((by ring : (115200 * exp 16) * ∫ x, poissonTruncWeight a b x ∂Po(r) =
        (115200 * exp 16) * 1 * ∫ x, poissonTruncWeight a b x ∂Po(r)).trans_le
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_ge_one (by positivity)) hint_nonneg))
  · have hconst : 24 * exp 16 + 4 ≤ 115200 * exp 16 := by
      linarith [one_le_exp (by norm_num : (0 : ℝ) ≤ 16)]
    exact (poissonVarTermII_le_of_lt_one (not_le.mp hr) ha hb).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)) hint_nonneg)

/-- Unified upper bound on the symmetric boundary cross term `poissonVarTermIII r a b` for all
rates `r : ℝ≥0` and parameters `a, b ≥ 2`. -/
theorem poissonVarTermIII_le {r : ℝ≥0} {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    poissonVarTermIII r a b ≤
      (115200 * exp 16) * √(a * b) * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  rw [poissonVarTermIII_eq_poissonVarTermII]
  exact poissonVarTermII_le ha hb

end

end Papers.arxiv_2207_02819
