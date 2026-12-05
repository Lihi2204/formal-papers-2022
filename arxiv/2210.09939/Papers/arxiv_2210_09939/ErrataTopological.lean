module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Abdellatif Chahbi,
   Elhoucien Elqorachi, "A variant of Wilson's functional equation on semigroups",
   arXiv:2210.09939 (v1), https://arxiv.org/abs/2210.09939. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2210_09939.Classification

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Topological Statement Discrepancy and Counterexample (`arXiv:2210.09939v1`)

This module formalizes the topological statement discrepancy in Theorem 3.3 (`\label{Th}`,
line 252) and proof (lines 416–418) of Aserrar, Chahbi, and Elqorachi (*A variant of Wilson's
functional equation on semigroups*, `arXiv:2210.09939v1`,
`youssef2.tex`):

- Section 2 defines a topological semigroup without requiring `σ` or `μ` to be continuous, yet
  Theorem 3.3 states that on any topological semigroup `S`, continuity of `f` (off Case (1))
  implies continuity of `g`, `χ`, and `χ^*`, and line 417 writes
  `g(x) = (f(x y₀) + μ(y₀) f(σ(y₀) x)) / (2 f(y₀))` (which equals `f(x) g(y₀) / f(y₀)` rather
  than solving `\eqref{A2}` at `(y₀, x)` for `g(x) = (f(y₀ x) + μ(x) f(σ(x) y₀)) / (2 f(y₀))`).
- On `ℚˣ ⊂ ℝ` (`Papers.arxiv_2210_09939.ratUnitsSubsemigroup` with the subspace topology from
  `ℝ`), taking `σ = MulEquiv.refl _`, `μ(q) = (-1) ^ padicValRat 2 q`
  (`Papers.arxiv_2210_09939.muParityTwo`), `f(q) = q` (`Papers.arxiv_2210_09939.ratIdFun`), and
  `g = Papers.arxiv_2210_09939.ratParityMean` gives a nonzero continuous solution `(f, g)` with
  `Continuous σ` whose companion `g` and twisted character `χ^*` are both discontinuous at `1`
  (`Papers.arxiv_2210_09939.erratum3_topological_counterexample`), and whose line 417 quotient
  disagrees with `g(2)` at `y₀ = 1`
  (`Papers.arxiv_2210_09939.erratum3_line417_counterexample`).
- Adding `Continuous σ` and `Continuous μ` yields the sharp repaired theorem
  `Papers.arxiv_2210_09939.erratum3_topological_repaired`.

## Main declarations

- `Papers.arxiv_2210_09939.ratUnitsSubsemigroup`,
  `Papers.arxiv_2210_09939.mem_ratUnitsSubsemigroup_iff`,
  `Papers.arxiv_2210_09939.ratUnitsOfRat`, `Papers.arxiv_2210_09939.coe_ratUnitsOfRat`,
  `Papers.arxiv_2210_09939.ratUnitsOfRat_mul`, `Papers.arxiv_2210_09939.ratUnitsVal`,
  `Papers.arxiv_2210_09939.ratUnitsVal_ne_zero`, `Papers.arxiv_2210_09939.coe_ratUnitsVal`,
  `Papers.arxiv_2210_09939.ratUnitsVal_ofRat`, `Papers.arxiv_2210_09939.ratUnitsVal_mul`,
  `Papers.arxiv_2210_09939.muParityTwo`, `Papers.arxiv_2210_09939.muParityTwo_apply`,
  `Papers.arxiv_2210_09939.ratIdFun`, `Papers.arxiv_2210_09939.ratIdFun_def`,
  `Papers.arxiv_2210_09939.ratIdFun_apply`, `Papers.arxiv_2210_09939.ratParityMean`,
  `Papers.arxiv_2210_09939.ratParityMean_def`, `Papers.arxiv_2210_09939.ratParityMean_apply`
- `Papers.arxiv_2210_09939.erratum3_topological_counterexample`,
  `Papers.arxiv_2210_09939.erratum3_line417_counterexample`,
  `Papers.arxiv_2210_09939.erratum3_topological_repaired`

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, Section 3, Theorem 3.3, line 252, and proof lines 416–418).

## Formalization Notes

- **Discrepancy 3 (Theorem 3.3, `youssef2.tex` lines 252 and 416–418)**: the topological
  continuity statement omits `Continuous σ` and `Continuous μ`, and line 417 applies `\eqref{A2}`
  at `(x, y₀)` instead of `(y₀, x)`; refuted by
  `Papers.arxiv_2210_09939.erratum3_topological_counterexample` and
  `Papers.arxiv_2210_09939.erratum3_line417_counterexample`, and repaired in
  `Papers.arxiv_2210_09939.erratum3_topological_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section Erratum3

/-- The multiplicative subsemigroup `ℚˣ ⊂ ℝ` of nonzero rational numbers inside `ℝ`, inheriting
the subspace topology from `ℝ`. -/
def ratUnitsSubsemigroup : Subsemigroup ℝ where
  carrier := {x : ℝ | ∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = x}
  mul_mem' {a b} := by
    rintro ⟨qa, hqa, rfl⟩ ⟨qb, hqb, rfl⟩
    exact ⟨qa * qb, mul_ne_zero hqa hqb, by push_cast; rfl⟩

/-- Membership characterization for `Papers.arxiv_2210_09939.ratUnitsSubsemigroup`. -/
@[simp, grind =]
theorem mem_ratUnitsSubsemigroup_iff {x : ℝ} :
    x ∈ ratUnitsSubsemigroup ↔ ∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = x :=
  Iff.rfl

/-- Embed a nonzero rational number `q : ℚ` into
`Papers.arxiv_2210_09939.ratUnitsSubsemigroup`. -/
def ratUnitsOfRat (q : ℚ) (hq : q ≠ 0) : ratUnitsSubsemigroup :=
  ⟨(q : ℝ), q, hq, rfl⟩

/-- Real coercion of `Papers.arxiv_2210_09939.ratUnitsOfRat q hq`. -/
@[simp, grind =]
theorem coe_ratUnitsOfRat (q : ℚ) (hq : q ≠ 0) :
    ((ratUnitsOfRat q hq : ratUnitsSubsemigroup) : ℝ) = (q : ℝ) :=
  rfl

/-- Multiplication in `Papers.arxiv_2210_09939.ratUnitsSubsemigroup` of rational embeddings
matches rational multiplication. -/
@[simp]
theorem ratUnitsOfRat_mul (q₁ : ℚ) (hq₁ : q₁ ≠ 0) (q₂ : ℚ) (hq₂ : q₂ ≠ 0) :
    ratUnitsOfRat q₁ hq₁ * ratUnitsOfRat q₂ hq₂ =
      ratUnitsOfRat (q₁ * q₂) (mul_ne_zero hq₁ hq₂) := by
  ext
  simp

/-- Recover the underlying nonzero rational number from an element of
`Papers.arxiv_2210_09939.ratUnitsSubsemigroup`. -/
noncomputable def ratUnitsVal (x : ratUnitsSubsemigroup) : ℚ :=
  Classical.choose x.2

/-- The rational representative `Papers.arxiv_2210_09939.ratUnitsVal x` is nonzero. -/
theorem ratUnitsVal_ne_zero (x : ratUnitsSubsemigroup) : ratUnitsVal x ≠ 0 :=
  (Classical.choose_spec x.2).1

/-- Coercing `Papers.arxiv_2210_09939.ratUnitsVal x` to `ℝ` recovers `(x : ℝ)`. -/
@[simp, grind =]
theorem coe_ratUnitsVal (x : ratUnitsSubsemigroup) : (ratUnitsVal x : ℝ) = (x : ℝ) :=
  (Classical.choose_spec x.2).2

/-- Evaluating `Papers.arxiv_2210_09939.ratUnitsVal` on
`Papers.arxiv_2210_09939.ratUnitsOfRat q hq` recovers `q`. -/
@[simp, grind =]
theorem ratUnitsVal_ofRat (q : ℚ) (hq : q ≠ 0) :
    ratUnitsVal (ratUnitsOfRat q hq) = q :=
  Rat.cast_injective (by rw [coe_ratUnitsVal, coe_ratUnitsOfRat])

/-- `Papers.arxiv_2210_09939.ratUnitsVal` preserves multiplication. -/
@[simp, grind =]
theorem ratUnitsVal_mul (x y : ratUnitsSubsemigroup) :
    ratUnitsVal (x * y) = ratUnitsVal x * ratUnitsVal y :=
  Rat.cast_injective (by
    rw [coe_ratUnitsVal, MulMemClass.coe_mul, ← coe_ratUnitsVal x, ← coe_ratUnitsVal y,
      Rat.cast_mul])

/-- The multiplicative weight `x ↦ (-1 : ℂ) ^ padicValRat 2 (ratUnitsVal x)` on
`Papers.arxiv_2210_09939.ratUnitsSubsemigroup`, recording the parity of the 2-adic
valuation. -/
noncomputable def muParityTwo : ratUnitsSubsemigroup →ₙ* ℂ where
  toFun x := (-1 : ℂ) ^ padicValRat 2 (ratUnitsVal x)
  map_mul' x y := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [ratUnitsVal_mul, padicValRat.mul (ratUnitsVal_ne_zero x) (ratUnitsVal_ne_zero y),
      zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]

/-- Pointwise evaluation of `Papers.arxiv_2210_09939.muParityTwo`. -/
@[simp, grind =]
theorem muParityTwo_apply (x : ratUnitsSubsemigroup) :
    muParityTwo x = (-1 : ℂ) ^ padicValRat 2 (ratUnitsVal x) :=
  rfl

/-- The canonical inclusion `x ↦ ((x : ℝ) : ℂ)` on
`Papers.arxiv_2210_09939.ratUnitsSubsemigroup`. -/
def ratIdFun (x : ratUnitsSubsemigroup) : ℂ :=
  ((x : ℝ) : ℂ)

/-- Definitional equality for `Papers.arxiv_2210_09939.ratIdFun`. -/
theorem ratIdFun_def :
    ratIdFun = fun x : ratUnitsSubsemigroup ↦ ((x : ℝ) : ℂ) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09939.ratIdFun`. -/
@[simp, grind =]
theorem ratIdFun_apply (x : ratUnitsSubsemigroup) :
    ratIdFun x = ((x : ℝ) : ℂ) :=
  rfl

/-- The `muParityTwo`-twisted mean `(ratIdFun + (ratIdFun)^*) / 2` on
`Papers.arxiv_2210_09939.ratUnitsSubsemigroup` with respect to `MulEquiv.refl _`. -/
noncomputable def ratParityMean (x : ratUnitsSubsemigroup) : ℂ :=
  (ratIdFun x + wilsonStar (MulEquiv.refl ratUnitsSubsemigroup) muParityTwo ratIdFun x) / 2

/-- Definitional equality for `Papers.arxiv_2210_09939.ratParityMean`. -/
theorem ratParityMean_def :
    ratParityMean = fun x : ratUnitsSubsemigroup ↦
      (ratIdFun x +
        wilsonStar (MulEquiv.refl ratUnitsSubsemigroup) muParityTwo ratIdFun x) / 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09939.ratParityMean`. -/
@[simp, grind =]
theorem ratParityMean_apply (x : ratUnitsSubsemigroup) :
    ratParityMean x =
      (ratIdFun x +
        wilsonStar (MulEquiv.refl ratUnitsSubsemigroup) muParityTwo ratIdFun x) / 2 :=
  rfl

private theorem muParityTwo_one_unit :
    muParityTwo (ratUnitsOfRat 1 one_ne_zero) = 1 := by
  simp

private theorem muParityTwo_two_unit :
    muParityTwo (ratUnitsOfRat 2 two_ne_zero) = -1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [muParityTwo_apply, ratUnitsVal_ofRat]
  have h2 : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
  rw [h2, padicValRat.self one_lt_two]
  norm_num

private theorem padicValRat_two_one_add_inv_pow (n : ℕ) :
    padicValRat 2 (((2 ^ (2 * n + 1) + 1 : ℕ) : ℚ) / ((2 ^ (2 * n + 1) : ℕ) : ℚ)) =
      -(2 * (n : ℤ) + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnum_ne : ((2 ^ (2 * n + 1) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hden_ne : ((2 ^ (2 * n + 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  rw [padicValRat.div hnum_ne hden_ne, padicValRat.of_nat, padicValRat.of_nat]
  have hnotdvd : ¬ 2 ∣ (2 ^ (2 * n + 1) + 1) := by
    intro hdvd
    have hpow_dvd : 2 ∣ 2 ^ (2 * n + 1) := dvd_pow_self 2 (Nat.succ_ne_zero _)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right hpow_dvd).mp hdvd
    omega
  rw [multiplicity_eq_zero_of_not_dvd hnotdvd, Nat.multiplicity_prime_pow]
  push_cast
  ring

private theorem neg_one_zpow_neg_two_mul_add_one (n : ℕ) :
    (-1 : ℂ) ^ (-(2 * (n : ℤ) + 1)) = -1 := by
  have hpow : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [zpow_neg, show (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, hpow]
  norm_num

/-- Counterexample showing that without `Continuous μ` (and `Continuous σ`), continuity of `f`
and `σ` does not imply continuity of `g` or `wilsonStar σ μ f` for nonzero solutions of
`Papers.arxiv_2210_09939.IsWilsonVariant`: on `ℚˣ ⊂ ℝ`
(`Papers.arxiv_2210_09939.ratUnitsSubsemigroup` with the subspace topology),
`σ = MulEquiv.refl _`, `μ = Papers.arxiv_2210_09939.muParityTwo`,
`f = Papers.arxiv_2210_09939.ratIdFun`, and `g = Papers.arxiv_2210_09939.ratParityMean`
satisfy `Continuous σ`, `Continuous f`, `f ≠ 0`, `g ≠ 0`, and
`Papers.arxiv_2210_09939.IsWilsonVariant`, yet both `g` and `wilsonStar σ μ f` are
discontinuous. -/
theorem erratum3_topological_counterexample :
    (∀ x : ratUnitsSubsemigroup, muParityTwo (x * MulEquiv.refl ratUnitsSubsemigroup x) = 1) ∧
    Continuous (MulEquiv.refl ratUnitsSubsemigroup) ∧
    Continuous ratIdFun ∧
    ratIdFun ≠ 0 ∧
    ratParityMean ≠ 0 ∧
    IsWilsonVariant (MulEquiv.refl ratUnitsSubsemigroup) muParityTwo ratIdFun ratParityMean ∧
    ¬ Continuous ratParityMean ∧
    ¬ Continuous (wilsonStar (MulEquiv.refl ratUnitsSubsemigroup) muParityTwo ratIdFun) := by
  have hmu : ∀ x : ratUnitsSubsemigroup,
      muParityTwo (x * MulEquiv.refl ratUnitsSubsemigroup x) = 1 := by
    intro x
    rw [MulEquiv.coe_refl, id_eq, map_mul, muParityTwo_apply,
      ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      show padicValRat 2 (ratUnitsVal x) + padicValRat 2 (ratUnitsVal x) =
        2 * padicValRat 2 (ratUnitsVal x) by ring,
      zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hσ_cont : Continuous (MulEquiv.refl ratUnitsSubsemigroup) := continuous_id
  have hf_cont : Continuous ratIdFun := by
    rw [ratIdFun_def]
    exact Complex.continuous_ofReal.comp continuous_subtype_val
  have hf_ne : ratIdFun ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (ratUnitsOfRat 1 one_ne_zero)
    simp only [ratIdFun_apply, coe_ratUnitsOfRat, Rat.cast_one, Complex.ofReal_one,
      Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hmean_one : ratParityMean (ratUnitsOfRat 1 one_ne_zero) = 1 := by
    simp only [ratParityMean_apply, wilsonStar_apply, MulEquiv.coe_refl, id_eq,
      muParityTwo_one_unit, ratIdFun_apply, coe_ratUnitsOfRat, Rat.cast_one, Complex.ofReal_one]
    norm_num
  have hg_ne : ratParityMean ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (ratUnitsOfRat 1 one_ne_zero)
    rw [hmean_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hwilson :
      IsWilsonVariant (MulEquiv.refl ratUnitsSubsemigroup) muParityTwo ratIdFun ratParityMean := by
    rw [isWilsonVariant_iff]
    intro x y
    simp only [ratParityMean_apply, wilsonStar_apply, MulEquiv.coe_refl, id_eq, ratIdFun_apply,
      MulMemClass.coe_mul, Complex.ofReal_mul]
    ring
  let qSeq : ℕ → ℚ := fun n ↦ ((2 ^ (2 * n + 1) + 1 : ℕ) : ℚ) / ((2 ^ (2 * n + 1) : ℕ) : ℚ)
  have hqSeq_ne : ∀ n : ℕ, qSeq n ≠ 0 := fun n ↦
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))
  let xSeq : ℕ → ratUnitsSubsemigroup := fun n ↦ ratUnitsOfRat (qSeq n) (hqSeq_ne n)
  have hxSeq_real : ∀ n : ℕ, (xSeq n : ℝ) = 1 + (2 : ℝ)⁻¹ ^ (2 * n + 1) := by
    intro n
    simp only [xSeq, qSeq, coe_ratUnitsOfRat, Rat.cast_div, Rat.cast_natCast]
    push_cast
    have hpow_ne : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [inv_pow, add_div, div_self hpow_ne, one_div]
  have htend_xSeq :
      Filter.Tendsto xSeq Filter.atTop (nhds (ratUnitsOfRat 1 one_ne_zero)) := by
    rw [tendsto_subtype_rng, coe_ratUnitsOfRat, Rat.cast_one]
    have hpow_tend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hidx : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hsum :
        Filter.Tendsto (fun n : ℕ ↦ 1 + (2 : ℝ)⁻¹ ^ (2 * n + 1)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (hpow_tend.comp hidx)
    rw [add_zero] at hsum
    exact hsum.congr fun n ↦ (hxSeq_real n).symm
  have hmu_xSeq : ∀ n : ℕ, muParityTwo (xSeq n) = -1 := by
    intro n
    simp only [xSeq, muParityTwo_apply, ratUnitsVal_ofRat]
    rw [padicValRat_two_one_add_inv_pow n, neg_one_zpow_neg_two_mul_add_one n]
  have hmean_xSeq : ∀ n : ℕ, ratParityMean (xSeq n) = 0 := by
    intro n
    simp only [ratParityMean_apply, wilsonStar_apply, MulEquiv.coe_refl, id_eq, hmu_xSeq n]
    ring
  have hnot_mean : ¬ Continuous ratParityMean := by
    intro hcont
    have htend_val :
        Filter.Tendsto (fun n : ℕ ↦ ratParityMean (xSeq n)) Filter.atTop (nhds 1) := by
      have h := hcont.continuousAt.tendsto.comp htend_xSeq
      simpa only [Function.comp_def, hmean_one] using h
    have htend_zero :
        Filter.Tendsto (fun n : ℕ ↦ ratParityMean (xSeq n)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr fun n ↦ (hmean_xSeq n).symm
    exact zero_ne_one (tendsto_nhds_unique htend_zero htend_val)
  have hnot_star :
      ¬ Continuous (wilsonStar (MulEquiv.refl ratUnitsSubsemigroup) muParityTwo ratIdFun) := by
    intro hstar
    apply hnot_mean
    rw [ratParityMean_def]
    exact (hf_cont.add hstar).div_const 2
  exact ⟨hmu, hσ_cont, hf_cont, hf_ne, hg_ne, hwilson, hnot_mean, hnot_star⟩

/-- Counterexample refuting the quotient formula `g x = (f (x * y₀) + μ y₀ * f (σ y₀ * x)) /
(2 * f y₀)` for solutions of `Papers.arxiv_2210_09939.IsWilsonVariant`: at `y₀ = 1` and `x = 2`
on `Papers.arxiv_2210_09939.ratUnitsSubsemigroup`, the quotient evaluates to `2` whereas
`Papers.arxiv_2210_09939.ratParityMean 2 = 0`. -/
theorem erratum3_line417_counterexample :
    ratIdFun (ratUnitsOfRat 1 one_ne_zero) ≠ 0 ∧
      (ratIdFun (ratUnitsOfRat 2 two_ne_zero * ratUnitsOfRat 1 one_ne_zero) +
        muParityTwo (ratUnitsOfRat 1 one_ne_zero) *
          ratIdFun (MulEquiv.refl ratUnitsSubsemigroup (ratUnitsOfRat 1 one_ne_zero) *
            ratUnitsOfRat 2 two_ne_zero)) /
        (2 * ratIdFun (ratUnitsOfRat 1 one_ne_zero)) ≠
        ratParityMean (ratUnitsOfRat 2 two_ne_zero) := by
  refine ⟨?_, ?_⟩
  · simp only [ratIdFun_apply, coe_ratUnitsOfRat, Rat.cast_one, Complex.ofReal_one]
    exact one_ne_zero
  · simp only [ratUnitsOfRat_mul, mul_one, one_mul, MulEquiv.coe_refl, id_eq, ratIdFun_apply,
      coe_ratUnitsOfRat, Rat.cast_ofNat, Complex.ofReal_ofNat, Rat.cast_one, Complex.ofReal_one,
      ratParityMean_apply, wilsonStar_apply, muParityTwo_one_unit, muParityTwo_two_unit]
    norm_num

/-- Sharp repaired topological regularity statement: on a topological semigroup `S` with
continuous automorphism `σ : S ≃* S` and continuous multiplicative weight `μ : S →ₙ* ℂ` satisfying
`μ (x * σ x) = 1`, any solution `(f, g)` of `Papers.arxiv_2210_09939.IsWilsonVariant σ μ f g`
with `f ≠ 0` and `Continuous f` has `Continuous g` (by
`Papers.arxiv_2210_09939.continuous_right_of_isWilsonVariant`), and whenever `g ≠ 0` the Case (2)
or Case (3) classification functions are likewise continuous (by
`Papers.arxiv_2210_09939.continuous_classification_of_isWilsonVariant`). -/
theorem erratum3_topological_repaired {S : Type*} [Semigroup S] [TopologicalSpace S]
    [ContinuousMul S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    (hμ : ∀ x : S, μ (x * σ x) = 1) (hσ : Continuous σ) (hμ_cont : Continuous μ)
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (hf : f ≠ 0) (hf_cont : Continuous f) :
    Continuous g ∧
      (g ≠ 0 →
        (∃ (χ : S → ℂ) (α β : ℂ),
          IsMultiplicative χ ∧ χ ≠ 0 ∧ (α ≠ 0 ∨ β ≠ 0) ∧ wilsonStar σ μ χ ≠ χ ∧
          (β ≠ 0 → ∀ x : S, χ (σ (σ x)) = χ x) ∧
          (∀ x : S, f x = α * χ x + β * wilsonStar σ μ χ x) ∧
          (∀ x : S, g x = (χ x + wilsonStar σ μ χ x) / 2) ∧
          Continuous χ ∧ Continuous (wilsonStar σ μ χ)) ∨
        (∃ (χ : S → ℂ) (hχ : IsMultiplicative χ) (c : ℂ)
          (A : nonZeroSubsemigroup χ hχ → ℂ) (ρ : primeLayer χ → ℂ),
          χ ≠ 0 ∧ IsMulAdditive A ∧ wilsonStar σ μ χ = χ ∧
          (∀ (u : S) (hu : u ∉ zeroIdeal χ) (hsu : σ u ∉ zeroIdeal χ),
            A ⟨σ u, hsu⟩ = -A ⟨u, hu⟩) ∧
          (c ≠ 0 ∨ A ≠ 0 ∨ ρ ≠ 0) ∧
          (∀ (p : S) (hp : p ∈ primeLayer χ) (hsp : σ p ∈ primeLayer χ),
            μ p * ρ ⟨σ p, hsp⟩ = -ρ ⟨p, hp⟩) ∧
          g = χ ∧
          (∀ x : S, f x = @dite _ (x ∉ zeroIdeal χ) (Classical.propDecidable _)
            (fun hx ↦ χ x * (c + A ⟨x, hx⟩))
            (fun _ ↦ @dite _ (x ∈ primeLayer χ) (Classical.propDecidable _)
              (fun hp ↦ ρ ⟨x, hp⟩) (fun _ ↦ 0))) ∧
          (∀ (p : S) (hp : p ∈ primeLayer χ) (u v : S) (hu : u ∉ zeroIdeal χ)
            (hv : v ∉ zeroIdeal χ),
            ρ ⟨u * p, mul_mem_primeLayer_left (hχ := hχ) hu hp⟩ = ρ ⟨p, hp⟩ * χ u ∧
            ρ ⟨p * v, mul_mem_primeLayer_right (hχ := hχ) hp hv⟩ = ρ ⟨p, hp⟩ * χ v ∧
            ρ ⟨u * p * v, mul_mem_primeLayer_both (hχ := hχ) hu hp hv⟩ =
              ρ ⟨p, hp⟩ * χ (u * v)) ∧
          (∀ x ∉ zeroIdeal χ, ∀ y ∈ zeroIdeal χ \ primeLayer χ,
            f (x * y) = 0 ∧ f (y * x) = 0) ∧
          Continuous χ ∧ Continuous (wilsonStar σ μ χ) ∧ Continuous A ∧ Continuous ρ)) :=
  ⟨continuous_right_of_isWilsonVariant hfg hf hσ hμ_cont hf_cont,
    fun hg ↦ (continuous_classification_of_isWilsonVariant hμ hσ hμ_cont hfg hf hg hf_cont).2⟩

end Erratum3

end Papers.arxiv_2210_09939
