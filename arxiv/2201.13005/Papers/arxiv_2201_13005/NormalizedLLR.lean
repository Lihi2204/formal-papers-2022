module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Watanabe, "On Sub-optimality of Random
   Binning for Distributed Hypothesis Testing", arXiv:2201.13005 (v2),
   https://arxiv.org/abs/2201.13005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents
public import PaperLib.InformationTheory.Entropy.DistributedTesting.Marginals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.InformationTheory.Entropy.DistributedTesting.IProjection

/-!
# Normalized Log-Likelihood Ratio and No-Quantization Conditions

This module formalizes Section III ("On Evaluation of SHA Scheme") of Shun Watanabe, *"On
Sub-optimality of Random Binning for Distributed Hypothesis Testing"* (`arXiv:2201.13005v2`),
under standard Lean axioms:

1. **Normalized log-likelihood ratio (`normalizedLLR`)**: for joint distributions `P, Q` on
   `X × Y` and a reference symbol `y₀ : Y`, the row-normalized log-likelihood ratio
   $\hat{\Lambda}(x, y) = \log \frac{P(x, y)}{Q(x, y)} - \log \frac{P(x, y_0)}{Q(x, y_0)}$
   (`normalizedLLR_def`, `normalizedLLR_ref_eq_zero`, `normalizedLLR_eq_iff`).
2. **Necessity of no quantization and disjoint-support SHA equivalence**: under full support of `P`
   and `Q`, if all rows `normalizedLLR P Q y₀ x` are pairwise distinct, then any test channel `W`
   attaining `hanExponent P Q W = klDiv P.toMeasure Q.toMeasure` (or
   `shaExponent P Q W R = klDiv P.toMeasure Q.toMeasure`) cannot assign positive probability to two
   distinct source symbols `x ≠ x'` under the same auxiliary symbol `u`
   (`no_quantization_of_hanExponent_eq_klDiv`, `no_quantization_of_shaExponent_eq_klDiv`), and
   hence its Shimokawa–Han–Amari exponent coincides with the unquantized binning exponent
   (`shaExponent_eq_binningExponent_of_shaExponent_eq_klDiv`).
3. **Pythagorean identity and lossless merging**: merging source symbols `x` with identical rows
   `normalizedLLR P Q y₀ x` via `κ : X → U` yields Csiszár's Pythagorean identity
   (`pythagorean_of_merged_normalizedLLR`) and achieves
   `hanExponent P Q (fun x ↦ PMF.pure (κ x)) = klDiv P.toMeasure Q.toMeasure`
   (`hanExponent_eq_klDiv_of_merged_normalizedLLR`).
4. **3×3 counterexample**: explicit distributions `counterexampleP` and `counterexampleQ` on
   `Fin 3 × Fin 3` whose unnormalized log-likelihood ratio rows are pairwise distinct, while rows
   `1` and `2` of `normalizedLLR counterexampleP counterexampleQ 0` agree and merge losslessly
   (`counterexample_hanExponent_merged_eq_klDiv`).
5. **Block log-likelihood ratio invariance**: for sequences `x, x' : Fin n → X` with
   componentwise equal rows of `normalizedLLR`, the difference
   `blockLLR P Q n x y - blockLLR P Q n x' y` is independent of `y`
   (`blockLLR_sub_eq_of_normalizedLLR_eq`).

## Main declarations

- `Papers.arxiv_2201_13005.normalizedLLR`
- `Papers.arxiv_2201_13005.no_quantization_of_hanExponent_eq_klDiv`
- `Papers.arxiv_2201_13005.no_quantization_of_shaExponent_eq_klDiv`
- `Papers.arxiv_2201_13005.shaExponent_eq_binningExponent_of_shaExponent_eq_klDiv`
- `Papers.arxiv_2201_13005.pythagorean_of_merged_normalizedLLR`
- `Papers.arxiv_2201_13005.hanExponent_eq_klDiv_of_merged_normalizedLLR`
- `Papers.arxiv_2201_13005.counterexampleP`, `Papers.arxiv_2201_13005.counterexampleQ`,
  `Papers.arxiv_2201_13005.counterexample_hanExponent_merged_eq_klDiv`
- `Papers.arxiv_2201_13005.blockLLR`,
  `Papers.arxiv_2201_13005.blockLLR_sub_eq_of_normalizedLLR_eq`

## Source correspondence

Formalizes `isit2022hypo.tex` (`arXiv:2201.13005v2`), Section III,
eqs. (3)–(6), Proposition 1, Footnote 2, Proposition 2, the $3 \times 3$ counterexample, and
Remark 3.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2201_13005

private lemma pmf_toReal_pos {α : Type*} {P : PMF α} {a : α} (ha : P a ≠ 0) :
    0 < (P a).toReal :=
  ENNReal.toReal_pos ha (P.apply_ne_top a)

private lemma ratio_jointWithChannel_eq {U X Y : Type*}
    (P Q : PMF (X × Y)) (W : X → PMF U) (u : U) (x : X) (y : Y) (hw : W x u ≠ 0) :
    (jointWithChannel P W (u, x, y)).toReal / (jointWithChannel Q W (u, x, y)).toReal =
      (P (x, y)).toReal / (Q (x, y)).toReal := by
  rw [jointWithChannel_apply, jointWithChannel_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hwne : (W x u).toReal ≠ 0 := (pmf_toReal_pos hw).ne'
  field_simp

/-! ### Normalized log-likelihood ratio -/

section NormalizedLLR

/-- Row-normalized log-likelihood ratio $\hat{\Lambda}(x, y)$ relative to reference symbol
`y₀ : Y`: $\log(P(x, y) / Q(x, y)) - \log(P(x, y_0) / Q(x, y_0))$. -/
@[expose] def normalizedLLR {X Y : Type*} (P Q : PMF (X × Y)) (y₀ : Y) (x : X) (y : Y) : ℝ :=
  Real.log ((P (x, y)).toReal / (Q (x, y)).toReal) -
    Real.log ((P (x, y₀)).toReal / (Q (x, y₀)).toReal)

/-- Definitional unfolding of `normalizedLLR`. -/
lemma normalizedLLR_def {X Y : Type*} (P Q : PMF (X × Y)) (y₀ : Y) (x : X) (y : Y) :
    normalizedLLR P Q y₀ x y =
      Real.log ((P (x, y)).toReal / (Q (x, y)).toReal) -
        Real.log ((P (x, y₀)).toReal / (Q (x, y₀)).toReal) := rfl

/-- Evaluating `normalizedLLR P Q y₀ x` at the reference symbol `y₀` gives `0`. -/
@[simp, grind =]
theorem normalizedLLR_ref_eq_zero {X Y : Type*} (P Q : PMF (X × Y)) (y₀ : Y) (x : X) :
    normalizedLLR P Q y₀ x y₀ = 0 := by
  rw [normalizedLLR_def, sub_self]

/-- Under full support of `P` and `Q`, two rows `normalizedLLR P Q y₀ x` and
`normalizedLLR P Q y₀ x'` agree if and only if their likelihood ratios relative to `y₀` have
equal cross-products for every `y : Y`. -/
theorem normalizedLLR_eq_iff {X Y : Type*} {P Q : PMF (X × Y)}
    (hP : ∀ z, P z ≠ 0) (hQ : ∀ z, Q z ≠ 0) (y₀ : Y) (x x' : X) :
    normalizedLLR P Q y₀ x = normalizedLLR P Q y₀ x' ↔
      ∀ y : Y,
        (P (x, y)).toReal * (Q (x, y₀)).toReal * (Q (x', y)).toReal * (P (x', y₀)).toReal =
          (Q (x, y)).toReal * (P (x, y₀)).toReal * (P (x', y)).toReal * (Q (x', y₀)).toReal := by
  rw [funext_iff]
  refine forall_congr' fun y ↦ ?_
  have hpxy : 0 < (P (x, y)).toReal := pmf_toReal_pos (hP (x, y))
  have hqxy : 0 < (Q (x, y)).toReal := pmf_toReal_pos (hQ (x, y))
  have hpx0 : 0 < (P (x, y₀)).toReal := pmf_toReal_pos (hP (x, y₀))
  have hqx0 : 0 < (Q (x, y₀)).toReal := pmf_toReal_pos (hQ (x, y₀))
  have hpx'y : 0 < (P (x', y)).toReal := pmf_toReal_pos (hP (x', y))
  have hqx'y : 0 < (Q (x', y)).toReal := pmf_toReal_pos (hQ (x', y))
  have hpx'0 : 0 < (P (x', y₀)).toReal := pmf_toReal_pos (hP (x', y₀))
  have hqx'0 : 0 < (Q (x', y₀)).toReal := pmf_toReal_pos (hQ (x', y₀))
  have hr1 : 0 < (P (x, y)).toReal / (Q (x, y)).toReal := div_pos hpxy hqxy
  have hr2 : 0 < (P (x, y₀)).toReal / (Q (x, y₀)).toReal := div_pos hpx0 hqx0
  have hr3 : 0 < (P (x', y)).toReal / (Q (x', y)).toReal := div_pos hpx'y hqx'y
  have hr4 : 0 < (P (x', y₀)).toReal / (Q (x', y₀)).toReal := div_pos hpx'0 hqx'0
  rw [normalizedLLR_def, normalizedLLR_def,
    ← Real.log_div hr1.ne' hr2.ne', ← Real.log_div hr3.ne' hr4.ne',
    Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (div_pos hr1 hr2))
      (Set.mem_Ioi.mpr (div_pos hr3 hr4)),
    div_div_div_eq, div_div_div_eq,
    div_eq_div_iff (mul_pos hqxy hpx0).ne' (mul_pos hqx'y hpx'0).ne']
  constructor <;> intro h <;> linarith

end NormalizedLLR

/-! ### Necessity of no quantization -/

section NoQuantization

/-- Suppose `P` and `Q` have full support and all rows `normalizedLLR P Q y₀ x` are pairwise
distinct. If a test channel `W` achieves Han's exponent
`hanExponent P Q W = klDiv P.toMeasure Q.toMeasure`, then for every `u : U` and `x ≠ x'`,
`W x u * W x' u = 0` (no two distinct source symbols share a quantization symbol `u`). -/
theorem no_quantization_of_hanExponent_eq_klDiv
    {U X Y : Type*} [Finite U] [Finite X] [Finite Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P Q : PMF (X × Y)} (hP : ∀ z, P z ≠ 0) (hQ : ∀ z, Q z ≠ 0)
    (y₀ : Y) (hDistinct : ∀ x x' : X, x ≠ x' → normalizedLLR P Q y₀ x ≠ normalizedLLR P Q y₀ x')
    {W : X → PMF U} (hAttain : hanExponent P Q W = klDiv P.toMeasure Q.toMeasure)
    (u : U) {x x' : X} (hxx' : x ≠ x') :
    W x u * W x' u = 0 := by
  let P_UXY := jointWithChannel P W
  let Q_UXY := jointWithChannel Q W
  have hSupp : ∀ z : U × X × Y, P_UXY z ≠ 0 ↔ Q_UXY z ≠ 0 := by
    rintro ⟨u₁, x₁, y₁⟩
    simp only [P_UXY, Q_UXY, jointWithChannel_apply, mul_ne_zero_iff, hP (x₁, y₁), hQ (x₁, y₁),
      ne_eq, not_false_eq_true, true_and]
  have hMin : ∀ P' : PMF (U × X × Y), (∀ z, P' z ≠ 0 → P_UXY z ≠ 0) →
      P'.map (fun z ↦ (z.1, z.2.1)) = P_UXY.map (fun z ↦ (z.1, z.2.1)) →
      P'.map (fun z ↦ (z.1, z.2.2)) = P_UXY.map (fun z ↦ (z.1, z.2.2)) →
      klDiv P_UXY.toMeasure Q_UXY.toMeasure ≤ klDiv P'.toMeasure Q_UXY.toMeasure := by
    intro P' _ hux huy
    have hmem : P' ∈ hanConstraintSet P W := by
      rw [mem_hanConstraintSet_iff, marginalUX_def, marginalUX_def, marginalUY_def, marginalUY_def]
      exact ⟨hux, huy⟩
    have hle : hanExponent P Q W ≤ klDiv P'.toMeasure Q_UXY.toMeasure := by
      rw [hanExponent_def]
      exact iInf₂_le P' hmem
    rwa [hAttain, ← klDiv_jointWithChannel P Q W] at hle
  obtain ⟨g₁, g₂, hAdd⟩ := log_div_eq_add_of_isMinOn_klDiv_marginals P_UXY Q_UXY hSupp hMin
  by_contra hmul
  rw [mul_eq_zero] at hmul
  push Not at hmul
  obtain ⟨hwx, hwx'⟩ := hmul
  have hRowEq : normalizedLLR P Q y₀ x = normalizedLLR P Q y₀ x' := by
    ext y
    have hPxy : P_UXY (u, x, y) ≠ 0 := by
      simp [P_UXY, jointWithChannel_apply, hP (x, y), hwx]
    have hPx0 : P_UXY (u, x, y₀) ≠ 0 := by
      simp [P_UXY, jointWithChannel_apply, hP (x, y₀), hwx]
    have hPx'y : P_UXY (u, x', y) ≠ 0 := by
      simp [P_UXY, jointWithChannel_apply, hP (x', y), hwx']
    have hPx'0 : P_UXY (u, x', y₀) ≠ 0 := by
      simp [P_UXY, jointWithChannel_apply, hP (x', y₀), hwx']
    have h1 := hAdd u x y hPxy
    have h2 := hAdd u x y₀ hPx0
    have h3 := hAdd u x' y hPx'y
    have h4 := hAdd u x' y₀ hPx'0
    rw [ratio_jointWithChannel_eq P Q W u x y hwx] at h1
    rw [ratio_jointWithChannel_eq P Q W u x y₀ hwx] at h2
    rw [ratio_jointWithChannel_eq P Q W u x' y hwx'] at h3
    rw [ratio_jointWithChannel_eq P Q W u x' y₀ hwx'] at h4
    rw [normalizedLLR_def, normalizedLLR_def, h1, h2, h3, h4]
    ring
  exact hDistinct x x' hxx' hRowEq

/-- Equivalent real-valued form of `no_quantization_of_hanExponent_eq_klDiv`: under the same
hypotheses, `¬ (0 < (W x u).toReal * (W x' u).toReal)`. -/
theorem not_pos_toReal_mul_of_hanExponent_eq_klDiv
    {U X Y : Type*} [Finite U] [Finite X] [Finite Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P Q : PMF (X × Y)} (hP : ∀ z, P z ≠ 0) (hQ : ∀ z, Q z ≠ 0)
    (y₀ : Y) (hDistinct : ∀ x x' : X, x ≠ x' → normalizedLLR P Q y₀ x ≠ normalizedLLR P Q y₀ x')
    {W : X → PMF U} (hAttain : hanExponent P Q W = klDiv P.toMeasure Q.toMeasure)
    (u : U) {x x' : X} (hxx' : x ≠ x') :
    ¬ (0 < (W x u).toReal * (W x' u).toReal) := by
  have h0 := no_quantization_of_hanExponent_eq_klDiv hP hQ y₀ hDistinct hAttain u hxx'
  rw [← ENNReal.toReal_mul, h0, ENNReal.toReal_zero]
  exact lt_irrefl 0

/-- No-quantization necessity for the Shimokawa–Han–Amari exponent: if
`shaExponent P Q W R = klDiv P.toMeasure Q.toMeasure` under full support and pairwise distinct
rows of `normalizedLLR P Q y₀`, then `W x u * W x' u = 0` for all `u` and `x ≠ x'`. -/
theorem no_quantization_of_shaExponent_eq_klDiv
    {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P Q : PMF (X × Y)} (hP : ∀ z, P z ≠ 0) (hQ : ∀ z, Q z ≠ 0)
    (y₀ : Y) (hDistinct : ∀ x x' : X, x ≠ x' → normalizedLLR P Q y₀ x ≠ normalizedLLR P Q y₀ x')
    {W : X → PMF U} {R : ℝ} (hAttain : shaExponent P Q W R = klDiv P.toMeasure Q.toMeasure)
    (u : U) {x x' : X} (hxx' : x ≠ x') :
    W x u * W x' u = 0 := by
  have hHan : hanExponent P Q W = klDiv P.toMeasure Q.toMeasure :=
    le_antisymm (hanExponent_le_klDiv P Q W)
      (hAttain.symm.trans_le (shaExponent_le_hanExponent P Q W R))
  exact no_quantization_of_hanExponent_eq_klDiv hP hQ y₀ hDistinct hHan u hxx'

/-- Under full support and pairwise distinct rows of `normalizedLLR P Q y₀`, any test channel
`W` attaining `shaExponent P Q W R = klDiv P.toMeasure Q.toMeasure` yields the same exponent as
the unquantized binning exponent: `shaExponent P Q W R = binningExponent P Q R`. -/
theorem shaExponent_eq_binningExponent_of_shaExponent_eq_klDiv
    {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P Q : PMF (X × Y)} (hP : ∀ z, P z ≠ 0) (hQ : ∀ z, Q z ≠ 0)
    (y₀ : Y) (hDistinct : ∀ x x' : X, x ≠ x' → normalizedLLR P Q y₀ x ≠ normalizedLLR P Q y₀ x')
    {W : X → PMF U} {R : ℝ} (hAttain : shaExponent P Q W R = klDiv P.toMeasure Q.toMeasure) :
    shaExponent P Q W R = binningExponent P Q R :=
  shaExponent_of_mul_eq_zero P Q W R
    (no_quantization_of_shaExponent_eq_klDiv hP hQ y₀ hDistinct hAttain)

end NoQuantization

/-! ### Pythagorean identity and lossless merging -/

section MergedQuantization

/-- **Pythagorean identity**: if `P` and `Q` have full support and `κ : X → U` merges precisely
the source symbols having identical rows of `normalizedLLR P Q y₀`, then every
`P' : PMF (U × X × Y)` matching the `(U, X)`- and `(U, Y)`-marginals of
`jointWithChannel P (fun x ↦ PMF.pure (κ x))` satisfies Csiszár's Pythagorean identity. -/
theorem pythagorean_of_merged_normalizedLLR
    {U X Y : Type*} [Finite U] [Finite X] [Finite Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P Q : PMF (X × Y)} (hP : ∀ z, P z ≠ 0) (hQ : ∀ z, Q z ≠ 0)
    (y₀ : Y) {κ : X → U}
    (hκ : ∀ x x' : X, κ x = κ x' ↔ normalizedLLR P Q y₀ x = normalizedLLR P Q y₀ x')
    {P' : PMF (U × X × Y)}
    (hux : marginalUX P' = marginalUX (jointWithChannel P fun x ↦ PMF.pure (κ x)))
    (huy : marginalUY P' = marginalUY (jointWithChannel P fun x ↦ PMF.pure (κ x))) :
    klDiv P'.toMeasure (jointWithChannel Q fun x ↦ PMF.pure (κ x)).toMeasure =
      klDiv P'.toMeasure (jointWithChannel P fun x ↦ PMF.pure (κ x)).toMeasure +
        klDiv (jointWithChannel P fun x ↦ PMF.pure (κ x)).toMeasure
          (jointWithChannel Q fun x ↦ PMF.pure (κ x)).toMeasure := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  have _ : Nonempty X := ⟨P.support_nonempty.some.1⟩
  let W : X → PMF U := fun x ↦ PMF.pure (κ x)
  let P_UXY := jointWithChannel P W
  let Q_UXY := jointWithChannel Q W
  have hPQ : ∀ z : U × X × Y, P_UXY z ≠ 0 → Q_UXY z ≠ 0 := by
    rintro ⟨u, x, y⟩ hz
    simp only [P_UXY, Q_UXY, jointWithChannel_apply, mul_ne_zero_iff] at hz ⊢
    exact ⟨hQ (x, y), hz.2⟩
  have hP'P : ∀ z : U × X × Y, P' z ≠ 0 → P_UXY z ≠ 0 := by
    rintro ⟨u, x, y⟩ hz
    have hux_ne : marginalUX P' (u, x) ≠ 0 := by
      by_contra h0
      rw [marginalUX_apply, Finset.sum_eq_zero_iff] at h0
      exact hz (h0 y (Finset.mem_univ y))
    rw [hux, marginalUX_jointWithChannel_apply, mul_ne_zero_iff] at hux_ne
    simp only [P_UXY, jointWithChannel_apply, mul_ne_zero_iff]
    exact ⟨hP (x, y), hux_ne.2⟩
  let xRep : U → X := fun u ↦
    if hu : ∃ x : X, κ x = u then Classical.choose hu else Classical.arbitrary X
  have hxRep : ∀ {u : U} {x : X}, κ x = u → κ (xRep u) = u := by
    intro u x hxu
    have hu : ∃ x' : X, κ x' = u := ⟨x, hxu⟩
    simp only [xRep, hu, ↓reduceDIte]
    exact Classical.choose_spec hu
  let g₁ : U × X → ℝ := fun ux ↦ Real.log ((P (ux.2, y₀)).toReal / (Q (ux.2, y₀)).toReal)
  let g₂ : U × Y → ℝ := fun uy ↦ normalizedLLR P Q y₀ (xRep uy.1) uy.2
  let f : (U × X) ⊕ (U × Y) → U × X × Y → ℝ
    | Sum.inl ux, z => if (z.1, z.2.1) = ux then 1 else 0
    | Sum.inr uy, z => if (z.1, z.2.2) = uy then 1 else 0
  let θ : (U × X) ⊕ (U × Y) → ℝ
    | Sum.inl ux => g₁ ux
    | Sum.inr uy => g₂ uy
  have hExp : ∀ z : U × X × Y, P_UXY z ≠ 0 →
      Real.log ((P_UXY z).toReal / (Q_UXY z).toReal) = 0 + ∑ i, θ i * f i z := by
    rintro ⟨u, x, y⟩ hz
    simp only [P_UXY, jointWithChannel_apply, W, mul_ne_zero_iff] at hz
    have hux_eq : κ x = u := by
      by_contra hne
      exact hz.2 (PMF.pure_apply_of_ne (κ x) u (Ne.symm hne))
    have hrow : normalizedLLR P Q y₀ x = normalizedLLR P Q y₀ (xRep u) :=
      (hκ x (xRep u)).mp (hux_eq.trans (hxRep hux_eq).symm)
    have hrow_y : normalizedLLR P Q y₀ x y = g₂ (u, y) := congrFun hrow y
    have hlog : Real.log ((P_UXY (u, x, y)).toReal / (Q_UXY (u, x, y)).toReal) =
        g₁ (u, x) + g₂ (u, y) := by
      rw [ratio_jointWithChannel_eq P Q W u x y hz.2, ← hrow_y, normalizedLLR_def]
      dsimp [g₁]
      ring
    rw [hlog, zero_add, Fintype.sum_sum_type]
    have hsum1 :
        (∑ ux : U × X, θ (Sum.inl ux) * f (Sum.inl ux) (u, x, y)) = g₁ (u, x) := by
      simp [f, θ]
    have hsum2 :
        (∑ uy : U × Y, θ (Sum.inr uy) * f (Sum.inr uy) (u, x, y)) = g₂ (u, y) := by
      simp [f, θ]
    rw [hsum1, hsum2]
  have hMom : ∀ i : (U × X) ⊕ (U × Y),
      ∑ z : U × X × Y, (P' z).toReal * f i z = ∑ z : U × X × Y, (P_UXY z).toReal * f i z := by
    rintro (⟨u, x⟩ | ⟨u, y⟩)
    · have hux_pt : (marginalUX P' (u, x)).toReal = (marginalUX P_UXY (u, x)).toReal := by
        rw [hux]
      rw [marginalUX_apply, marginalUX_apply,
        ENNReal.toReal_sum (fun y' _ ↦ P'.apply_ne_top (u, x, y')),
        ENNReal.toReal_sum (fun y' _ ↦ P_UXY.apply_ne_top (u, x, y'))] at hux_pt
      simp_rw [Fintype.sum_prod_type (γ := ℝ), f, mul_ite, mul_one, mul_zero,
        Prod.mk.injEq, ite_and]
      have hleft :
          (∑ u' : U, ∑ x' : X, ∑ y' : Y,
            if u' = u then if x' = x then (P' (u', x', y')).toReal else 0 else 0) =
          ∑ y' : Y, (P' (u, x, y')).toReal := by
        rw [Fintype.sum_eq_single u]
        · simp
        · intro u' hu'; simp [hu']
      have hright :
          (∑ u' : U, ∑ x' : X, ∑ y' : Y,
            if u' = u then if x' = x then (P_UXY (u', x', y')).toReal else 0 else 0) =
          ∑ y' : Y, (P_UXY (u, x, y')).toReal := by
        rw [Fintype.sum_eq_single u]
        · simp
        · intro u' hu'; simp [hu']
      rw [hleft, hright, hux_pt]
    · have huy_pt : (marginalUY P' (u, y)).toReal = (marginalUY P_UXY (u, y)).toReal := by
        rw [huy]
      rw [marginalUY_apply, marginalUY_apply,
        ENNReal.toReal_sum (fun x' _ ↦ P'.apply_ne_top (u, x', y)),
        ENNReal.toReal_sum (fun x' _ ↦ P_UXY.apply_ne_top (u, x', y))] at huy_pt
      simp_rw [Fintype.sum_prod_type (γ := ℝ), f, mul_ite, mul_one, mul_zero,
        Prod.mk.injEq, ite_and]
      have hleft :
          (∑ u' : U, ∑ x' : X, ∑ y' : Y,
            if u' = u then if y' = y then (P' (u', x', y')).toReal else 0 else 0) =
          ∑ x' : X, (P' (u, x', y)).toReal := by
        rw [Fintype.sum_eq_single u]
        · simp
        · intro u' hu'; simp [hu']
      have hright :
          (∑ u' : U, ∑ x' : X, ∑ y' : Y,
            if u' = u then if y' = y then (P_UXY (u', x', y')).toReal else 0 else 0) =
          ∑ x' : X, (P_UXY (u, x', y)).toReal := by
        rw [Fintype.sum_eq_single u]
        · simp
        · intro u' hu'; simp [hu']
      rw [hleft, hright, huy_pt]
  exact klDiv_pythagorean_of_exponentialFamily hPQ hExp hP'P hMom

/-- Merging source symbols having identical rows of `normalizedLLR P Q y₀` via `κ : X → U`
preserves the full Stein exponent, i.e.,
`hanExponent P Q (fun x ↦ PMF.pure (κ x)) = klDiv P.toMeasure Q.toMeasure`. -/
theorem hanExponent_eq_klDiv_of_merged_normalizedLLR
    {U X Y : Type*} [Finite U] [Finite X] [Finite Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P Q : PMF (X × Y)} (hP : ∀ z, P z ≠ 0) (hQ : ∀ z, Q z ≠ 0)
    (y₀ : Y) {κ : X → U}
    (hκ : ∀ x x' : X, κ x = κ x' ↔ normalizedLLR P Q y₀ x = normalizedLLR P Q y₀ x') :
    hanExponent P Q (fun x ↦ PMF.pure (κ x)) = klDiv P.toMeasure Q.toMeasure := by
  let W : X → PMF U := fun x ↦ PMF.pure (κ x)
  refine le_antisymm (hanExponent_le_klDiv P Q W) ?_
  rw [hanExponent_def]
  refine le_iInf₂ fun P' hP' ↦ ?_
  rw [mem_hanConstraintSet_iff] at hP'
  rw [pythagorean_of_merged_normalizedLLR hP hQ y₀ hκ hP'.1 hP'.2,
    klDiv_jointWithChannel P Q W]
  exact le_add_self

end MergedQuantization

/-! ### 3×3 counterexample to unnormalized LLR distinctness -/

section Counterexample

private def counterexamplePVal (z : Fin 3 × Fin 3) : ℝ :=
  match z.1, z.2 with
  | 0, 0 => 1 / 24
  | 0, 1 => 2 / 24
  | 0, 2 => 3 / 24
  | 1, 0 => 2 / 24
  | 1, 1 => 3 / 24
  | 1, 2 => 3 / 24
  | 2, 0 => 1 / 24
  | 2, 1 => 3 / 24
  | 2, 2 => 6 / 24

private def counterexampleQVal (z : Fin 3 × Fin 3) : ℝ :=
  match z.1, z.2 with
  | 0, 0 => 2 / 14
  | 0, 1 => 1 / 14
  | 0, 2 => 1 / 14
  | 1, 0 => 1 / 14
  | 1, 1 => 1 / 14
  | 1, 2 => 1 / 14
  | 2, 0 => 1 / 14
  | 2, 1 => 2 / 14
  | 2, 2 => 4 / 14

private lemma counterexamplePVal_pos (z : Fin 3 × Fin 3) : 0 < counterexamplePVal z := by
  rcases z with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> norm_num [counterexamplePVal]

private lemma counterexampleQVal_pos (z : Fin 3 × Fin 3) : 0 < counterexampleQVal z := by
  rcases z with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> norm_num [counterexampleQVal]

/-- Null distribution $P_{XY} = \frac{1}{24}\begin{bmatrix} 1 & 2 & 3 \\ 2 & 3 & 3 \\ 1 & 3 & 6
\end{bmatrix}$ on `Fin 3 × Fin 3`. -/
def counterexampleP : PMF (Fin 3 × Fin 3) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (counterexamplePVal z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ (counterexamplePVal_pos z).le)]
    have hsum : ∑ z : Fin 3 × Fin 3, counterexamplePVal z = 1 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, counterexamplePVal]
      norm_num
    rw [hsum, ENNReal.ofReal_one])

/-- Alternative distribution $Q_{XY} = \frac{1}{14}\begin{bmatrix} 2 & 1 & 1 \\ 1 & 1 & 1 \\
1 & 2 & 4 \end{bmatrix}$ on `Fin 3 × Fin 3`. -/
def counterexampleQ : PMF (Fin 3 × Fin 3) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (counterexampleQVal z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ (counterexampleQVal_pos z).le)]
    have hsum : ∑ z : Fin 3 × Fin 3, counterexampleQVal z = 1 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, counterexampleQVal]
      norm_num
    rw [hsum, ENNReal.ofReal_one])

private lemma counterexampleP_apply_val (z : Fin 3 × Fin 3) :
    (counterexampleP z).toReal = counterexamplePVal z := by
  rw [counterexampleP, PMF.ofFintype_apply, ENNReal.toReal_ofReal (counterexamplePVal_pos z).le]

private lemma counterexampleQ_apply_val (z : Fin 3 × Fin 3) :
    (counterexampleQ z).toReal = counterexampleQVal z := by
  rw [counterexampleQ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (counterexampleQVal_pos z).le]

/-- Real-valued pointwise evaluation of `counterexampleP`. -/
@[simp]
theorem counterexampleP_apply_toReal (x y : Fin 3) :
    (counterexampleP (x, y)).toReal =
      match x, y with
      | 0, 0 => 1 / 24
      | 0, 1 => 2 / 24
      | 0, 2 => 3 / 24
      | 1, 0 => 2 / 24
      | 1, 1 => 3 / 24
      | 1, 2 => 3 / 24
      | 2, 0 => 1 / 24
      | 2, 1 => 3 / 24
      | 2, 2 => 6 / 24 :=
  counterexampleP_apply_val (x, y)

/-- Real-valued pointwise evaluation of `counterexampleQ`. -/
@[simp]
theorem counterexampleQ_apply_toReal (x y : Fin 3) :
    (counterexampleQ (x, y)).toReal =
      match x, y with
      | 0, 0 => 2 / 14
      | 0, 1 => 1 / 14
      | 0, 2 => 1 / 14
      | 1, 0 => 1 / 14
      | 1, 1 => 1 / 14
      | 1, 2 => 1 / 14
      | 2, 0 => 1 / 14
      | 2, 1 => 2 / 14
      | 2, 2 => 4 / 14 :=
  counterexampleQ_apply_val (x, y)

/-- `counterexampleP` has full support on `Fin 3 × Fin 3`. -/
theorem counterexampleP_ne_zero (z : Fin 3 × Fin 3) : counterexampleP z ≠ 0 := by
  rw [counterexampleP, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero]
  exact not_le.mpr (counterexamplePVal_pos z)

/-- `counterexampleQ` has full support on `Fin 3 × Fin 3`. -/
theorem counterexampleQ_ne_zero (z : Fin 3 × Fin 3) : counterexampleQ z ≠ 0 := by
  rw [counterexampleQ, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero]
  exact not_le.mpr (counterexampleQVal_pos z)

/-- All three rows of the unnormalized log-likelihood ratio of `(counterexampleP, counterexampleQ)`
are pairwise distinct. -/
theorem counterexample_unnormalizedLLR_row_ne {x x' : Fin 3} (hxx' : x ≠ x') :
    (fun y : Fin 3 ↦
      Real.log ((counterexampleP (x, y)).toReal / (counterexampleQ (x, y)).toReal)) ≠
    (fun y : Fin 3 ↦
      Real.log ((counterexampleP (x', y)).toReal / (counterexampleQ (x', y)).toReal)) := by
  intro heq
  have h0 := congrFun heq 0
  rw [counterexampleP_apply_val, counterexampleQ_apply_val,
    counterexampleP_apply_val, counterexampleQ_apply_val] at h0
  have hp1 : 0 < counterexamplePVal (x, 0) / counterexampleQVal (x, 0) :=
    div_pos (counterexamplePVal_pos (x, 0)) (counterexampleQVal_pos (x, 0))
  have hp2 : 0 < counterexamplePVal (x', 0) / counterexampleQVal (x', 0) :=
    div_pos (counterexamplePVal_pos (x', 0)) (counterexampleQVal_pos (x', 0))
  have hdiv : counterexamplePVal (x, 0) / counterexampleQVal (x, 0) =
      counterexamplePVal (x', 0) / counterexampleQVal (x', 0) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr hp1) (Set.mem_Ioi.mpr hp2) h0
  fin_cases x <;> fin_cases x' <;>
    simp_all [counterexamplePVal, counterexampleQVal] <;>
    norm_num at hdiv

/-- Rows `1` and `2` of `normalizedLLR counterexampleP counterexampleQ 0` are identical, while
row `0` differs from row `1`. -/
theorem counterexample_normalizedLLR_row_one_eq_two :
    normalizedLLR counterexampleP counterexampleQ 0 1 =
      normalizedLLR counterexampleP counterexampleQ 0 2 := by
  rw [normalizedLLR_eq_iff counterexampleP_ne_zero counterexampleQ_ne_zero 0 1 2]
  intro y
  fin_cases y <;>
    simp only [counterexampleP_apply_toReal, counterexampleQ_apply_toReal] <;>
    norm_num

/-- Row `0` and row `1` of `normalizedLLR counterexampleP counterexampleQ 0` are distinct. -/
theorem counterexample_normalizedLLR_row_zero_ne_one :
    normalizedLLR counterexampleP counterexampleQ 0 0 ≠
      normalizedLLR counterexampleP counterexampleQ 0 1 := by
  rw [ne_eq, normalizedLLR_eq_iff counterexampleP_ne_zero counterexampleQ_ne_zero 0 0 1]
  intro hall
  have h1 := hall 1
  simp only [counterexampleP_apply_toReal, counterexampleQ_apply_toReal] at h1
  norm_num at h1

/-- Deterministic quantizer `κ : Fin 3 → Fin 2` mapping `0 ↦ 0` and merging `1, 2 ↦ 1`. -/
@[expose] def counterexampleMerge : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 1

/-- Definitional unfolding of `counterexampleMerge`. -/
lemma counterexampleMerge_def :
    counterexampleMerge = fun x : Fin 3 ↦ match x with | 0 => 0 | 1 => 1 | 2 => 1 := rfl

@[simp] theorem counterexampleMerge_zero : counterexampleMerge 0 = 0 := rfl
@[simp] theorem counterexampleMerge_one : counterexampleMerge 1 = 1 := rfl
@[simp] theorem counterexampleMerge_two : counterexampleMerge 2 = 1 := rfl

/-- `counterexampleMerge` identifies two symbols in `Fin 3` if and only if their rows of
`normalizedLLR counterexampleP counterexampleQ 0` coincide. -/
theorem counterexampleMerge_eq_iff (x x' : Fin 3) :
    counterexampleMerge x = counterexampleMerge x' ↔
      normalizedLLR counterexampleP counterexampleQ 0 x =
        normalizedLLR counterexampleP counterexampleQ 0 x' := by
  have h12 := counterexample_normalizedLLR_row_one_eq_two
  have h01 := counterexample_normalizedLLR_row_zero_ne_one
  have h02 : normalizedLLR counterexampleP counterexampleQ 0 0 ≠
      normalizedLLR counterexampleP counterexampleQ 0 2 := fun h ↦ h01 (h.trans h12.symm)
  fin_cases x <;> fin_cases x' <;> simp [h12, h02, h02.symm]

/-- Merging `1` and `2` via `counterexampleMerge` achieves Han's exponent equal to the full
Kullback–Leibler divergence `klDiv counterexampleP.toMeasure counterexampleQ.toMeasure`. -/
theorem counterexample_hanExponent_merged_eq_klDiv :
    hanExponent counterexampleP counterexampleQ
        (fun x ↦ PMF.pure (counterexampleMerge x)) =
      klDiv counterexampleP.toMeasure counterexampleQ.toMeasure :=
  hanExponent_eq_klDiv_of_merged_normalizedLLR
    counterexampleP_ne_zero counterexampleQ_ne_zero 0 counterexampleMerge_eq_iff

end Counterexample

/-! ### Remark 3: Block log-likelihood ratio invariance -/

section BlockLLR

/-- Additive $n$-block log-likelihood ratio
$\Lambda_n(\mathbf{x}, \mathbf{y}) = \sum_{i=1}^n \log \frac{P(x_i, y_i)}{Q(x_i, y_i)}$. -/
@[expose] def blockLLR {X Y : Type*} (P Q : PMF (X × Y)) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ i : Fin n, Real.log ((P (x i, y i)).toReal / (Q (x i, y i)).toReal)

/-- Definitional unfolding of `blockLLR`. -/
lemma blockLLR_def {X Y : Type*} (P Q : PMF (X × Y)) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    blockLLR P Q n x y =
      ∑ i : Fin n, Real.log ((P (x i, y i)).toReal / (Q (x i, y i)).toReal) := rfl

/-- If `x, x' : Fin n → X` have componentwise identical rows of `normalizedLLR P Q y₀`, then the
block log-likelihood ratio difference `blockLLR P Q n x y - blockLLR P Q n x' y` is independent of
`y : Fin n → Y` and equals its value at the constant reference sequence `fun _ ↦ y₀`. -/
theorem blockLLR_sub_eq_of_normalizedLLR_eq {X Y : Type*} (P Q : PMF (X × Y)) (y₀ : Y) (n : ℕ)
    {x x' : Fin n → X}
    (hrow : ∀ i : Fin n, normalizedLLR P Q y₀ (x i) = normalizedLLR P Q y₀ (x' i))
    (y : Fin n → Y) :
    blockLLR P Q n x y - blockLLR P Q n x' y =
      blockLLR P Q n x (fun _ ↦ y₀) - blockLLR P Q n x' (fun _ ↦ y₀) := by
  rw [blockLLR_def, blockLLR_def, blockLLR_def, blockLLR_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : normalizedLLR P Q y₀ (x i) (y i) = normalizedLLR P Q y₀ (x' i) (y i) :=
    congrFun (hrow i) (y i)
  rw [normalizedLLR_def, normalizedLLR_def] at hi
  linarith

end BlockLLR

end Papers.arxiv_2201_13005

end
