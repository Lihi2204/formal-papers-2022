module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.TimeSeries.Mixing
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Real

/-!
# Dependence Measures: Asymptotics, Stationarity, $\alpha$- and $\beta$-Dependence

This module defines asymptotic equivalence (`IsAsympEquiv`), at-least-exponential decay
(`TendstoExpFast`), generated and process $\sigma$-algebras (`rvSigma`, `familySigma`,
`pastSigma`, `futureSigma`), strict stationarity (`IsStrictlyStationary`), and the strong-mixing
(`alphaDep`) and absolute-regularity (`betaDep`) dependence coefficients, together with
`rhoDep`, proved under standard Lean axioms.

## Main declarations

- `IsAsympEquiv`, `TendstoExpFast`: positive-sequence asymptotic equivalence (`a_n \asymp b_n`)
  and at-least-exponential convergence to `0`.
- `rvSigma`, `familySigma`, `pastSigma`, `futureSigma`, `IsStrictlyStationary`: generated
  $\sigma$-algebras, past/future block $\sigma$-algebras, and strict stationarity.
- `alphaDep`, `IsFiniteMeasurablePartition`, `betaDep`, `rhoDep`: definitions of the three
  dependence coefficients between sub-$\sigma$-algebras.
- `two_mul_alphaDep_le_betaDep`, `betaDep_le_one`, `indep_iff_alphaDep_eq_zero`,
  `indep_iff_betaDep_eq_zero`, `alphaDep_comap`, `betaDep_comap`: basic bounds,
  independence characterizations, and pushforward invariance for `alphaDep` and `betaDep`.

## Source correspondence

Corresponds to `main.tex`:

- Setting 1.1 intro: `IsAsympEquiv`, `TendstoExpFast`.
- Setting 1.1 Part 1: `rvSigma`, `familySigma`.
- Setting 1.1 Part 2 (, –): `alphaDep`,
  `IsFiniteMeasurablePartition`, `betaDep`, `rhoDep`, `two_mul_alphaDep_le_betaDep`,
  `betaDep_le_one`, `indep_iff_alphaDep_eq_zero`, `indep_iff_betaDep_eq_zero`.
- Setting 1.1 Part 3: `pastSigma`, `futureSigma`, `IsStrictlyStationary`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal symmDiff Function

namespace Papers.arxiv_2210_00355

/-! ### 1. Asymptotic Equivalence and Exponential Decay -/

section Asymptotics

/-- Asymptotic equivalence `a n ≍ b n` as `n → ∞` for sequences of positive real numbers on
`n ≥ 1`, meaning `a n = O(b n)` and `b n = O(a n)`. -/
def IsAsympEquiv (a b : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 < a n) ∧ (∀ n ≥ 1, 0 < b n) ∧
    Asymptotics.IsBigO Filter.atTop a b ∧ Asymptotics.IsBigO Filter.atTop b a

/-- Definitional unfolding of `IsAsympEquiv`. -/
lemma isAsympEquiv_def (a b : ℕ → ℝ) :
    IsAsympEquiv a b ↔
      (∀ n ≥ 1, 0 < a n) ∧ (∀ n ≥ 1, 0 < b n) ∧
        Asymptotics.IsBigO Filter.atTop a b ∧ Asymptotics.IsBigO Filter.atTop b a :=
  Iff.rfl

/-- Characterization of `IsAsympEquiv`. -/
lemma isAsympEquiv_iff {a b : ℕ → ℝ} :
    IsAsympEquiv a b ↔
      (∀ n ≥ 1, 0 < a n) ∧ (∀ n ≥ 1, 0 < b n) ∧
        Asymptotics.IsBigO Filter.atTop a b ∧ Asymptotics.IsBigO Filter.atTop b a :=
  Iff.rfl

/-- Reflexivity of `IsAsympEquiv` on positive sequences. -/
lemma IsAsympEquiv.refl {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 < a n) : IsAsympEquiv a a :=
  ⟨ha, ha, Asymptotics.isBigO_refl a Filter.atTop, Asymptotics.isBigO_refl a Filter.atTop⟩

/-- Symmetry of `IsAsympEquiv`. -/
lemma IsAsympEquiv.symm {a b : ℕ → ℝ} (h : IsAsympEquiv a b) : IsAsympEquiv b a :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Transitivity of `IsAsympEquiv`. -/
lemma IsAsympEquiv.trans {a b c : ℕ → ℝ} (hab : IsAsympEquiv a b) (hbc : IsAsympEquiv b c) :
    IsAsympEquiv a c :=
  ⟨hab.1, hbc.2.1, hab.2.2.1.trans hbc.2.2.1, hbc.2.2.2.trans hab.2.2.2⟩

/-- Two-sided constant-factor bounds `c₁ * b n ≤ a n ≤ c₂ * b n` with `0 < c₁` for `n ≥ 1`
imply `IsAsympEquiv a b` whenever `b` is positive for `n ≥ 1`. -/
lemma isAsympEquiv_of_bounds {a b : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hb : ∀ n ≥ 1, 0 < b n) (hlo : ∀ n ≥ 1, c₁ * b n ≤ a n)
    (hhi : ∀ n ≥ 1, a n ≤ c₂ * b n) :
    IsAsympEquiv a b := by
  have ha : ∀ n ≥ 1, 0 < a n := fun n hn ↦ (mul_pos hc₁ (hb n hn)).trans_le (hlo n hn)
  refine ⟨ha, hb, Asymptotics.IsBigO.of_bound c₂ ?_, Asymptotics.IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (ha n hn), abs_of_pos (hb n hn)]
    exact hhi n hn
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (ha n hn), abs_of_pos (hb n hn),
      le_inv_mul_iff₀ hc₁]
    exact hlo n hn

/-- Eventually holding two-sided constant-factor bounds together with positivity on `n ≥ 1`
imply `IsAsympEquiv a b`. -/
lemma isAsympEquiv_of_eventually_bounds {a b : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (ha : ∀ n ≥ 1, 0 < a n) (hb : ∀ n ≥ 1, 0 < b n)
    (hlo : ∀ᶠ n in Filter.atTop, c₁ * b n ≤ a n)
    (hhi : ∀ᶠ n in Filter.atTop, a n ≤ c₂ * b n) :
    IsAsympEquiv a b := by
  refine ⟨ha, hb, Asymptotics.IsBigO.of_bound c₂ ?_, Asymptotics.IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1, hhi] with n hn hle
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (ha n hn), abs_of_pos (hb n hn)]
    exact hle
  · filter_upwards [Filter.eventually_ge_atTop 1, hlo] with n hn hle
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (ha n hn), abs_of_pos (hb n hn),
      le_inv_mul_iff₀ hc₁]
    exact hle

/-- Convergence of a nonnegative sequence `a : ℕ → ℝ` to `0` at least exponentially fast as
`n → ∞`, meaning `∃ c > 0, a n = O(exp (-c * n))`. -/
def TendstoExpFast (a : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 ≤ a n) ∧
    ∃ c > 0, Asymptotics.IsBigO Filter.atTop a (fun n : ℕ ↦ Real.exp (-c * (n : ℝ)))

/-- Definitional unfolding of `TendstoExpFast`. -/
lemma tendstoExpFast_def (a : ℕ → ℝ) :
    TendstoExpFast a ↔
      (∀ n ≥ 1, 0 ≤ a n) ∧
        ∃ c > 0, Asymptotics.IsBigO Filter.atTop a (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) :=
  Iff.rfl

/-- Characterization of `TendstoExpFast`. -/
lemma tendstoExpFast_iff {a : ℕ → ℝ} :
    TendstoExpFast a ↔
      (∀ n ≥ 1, 0 ≤ a n) ∧
        ∃ c > 0, Asymptotics.IsBigO Filter.atTop a (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) :=
  Iff.rfl

/-- Exponential upper bound `a n ≤ C * exp (-c * n)` eventually for `c > 0` implies
`TendstoExpFast a`. -/
lemma tendstoExpFast_of_eventually_le {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n)
    {c C : ℝ} (hc : 0 < c) (hle : ∀ᶠ n in Filter.atTop, a n ≤ C * Real.exp (-c * (n : ℝ))) :
    TendstoExpFast a := by
  refine ⟨ha, c, hc, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hle] with n hn h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ha n hn),
    abs_of_pos (Real.exp_pos _)]
  exact h

/-- Any sequence decaying at least exponentially fast converges to `0`. -/
theorem TendstoExpFast.tendsto_zero {a : ℕ → ℝ} (ha : TendstoExpFast a) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  rcases ha with ⟨_, c, hc, hO⟩
  have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop
  exact hO.trans_tendsto hexp

end Asymptotics

/-! ### 2. Generated $\sigma$-Fields, Process $\sigma$-Fields, and Strict Stationarity -/

section SigmaFieldsAndStationarity

/-- Sub-$\sigma$-algebra on `Ω` generated by a single random variable `Y : Ω → E`. -/
@[instance_reducible]
def rvSigma {Ω E : Type*} [MeasurableSpace E] (Y : Ω → E) : MeasurableSpace Ω :=
  MeasurableSpace.comap Y inferInstance

/-- Definitional unfolding of `rvSigma`. -/
lemma rvSigma_def {Ω E : Type*} [MeasurableSpace E] (Y : Ω → E) :
    rvSigma Y = MeasurableSpace.comap Y inferInstance :=
  rfl

/-- `Y` is measurable with respect to `rvSigma Y`. -/
lemma measurable_rvSigma {Ω E : Type*} [MeasurableSpace E] (Y : Ω → E) :
    Measurable[rvSigma Y] Y :=
  comap_measurable Y

/-- If `Y` is measurable with respect to `mΩ`, then `rvSigma Y ≤ mΩ`. -/
lemma rvSigma_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {Y : Ω → E} (hY : Measurable Y) :
    rvSigma Y ≤ mΩ :=
  hY.comap_le

/-- Characterization of sets measurable with respect to `rvSigma Y`. -/
lemma measurableSet_rvSigma_iff {Ω E : Type*} [MeasurableSpace E] (Y : Ω → E) (s : Set Ω) :
    MeasurableSet[rvSigma Y] s ↔ ∃ t : Set E, MeasurableSet t ∧ Y ⁻¹' t = s :=
  Iff.rfl

/-- Sub-$\sigma$-algebra $\sigma(Y_i, i \in I)$ on `Ω` generated by a family `Y : ι → Ω → E`. -/
@[instance_reducible]
def familySigma {Ω ι E : Type*} [MeasurableSpace E] (Y : ι → Ω → E) : MeasurableSpace Ω :=
  ⨆ i, MeasurableSpace.comap (Y i) inferInstance

/-- Definitional unfolding of `familySigma`. -/
lemma familySigma_def {Ω ι E : Type*} [MeasurableSpace E] (Y : ι → Ω → E) :
    familySigma Y = ⨆ i, MeasurableSpace.comap (Y i) inferInstance :=
  rfl

/-- Each coordinate `Y i` is measurable with respect to `familySigma Y`. -/
lemma measurable_familySigma {Ω ι E : Type*} [MeasurableSpace E] (Y : ι → Ω → E) (i : ι) :
    Measurable[familySigma Y] (Y i) :=
  (comap_measurable (Y i)).mono (le_iSup (fun j ↦ MeasurableSpace.comap (Y j) inferInstance) i)
    le_rfl

/-- `rvSigma (Y i) ≤ familySigma Y` for every `i`. -/
lemma rvSigma_le_familySigma {Ω ι E : Type*} [MeasurableSpace E] (Y : ι → Ω → E) (i : ι) :
    rvSigma (Y i) ≤ familySigma Y :=
  le_iSup (fun j ↦ MeasurableSpace.comap (Y j) inferInstance) i

/-- If every coordinate `Y i` is `mΩ`-measurable, then `familySigma Y ≤ mΩ`. -/
lemma familySigma_le {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {Y : ι → Ω → E} (hY : ∀ i, Measurable (Y i)) :
    familySigma Y ≤ mΩ :=
  iSup_le fun i ↦ (hY i).comap_le

/-- Alias for `ProbabilityTheory.pastSigma`, the past $\sigma$-algebra
$\mathcal{F}_{-\infty}^t = \sigma(X_k, k \le t)$. -/
abbrev pastSigma {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (t : ℤ) :
    MeasurableSpace Ω :=
  ProbabilityTheory.pastSigma X t

/-- Alias for `ProbabilityTheory.futureSigma`, the future $\sigma$-algebra
$\mathcal{F}_t^{\infty} = \sigma(X_k, k \ge t)$. -/
abbrev futureSigma {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (t : ℤ) :
    MeasurableSpace Ω :=
  ProbabilityTheory.futureSigma X t

/-- `pastSigma X t` expressed as an indexed supremum over `k ≤ t`. -/
lemma pastSigma_eq_iSup {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (t : ℤ) :
    pastSigma X t = ⨆ (k : ℤ) (_ : k ≤ t), rvSigma (X k) := by
  refine le_antisymm (sSup_le ?_) (iSup₂_le fun k hk ↦ le_sSup ⟨k, hk, rfl⟩)
  rintro m ⟨k, hk, rfl⟩
  exact le_iSup₂ (f := fun k (_ : k ≤ t) ↦ rvSigma (X k)) k hk

/-- `futureSigma X t` expressed as an indexed supremum over `t ≤ k`. -/
lemma futureSigma_eq_iSup {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E) (t : ℤ) :
    futureSigma X t = ⨆ (k : ℤ) (_ : t ≤ k), rvSigma (X k) := by
  refine le_antisymm (sSup_le ?_) (iSup₂_le fun k hk ↦ le_sSup ⟨k, hk, rfl⟩)
  rintro m ⟨k, hk, rfl⟩
  exact le_iSup₂ (f := fun k (_ : t ≤ k) ↦ rvSigma (X k)) k hk

/-- `rvSigma (X k) ≤ pastSigma X t` whenever `k ≤ t`. -/
lemma rvSigma_le_pastSigma {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E)
    {k t : ℤ} (hk : k ≤ t) :
    rvSigma (X k) ≤ pastSigma X t :=
  (ProbabilityTheory.measurable_pastSigma_of_le X hk).comap_le

/-- `rvSigma (X k) ≤ futureSigma X t` whenever `t ≤ k`. -/
lemma rvSigma_le_futureSigma {Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E)
    {k t : ℤ} (hk : t ≤ k) :
    rvSigma (X k) ≤ futureSigma X t :=
  (ProbabilityTheory.measurable_futureSigma_of_le X hk).comap_le

private def seqShift {E : Type*} (s : ℤ) (x : ℤ → E) : ℤ → E :=
  fun k ↦ x (k + s)

private lemma measurable_seqShift {E : Type*} [MeasurableSpace E] (s : ℤ) :
    Measurable (seqShift (E := E) s) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (k + s)

private lemma seqShift_zero {E : Type*} : seqShift (E := E) 0 = id := by
  ext x k; simp [seqShift]

private lemma seqShift_add {E : Type*} (s₁ s₂ : ℤ) :
    seqShift (E := E) (s₁ + s₂) = seqShift s₁ ∘ seqShift s₂ := by
  ext x k; simp [seqShift, add_assoc]

private lemma seqShift_natCast_iterate {E : Type*} (n : ℕ) :
    (seqShift (E := E) 1)^[n] = seqShift (n : ℤ) := by
  induction n with
  | zero => exact seqShift_zero.symm
  | succ n ih =>
    rw [Function.iterate_succ', ih, ← seqShift_add, add_comm (1 : ℤ) n, Nat.cast_succ]

private lemma seqShift_neg_natCast_iterate {E : Type*} (n : ℕ) :
    (seqShift (E := E) (-1))^[n] = seqShift (-(n : ℤ)) := by
  induction n with
  | zero => simp [seqShift_zero]
  | succ n ih =>
    rw [Function.iterate_succ', ih, ← seqShift_add]
    congr 1; push_cast; ring

/-- Strict stationarity of a $\mathbb{Z}$-indexed stochastic process `X : ℤ → Ω → E` under `P`:
every coordinate `X k` is measurable and every integer time shift preserves the trajectory law
`P.map (fun ω k ↦ X k ω)`. -/
def IsStrictlyStationary {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) : Prop :=
  (∀ k : ℤ, Measurable (X k)) ∧
    ∀ s : ℤ, MeasurePreserving (fun (x : ℤ → E) (k : ℤ) ↦ x (k + s))
      (P.map (fun ω k ↦ X k ω)) (P.map (fun ω k ↦ X k ω))

/-- Definitional unfolding of `IsStrictlyStationary`. -/
lemma isStrictlyStationary_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) :
    IsStrictlyStationary X P ↔
      (∀ k : ℤ, Measurable (X k)) ∧
        ∀ s : ℤ, MeasurePreserving (fun (x : ℤ → E) (k : ℤ) ↦ x (k + s))
          (P.map (fun ω k ↦ X k ω)) (P.map (fun ω k ↦ X k ω)) :=
  Iff.rfl

/-- Characterization of `IsStrictlyStationary`. -/
lemma isStrictlyStationary_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} :
    IsStrictlyStationary X P ↔
      (∀ k : ℤ, Measurable (X k)) ∧
        ∀ s : ℤ, MeasurePreserving (fun (x : ℤ → E) (k : ℤ) ↦ x (k + s))
          (P.map (fun ω k ↦ X k ω)) (P.map (fun ω k ↦ X k ω)) :=
  Iff.rfl

/-- Strict stationarity is equivalent to measurability of all coordinates together with shift
invariance `P.map (fun ω k ↦ X (k + s) ω) = P.map (fun ω k ↦ X k ω)` for every `s : ℤ`. -/
theorem isStrictlyStationary_iff_map_shift {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} :
    IsStrictlyStationary X P ↔
      (∀ k : ℤ, Measurable (X k)) ∧
        ∀ s : ℤ, P.map (fun ω k ↦ X (k + s) ω) = P.map (fun ω k ↦ X k ω) := by
  refine ⟨fun ⟨hX, hmp⟩ ↦ ⟨hX, fun s ↦ ?_⟩, fun ⟨hX, hmap⟩ ↦ ⟨hX, fun s ↦ ?_⟩⟩
  · have htraj : Measurable (fun ω k ↦ X k ω) := Measurable.of_eval hX
    change P.map (seqShift s ∘ fun ω k ↦ X k ω) = P.map (fun ω k ↦ X k ω)
    rw [← Measure.map_map (measurable_seqShift s) htraj]
    exact (hmp s).map_eq
  · refine ⟨measurable_seqShift s, ?_⟩
    have htraj : Measurable (fun ω k ↦ X k ω) := Measurable.of_eval hX
    change (P.map (fun ω k ↦ X k ω)).map (seqShift s) = P.map (fun ω k ↦ X k ω)
    rw [Measure.map_map (measurable_seqShift s) htraj]
    exact hmap s

/-- Strict stationarity is equivalent to invariance under the single unit shift `s = 1`. -/
theorem isStrictlyStationary_iff_shift_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} :
    IsStrictlyStationary X P ↔
      (∀ k : ℤ, Measurable (X k)) ∧
        MeasurePreserving (fun (x : ℤ → E) (k : ℤ) ↦ x (k + 1))
          (P.map (fun ω k ↦ X k ω)) (P.map (fun ω k ↦ X k ω)) := by
  refine ⟨fun ⟨hX, hmp⟩ ↦ ⟨hX, hmp 1⟩, fun ⟨hX, h1⟩ ↦ ⟨hX, fun s ↦ ?_⟩⟩
  let μ := P.map (fun ω k ↦ X k ω)
  have h1_map : μ.map (seqShift 1) = μ := h1.map_eq
  have hinv1 : MeasurePreserving (seqShift (E := E) (-1)) μ μ := by
    refine ⟨measurable_seqShift (-1), ?_⟩
    have hleft : seqShift (E := E) (-1) ∘ seqShift 1 = id := by
      ext x k; simp [seqShift]
    calc
      μ.map (seqShift (-1)) = (μ.map (seqShift 1)).map (seqShift (-1)) := by rw [h1_map]
      _ = μ.map (seqShift (-1) ∘ seqShift 1) :=
        Measure.map_map (measurable_seqShift (-1)) (measurable_seqShift 1)
      _ = μ := by rw [hleft, Measure.map_id]
  rcases Int.eq_nat_or_neg s with ⟨n, rfl | rfl⟩
  · change MeasurePreserving (seqShift (n : ℤ)) μ μ
    rw [← seqShift_natCast_iterate]
    exact h1.iterate n
  · change MeasurePreserving (seqShift (-(n : ℤ))) μ μ
    rw [← seqShift_neg_natCast_iterate]
    exact hinv1.iterate n

/-- Finite-dimensional marginal characterization of strict stationarity under a finite measure:
`X` is strictly stationary if and only if every finite tuple `(X (t 0 + s), ..., X (t (n-1) + s))`
has the same joint distribution as `(X (t 0), ..., X (t (n-1)))`. -/
theorem isStrictlyStationary_iff_fin {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P] :
    IsStrictlyStationary X P ↔
      (∀ k : ℤ, Measurable (X k)) ∧
        ∀ (s : ℤ) (n : ℕ) (t : Fin n → ℤ),
          P.map (fun ω i ↦ X (t i + s) ω) = P.map (fun ω i ↦ X (t i) ω) := by
  rw [isStrictlyStationary_iff_map_shift]
  refine ⟨fun ⟨hX, hmap⟩ ↦ ⟨hX, fun s n t ↦ ?_⟩, fun ⟨hX, hfin⟩ ↦ ⟨hX, fun s ↦ ?_⟩⟩
  · have hproj : Measurable (fun (x : ℤ → E) (i : Fin n) ↦ x (t i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (t i)
    have htraj : Measurable (fun ω k ↦ X (k + s) ω) :=
      Measurable.of_eval fun k ↦ hX (k + s)
    have htraj0 : Measurable (fun ω k ↦ X k ω) := Measurable.of_eval hX
    calc
      P.map (fun ω i ↦ X (t i + s) ω)
          = (P.map (fun ω k ↦ X (k + s) ω)).map (fun x i ↦ x (t i)) :=
            (Measure.map_map hproj htraj).symm
      _ = (P.map (fun ω k ↦ X k ω)).map (fun x i ↦ x (t i)) := by rw [hmap s]
      _ = P.map (fun ω i ↦ X (t i) ω) := Measure.map_map hproj htraj0
  · have htraj : Measurable (fun ω k ↦ X k ω) := Measurable.of_eval hX
    have htraj_s : Measurable (fun ω k ↦ X (k + s) ω) :=
      Measurable.of_eval fun k ↦ hX (k + s)
    refine Measure.ext_of_generateFrom_of_iUnion
      (MeasureTheory.measurableCylinders (fun _ : ℤ ↦ E)) (fun _ ↦ Set.univ)
      MeasureTheory.generateFrom_measurableCylinders.symm
      MeasureTheory.isPiSystem_measurableCylinders
      (Set.iUnion_const _)
      (fun _ ↦ MeasureTheory.univ_mem_measurableCylinders _)
      (fun _ ↦ measure_ne_top _ _) ?_
    intro C hC
    have hC_meas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
    obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders C).mp hC
    let t : Fin I.card → ℤ := fun k ↦ (I.equivFin.symm k).1
    let φ : (Fin I.card → E) → (∀ i : I, E) := fun y i ↦ y (I.equivFin i)
    have hφ : Measurable φ := Measurable.of_eval fun i ↦ measurable_pi_apply _
    let S' : Set (Fin I.card → E) := φ ⁻¹' S
    have hS' : MeasurableSet S' := hφ hS
    have hpre_s : (fun ω k ↦ X (k + s) ω) ⁻¹' MeasureTheory.cylinder I S =
        (fun ω k ↦ X (t k + s) ω) ⁻¹' S' := by
      ext ω
      have hid : (fun i : I ↦ X (t (I.equivFin i) + s) ω) =
          Finset.restrict I (fun k ↦ X (k + s) ω) := by
        funext i; simp [t, Finset.restrict]
      simp only [Set.mem_preimage, MeasureTheory.mem_cylinder, S', φ, hid]
    have hpre_0 : (fun ω k ↦ X k ω) ⁻¹' MeasureTheory.cylinder I S =
        (fun ω k ↦ X (t k) ω) ⁻¹' S' := by
      ext ω
      have hid : (fun i : I ↦ X (t (I.equivFin i)) ω) = Finset.restrict I (fun k ↦ X k ω) := by
        funext i; simp [t, Finset.restrict]
      simp only [Set.mem_preimage, MeasureTheory.mem_cylinder, S', φ, hid]
    rw [Measure.map_apply htraj_s hC_meas, Measure.map_apply htraj hC_meas, hpre_s, hpre_0,
      ← Measure.map_apply (Measurable.of_eval fun k ↦ hX (t k + s)) hS',
      ← Measure.map_apply (Measurable.of_eval fun k ↦ hX (t k)) hS', hfin s I.card t]

/-- Any measurable state-space transformation of a strictly stationary process is strictly
stationary. -/
theorem IsStrictlyStationary.comp {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {X : ℤ → Ω → E} {P : Measure Ω} (hX : IsStrictlyStationary X P)
    {g : E → F} (hg : Measurable g) :
    IsStrictlyStationary (fun k ω ↦ g (X k ω)) P := by
  rw [isStrictlyStationary_iff_map_shift] at hX ⊢
  refine ⟨fun k ↦ hg.comp (hX.1 k), fun s ↦ ?_⟩
  have hmap : Measurable (fun (x : ℤ → E) (k : ℤ) ↦ g (x k)) :=
    Measurable.of_eval fun k ↦ hg.comp (measurable_pi_apply k)
  have htraj_s : Measurable (fun ω k ↦ X (k + s) ω) :=
    Measurable.of_eval fun k ↦ hX.1 (k + s)
  have htraj_0 : Measurable (fun ω k ↦ X k ω) := Measurable.of_eval hX.1
  calc
    P.map (fun ω k ↦ g (X (k + s) ω))
        = (P.map (fun ω k ↦ X (k + s) ω)).map (fun x k ↦ g (x k)) :=
          (Measure.map_map hmap htraj_s).symm
    _ = (P.map (fun ω k ↦ X k ω)).map (fun x k ↦ g (x k)) := by rw [hX.2 s]
    _ = P.map (fun ω k ↦ g (X k ω)) := Measure.map_map hmap htraj_0

/-- Identical distribution of shifted coordinates under strict stationarity. -/
theorem IsStrictlyStationary.identDistrib_coord {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} (hX : IsStrictlyStationary X P)
    (j k : ℤ) :
    ProbabilityTheory.IdentDistrib (X j) (X k) P P := by
  rw [isStrictlyStationary_iff_map_shift] at hX
  refine ⟨(hX.1 j).aemeasurable, (hX.1 k).aemeasurable, ?_⟩
  have hev0 : Measurable (fun x : ℤ → E ↦ x 0) := measurable_pi_apply 0
  have htraj : ∀ s, Measurable (fun ω m ↦ X (m + s) ω) :=
    fun s ↦ Measurable.of_eval fun m ↦ hX.1 (m + s)
  have hcoord : ∀ t : ℤ, P.map (X t) = (P.map (fun ω m ↦ X m ω)).map (fun x ↦ x 0) := by
    intro t
    calc
      P.map (X t) = P.map ((fun x : ℤ → E ↦ x 0) ∘ (fun ω m ↦ X (m + t) ω)) := by
        congr 1; ext ω; simp
      _ = (P.map (fun ω m ↦ X (m + t) ω)).map (fun x ↦ x 0) :=
        (Measure.map_map hev0 (htraj t)).symm
      _ = (P.map (fun ω m ↦ X m ω)).map (fun x ↦ x 0) := by rw [hX.2 t]
  rw [hcoord j, hcoord k]

end SigmaFieldsAndStationarity

/-! ### 3. Three Measures of Dependence: $\alpha$, $\beta$, and $\rho$ -/

section DependenceDefinitions

/-- Strong mixing ($\alpha$-) dependence coefficient between two sub-$\sigma$-algebras `mA` and
`mB` under `P`: $\sup_{A \in \mathcal{A},\, B \in \mathcal{B}} |P(A \cap B) - P(A) P(B)|$. -/
noncomputable def alphaDep {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) : ℝ :=
  ProbabilityTheory.alphaMixing mA mB P

/-- Definitional unfolding of `alphaDep`. -/
lemma alphaDep_def {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    alphaDep mA mB P = ProbabilityTheory.alphaMixing mA mB P :=
  rfl

/-- Predicate expressing that `A : Fin k → Set Ω` is a finite `m`-measurable partition of `Ω`. -/
def IsFiniteMeasurablePartition {Ω : Type*} (m : MeasurableSpace Ω) {k : ℕ}
    (A : Fin k → Set Ω) : Prop :=
  (∀ i, MeasurableSet[m] (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Set.univ

/-- Definitional unfolding of `IsFiniteMeasurablePartition`. -/
lemma isFiniteMeasurablePartition_def {Ω : Type*} (m : MeasurableSpace Ω) {k : ℕ}
    (A : Fin k → Set Ω) :
    IsFiniteMeasurablePartition m A ↔
      (∀ i, MeasurableSet[m] (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Set.univ :=
  Iff.rfl

/-- Characterization of `IsFiniteMeasurablePartition`. -/
lemma isFiniteMeasurablePartition_iff {Ω : Type*} {m : MeasurableSpace Ω} {k : ℕ}
    {A : Fin k → Set Ω} :
    IsFiniteMeasurablePartition m A ↔
      (∀ i, MeasurableSet[m] (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Set.univ :=
  Iff.rfl

/-- Absolute regularity ($\beta$-) dependence coefficient between two sub-$\sigma$-algebras `mA`
and `mB` under `P`, defined as the supremum of
$\frac{1}{2} \sum_{i=1}^I \sum_{j=1}^J |P(A_i \cap B_j) - P(A_i) P(B_j)|$ over pairs of finite
measurable partitions. -/
noncomputable def betaDep {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ (I J : ℕ) (_ : 0 < I) (_ : 0 < J) (A : Fin I → Set Ω) (B : Fin J → Set Ω),
    IsFiniteMeasurablePartition mA A ∧ IsFiniteMeasurablePartition mB B ∧
      r = (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
        |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)|}

/-- Definitional unfolding of `betaDep`. -/
lemma betaDep_def {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    betaDep mA mB P =
      sSup {r : ℝ | ∃ (I J : ℕ) (_ : 0 < I) (_ : 0 < J) (A : Fin I → Set Ω) (B : Fin J → Set Ω),
        IsFiniteMeasurablePartition mA A ∧ IsFiniteMeasurablePartition mB B ∧
          r = (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
            |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)|} :=
  rfl

/-- Maximal correlation ($\rho$-) dependence coefficient between two sub-$\sigma$-algebras `mA`
and `mB` under `P`: $\sup \{|\mathrm{Corr}(Y, Z)| : Y \in L^2(\mathcal{A}),\,
Z \in L^2(\mathcal{B})\}$. -/
noncomputable def rhoDep {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ Y Z : Ω → ℝ, Measurable[mA] Y ∧ Measurable[mB] Z ∧
    MemLp Y 2 P ∧ MemLp Z 2 P ∧ r = |ProbabilityTheory.pearsonCorr Y Z P|}

/-- Definitional unfolding of `rhoDep`. -/
lemma rhoDep_def {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    rhoDep mA mB P =
      sSup {r : ℝ | ∃ Y Z : Ω → ℝ, Measurable[mA] Y ∧ Measurable[mB] Z ∧
        MemLp Y 2 P ∧ MemLp Z 2 P ∧ r = |ProbabilityTheory.pearsonCorr Y Z P|} :=
  rfl

end DependenceDefinitions

section AlphaDepAPI

/-- Nonnegativity of `alphaDep`. -/
theorem alphaDep_nonneg {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    0 ≤ alphaDep mA mB P :=
  ProbabilityTheory.alphaMixing_nonneg mA mB P

/-- Symmetry of `alphaDep`. -/
theorem alphaDep_comm {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    alphaDep mA mB P = alphaDep mB mA P :=
  ProbabilityTheory.alphaMixing_comm mA mB P

/-- Pointwise bound by `alphaDep`. -/
lemma le_alphaDep {Ω : Type*} {mA mB : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B : Set Ω}
    (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    |P.real (A ∩ B) - P.real A * P.real B| ≤ alphaDep mA mB P :=
  ProbabilityTheory.le_alphaMixing hA hB

/-- Least-upper-bound characterization of `alphaDep mA mB P ≤ c`. -/
lemma alphaDep_le_iff {Ω : Type*} {mA mB : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {c : ℝ} :
    alphaDep mA mB P ≤ c ↔
      ∀ A B : Set Ω, MeasurableSet[mA] A → MeasurableSet[mB] B →
        |P.real (A ∩ B) - P.real A * P.real B| ≤ c :=
  ProbabilityTheory.alphaMixing_le_iff

/-- Monotonicity of `alphaDep` under refining $\sigma$-algebras. -/
theorem alphaDep_mono {Ω : Type*} {mA₁ mA₂ mB₁ mB₂ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hA : mA₁ ≤ mA₂) (hB : mB₁ ≤ mB₂) :
    alphaDep mA₁ mB₁ P ≤ alphaDep mA₂ mB₂ P :=
  ProbabilityTheory.alphaMixing_mono hA hB

/-- Sharp universal upper bound `alphaDep mA mB P ≤ 1 / 4` on a probability space. -/
theorem alphaDep_le_quarter {Ω : Type*} {mA mB : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hmA : mA ≤ mΩ) :
    alphaDep mA mB P ≤ 1 / 4 :=
  ProbabilityTheory.alphaMixing_le_quarter hmA

/-- Vanishing of `alphaDep` under the zero measure. -/
@[simp, grind =]
lemma alphaDep_zero_measure {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] :
    alphaDep mA mB (0 : Measure Ω) = 0 :=
  ProbabilityTheory.alphaMixing_zero_measure mA mB

/-- Vanishing of `alphaDep ⊥ mB P` on a probability space. -/
@[simp, grind =]
lemma alphaDep_bot_left {Ω : Type*} (mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    alphaDep ⊥ mB P = 0 :=
  ProbabilityTheory.alphaMixing_bot_left mB P

/-- Vanishing of `alphaDep mA ⊥ P` on a probability space. -/
@[simp, grind =]
lemma alphaDep_bot_right {Ω : Type*} (mA : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    alphaDep mA ⊥ P = 0 :=
  ProbabilityTheory.alphaMixing_bot_right mA P

/-- Independence equivalence for `alphaDep`. -/
theorem indep_iff_alphaDep_eq_zero {Ω : Type*} {mA mB : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ProbabilityTheory.Indep mA mB P ↔ alphaDep mA mB P = 0 :=
  ProbabilityTheory.alphaMixing_eq_zero_iff_indep.symm

/-- Strict positivity of `alphaDep` when `mA` and `mB` are not independent. -/
theorem alphaDep_pos_of_not_indep {Ω : Type*} {mA mB : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : ¬ ProbabilityTheory.Indep mA mB P) :
    0 < alphaDep mA mB P :=
  (alphaDep_nonneg mA mB P).lt_of_ne' (mt indep_iff_alphaDep_eq_zero.mpr h)

/-- Pushforward invariance of `alphaDep` along a measurable map. -/
theorem alphaDep_comap {Ω Ω' : Type*} {mA' mB' : MeasurableSpace Ω'}
    [MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {P : Measure Ω}
    (hmA' : mA' ≤ mΩ') (hmB' : mB' ≤ mΩ')
    {φ : Ω → Ω'} (hφ : Measurable φ) [IsFiniteMeasure P] :
    alphaDep (mA'.comap φ) (mB'.comap φ) P = alphaDep mA' mB' (P.map φ) := by
  refine le_antisymm ?_ ?_
  · rw [alphaDep_le_iff]
    rintro _ _ ⟨A', hA', rfl⟩ ⟨B', hB', rfl⟩
    rw [← Set.preimage_inter,
      ← MeasureTheory.map_measureReal_apply hφ (hmA' A' hA'),
      ← MeasureTheory.map_measureReal_apply hφ (hmB' B' hB'),
      ← MeasureTheory.map_measureReal_apply hφ ((hmA' A' hA').inter (hmB' B' hB'))]
    exact le_alphaDep hA' hB'
  · rw [alphaDep_le_iff]
    intro A' B' hA' hB'
    rw [MeasureTheory.map_measureReal_apply hφ ((hmA' A' hA').inter (hmB' B' hB')),
      MeasureTheory.map_measureReal_apply hφ (hmA' A' hA'),
      MeasureTheory.map_measureReal_apply hφ (hmB' B' hB'), Set.preimage_inter]
    exact le_alphaDep (⟨A', hA', rfl⟩ : MeasurableSet[mA'.comap φ] (φ ⁻¹' A'))
      (⟨B', hB', rfl⟩ : MeasurableSet[mB'.comap φ] (φ ⁻¹' B'))

/-- Invariance of `alphaDep` under a measurable equivalence. -/
theorem alphaDep_map_equiv {Ω Ω' : Type*} (mA mB : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} (e : Ω ≃ᵐ Ω') (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) [IsFiniteMeasure P] :
    alphaDep (mA.comap e.symm) (mB.comap e.symm) (P.map e) = alphaDep mA mB P := by
  have hmA' : mA.comap e.symm ≤ mΩ' := fun s ⟨t, ht, hs⟩ ↦ by
    rw [← hs]; exact e.symm.measurable (hmA t ht)
  have hmB' : mB.comap e.symm ≤ mΩ' := fun s ⟨t, ht, hs⟩ ↦ by
    rw [← hs]; exact e.symm.measurable (hmB t ht)
  rw [← alphaDep_comap hmA' hmB' e.measurable, MeasurableSpace.comap_comp,
    MeasurableSpace.comap_comp]
  have hcomp : ((e.symm : Ω' → Ω) ∘ (e : Ω → Ω')) = id := by ext ω; simp
  rw [hcomp, MeasurableSpace.comap_id, MeasurableSpace.comap_id]

end AlphaDepAPI

section BetaDepAPI

private lemma sum_measureReal_partition {Ω : Type*} {mA : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm : mA ≤ mΩ)
    {k : ℕ} {A : Fin k → Set Ω} (hA : IsFiniteMeasurablePartition mA A) :
    ∑ i : Fin k, P.real (A i) = P.real Set.univ := by
  rw [← MeasureTheory.measureReal_iUnion_fintype hA.2.1 (fun i ↦ hm _ (hA.1 i)), hA.2.2]

private lemma sum_measureReal_inter_partition {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {I J : ℕ} {A : Fin I → Set Ω} {B : Fin J → Set Ω}
    (hA : IsFiniteMeasurablePartition mA A) (hB : IsFiniteMeasurablePartition mB B) :
    ∑ i : Fin I, ∑ j : Fin J, P.real (A i ∩ B j) = P.real Set.univ := by
  have hinner : ∀ i : Fin I, ∑ j : Fin J, P.real (A i ∩ B j) = P.real (A i) := by
    intro i
    have hdisj : Pairwise (Disjoint on fun j : Fin J ↦ A i ∩ B j) :=
      fun j₁ j₂ hj ↦ (hB.2.1 hj).mono Set.inter_subset_right Set.inter_subset_right
    have hmeas : ∀ j : Fin J, MeasurableSet (A i ∩ B j) :=
      fun j ↦ (hmA _ (hA.1 i)).inter (hmB _ (hB.1 j))
    rw [← MeasureTheory.measureReal_iUnion_fintype hdisj hmeas, ← Set.inter_iUnion, hB.2.2,
      Set.inter_univ]
  simp_rw [hinner]
  exact sum_measureReal_partition hmA hA

private lemma sum_betaDep_terms_le {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {I J : ℕ} {A : Fin I → Set Ω} {B : Fin J → Set Ω}
    (hA : IsFiniteMeasurablePartition mA A) (hB : IsFiniteMeasurablePartition mB B) :
    (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
        |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| ≤
      (1 / 2 : ℝ) * (P.real Set.univ + P.real Set.univ * P.real Set.univ) := by
  have hterm : ∀ i j,
      |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| ≤
        P.real (A i ∩ B j) + P.real (A i) * P.real (B j) := fun i j ↦ by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
  have hsum_le :
      ∑ i : Fin I, ∑ j : Fin J, |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| ≤
        ∑ i : Fin I, ∑ j : Fin J, (P.real (A i ∩ B j) + P.real (A i) * P.real (B j)) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  have hrhs :
      ∑ i : Fin I, ∑ j : Fin J, (P.real (A i ∩ B j) + P.real (A i) * P.real (B j)) =
        P.real Set.univ + P.real Set.univ * P.real Set.univ := by
    simp_rw [Finset.sum_add_distrib]
    rw [sum_measureReal_inter_partition hmA hmB hA hB, ← Finset.sum_mul_sum,
      sum_measureReal_partition hmA hA, sum_measureReal_partition hmB hB]
  linarith

/-- The defining set of `betaDep` is nonempty (witnessed by the 1-cell partition `{Set.univ}`). -/
lemma nonempty_betaDep_set {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    {r : ℝ | ∃ (I J : ℕ) (_ : 0 < I) (_ : 0 < J) (A : Fin I → Set Ω) (B : Fin J → Set Ω),
      IsFiniteMeasurablePartition mA A ∧ IsFiniteMeasurablePartition mB B ∧
        r = (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
          |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)|}.Nonempty := by
  refine ⟨_, 1, 1, Nat.one_pos, Nat.one_pos, fun _ ↦ Set.univ, fun _ ↦ Set.univ,
    ⟨fun _ ↦ @MeasurableSet.univ Ω mA, fun _ _ h ↦ absurd (Subsingleton.elim _ _) h,
      Set.iUnion_const Set.univ⟩,
    ⟨fun _ ↦ @MeasurableSet.univ Ω mB, fun _ _ h ↦ absurd (Subsingleton.elim _ _) h,
      Set.iUnion_const Set.univ⟩,
    rfl⟩

/-- Under a finite measure `P` and `mA ≤ mΩ`, `mB ≤ mΩ`, the defining set of `betaDep` is
bounded above. -/
lemma bddAbove_betaDep_set {Ω : Type*} {mA mB : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    BddAbove {r : ℝ | ∃ (I J : ℕ) (_ : 0 < I) (_ : 0 < J) (A : Fin I → Set Ω)
      (B : Fin J → Set Ω), IsFiniteMeasurablePartition mA A ∧
        IsFiniteMeasurablePartition mB B ∧
          r = (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
            |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)|} :=
  ⟨(1 / 2 : ℝ) * (P.real Set.univ + P.real Set.univ * P.real Set.univ),
    fun _ ⟨_, _, _, _, _, _, hA, hB, hr⟩ ↦ hr ▸ sum_betaDep_terms_le hmA hmB hA hB⟩

/-- Pointwise upper bound on partition sums by `betaDep`. -/
lemma le_betaDep {Ω : Type*} {mA mB : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {I J : ℕ} (hI : 0 < I) (hJ : 0 < J) {A : Fin I → Set Ω} {B : Fin J → Set Ω}
    (hA : IsFiniteMeasurablePartition mA A) (hB : IsFiniteMeasurablePartition mB B) :
    (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
        |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| ≤
      betaDep mA mB P :=
  le_csSup (bddAbove_betaDep_set hmA hmB) ⟨I, J, hI, hJ, A, B, hA, hB, rfl⟩

/-- Least-upper-bound characterization of `betaDep mA mB P ≤ c`. -/
lemma betaDep_le_iff {Ω : Type*} {mA mB : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {c : ℝ} :
    betaDep mA mB P ≤ c ↔
      ∀ (I J : ℕ), 0 < I → 0 < J → ∀ (A : Fin I → Set Ω) (B : Fin J → Set Ω),
        IsFiniteMeasurablePartition mA A → IsFiniteMeasurablePartition mB B →
          (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
            |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| ≤ c := by
  rw [betaDep_def, csSup_le_iff (bddAbove_betaDep_set hmA hmB) (nonempty_betaDep_set mA mB P)]
  exact ⟨fun h I J hI hJ A B hA hB ↦ h _ ⟨I, J, hI, hJ, A, B, hA, hB, rfl⟩,
    fun h _ ⟨I, J, hI, hJ, A, B, hA, hB, hr⟩ ↦ hr ▸ h I J hI hJ A B hA hB⟩

/-- Nonnegativity of `betaDep`. -/
theorem betaDep_nonneg {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    0 ≤ betaDep mA mB P :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Symmetry of `betaDep`. -/
theorem betaDep_comm {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    betaDep mA mB P = betaDep mB mA P := by
  rw [betaDep_def, betaDep_def]
  congr 1; ext r
  constructor <;> rintro ⟨I, J, hI, hJ, A, B, hA, hB, rfl⟩ <;>
    exact ⟨J, I, hJ, hI, B, A, hB, hA, by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Set.inter_comm, mul_comm]⟩

/-- Monotonicity of `betaDep` under refining $\sigma$-algebras. -/
theorem betaDep_mono {Ω : Type*} {mA₁ mA₂ mB₁ mB₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hmA₂ : mA₂ ≤ mΩ) (hmB₂ : mB₂ ≤ mΩ)
    (hA : mA₁ ≤ mA₂) (hB : mB₁ ≤ mB₂) :
    betaDep mA₁ mB₁ P ≤ betaDep mA₂ mB₂ P := by
  have hmA₁ : mA₁ ≤ mΩ := hA.trans hmA₂
  have hmB₁ : mB₁ ≤ mΩ := hB.trans hmB₂
  rw [betaDep_le_iff hmA₁ hmB₁]
  intro I J hI hJ A B hA_part hB_part
  exact le_betaDep hmA₂ hmB₂ hI hJ
    ⟨fun i ↦ hA _ (hA_part.1 i), hA_part.2.1, hA_part.2.2⟩
    ⟨fun j ↦ hB _ (hB_part.1 j), hB_part.2.1, hB_part.2.2⟩

/-- Universal upper bound `betaDep mA mB P ≤ 1` on a probability space. -/
theorem betaDep_le_one {Ω : Type*} {mA mB : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    betaDep mA mB P ≤ 1 := by
  rw [betaDep_le_iff hmA hmB]
  intro I J _ _ A B hA hB
  have hle := sum_betaDep_terms_le (P := P) hmA hmB hA hB
  rw [probReal_univ (μ := P)] at hle
  linarith

/-- Vanishing of `betaDep` under the zero measure. -/
@[simp, grind =]
lemma betaDep_zero_measure {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] :
    betaDep mA mB (0 : Measure Ω) = 0 := by
  have hS :
      {r : ℝ | ∃ (I J : ℕ) (_ : 0 < I) (_ : 0 < J) (A : Fin I → Set Ω) (B : Fin J → Set Ω),
        IsFiniteMeasurablePartition mA A ∧ IsFiniteMeasurablePartition mB B ∧
          r = (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
            |(0 : Measure Ω).real (A i ∩ B j) -
              (0 : Measure Ω).real (A i) * (0 : Measure Ω).real (B j)|} = {0} := by
    ext r
    simp only [Measure.real, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, mul_zero,
      sub_self, abs_zero, Finset.sum_const_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, _, _, _, _, _, _, rfl⟩; rfl
    · rintro rfl
      exact ⟨1, 1, Nat.one_pos, Nat.one_pos, fun _ ↦ Set.univ, fun _ ↦ Set.univ,
        ⟨fun _ ↦ @MeasurableSet.univ Ω mA, fun _ _ h ↦ absurd (Subsingleton.elim _ _) h,
          Set.iUnion_const Set.univ⟩,
        ⟨fun _ ↦ @MeasurableSet.univ Ω mB, fun _ _ h ↦ absurd (Subsingleton.elim _ _) h,
          Set.iUnion_const Set.univ⟩,
        rfl⟩
  rw [betaDep_def, hS, csSup_singleton]

/-- Vanishing of `betaDep ⊥ mB P` on a probability space. -/
@[simp, grind =]
lemma betaDep_bot_left {Ω : Type*} (mB : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hmB : mB ≤ mΩ) :
    betaDep ⊥ mB P = 0 := by
  refine le_antisymm ?_ (betaDep_nonneg ⊥ mB P)
  rw [betaDep_le_iff bot_le hmB]
  intro I J _ _ A B hA _
  have hterm : ∀ i j, |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| = 0 := by
    intro i j
    rcases (MeasurableSpace.measurableSet_bot_iff.mp (hA.1 i)) with h0 | huniv
    · simp [h0]
    · simp [huniv, probReal_univ]
  simp [hterm]

/-- Vanishing of `betaDep mA ⊥ P` on a probability space. -/
@[simp, grind =]
lemma betaDep_bot_right {Ω : Type*} (mA : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hmA : mA ≤ mΩ) :
    betaDep mA ⊥ P = 0 := by
  rw [betaDep_comm]
  exact betaDep_bot_left mA P hmA

/-- Quantitative comparison `2 * alphaDep mA mB P ≤ betaDep mA mB P` on a probability space
(equation (1.4)). -/
theorem two_mul_alphaDep_le_betaDep {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    2 * alphaDep mA mB P ≤ betaDep mA mB P := by
  suffices h : alphaDep mA mB P ≤ betaDep mA mB P / 2 by linarith
  rw [alphaDep_le_iff]
  intro A B hA hB
  let A' : Fin 2 → Set Ω := ![A, Aᶜ]
  let B' : Fin 2 → Set Ω := ![B, Bᶜ]
  have hA' : IsFiniteMeasurablePartition mA A' := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i
      · exact hA
      · exact hA.compl
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hij
    · ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Fin.exists_fin_two,
        A', Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_compl_iff]; exact em (ω ∈ A)
  have hB' : IsFiniteMeasurablePartition mB B' := by
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases j
      · exact hB
      · exact hB.compl
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hij
    · ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Fin.exists_fin_two,
        B', Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_compl_iff]; exact em (ω ∈ B)
  have hbeta := le_betaDep (P := P) hmA hmB (by norm_num : 0 < 2) (by norm_num : 0 < 2) hA' hB'
  have hAm := hmA A hA
  have hBm := hmB B hB
  have hAc : P.real Aᶜ = 1 - P.real A := probReal_compl_eq_one_sub hAm
  have hBc : P.real Bᶜ = 1 - P.real B := probReal_compl_eq_one_sub hBm
  have hAcB : P.real (Aᶜ ∩ B) = P.real B - P.real (A ∩ B) := by
    have hs : B \ A = Aᶜ ∩ B := by ext ω; simp [and_comm]
    have hsum := measureReal_inter_add_sdiff (μ := P) (s := B) hAm
    rw [Set.inter_comm, hs] at hsum
    linarith
  have hABc : P.real (A ∩ Bᶜ) = P.real A - P.real (A ∩ B) := by
    have hs : A \ B = A ∩ Bᶜ := by ext ω; simp
    have hsum := measureReal_inter_add_sdiff (μ := P) (s := A) hBm
    rw [hs] at hsum
    linarith
  have hAcBc : P.real (Aᶜ ∩ Bᶜ) = 1 - P.real A - P.real B + P.real (A ∩ B) := by
    have hs : Aᶜ \ B = Aᶜ ∩ Bᶜ := by ext ω; simp
    have hsum := measureReal_inter_add_sdiff (μ := P) (s := Aᶜ) hBm
    rw [hs, hAc, hAcB] at hsum
    linarith
  set d := P.real (A ∩ B) - P.real A * P.real B
  have h1 : P.real (Aᶜ ∩ B) - P.real Aᶜ * P.real B = -d := by rw [hAcB, hAc]; ring
  have h2 : P.real (A ∩ Bᶜ) - P.real A * P.real Bᶜ = -d := by rw [hABc, hBc]; ring
  have h3 : P.real (Aᶜ ∩ Bᶜ) - P.real Aᶜ * P.real Bᶜ = d := by rw [hAcBc, hAc, hBc]; ring
  have hsum_eq :
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
          |P.real (A' i ∩ B' j) - P.real (A' i) * P.real (B' j)| =
        2 * |d| := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    change (1 / 2 : ℝ) * ((|P.real (A ∩ B) - P.real A * P.real B| +
        |P.real (A ∩ Bᶜ) - P.real A * P.real Bᶜ|) +
      (|P.real (Aᶜ ∩ B) - P.real Aᶜ * P.real B| +
        |P.real (Aᶜ ∩ Bᶜ) - P.real Aᶜ * P.real Bᶜ|)) = 2 * |d|
    rw [h1, h2, h3, abs_neg]
    dsimp [d]
    ring
  rw [hsum_eq] at hbeta
  linarith

/-- Independence equivalence for `betaDep`. -/
theorem indep_iff_betaDep_eq_zero {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    ProbabilityTheory.Indep mA mB P ↔ betaDep mA mB P = 0 := by
  constructor
  · intro hindep
    refine le_antisymm ?_ (betaDep_nonneg mA mB P)
    rw [betaDep_le_iff hmA hmB]
    intro I J _ _ A B hA hB
    have hterm : ∀ i j, |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| = 0 := by
      intro i j
      have hind := (ProbabilityTheory.Indep_iff mA mB P).mp hindep (A i) (B j) (hA.1 i) (hB.1 j)
      have hreal : P.real (A i ∩ B j) = P.real (A i) * P.real (B j) := by
        simp only [Measure.real, hind, ENNReal.toReal_mul]
      rw [hreal, sub_self, abs_zero]
    simp [hterm]
  · intro h0
    rw [indep_iff_alphaDep_eq_zero]
    have h1 := alphaDep_nonneg mA mB P
    have h2 := two_mul_alphaDep_le_betaDep (P := P) hmA hmB
    linarith

/-- Strict positivity of `betaDep` when `mA` and `mB` are not independent. -/
theorem betaDep_pos_of_not_indep {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) (h : ¬ ProbabilityTheory.Indep mA mB P) :
    0 < betaDep mA mB P :=
  (betaDep_nonneg mA mB P).lt_of_ne' (mt (indep_iff_betaDep_eq_zero hmA hmB).mpr h)

private noncomputable def disjointify {α : Type*} {I : ℕ} (S : Fin I → Set α) (i : Fin I) :
    Set α :=
  if i.1 + 1 < I then S i \ ⋃ (k : Fin I) (_ : k < i), S k
  else (⋃ (k : Fin I) (_ : k < i), S k)ᶜ

private lemma disjointify_preimage {α β : Type*} (φ : α → β) {I : ℕ} (S : Fin I → Set β)
    (i : Fin I) :
    φ ⁻¹' (disjointify S i) = disjointify (fun k ↦ φ ⁻¹' S k) i := by
  dsimp [disjointify]
  split_ifs
  · simp only [Set.preimage_sdiff, Set.preimage_iUnion]
  · simp only [Set.preimage_compl, Set.preimage_iUnion]

private lemma measurableSet_disjointify {α : Type*} (m : MeasurableSpace α) {I : ℕ}
    {S : Fin I → Set α} (hS : ∀ k, MeasurableSet[m] (S k)) (i : Fin I) :
    MeasurableSet[m] (disjointify S i) := by
  dsimp [disjointify]
  split_ifs
  · exact (hS i).diff (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hS k)
  · exact (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hS k).compl

private lemma pairwise_disjoint_disjointify {α : Type*} {I : ℕ} (S : Fin I → Set α) :
    Pairwise (Disjoint on disjointify S) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this S hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hi_lt : i.1 + 1 < I := by omega
  rw [Function.onFun, disjointify, disjointify]
  split_ifs
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    exact hxj (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)

private lemma iUnion_disjointify {α : Type*} {I : ℕ} (hI : 0 < I) (S : Fin I → Set α) :
    (⋃ i : Fin I, disjointify S i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  classical
  let s : Finset (Fin I) := Finset.univ.filter (fun k ↦ k.1 + 1 < I ∧ x ∈ S k)
  by_cases hs : s.Nonempty
  · obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image s (fun k : Fin I ↦ k.1) hs
    have hk_filt := (Finset.mem_filter.mp hk_mem).2
    refine ⟨k, ?_⟩
    rw [disjointify]
    split_ifs with h_if
    · refine ⟨hk_filt.2, ?_⟩
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro j hj_lt hj_mem
      have hj_in : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, hj_mem⟩
      have hle := hk_min j hj_in
      exact absurd hle (not_le_of_gt hj_lt)
    · exact absurd hk_filt.1 h_if
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hs
    let last : Fin I := ⟨I - 1, Nat.sub_lt hI Nat.one_pos⟩
    have hlast_not : ¬ (last.1 + 1 < I) := by dsimp [last]; omega
    refine ⟨last, ?_⟩
    rw [disjointify]
    split_ifs
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro j hj_lt hj_mem
    have hj_ltI : j.1 + 1 < I := by dsimp [last] at hj_lt; omega
    exact hs (Finset.mem_univ j) ⟨hj_ltI, hj_mem⟩

private lemma disjointify_eq_of_partition {α : Type*} {I : ℕ} {A : Fin I → Set α}
    (hdisj : Pairwise (Disjoint on A)) (hcov : (⋃ i, A i) = Set.univ) (i : Fin I) :
    disjointify A i = A i := by
  dsimp [disjointify]
  split_ifs with hi
  · ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and,
      and_iff_left_iff_imp]
    intro hx k hk hx'
    exact Set.disjoint_left.mp (hdisj hk.ne) hx' hx
  · ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · intro hnot
      have hx_univ : x ∈ (⋃ k, A k) := hcov ▸ Set.mem_univ x
      rcases Set.mem_iUnion.mp hx_univ with ⟨k, hk⟩
      by_cases hki : k = i
      · exact hki ▸ hk
      · exact False.elim (hnot k (lt_of_le_of_ne (by omega) hki) hk)
    · intro hxi k hk hxk
      exact Set.disjoint_left.mp (hdisj hk.ne) hxk hxi

/-- Pushforward invariance of `betaDep` along a measurable map. -/
theorem betaDep_comap {Ω Ω' : Type*} {mA' mB' : MeasurableSpace Ω'}
    [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {P : Measure Ω}
    (hmA' : mA' ≤ mΩ') (hmB' : mB' ≤ mΩ')
    {φ : Ω → Ω'} (hφ : Measurable φ) [IsFiniteMeasure P] :
    betaDep (mA'.comap φ) (mB'.comap φ) P = betaDep mA' mB' (P.map φ) := by
  have hmA : mA'.comap φ ≤ mΩ := fun _ ⟨t, ht, hs⟩ ↦ hs ▸ hφ (hmA' t ht)
  have hmB : mB'.comap φ ≤ mΩ := fun _ ⟨t, ht, hs⟩ ↦ hs ▸ hφ (hmB' t ht)
  refine le_antisymm ?_ ?_
  · rw [betaDep_le_iff hmA hmB]
    intro I J hI hJ A B hA hB
    have hSA_ex : ∀ i : Fin I, ∃ S : Set Ω', MeasurableSet[mA'] S ∧ φ ⁻¹' S = A i := hA.1
    have hSB_ex : ∀ j : Fin J, ∃ T : Set Ω', MeasurableSet[mB'] T ∧ φ ⁻¹' T = B j := hB.1
    choose SA hSA_m hSA_eq using hSA_ex
    choose SB hSB_m hSB_eq using hSB_ex
    let A' : Fin I → Set Ω' := disjointify SA
    let B' : Fin J → Set Ω' := disjointify SB
    have hA' : IsFiniteMeasurablePartition mA' A' :=
      ⟨measurableSet_disjointify mA' hSA_m, pairwise_disjoint_disjointify SA,
        iUnion_disjointify hI SA⟩
    have hB' : IsFiniteMeasurablePartition mB' B' :=
      ⟨measurableSet_disjointify mB' hSB_m, pairwise_disjoint_disjointify SB,
        iUnion_disjointify hJ SB⟩
    have hpreA : ∀ i, φ ⁻¹' A' i = A i := fun i ↦ by
      rw [disjointify_preimage]
      simp_rw [hSA_eq]
      exact disjointify_eq_of_partition hA.2.1 hA.2.2 i
    have hpreB : ∀ j, φ ⁻¹' B' j = B j := fun j ↦ by
      rw [disjointify_preimage]
      simp_rw [hSB_eq]
      exact disjointify_eq_of_partition hB.2.1 hB.2.2 j
    have hterm : ∀ i j,
        |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| =
          |(P.map φ).real (A' i ∩ B' j) - (P.map φ).real (A' i) * (P.map φ).real (B' j)| := by
      intro i j
      rw [MeasureTheory.map_measureReal_apply hφ ((hmA' _ (hA'.1 i)).inter (hmB' _ (hB'.1 j))),
        MeasureTheory.map_measureReal_apply hφ (hmA' _ (hA'.1 i)),
        MeasureTheory.map_measureReal_apply hφ (hmB' _ (hB'.1 j)),
        Set.preimage_inter, hpreA, hpreB]
    simp_rw [hterm]
    exact le_betaDep hmA' hmB' hI hJ hA' hB'
  · rw [betaDep_le_iff hmA' hmB']
    intro I J hI hJ A' B' hA' hB'
    let A : Fin I → Set Ω := fun i ↦ φ ⁻¹' A' i
    let B : Fin J → Set Ω := fun j ↦ φ ⁻¹' B' j
    have hA : IsFiniteMeasurablePartition (mA'.comap φ) A := by
      refine ⟨fun i ↦ ⟨A' i, hA'.1 i, rfl⟩, fun i₁ i₂ hne ↦ ?_, ?_⟩
      · exact (hA'.2.1 hne).preimage φ
      · rw [← Set.preimage_iUnion, hA'.2.2, Set.preimage_univ]
    have hB : IsFiniteMeasurablePartition (mB'.comap φ) B := by
      refine ⟨fun j ↦ ⟨B' j, hB'.1 j, rfl⟩, fun j₁ j₂ hne ↦ ?_, ?_⟩
      · exact (hB'.2.1 hne).preimage φ
      · rw [← Set.preimage_iUnion, hB'.2.2, Set.preimage_univ]
    have hterm : ∀ i j,
        |(P.map φ).real (A' i ∩ B' j) - (P.map φ).real (A' i) * (P.map φ).real (B' j)| =
          |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| := by
      intro i j
      rw [MeasureTheory.map_measureReal_apply hφ ((hmA' _ (hA'.1 i)).inter (hmB' _ (hB'.1 j))),
        MeasureTheory.map_measureReal_apply hφ (hmA' _ (hA'.1 i)),
        MeasureTheory.map_measureReal_apply hφ (hmB' _ (hB'.1 j)),
        Set.preimage_inter]
    simp_rw [hterm]
    exact le_betaDep hmA hmB hI hJ hA hB

/-- Invariance of `betaDep` under a measurable equivalence. -/
theorem betaDep_map_equiv {Ω Ω' : Type*} (mA mB : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} (e : Ω ≃ᵐ Ω') (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) [IsFiniteMeasure P] :
    betaDep (mA.comap e.symm) (mB.comap e.symm) (P.map e) = betaDep mA mB P := by
  have hmA' : mA.comap e.symm ≤ mΩ' := fun s ⟨t, ht, hs⟩ ↦ by
    rw [← hs]; exact e.symm.measurable (hmA t ht)
  have hmB' : mB.comap e.symm ≤ mΩ' := fun s ⟨t, ht, hs⟩ ↦ by
    rw [← hs]; exact e.symm.measurable (hmB t ht)
  rw [← betaDep_comap hmA' hmB' e.measurable, MeasurableSpace.comap_comp,
    MeasurableSpace.comap_comp]
  have hcomp : ((e.symm : Ω' → Ω) ∘ (e : Ω → Ω')) = id := by ext ω; simp
  rw [hcomp, MeasurableSpace.comap_id, MeasurableSpace.comap_id]

end BetaDepAPI

end Papers.arxiv_2210_00355
