module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Bounds on Irrationality
   Measures and the Flint-Hills Series", arXiv:2208.13356 (v1),
   https://arxiv.org/abs/2208.13356. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.NumberTheory.DiophantineApproximation.Exponent

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Order.Basic

/-!
# Core Definitions for Irrationality Measures and Generalized Flint–Hills Series

This module defines the fundamental notions from Section 2 of Alex Meiburg,
*Bounds on Irrationality Measures and the Flint-Hills Series* (`arXiv:2208.13356`), stated on
canonical `Mathlib` and `TauCeti` types:

1. **Irrationality measure** (`irrationalityMeasure`): bridged directly to
   `TauCeti.irrationalityExponent : ℝ → ℝ≥0∞`, with characterizations via infinitely many /
   finitely many rational approximations (both reduced rationals `r : ℚ` and integer-natural pairs
   `(p, q) : ℤ × ℕ`), inversion invariance, and the Dirichlet lower bound
   `2 ≤ irrationalityMeasure α` for irrational `α`.
2. **Good rational approximations** (`IsEpsGoodApprox`, `goodApproxDens`): `ε`-good rational
   approximations `p / q` to `α` with `irrationalityMeasure α ≠ ⊤` and
   `0 < |α - p / q| < q ^ (-(μ(α) - ε))`, and the set `goodApproxDens α ε : Set ℕ` of positive
   denominators admitting a positive numerator `p`.
3. **Approximation exponents and `δ`-closeness** (`approxExponent`, `IsDeltaClose`): the
   approximation exponent `r_α(q) = -log_q(⨅ p ∈ ℤ, |1 / α - p / q|)` realized via
   `round (q / α)`, together with exact inversion formulas and `δ`-closeness `q₂ - q₁ < q₁ ^ δ`.
4. **Sine-like periodic functions and generalized Flint–Hills series** (`IsSineLike`,
   `flintHillsTerm`, `flintHillsPartialSum`, `flintHillsClassicalTerm`): periodic functions
   sandwiched linearly near multiples of their period `α`, instantiated on `|Real.sin x|` with
   period `Real.pi` and constants `(1 / 2, 1)`, equivalence of `ℕ`- and `ℤ`-periodicity
   (`isSineLike_of_nat_periodic`), refutation of the unbarred linear sandwich
   (`not_sineLike_without_abs`), and the series terms `n ^ (-u) * P(n) ^ (-v)`.

## Main declarations

- `Papers.arxiv_2208_13356.irrationalityMeasure`
- `Papers.arxiv_2208_13356.infinite_rat_of_lt_irrationalityMeasure`
- `Papers.arxiv_2208_13356.finite_rat_of_gt_irrationalityMeasure`
- `Papers.arxiv_2208_13356.infinite_pair_of_lt_irrationalityMeasure`
- `Papers.arxiv_2208_13356.finite_pair_of_gt_irrationalityMeasure`
- `Papers.arxiv_2208_13356.IsEpsGoodApprox`
- `Papers.arxiv_2208_13356.goodApproxDens`
- `Papers.arxiv_2208_13356.ciInf_abs_inv_sub_div`
- `Papers.arxiv_2208_13356.approxExponent`
- `Papers.arxiv_2208_13356.approxExponent_eq_neg_logb_iInf`
- `Papers.arxiv_2208_13356.IsDeltaClose`
- `Papers.arxiv_2208_13356.IsSineLike`
- `Papers.arxiv_2208_13356.isSineLike_of_nat_periodic`
- `Papers.arxiv_2208_13356.not_sineLike_without_abs`
- `Papers.arxiv_2208_13356.isSineLike_abs_sin`
- `Papers.arxiv_2208_13356.flintHillsTerm`
- `Papers.arxiv_2208_13356.flintHillsPartialSum`
- `Papers.arxiv_2208_13356.flintHillsClassicalTerm`

## Source correspondence

- `main.tex`:
  - Definition 2.1 (Irrationality measure): `irrationalityMeasure`,
    `infinite_pair_of_lt_irrationalityMeasure`, `finite_pair_of_gt_irrationalityMeasure`.
  - Definition 2.2 (`ε`-good approximation) & Theorem 2.5 (`\label{thm:a}`, set `Q`):
    `IsEpsGoodApprox`, `goodApproxDens`.
  - Definition 2.3 (Approximation exponent, eq. (1)): `ciInf_abs_inv_sub_div`, `approxExponent`,
    `approxExponent_eq_neg_logb_iInf`.
  - Definition 2.4 (`δ`-close approximations): `IsDeltaClose`.
  - Section 2 (Sine-like functions & generalized Flint–Hills series): `IsSineLike`,
    `isSineLike_of_nat_periodic`, `not_sineLike_without_abs`, `isSineLike_abs_sin`,
    `flintHillsTerm`, `flintHillsPartialSum`, `flintHillsClassicalTerm`.

## Formalization notes

- Definition 2.3 (`eq. (1)`) writes `1 / α` outside the absolute value in
  `1 - log_q((1 / α) min |q - α p|)`; for `α > 0` (the standing regime throughout the paper)
  `1 / α > 0`, so both forms coincide.
- Section 2 states the linear sandwich for a sine-like function `P` on `|x| ≤ α / 2` as
  `B₁ x ≤ P(x) ≤ B₂ x` without absolute value bars around `x`; at `x = -(α / 2)` periodicity
  forces `P(α / 2) = P(-(α / 2))`, making the unbarred condition unsatisfiable for any
  `α, B₁, B₂ > 0` (`not_sineLike_without_abs`), so `B₁ |x| ≤ P(x) ≤ B₂ |x|` is required.
-/

public section

namespace Papers.arxiv_2208_13356

open Filter Set
open scoped ENNReal Topology

/-! ### Definition 2.1: Irrationality measure -/

/-- The irrationality measure `μ(α) ∈ [1, ∞]` of a real number `α` (Definition 2.1 of
`arXiv:2208.13356`), defined via `TauCeti.irrationalityExponent α`. -/
noncomputable def irrationalityMeasure (α : ℝ) : ℝ≥0∞ :=
  TauCeti.irrationalityExponent α

/-- Definitional unfolding of `irrationalityMeasure`. -/
theorem irrationalityMeasure_def (α : ℝ) :
    irrationalityMeasure α = TauCeti.irrationalityExponent α := by
  simp [irrationalityMeasure]

/-- The irrationality measure is invariant under inversion (`μ(1 / α) = μ(α)`). -/
@[simp]
theorem irrationalityMeasure_inv (α : ℝ) :
    irrationalityMeasure α⁻¹ = irrationalityMeasure α := by
  simp only [irrationalityMeasure_def, TauCeti.irrationalityExponent_inv]

/-- Every irrational real number has irrationality measure at least `2`. -/
theorem two_le_irrationalityMeasure {α : ℝ} (hα : Irrational α) :
    2 ≤ irrationalityMeasure α := by
  rw [irrationalityMeasure_def]
  exact (TauCeti.two_le_irrationalityExponent_iff α).mpr hα

/-- Any real number with irrationality measure strictly greater than `1` is irrational. -/
theorem irrational_of_one_lt_irrationalityMeasure {α : ℝ} (hα : 1 < irrationalityMeasure α) :
    Irrational α := by
  rw [irrationalityMeasure_def] at hα
  exact TauCeti.irrational_of_one_lt_irrationalityExponent hα

/-- For any exponent `s` strictly below `μ(α)`, there are infinitely many reduced rationals `r`
with `|α - r| < r.den ^ (-s)`. -/
theorem infinite_rat_of_lt_irrationalityMeasure {α s : ℝ}
    (hs : ENNReal.ofReal s < irrationalityMeasure α) :
    {r : ℚ | |α - r| < (r.den : ℝ) ^ (-s)}.Infinite := by
  rw [irrationalityMeasure_def, TauCeti.irrationalityExponent_eq_iSup_infinite] at hs
  obtain ⟨p, hp⟩ := lt_iSup_iff.mp hs
  obtain ⟨hp_inf, hsp⟩ := lt_iSup_iff.mp hp
  have hsp' : s < p := (ENNReal.ofReal_lt_ofReal_iff'.mp hsp).1
  refine hp_inf.mono fun r hr ↦ ?_
  rw [mem_ofPred_eq] at hr ⊢
  refine lt_of_lt_of_le hr ?_
  have hd : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
  exact Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg hsp'.le)

/-- For any exponent `s` strictly above `μ(α)`, only finitely many reduced rationals `r` satisfy
`|α - r| < r.den ^ (-s)`. -/
theorem finite_rat_of_gt_irrationalityMeasure {α s : ℝ}
    (hs : irrationalityMeasure α < ENNReal.ofReal s) :
    {r : ℚ | |α - r| < (r.den : ℝ) ^ (-s)}.Finite := by
  by_contra hinf
  have hle : ENNReal.ofReal s ≤ irrationalityMeasure α := by
    rw [irrationalityMeasure_def, TauCeti.irrationalityExponent_eq_iSup_infinite]
    exact le_iSup₂_of_le s hinf le_rfl
  exact hs.not_ge hle

/-- For any exponent `s` strictly below `μ(α)`, there are infinitely many pairs
`(p, q) : ℤ × ℕ` with `q > 0` and `0 < |α - p / q| < q ^ (-s)` (Definition 2.1 of
`arXiv:2208.13356`). -/
theorem infinite_pair_of_lt_irrationalityMeasure {α s : ℝ}
    (hs : ENNReal.ofReal s < irrationalityMeasure α) :
    {pq : ℤ × ℕ | 0 < pq.2 ∧ 0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-s)}.Infinite := by
  have hS_inf : {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-s)}.Infinite :=
    infinite_rat_of_lt_irrationalityMeasure hs
  have hfin_eq : {r : ℚ | (r : ℝ) = α}.Finite :=
    Set.Subsingleton.finite fun r₁ hr₁ r₂ hr₂ ↦ Rat.cast_injective (hr₁.trans hr₂.symm)
  set S' : Set ℚ := {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-s)} \ {r : ℚ | (r : ℝ) = α}
  have hS'_inf : S'.Infinite := hS_inf.sdiff hfin_eq
  let f : ℚ → ℤ × ℕ := fun r ↦ (r.num, r.den)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    have hnum : r₁.num = r₂.num := (Prod.ext_iff.mp h).1
    have hden : r₁.den = r₂.den := (Prod.ext_iff.mp h).2
    exact Rat.ext hnum hden
  refine (hS'_inf.image hf_inj.injOn).mono ?_
  rintro pq ⟨r, ⟨hrS, hr_ne⟩, rfl⟩
  rw [mem_ofPred_eq] at hrS hr_ne ⊢
  refine ⟨r.pos, ?_, ?_⟩
  · simpa [f, Rat.cast_def] using abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hr_ne))
  · simpa [f, Rat.cast_def] using hrS

/-- For any exponent `s` strictly above `μ(α)`, only finitely many pairs `(p, q) : ℤ × ℕ` with
`q > 0` satisfy `0 < |α - p / q| < q ^ (-s)` (Definition 2.1 of `arXiv:2208.13356`). -/
theorem finite_pair_of_gt_irrationalityMeasure {α s : ℝ}
    (hs : irrationalityMeasure α < ENNReal.ofReal s) :
    {pq : ℤ × ℕ | 0 < pq.2 ∧ 0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-s)}.Finite := by
  have hs_gt1 : (1 : ℝ) < s := by
    by_contra hle
    push Not at hle
    have hle' : ENNReal.ofReal s ≤ irrationalityMeasure α := by
      refine (ENNReal.ofReal_le_ofReal hle).trans ?_
      rw [ENNReal.ofReal_one, irrationalityMeasure_def]
      exact TauCeti.one_le_irrationalityExponent α
    exact hs.not_ge hle'
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  set S : Set (ℤ × ℕ) :=
    {pq : ℤ × ℕ | 0 < pq.2 ∧ 0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-s)}
  set R : Set ℚ := {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-s)}
  have hR_fin : R.Finite := finite_rat_of_gt_irrationalityMeasure hs
  let φ : ℤ × ℕ → ℚ := fun pq ↦ (pq.1 : ℚ) / (pq.2 : ℚ)
  have hmaps : Set.MapsTo φ S R := by
    intro pq hpq
    obtain ⟨hq_pos, _, habs_lt⟩ := hpq
    set r : ℚ := φ pq
    have hmulQ : r * (pq.2 : ℚ) = (pq.1 : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq_pos.ne')
    have hmulZ : r.num * (pq.2 : ℤ) = pq.1 * (r.den : ℤ) := by
      have h1 : ((r.num * (pq.2 : ℤ) : ℤ) : ℚ) = ((pq.1 * (r.den : ℤ) : ℤ) : ℚ) := by
        push_cast
        calc (r.num : ℚ) * (pq.2 : ℚ)
            = (r * (r.den : ℚ)) * (pq.2 : ℚ) := by rw [Rat.mul_den_eq_num]
          _ = (r * (pq.2 : ℚ)) * (r.den : ℚ) := by ring
          _ = (pq.1 : ℚ) * (r.den : ℚ) := by rw [hmulQ]
      exact Int.cast_injective h1
    have habs_eq : r.num.natAbs * pq.2 = r.den * pq.1.natAbs := by
      have h1 := congrArg Int.natAbs hmulZ
      simpa [Int.natAbs_mul, mul_comm] using h1
    have hdvd : r.den ∣ pq.2 :=
      r.reduced.symm.dvd_of_dvd_mul_left ⟨pq.1.natAbs, habs_eq⟩
    have hden_le : r.den ≤ pq.2 := Nat.le_of_dvd hq_pos hdvd
    have hcast : (r : ℝ) = (pq.1 : ℝ) / (pq.2 : ℝ) := by simp [r, φ]
    rw [mem_ofPred_eq, hcast]
    refine habs_lt.trans_le ?_
    have hden0 : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
    have hden_leR : (r.den : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hden_le
    exact Real.rpow_le_rpow_of_nonpos hden0 hden_leR (neg_nonpos.mpr hs_pos.le)
  have hfib : ∀ r : ℚ, (S ∩ φ ⁻¹' {r}).Finite := by
    intro r
    set N : ℕ := ⌈|α - (r : ℝ)|⁻¹ ^ (1 / s)⌉₊
    refine Set.Finite.of_finite_image (f := Prod.snd) ((Set.finite_Iic N).subset ?_) ?_
    · rintro q ⟨pq, ⟨⟨hq_pos, habs_pos, habs_lt⟩, hpq_r⟩, rfl⟩
      rw [mem_preimage, mem_singleton_iff] at hpq_r
      have hcast : (pq.1 : ℝ) / (pq.2 : ℝ) = (r : ℝ) := by
        simpa [φ] using congrArg (fun x : ℚ ↦ (x : ℝ)) hpq_r
      rw [hcast] at habs_pos habs_lt
      have hq_posR : (0 : ℝ) < (pq.2 : ℝ) := Nat.cast_pos.mpr hq_pos
      have h1 : (pq.2 : ℝ) ^ s < |α - (r : ℝ)|⁻¹ := by
        rw [Real.rpow_neg hq_posR.le] at habs_lt
        exact (lt_inv_comm₀ habs_pos (Real.rpow_pos_of_pos hq_posR s)).mp habs_lt
      have h2 : ((pq.2 : ℝ) ^ s) ^ (1 / s) < |α - (r : ℝ)|⁻¹ ^ (1 / s) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hq_posR.le s) h1 (one_div_pos.mpr hs_pos)
      rw [← Real.rpow_mul hq_posR.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one] at h2
      exact Set.mem_Iic.mpr (by exact_mod_cast h2.le.trans (Nat.le_ceil _))
    · rintro pq₁ ⟨⟨hq₁, _⟩, hpq₁⟩ pq₂ ⟨⟨hq₂, _⟩, hpq₂⟩ hq_eq
      rw [mem_preimage, mem_singleton_iff] at hpq₁ hpq₂
      have hq₁Q : (pq₁.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne'
      have h1 : (pq₁.1 : ℚ) = r * (pq₁.2 : ℚ) := (div_eq_iff hq₁Q).mp hpq₁
      have h2 : (pq₂.1 : ℚ) = r * (pq₂.2 : ℚ) := (div_eq_iff (hq_eq ▸ hq₁Q)).mp hpq₂
      have hp_eq : pq₁.1 = pq₂.1 := by
        exact_mod_cast (show (pq₁.1 : ℚ) = (pq₂.1 : ℚ) by rw [h1, h2, hq_eq])
      exact Prod.ext hp_eq hq_eq
  have hsub : S ⊆ ⋃ r ∈ R, S ∩ φ ⁻¹' {r} := fun pq hpq ↦
    mem_iUnion₂.mpr ⟨φ pq, hmaps hpq, hpq, rfl⟩
  exact (hR_fin.biUnion fun r _ ↦ hfib r).subset hsub

/-! ### Definition 2.2: `ε`-good approximations and their denominator set -/

/-- A rational fraction `p / q` with `q > 0` is an `ε`-good approximation to `α` (Definition 2.2
and Theorem 2.5 of `arXiv:2208.13356`) if `μ(α) ≠ ⊤` and `0 < |α - p / q| < q ^ (-(μ(α) - ε))`. -/
def IsEpsGoodApprox (α ε : ℝ) (p q : ℤ) : Prop :=
  irrationalityMeasure α ≠ ⊤ ∧ 0 < q ∧ 0 < |α - (p : ℝ) / (q : ℝ)| ∧
    |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-((irrationalityMeasure α).toReal - ε))

/-- Characterization of `IsEpsGoodApprox`. -/
@[simp]
theorem isEpsGoodApprox_iff {α ε : ℝ} {p q : ℤ} :
    IsEpsGoodApprox α ε p q ↔
      irrationalityMeasure α ≠ ⊤ ∧ 0 < q ∧ 0 < |α - (p : ℝ) / (q : ℝ)| ∧
        |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-((irrationalityMeasure α).toReal - ε)) := by
  simp [IsEpsGoodApprox]

/-- The set `Q` of positive denominators `q ∈ ℤ⁺` admitting a positive numerator `p ∈ ℤ⁺` such
that `p / q` is an `ε`-good approximation to `α` (Theorem 2.5 of `arXiv:2208.13356`). -/
def goodApproxDens (α ε : ℝ) : Set ℕ :=
  {q : ℕ | 0 < q ∧ ∃ p : ℤ, 0 < p ∧ IsEpsGoodApprox α ε p (q : ℤ)}

/-- Membership characterization for `goodApproxDens`. -/
@[simp]
theorem mem_goodApproxDens_iff {α ε : ℝ} {q : ℕ} :
    q ∈ goodApproxDens α ε ↔
      irrationalityMeasure α ≠ ⊤ ∧ 0 < q ∧ ∃ p : ℤ, 0 < p ∧ 0 < |α - (p : ℝ) / (q : ℝ)| ∧
        |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-((irrationalityMeasure α).toReal - ε)) := by
  simp only [goodApproxDens, IsEpsGoodApprox, Nat.cast_pos, mem_ofPred_eq]
  constructor
  · rintro ⟨hq0, p, hp0, hfin, _, habs_pos, habs_lt⟩
    exact ⟨hfin, hq0, p, hp0, habs_pos, habs_lt⟩
  · rintro ⟨hfin, hq0, p, hp0, habs_pos, habs_lt⟩
    exact ⟨hq0, p, hp0, hfin, hq0, habs_pos, habs_lt⟩

/-- A positive rational `r : ℚ` distinct from `α` with `|α - r| < r.den ^ (-(μ(α) - ε))` (when
`μ(α) ≠ ⊤`) places `r.den` into `goodApproxDens α ε`. -/
theorem mem_goodApproxDens_of_rat {α ε : ℝ} {r : ℚ} (hfin : irrationalityMeasure α ≠ ⊤)
    (hr_pos : 0 < r) (hr_ne : (r : ℝ) ≠ α)
    (hr_lt : |α - (r : ℝ)| < (r.den : ℝ) ^ (-((irrationalityMeasure α).toReal - ε))) :
    r.den ∈ goodApproxDens α ε := by
  refine mem_goodApproxDens_iff.mpr ⟨hfin, r.pos, r.num, Rat.num_pos.mpr hr_pos, ?_, ?_⟩
  · simpa [Rat.cast_def] using abs_pos.mpr (sub_ne_zero.mpr hr_ne.symm)
  · simpa [Rat.cast_def] using hr_lt

/-! ### Definition 2.3 & 2.4: Approximation exponent and `δ`-closeness -/

/-- Rounding `x : ℝ` to the nearest integer `round x : ℤ` minimizes `|x - p|` over all `p : ℤ`. -/
theorem abs_sub_round_le (x : ℝ) (p : ℤ) : |x - (round x : ℝ)| ≤ |x - (p : ℝ)| := by
  by_cases hp : p = round x
  · subst hp; exact le_rfl
  · have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have hdiff : (1 : ℝ) ≤ |(p : ℝ) - (round x : ℝ)| := by
      have hne : p - round x ≠ 0 := sub_ne_zero.mpr hp
      have h1 : (1 : ℤ) ≤ |p - round x| := Int.one_le_abs hne
      exact_mod_cast h1
    have htri : |(p : ℝ) - (round x : ℝ)| ≤ |x - (p : ℝ)| + |x - (round x : ℝ)| := by
      calc |(p : ℝ) - (round x : ℝ)|
          = |(x - (round x : ℝ)) - (x - (p : ℝ))| := by ring_nf
        _ ≤ |x - (round x : ℝ)| + |x - (p : ℝ)| := abs_sub _ _
        _ = |x - (p : ℝ)| + |x - (round x : ℝ)| := add_comm _ _
    linarith

/-- Rounding `(q : ℝ) / α` to the nearest integer minimizes `|1 / α - p / q|` over all `p : ℤ`
(Definition 2.3 of `arXiv:2208.13356`). -/
theorem abs_inv_sub_round_div_le {α : ℝ} (hα : 0 < α) {q : ℕ} (hq : 0 < q) (p : ℤ) :
    |1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ)| ≤ |1 / α - (p : ℝ) / (q : ℝ)| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hfactor : ∀ m : ℤ,
      |1 / α - (m : ℝ) / (q : ℝ)| = (1 / (q : ℝ)) * |(q : ℝ) / α - (m : ℝ)| := by
    intro m
    have h1 : 1 / α - (m : ℝ) / (q : ℝ) = (1 / (q : ℝ)) * ((q : ℝ) / α - (m : ℝ)) := by
      field_simp [hα.ne', hq_pos.ne']
    rw [h1, abs_mul, abs_of_pos (one_div_pos.mpr hq_pos)]
  rw [hfactor (round ((q : ℝ) / α)), hfactor p]
  exact mul_le_mul_of_nonneg_left (abs_sub_round_le ((q : ℝ) / α) p) (by positivity)

/-- The infimum over `p : ℤ` of `|1 / α - p / q|` is attained at `p = round (q / α)`
(Definition 2.3 of `arXiv:2208.13356`). -/
theorem ciInf_abs_inv_sub_div {α : ℝ} (hα : 0 < α) {q : ℕ} (hq : 0 < q) :
    (⨅ p : ℤ, |1 / α - (p : ℝ) / (q : ℝ)|) =
      |1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ)| := by
  refine le_antisymm ?_ ?_
  · exact ciInf_le ⟨0, fun _ ⟨_, hp⟩ ↦ hp ▸ abs_nonneg _⟩ (round ((q : ℝ) / α))
  · exact le_ciInf fun p ↦ abs_inv_sub_round_div_le hα hq p

/-- For irrational `α > 0` and positive integer `q`, `|1 / α - round (q / α) / q|` is strictly
positive. -/
theorem abs_inv_sub_round_div_pos {α : ℝ} (hα : Irrational α) (hα_pos : 0 < α) {q : ℕ}
    (hq : 0 < q) :
    0 < |1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ)| := by
  rw [abs_pos, sub_ne_zero]
  intro heq
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  set p := round ((q : ℝ) / α)
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, Int.cast_zero, zero_div] at heq
    exact one_div_ne_zero hα_pos.ne' heq
  have hα_rat : (((q : ℚ) / (p : ℚ) : ℚ) : ℝ) = α := by
    push_cast
    have hpR : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp_ne
    have h1 : (1 : ℝ) * (q : ℝ) = (p : ℝ) * α := by
      have := congrArg (fun t ↦ t * α * (q : ℝ)) heq
      field_simp at this
      linarith
    field_simp
    linarith
  exact hα.ne_rat ((q : ℚ) / (p : ℚ)) hα_rat.symm

/-- The approximation exponent `r_α(q)` of a denominator `q` relative to `1 / α` (Definition 2.3,
eq. (1) of `arXiv:2208.13356`): `r_α(q) = -log_q(min_{p ∈ ℤ} |1 / α - p / q|)`. -/
noncomputable def approxExponent (α : ℝ) (q : ℕ) : ℝ :=
  -Real.logb (q : ℝ) |1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ)|

/-- Definitional unfolding of `approxExponent`. -/
theorem approxExponent_def (α : ℝ) (q : ℕ) :
    approxExponent α q = -Real.logb (q : ℝ) |1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ)| := by
  simp [approxExponent]

/-- Infimum formulation `r_α(q) = -log_q(⨅ p ∈ ℤ, |1 / α - p / q|)` from Definition 2.3, eq. (1)
of `arXiv:2208.13356` for `α > 0` and `q > 0`. -/
theorem approxExponent_eq_neg_logb_iInf {α : ℝ} (hα : 0 < α) {q : ℕ} (hq : 0 < q) :
    approxExponent α q = -Real.logb (q : ℝ) (⨅ p : ℤ, |1 / α - (p : ℝ) / (q : ℝ)|) := by
  rw [ciInf_abs_inv_sub_div hα hq, approxExponent]

/-- Equivalent form `r_α(q) = 1 - log_q((1 / α) |q - α round(q / α)|)` from eq. (1) of
`arXiv:2208.13356` for `α > 0` and `q ≥ 2`. -/
theorem approxExponent_eq_one_sub {α : ℝ} (hα : Irrational α) (hα_pos : 0 < α) {q : ℕ}
    (hq : 2 ≤ q) :
    approxExponent α q =
      1 - Real.logb (q : ℝ) ((1 / α) * |(q : ℝ) - α * (round ((q : ℝ) / α) : ℝ)|) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have habs_pos : 0 < |1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ)| :=
    abs_inv_sub_round_div_pos hα hα_pos (by omega)
  have hmul_pos : 0 < (1 / α) * |(q : ℝ) - α * (round ((q : ℝ) / α) : ℝ)| := by
    refine mul_pos (one_div_pos.mpr hα_pos) ?_
    rw [abs_pos, sub_ne_zero]
    intro heq
    apply habs_pos.ne'
    rw [abs_eq_zero, sub_eq_zero]
    field_simp
    linarith
  have hrel : |1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ)| =
      ((1 / α) * |(q : ℝ) - α * (round ((q : ℝ) / α) : ℝ)|) / (q : ℝ) := by
    have h1 : 1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ) =
        ((1 / α) * ((q : ℝ) - α * (round ((q : ℝ) / α) : ℝ))) / (q : ℝ) := by
      field_simp
    rw [h1, abs_div, abs_mul, abs_of_pos (one_div_pos.mpr hα_pos), abs_of_pos hq0]
  rw [approxExponent, hrel, Real.logb_div hmul_pos.ne' hq0.ne',
    Real.logb_self_eq_one hq1]
  ring

/-- Power inversion identity `q ^ (-r_α(q)) = |1 / α - round(q / α) / q|` for `q ≥ 2`. -/
theorem rpow_neg_approxExponent {α : ℝ} (hα : Irrational α) (hα_pos : 0 < α) {q : ℕ}
    (hq : 2 ≤ q) :
    (q : ℝ) ^ (-approxExponent α q) = |1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ)| := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have habs_pos : 0 < |1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ)| :=
    abs_inv_sub_round_div_pos hα hα_pos (by omega)
  rw [approxExponent, neg_neg, Real.rpow_logb hq0 hq1.ne' habs_pos]

/-- Distance identity `|q - α round(q / α)| = α * q ^ (1 - r_α(q))` (eqs. (3) and (14) of
`arXiv:2208.13356`). -/
theorem abs_sub_mul_round_eq {α : ℝ} (hα : Irrational α) (hα_pos : 0 < α) {q : ℕ}
    (hq : 2 ≤ q) :
    |(q : ℝ) - α * (round ((q : ℝ) / α) : ℝ)| = α * (q : ℝ) ^ (1 - approxExponent α q) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hrpow := rpow_neg_approxExponent hα hα_pos hq
  have hrel : |1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ)| =
      |(q : ℝ) - α * (round ((q : ℝ) / α) : ℝ)| / (α * (q : ℝ)) := by
    have h1 : 1 / α - (round ((q : ℝ) / α) : ℝ) / (q : ℝ) =
        ((q : ℝ) - α * (round ((q : ℝ) / α) : ℝ)) / (α * (q : ℝ)) := by
      field_simp
    rw [h1, abs_div, abs_of_pos (mul_pos hα_pos hq0)]
  rw [hrel, eq_div_iff (mul_pos hα_pos hq0).ne'] at hrpow
  calc |(q : ℝ) - α * (round ((q : ℝ) / α) : ℝ)|
      = (q : ℝ) ^ (-approxExponent α q) * (α * (q : ℝ)) := hrpow.symm
    _ = α * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-approxExponent α q)) := by
        rw [Real.rpow_one]; ring
    _ = α * (q : ℝ) ^ (1 - approxExponent α q) := by
        rw [← Real.rpow_add hq0, sub_eq_add_neg]

/-- Upper bound `|q - α round(q / α)| ≤ α / 2` for `α > 0`. -/
theorem abs_sub_mul_round_le_half {α : ℝ} (hα_pos : 0 < α) (q : ℕ) :
    |(q : ℝ) - α * (round ((q : ℝ) / α) : ℝ)| ≤ α / 2 := by
  have h1 : |(q : ℝ) / α - (round ((q : ℝ) / α) : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have h2 : |(q : ℝ) - α * (round ((q : ℝ) / α) : ℝ)| =
      α * |(q : ℝ) / α - (round ((q : ℝ) / α) : ℝ)| := by
    have h3 : (q : ℝ) - α * (round ((q : ℝ) / α) : ℝ) =
        α * ((q : ℝ) / α - (round ((q : ℝ) / α) : ℝ)) := by
      field_simp
    rw [h3, abs_mul, abs_of_pos hα_pos]
  rw [h2]
  nlinarith

/-- Two positive integers `q₁ < q₂` are `δ`-close if `q₂ - q₁ < q₁ ^ δ` (Definition 2.4 of
`arXiv:2208.13356`). -/
def IsDeltaClose (δ : ℝ) (q₁ q₂ : ℕ) : Prop :=
  0 < q₁ ∧ q₁ < q₂ ∧ (q₂ : ℝ) - (q₁ : ℝ) < (q₁ : ℝ) ^ δ

/-- Characterization of `IsDeltaClose`. -/
@[simp]
theorem isDeltaClose_iff {δ : ℝ} {q₁ q₂ : ℕ} :
    IsDeltaClose δ q₁ q₂ ↔ 0 < q₁ ∧ q₁ < q₂ ∧ (q₂ : ℝ) - (q₁ : ℝ) < (q₁ : ℝ) ^ δ := by
  simp [IsDeltaClose]

/-! ### Sine-like functions and generalized Flint–Hills series -/

/-- A function `P : ℝ → ℝ` is sine-like with period `α > 0` and linear sandwich constants
`0 < B₁, B₂` if `P(x + n α) = P(x)` for all `x ∈ ℝ, n ∈ ℤ` and `B₁ |x| ≤ P(x) ≤ B₂ |x|`
whenever `|x| ≤ α / 2` (Section 2 of `arXiv:2208.13356`). -/
def IsSineLike (P : ℝ → ℝ) (α B₁ B₂ : ℝ) : Prop :=
  0 < α ∧ 0 < B₁ ∧ 0 < B₂ ∧
    (∀ (x : ℝ) (n : ℤ), P (x + (n : ℝ) * α) = P x) ∧
    (∀ x : ℝ, |x| ≤ α / 2 → B₁ * |x| ≤ P x ∧ P x ≤ B₂ * |x|)

/-- Definitional unfolding of `IsSineLike`. -/
theorem IsSineLike_def (P : ℝ → ℝ) (α B₁ B₂ : ℝ) :
    IsSineLike P α B₁ B₂ ↔
      0 < α ∧ 0 < B₁ ∧ 0 < B₂ ∧
        (∀ (x : ℝ) (n : ℤ), P (x + (n : ℝ) * α) = P x) ∧
        (∀ x : ℝ, |x| ≤ α / 2 → B₁ * |x| ≤ P x ∧ P x ≤ B₂ * |x|) := by
  simp [IsSineLike]

/-- Characterization of `IsSineLike`. -/
@[simp]
theorem isSineLike_iff {P : ℝ → ℝ} {α B₁ B₂ : ℝ} :
    IsSineLike P α B₁ B₂ ↔
      0 < α ∧ 0 < B₁ ∧ 0 < B₂ ∧
        (∀ (x : ℝ) (n : ℤ), P (x + (n : ℝ) * α) = P x) ∧
        (∀ x : ℝ, |x| ≤ α / 2 → B₁ * |x| ≤ P x ∧ P x ≤ B₂ * |x|) := by
  simp [IsSineLike]

/-- A function `P : ℝ → ℝ` satisfying the `ℕ`-shift periodicity `P(x + n α) = P(x)` for all
`x ∈ ℝ` and `n ∈ ℕ` is automatically `ℤ`-periodic, hence sine-like whenever it satisfies the
positivity and linear sandwich conditions. -/
theorem isSineLike_of_nat_periodic {P : ℝ → ℝ} {α B₁ B₂ : ℝ} (hα : 0 < α) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (hper : ∀ (x : ℝ) (n : ℕ), P (x + (n : ℝ) * α) = P x)
    (hsand : ∀ x : ℝ, |x| ≤ α / 2 → B₁ * |x| ≤ P x ∧ P x ≤ B₂ * |x|) :
    IsSineLike P α B₁ B₂ := by
  refine ⟨hα, hB₁, hB₂, fun x n ↦ ?_, hsand⟩
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hper x m
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg]
    have h2 : x - (m : ℝ) * α + (m : ℝ) * α = x := sub_add_cancel _ _
    calc P (x - (m : ℝ) * α)
        = P ((x - (m : ℝ) * α) + (m : ℝ) * α) := (hper (x - (m : ℝ) * α) m).symm
      _ = P x := by rw [h2]

/-- Without absolute value bars around `x` in the linear sandwich `B₁ x ≤ P(x) ≤ B₂ x` on
`|x| ≤ α / 2` (as literally written in Section 2 of `arXiv:2208.13356`), no periodic function
`P : ℝ → ℝ` with `α, B₁, B₂ > 0` can satisfy the condition, as witnessed by `x = -(α / 2)`. -/
theorem not_sineLike_without_abs :
    ¬∃ (P : ℝ → ℝ) (α B₁ B₂ : ℝ), 0 < α ∧ 0 < B₁ ∧ 0 < B₂ ∧
      (∀ (x : ℝ) (n : ℤ), P (x + (n : ℝ) * α) = P x) ∧
      (∀ x : ℝ, |x| ≤ α / 2 → B₁ * x ≤ P x ∧ P x ≤ B₂ * x) := by
  rintro ⟨P, α, B₁, B₂, hα, hB₁, hB₂, hper, hsand⟩
  have hhalf_pos : 0 < α / 2 := half_pos hα
  have hneg_le : |-(α / 2)| ≤ α / 2 := by rw [abs_neg, abs_of_pos hhalf_pos]
  have hpos_le : |α / 2| ≤ α / 2 := by rw [abs_of_pos hhalf_pos]
  have hhi : P (-(α / 2)) ≤ B₂ * (-(α / 2)) := (hsand (-(α / 2)) hneg_le).2
  have hlo : B₁ * (α / 2) ≤ P (α / 2) := (hsand (α / 2) hpos_le).1
  have hshift : P (α / 2) = P (-(α / 2)) := by
    have h1 := hper (-(α / 2)) 1
    have h2 : -(α / 2) + ((1 : ℤ) : ℝ) * α = α / 2 := by norm_num; ring
    rwa [h2] at h1
  have hprod_pos : 0 < (B₁ + B₂) * (α / 2) := mul_pos (add_pos hB₁ hB₂) hhalf_pos
  linarith

/-- The canonical example `|Real.sin x|` is sine-like with period `Real.pi` and constants
`B₁ = 1 / 2`, `B₂ = 1` (Section 2 of `arXiv:2208.13356`). -/
theorem isSineLike_abs_sin :
    IsSineLike (fun x ↦ |Real.sin x|) Real.pi (1 / 2) 1 := by
  refine ⟨Real.pi_pos, by norm_num, zero_lt_one, fun x n ↦ ?_, fun x hx ↦ ?_⟩
  · have hanti : ∀ (y : ℝ) (m : ℕ), |Real.sin (y + (m : ℝ) * Real.pi)| = |Real.sin y| := by
      intro y m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, abs_neg, ih]
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact hanti x m
    · rw [Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg]
      have h2 : x - (m : ℝ) * Real.pi + (m : ℝ) * Real.pi = x := sub_add_cancel _ _
      calc |Real.sin (x - (m : ℝ) * Real.pi)|
          = |Real.sin ((x - (m : ℝ) * Real.pi) + (m : ℝ) * Real.pi)| :=
              (hanti (x - (m : ℝ) * Real.pi) m).symm
        _ = |Real.sin x| := by rw [h2]
  · refine ⟨?_, by simpa using Real.abs_sin_le_abs (x := x)⟩
    have hjordan := Real.mul_abs_le_abs_sin hx
    have hhalf : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith [Real.pi_le_four]
    exact (mul_le_mul_of_nonneg_right hhalf (abs_nonneg x)).trans hjordan

/-- For any positive period `α > 0`, the rescaled sine function `x ↦ |Real.sin (Real.pi * x / α)|`
is sine-like with period `α` and linear sandwich constants `Real.pi / (2 * α)` and
`Real.pi / α`. -/
theorem isSineLike_abs_sin_scaled {α : ℝ} (hα : 0 < α) :
    IsSineLike (fun x ↦ |Real.sin (Real.pi * x / α)|) α (Real.pi / (2 * α)) (Real.pi / α) := by
  obtain ⟨_, _, _, hper, hsand⟩ := isSineLike_iff.mp isSineLike_abs_sin
  refine ⟨hα, div_pos Real.pi_pos (by positivity), div_pos Real.pi_pos hα, fun x n ↦ ?_,
    fun x hx ↦ ?_⟩
  · have harg : Real.pi * (x + (n : ℝ) * α) / α = Real.pi * x / α + (n : ℝ) * Real.pi := by
      field_simp [hα.ne']
    dsimp only
    rw [harg]
    exact hper (Real.pi * x / α) n
  · have hy_abs : |Real.pi * x / α| = (Real.pi / α) * |x| := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hα]
      ring
    have hy_le : |Real.pi * x / α| ≤ Real.pi / 2 := by
      rw [hy_abs]
      calc (Real.pi / α) * |x|
          ≤ (Real.pi / α) * (α / 2) :=
            mul_le_mul_of_nonneg_left hx (div_nonneg Real.pi_pos.le hα.le)
        _ = Real.pi / 2 := by field_simp [hα.ne']
    obtain ⟨hlo, hhi⟩ := hsand (Real.pi * x / α) hy_le
    rw [hy_abs] at hlo hhi
    refine ⟨?_, by simpa using hhi⟩
    have hcoeff : Real.pi / (2 * α) * |x| = 1 / 2 * (Real.pi / α * |x|) := by ring
    rwa [hcoeff]

/-- For any sine-like function `P` with irrational period `α`, `P(q)` is strictly positive at
every `q ≥ 1` and sandwiched by `B₁ α q ^ (1 - r_α(q)) ≤ P(q) ≤ B₂ α q ^ (1 - r_α(q))` for
`q ≥ 2`. -/
theorem IsSineLike.pos_nat {P : ℝ → ℝ} {α B₁ B₂ : ℝ} (hP : IsSineLike P α B₁ B₂)
    (hα : Irrational α) {q : ℕ} (hq : 1 ≤ q) :
    0 < P (q : ℝ) := by
  obtain ⟨hα_pos, hB₁, _, hper, hsand⟩ := hP
  set p := round ((q : ℝ) / α)
  have hshift : P (q : ℝ) = P ((q : ℝ) - α * (p : ℝ)) := by
    have h1 := hper ((q : ℝ) - α * (p : ℝ)) p
    have h2 : (q : ℝ) - α * (p : ℝ) + (p : ℝ) * α = (q : ℝ) := by ring
    rwa [h2] at h1
  have habs_le : |(q : ℝ) - α * (p : ℝ)| ≤ α / 2 := abs_sub_mul_round_le_half hα_pos q
  have habs_pos : 0 < |(q : ℝ) - α * (p : ℝ)| := by
    rw [abs_pos, sub_ne_zero]
    intro heq
    have hinv := abs_inv_sub_round_div_pos hα hα_pos hq
    apply hinv.ne'
    rw [abs_eq_zero, sub_eq_zero]
    field_simp
    linarith
  rw [hshift]
  exact (mul_pos hB₁ habs_pos).trans_le (hsand _ habs_le).1

/-- Linear sandwich of `P(q)` in terms of `approxExponent α q` for `q ≥ 2` (eqs. (3) and (14) of
`arXiv:2208.13356`). -/
theorem IsSineLike.bound_approxExponent {P : ℝ → ℝ} {α B₁ B₂ : ℝ} (hP : IsSineLike P α B₁ B₂)
    (hα : Irrational α) {q : ℕ} (hq : 2 ≤ q) :
    B₁ * α * (q : ℝ) ^ (1 - approxExponent α q) ≤ P (q : ℝ) ∧
      P (q : ℝ) ≤ B₂ * α * (q : ℝ) ^ (1 - approxExponent α q) := by
  obtain ⟨hα_pos, _, _, hper, hsand⟩ := hP
  set p := round ((q : ℝ) / α)
  have hshift : P (q : ℝ) = P ((q : ℝ) - α * (p : ℝ)) := by
    have h1 := hper ((q : ℝ) - α * (p : ℝ)) p
    have h2 : (q : ℝ) - α * (p : ℝ) + (p : ℝ) * α = (q : ℝ) := by ring
    rwa [h2] at h1
  have habs_le : |(q : ℝ) - α * (p : ℝ)| ≤ α / 2 := abs_sub_mul_round_le_half hα_pos q
  have hdist := abs_sub_mul_round_eq hα hα_pos hq
  rw [hshift]
  obtain ⟨hlo, hhi⟩ := hsand _ habs_le
  rw [hdist] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- The `n`-th term `A_{u,v}(n) = n ^ (-u) * P(n) ^ (-v)` of the generalized Flint–Hills series
for `n ≥ 1` (with `0` at `n = 0`). -/
noncomputable def flintHillsTerm (P : ℝ → ℝ) (u v : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ (-u) * (P (n : ℝ)) ^ (-v)

/-- Definitional unfolding of `flintHillsTerm`. -/
theorem flintHillsTerm_def (P : ℝ → ℝ) (u v : ℝ) (n : ℕ) :
    flintHillsTerm P u v n = if n = 0 then 0 else (n : ℝ) ^ (-u) * (P (n : ℝ)) ^ (-v) := by
  simp [flintHillsTerm]

/-- Evaluation of `flintHillsTerm` at `n = 0`. -/
@[simp]
theorem flintHillsTerm_zero (P : ℝ → ℝ) (u v : ℝ) :
    flintHillsTerm P u v 0 = 0 := by
  simp [flintHillsTerm]

/-- Evaluation of `flintHillsTerm` at `n ≠ 0`. -/
theorem flintHillsTerm_of_ne_zero (P : ℝ → ℝ) (u v : ℝ) {n : ℕ} (hn : n ≠ 0) :
    flintHillsTerm P u v n = (n : ℝ) ^ (-u) * (P (n : ℝ)) ^ (-v) := by
  simp [flintHillsTerm, hn]

/-- Nonnegativity of `flintHillsTerm` whenever `P(n) ≥ 0`. -/
theorem flintHillsTerm_nonneg {P : ℝ → ℝ} (hP : ∀ n : ℕ, 0 ≤ P (n : ℝ)) (u v : ℝ) (n : ℕ) :
    0 ≤ flintHillsTerm P u v n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [flintHillsTerm_of_ne_zero P u v hn]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_nonneg (hP n) _)

/-- The `N`-th partial sum `S_{u,v}(N) = ∑_{i=1}^N A_{u,v}(i)` of the generalized Flint–Hills
series. -/
noncomputable def flintHillsPartialSum (P : ℝ → ℝ) (u v : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, flintHillsTerm P u v i

/-- Definitional unfolding of `flintHillsPartialSum`. -/
theorem flintHillsPartialSum_def (P : ℝ → ℝ) (u v : ℝ) (N : ℕ) :
    flintHillsPartialSum P u v N = ∑ i ∈ Finset.Icc 1 N, flintHillsTerm P u v i := by
  simp [flintHillsPartialSum]

/-- The `n`-th term `1 / (n ^ 3 * sin(n) ^ 2)` of the classical Flint–Hills series (matching
`0` at `n = 0` by totalized division). -/
noncomputable def flintHillsClassicalTerm (n : ℕ) : ℝ :=
  1 / ((n : ℝ) ^ 3 * (Real.sin (n : ℝ)) ^ 2)

/-- Definitional unfolding of `flintHillsClassicalTerm`. -/
theorem flintHillsClassicalTerm_def (n : ℕ) :
    flintHillsClassicalTerm n = 1 / ((n : ℝ) ^ 3 * (Real.sin (n : ℝ)) ^ 2) := by
  simp [flintHillsClassicalTerm]

/-- For `P = |Real.sin ·|`, `u = 3`, and `v = 2`, `flintHillsTerm` coincides identically with
`flintHillsClassicalTerm`. -/
theorem flintHillsTerm_abs_sin_three_two (n : ℕ) :
    flintHillsTerm (fun x ↦ |Real.sin x|) 3 2 n = flintHillsClassicalTerm n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [flintHillsTerm, flintHillsClassicalTerm]
  · simp only [flintHillsTerm, hn, ↓reduceIte, flintHillsClassicalTerm]
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_neg (abs_nonneg _),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, sq_abs, one_div, mul_inv]

end Papers.arxiv_2208_13356
