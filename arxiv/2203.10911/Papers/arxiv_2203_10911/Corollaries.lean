module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberta Filippucci, Marius Ghergu, "Higher
   order evolution inequalities with nonlinear convolution terms", arXiv:2203.10911v1,
   https://arxiv.org/abs/2203.10911v1, DOI: https://doi.org/10.1016/j.na.2022.112881. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10911.MainTheorem
public import Papers.arxiv_2203_10911.StationaryAndRadial

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Corollaries, Constant-Potential Specializations, and Critical Remarks

This module formalizes the remaining compiled corollaries, critical-exponent remarks, and
constant-potential specializations from Section 1 of R. Filippucci and M. Ghergu,
*Higher order evolution inequalities with nonlinear convolution terms* (`arXiv:2203.10911`,
`Hyperbolic_inequalities.tex`), together with concrete
intended-domain joint non-vacuity witnesses.

## Main declarations

* `Papers.«arxiv-2203.10911».nonneg_exponent_of_limsup_pos`: under Condition `(A)` and a positive
  `limsup`, the scaling exponent `(2N + 2m/k)/(p + q) - N + 2m(1 - 1/k)` is nonnegative.
* `Papers.«arxiv-2203.10911».cor1_nonexistence` and `Papers.«arxiv-2203.10911».cor1`: parabolic
  Riesz-kernel nonexistence (`k = 1`, `K(r) = r ^ (-α)`) and combined existence/nonexistence
  dichotomy.
* `Papers.«arxiv-2203.10911».cor2_existence_neg_dt`, `Papers.«arxiv-2203.10911».cor2_nonexistence`,
  and `Papers.«arxiv-2203.10911».cor2`: hyperbolic Riesz-kernel (`k = 2`, `m = 1`,
  `K(r) = r ^ (-α)`) decreasing-initial-data existence, nonexistence, and combined dichotomy.
* `Papers.«arxiv-2203.10911».cor1_const_one_nonexistence`,
  `Papers.«arxiv-2203.10911».cor1_const_one_existence`,
  `Papers.«arxiv-2203.10911».cor2_const_one_existence_neg_dt`,
  `Papers.«arxiv-2203.10911».cor2_const_one_nonexistence`, and
  `Papers.«arxiv-2203.10911».cor2_const_one_existence_pos_dt`: constant-potential (`K ≡ 1`,
  `α = 0`) counterparts for parabolic and hyperbolic nonlocal evolution inequalities.
* `Papers.«arxiv-2203.10911».cor1_nonexistence_witness`,
  `Papers.«arxiv-2203.10911».cor2_nonexistence_witness`,
  `Papers.«arxiv-2203.10911».cor1_const_one_nonexistence_witness`, and
  `Papers.«arxiv-2203.10911».cor2_const_one_nonexistence_witness`: concrete joint non-vacuity
  witnesses on genuine higher-dimensional domains.

## Source correspondence

Anchored to `Hyperbolic_inequalities.tex`:

* Remark on `\eqref{K_limsup}` (lines 232–235):
  `Papers.«arxiv-2203.10911».nonneg_exponent_of_limsup_pos`.
* Corollary 1 (`\label{cor1}`, `\eqref{mainp}`, lines 249–273):
  `Papers.«arxiv-2203.10911».cor1_nonexistence`, `Papers.«arxiv-2203.10911».cor1` (combining with
  `Papers.«arxiv-2203.10911».cor1_existence`).
* Corollary 2 (`\label{cor2}`, `\eqref{mainh}`, `\eqref{cintt}`, `\eqref{csol}`, lines 274–304):
  `Papers.«arxiv-2203.10911».cor2_existence_neg_dt`,
  `Papers.«arxiv-2203.10911».cor2_nonexistence`, `Papers.«arxiv-2203.10911».cor2` (combining with
  `Papers.«arxiv-2203.10911».cor2_existence_pos_dt`).
* Constant-potential `\eqref{maink1}` (`K ≡ 1`, `α = 0`, lines 318–329):
  `Papers.«arxiv-2203.10911».cor1_const_one_nonexistence`,
  `Papers.«arxiv-2203.10911».cor1_const_one_existence`,
  `Papers.«arxiv-2203.10911».cor2_const_one_existence_neg_dt`,
  `Papers.«arxiv-2203.10911».cor2_const_one_nonexistence`,
  `Papers.«arxiv-2203.10911».cor2_const_one_existence_pos_dt`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_10911

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Topology

/-! ### 1. Critical-Exponent Remark and Riesz-Potential Limsup Corollaries -/

section Helpers

private lemma limsup_rpow_pos_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    0 < Filter.limsup (fun R : ℝ ↦ ((R ^ c : ℝ) : EReal)) atTop := by
  have hfreq : ∃ᶠ R : ℝ in atTop, ((1 : ℝ) : EReal) ≤ ((R ^ c : ℝ) : EReal) :=
    ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦
      EReal.coe_le_coe_iff.mpr (Real.one_le_rpow hR hc)).frequently
  exact lt_of_lt_of_le (EReal.coe_pos.mpr zero_lt_one) (le_limsup_of_frequently_le hfreq)

end Helpers

section Remark

/-- Under Condition `(A)` on `K`, positivity of `limsup_{R → ∞} K(R) R^σ` with
`σ = (2N + 2m/k)/(p + q) - N + 2m(1 - 1/k)` forces `(2N + 2m/k)/(p + q) ≥ N - 2m(1 - 1/k)`. -/
theorem nonneg_exponent_of_limsup_pos {N m k : ℕ} {p q : ℝ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K)
    (hlim : 0 < Filter.limsup (fun R : ℝ ↦
      ((K R * R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / (p + q) - (N : ℝ) +
        2 * (m : ℝ) * (1 - 1 / (k : ℝ))) : ℝ) : EReal)) atTop) :
    (N : ℝ) - 2 * (m : ℝ) * (1 - 1 / (k : ℝ)) ≤
      (2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / (p + q) := by
  set σ : ℝ := (2 * (N : ℝ) + 2 * (m : ℝ) / (k : ℝ)) / (p + q) - (N : ℝ) +
    2 * (m : ℝ) * (1 - 1 / (k : ℝ))
  by_contra hlt
  push Not at hlt
  have hσ_neg : σ < 0 := by dsimp [σ]; linarith
  obtain ⟨R, δ, hδ, hR0, hR_step, hR_δ, _⟩ := exists_dyadic_seq_of_limsup_pos 1 hlim
  have hR_pos : ∀ j, 1 ≤ R j := fun j ↦ by
    induction j with
    | zero => exact hR0
    | succ j ih => linarith [hR_step j]
  have hpow_ge : ∀ j : ℕ, (2 : ℝ) ^ j * R 0 ≤ R j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hp : (2 : ℝ) ^ (j + 1) * R 0 = 2 * ((2 : ℝ) ^ j * R 0) := by ring
      linarith [ih, hR_step j, hp]
  have hR_tend : Tendsto R atTop atTop :=
    tendsto_atTop_mono hpow_ge
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith [hR0]))
  obtain ⟨Kmax, _, hKmax⟩ := hK.exists_bddAbove_Ici_one
  have htend0 : Tendsto (fun j ↦ Kmax * (R j) ^ σ) atTop (𝓝 0) := by
    simpa [neg_neg] using (tendsto_const_nhds (x := Kmax)).mul
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hσ_neg)).comp hR_tend)
  exact hδ.not_ge (ge_of_tendsto htend0 (Eventually.of_forall fun j ↦
    (hR_δ j).trans (mul_le_mul_of_nonneg_right (hKmax (R j) (hR_pos j))
      (Real.rpow_nonneg (zero_le_one.trans (hR_pos j)) _))))

end Remark

/-! ### 2. Parabolic and Hyperbolic Riesz-Potential Corollaries -/

section RieszCorollaries

/-- Nonexistence of nontrivial weak solutions for parabolic Riesz-kernel evolution inequalities:
for `1 ≤ N, m`, `0 < p, q`, `0 < α < N`, and `2 < p + q ≤ (2N + 2m)/(N + α)` (which forces
`α < m`), any nonnegative weak solution of `∂_t u + (-Δ)^m u ≥ (|x|^{-α} * |u|^p) |u|^q`
vanishes almost everywhere on `ℝ^N × (0, ∞)`. -/
theorem cor1_nonexistence {N m : ℕ} {p q α : ℝ}
    (hα0 : 0 < α) (hαN : α < (N : ℝ))
    (hpq_lo : 2 < p + q) (hpq_hi : p + q ≤ (2 * (N : ℝ) + 2 * m) / ((N : ℝ) + α))
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSol m 1 p q (fun r ↦ r ^ (-α)) uInit u)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] u) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  have hK := isRadialDecreasingPotential_rpow_neg (N := N) hα0 hαN
  have hNa_pos : 0 < (N : ℝ) + α := by positivity
  have hpq_pos : 0 < p + q := by linarith
  have hmul : (p + q) * ((N : ℝ) + α) ≤ 2 * (N : ℝ) + 2 * m := (le_div_iff₀ hNa_pos).mp hpq_hi
  have hexp_ge : 0 ≤ (2 * (N : ℝ) + 2 * m) / (p + q) - (N : ℝ) - α := by
    have h1 : (N : ℝ) + α ≤ (2 * (N : ℝ) + 2 * m) / (p + q) :=
      (le_div_iff₀ hpq_pos).mpr (by linarith)
    linarith
  have hcongr : (fun R : ℝ ↦
      ((R ^ (-α) * R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / ((1 : ℕ) : ℝ)) / (p + q) - (N : ℝ) +
        2 * (m : ℝ) * (1 - 1 / ((1 : ℕ) : ℝ))) : ℝ) : EReal)) =ᶠ[atTop]
      fun R : ℝ ↦ ((R ^ ((2 * (N : ℝ) + 2 * m) / (p + q) - (N : ℝ) - α) : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    congr 1
    rw [← Real.rpow_add hR]
    congr 1
    simp only [Nat.cast_one, div_one, sub_self, mul_zero, add_zero]
    ring
  have hlim : 0 < Filter.limsup (fun R : ℝ ↦
      ((R ^ (-α) * R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / ((1 : ℕ) : ℝ)) / (p + q) - (N : ℝ) +
        2 * (m : ℝ) * (1 - 1 / ((1 : ℕ) : ℝ))) : ℝ) : EReal)) atTop := by
    rw [Filter.limsup_congr hcongr]
    exact limsup_rpow_pos_of_nonneg hexp_ge
  exact thmain1_nonexistence (hsol.zero_init_of_ae_nonneg hu_nn) hK hpq_lo hlim
    (Or.inl (Eventually.of_forall fun _ ↦ le_rfl))

/-- Combined nonexistence and positive-solution existence dichotomy for parabolic Riesz-kernel
evolution inequalities `∂_t u + (-Δ)^m u ≥ (|x|^{-α} * |u|^p) |u|^q`. -/
theorem cor1 {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {p q α : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hα0 : 0 < α) (hαN : α < (N : ℝ)) :
    (α < (m : ℝ) → 2 < p + q → p + q ≤ (2 * (N : ℝ) + 2 * m) / ((N : ℝ) + α) →
      ∀ {uInit : Fin 1 → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ},
        IsWeakEvolutionSol m 1 p q (fun r ↦ r ^ (-α)) uInit u →
        0 ≤ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] u →
        u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0) ∧
    (2 * (m : ℝ) < (N : ℝ) →
      ((N : ℝ) - α) / ((N : ℝ) - 2 * m) < min p q →
      (2 * (N : ℝ) - α) / ((N : ℝ) - 2 * m) < p + q →
      ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
          IsWeakEvolutionSol m 1 p q (fun r ↦ r ^ (-α)) (fun _ x ↦ u (x, 0)) u) :=
  ⟨fun _ hpq_lo hpq_hi _ _ hsol hu_nn ↦
      cor1_nonexistence hα0 hαN hpq_lo hpq_hi hsol hu_nn,
   fun hmN hmin hsum ↦ cor1_existence hN hm hp hq hα0 hαN hmN hmin hsum⟩

/-- Decreasing-at-zero positive `C^∞` weak solution for hyperbolic Riesz-kernel inequalities: for
`1 ≤ N`, `0 < p`, `1 ≤ q`, and `0 < α < N`, the inequality
`∂_t^2 u - Δ u ≥ (|x|^{-α} * |u|^p) |u|^q` admits a strictly positive `C^∞` weak solution
satisfying `∂_t u(x, 0) < 0` for all `x ∈ ℝ^N`. -/
theorem cor2_existence_neg_dt {N : ℕ} (hN : 1 ≤ N) {p q α : ℝ}
    (hp : 0 < p) (hq : 1 ≤ q) (hα0 : 0 < α) (hαN : α < (N : ℝ)) :
    ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
        IsWeakEvolutionSol 1 2 p q (fun r ↦ r ^ (-α))
          (fun i x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) u ∧
        ∀ x, deriv (fun s ↦ u (x, s)) 0 < 0 := by
  obtain ⟨u, hu_cd, hu_pos, hsol, hdt⟩ := thmain1_existence_even hN le_rfl (by omega : 1 ≤ 2)
    ⟨1, rfl⟩ hp hq (isRadialDecreasingPotential_rpow_neg hα0 hαN)
  refine ⟨u, hu_cd, hu_pos, hsol, fun x ↦ ?_⟩
  simpa [iteratedDeriv_one] using hdt x

/-- Nonexistence of nontrivial weak solutions for hyperbolic Riesz-kernel evolution inequalities:
for `1 ≤ N`, `0 < p, q`, `0 < α < N`, and `2 < p + q ≤ (2N + 1)/(N + α - 1)` (which forces
`α < 3 / 2`), any weak solution of `∂_t^2 u - Δ u ≥ (|x|^{-α} * |u|^p) |u|^q` with `u_1 ≥ 0` a.e.
or `u_1 ∈ L^1` with `∫ u_1 > 0` vanishes almost everywhere on `ℝ^N × (0, ∞)`. -/
theorem cor2_nonexistence {N : ℕ} {p q α : ℝ}
    (hα0 : 0 < α) (hαN : α < (N : ℝ))
    (hpq_lo : 2 < p + q) (hpq_hi : p + q ≤ (2 * (N : ℝ) + 1) / ((N : ℝ) + α - 1))
    {uInit : Fin 2 → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSol 1 2 p q (fun r ↦ r ^ (-α)) uInit u)
    (hinit : (0 ≤ᵐ[volume] uInit 1) ∨ (Integrable (uInit 1) volume ∧ 0 < ∫ x, uInit 1 x)) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  have hK := isRadialDecreasingPotential_rpow_neg (N := N) hα0 hαN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsol.one_le_dim
  have hden_pos : 0 < (N : ℝ) + α - 1 := by linarith
  have hpq_pos : 0 < p + q := by linarith
  have hmul : (p + q) * ((N : ℝ) + α - 1) ≤ 2 * (N : ℝ) + 1 := (le_div_iff₀ hden_pos).mp hpq_hi
  have hexp_nn : 0 ≤ (2 * (N : ℝ) + 1) / (p + q) - ((N : ℝ) + α - 1) := by
    have h1 : (N : ℝ) + α - 1 ≤ (2 * (N : ℝ) + 1) / (p + q) :=
      (le_div_iff₀ hpq_pos).mpr (by linarith)
    linarith
  have hcongr : (fun R : ℝ ↦
      ((R ^ (-α) * R ^ ((2 * (N : ℝ) + 2 * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) / (p + q) -
        (N : ℝ) + 2 * ((1 : ℕ) : ℝ) * (1 - 1 / ((2 : ℕ) : ℝ))) : ℝ) : EReal)) =ᶠ[atTop]
      fun R : ℝ ↦ ((R ^ ((2 * (N : ℝ) + 1) / (p + q) - ((N : ℝ) + α - 1)) : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    congr 1
    rw [← Real.rpow_add hR]
    congr 1
    norm_num
    ring
  have hlim : 0 < Filter.limsup (fun R : ℝ ↦
      ((R ^ (-α) * R ^ ((2 * (N : ℝ) + 2 * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) / (p + q) -
        (N : ℝ) + 2 * ((1 : ℕ) : ℝ) * (1 - 1 / ((2 : ℕ) : ℝ))) : ℝ) : EReal)) atTop := by
    rw [Filter.limsup_congr hcongr]
    exact limsup_rpow_pos_of_nonneg hexp_nn
  exact thmain1_nonexistence hsol hK hpq_lo hlim (by simpa using hinit)

/-- Combined dichotomy for hyperbolic Riesz-kernel evolution inequalities
`∂_t^2 u - Δ u ≥ (|x|^{-α} * |u|^p) |u|^q`: decreasing-at-zero solutions (`q ≥ 1`), nonexistence
for `2 < p + q ≤ (2N + 1)/(N + α - 1)` when `0 < α < min N (3 / 2)`, and growing-in-time positive
solutions when `N > 2`, `min p q > (N - α)/(N - 2)`, and `p + q > (2N - α)/(N - 2)`. -/
theorem cor2 {N : ℕ} (hN : 1 ≤ N) {p q α : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hα0 : 0 < α) (hαN : α < (N : ℝ)) :
    (1 ≤ q →
      ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
          IsWeakEvolutionSol 1 2 p q (fun r ↦ r ^ (-α))
            (fun i x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) u ∧
          ∀ x, deriv (fun s ↦ u (x, s)) 0 < 0) ∧
    (α < 3 / 2 → 2 < p + q → p + q ≤ (2 * (N : ℝ) + 1) / ((N : ℝ) + α - 1) →
      ∀ {uInit : Fin 2 → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ},
        IsWeakEvolutionSol 1 2 p q (fun r ↦ r ^ (-α)) uInit u →
        ((0 ≤ᵐ[volume] uInit 1) ∨ (Integrable (uInit 1) volume ∧ 0 < ∫ x, uInit 1 x)) →
        u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0) ∧
    (2 < N → ((N : ℝ) - α) / ((N : ℝ) - 2) < min p q →
      (2 * (N : ℝ) - α) / ((N : ℝ) - 2) < p + q →
      ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
          IsWeakEvolutionSol 1 2 p q (fun r ↦ r ^ (-α))
            (fun i x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) u ∧
          ∀ x t, 0 ≤ t → 0 < deriv (fun s ↦ u (x, s)) t) :=
  ⟨fun hq1 ↦ cor2_existence_neg_dt hN hp hq1 hα0 hαN,
   fun _ hpq_lo hpq_hi _ _ hsol hinit ↦
      cor2_nonexistence hα0 hαN hpq_lo hpq_hi hsol hinit,
   fun hN2 hmin hsum ↦ cor2_existence_pos_dt hN2 hp hq hα0 hαN hmin hsum⟩

end RieszCorollaries

/-! ### 3. Constant-Potential (`K ≡ 1`, `α = 0`) Specializations -/

section ConstOneHelpers

private lemma rpow_neg_half_mul_rpow' {a b c : ℝ} (ha : 0 ≤ a) :
    ((a ^ (-b / 2)) ^ c) = a ^ (-(b * c) / 2) := by
  rw [← Real.rpow_mul ha]
  congr 1
  ring

private lemma exists_constOne_exponent {N m : ℕ} (hm : 1 ≤ m) {p q : ℝ}
    (hmN : 2 * (m : ℝ) < (N : ℝ)) (hmin : (N : ℝ) / ((N : ℝ) - 2 * m) < min p q) :
    ∃ β : ℝ, 0 < β ∧ β + 2 * (m : ℝ) < (N : ℝ) ∧ (N : ℝ) < β * p ∧
      β + 2 * (m : ℝ) < β * q := by
  have hmN_pos : 0 < (N : ℝ) - 2 * (m : ℝ) := by linarith
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hp_gt : (N : ℝ) / ((N : ℝ) - 2 * m) < p := lt_of_lt_of_le hmin (min_le_left _ _)
  have hq_gt : (N : ℝ) / ((N : ℝ) - 2 * m) < q := lt_of_lt_of_le hmin (min_le_right _ _)
  have hp : 0 < p := lt_trans (div_pos hN_pos hmN_pos) hp_gt
  have hq1_gt : 1 < q := by
    have hgt1 : 1 < (N : ℝ) / ((N : ℝ) - 2 * m) := by
      rw [one_lt_div hmN_pos]
      linarith
    exact lt_trans hgt1 hq_gt
  have hq_sub_pos : 0 < q - 1 := by linarith
  have hNp_lt : (N : ℝ) / p < (N : ℝ) - 2 * m := by
    rw [div_lt_iff₀ hp]
    calc (N : ℝ) < p * ((N : ℝ) - 2 * m) := (div_lt_iff₀ hmN_pos).mp hp_gt
      _ = ((N : ℝ) - 2 * m) * p := by ring
  have hmq_lt : 2 * (m : ℝ) / (q - 1) < (N : ℝ) - 2 * m := by
    rw [div_lt_iff₀ hq_sub_pos]
    have h1 : (N : ℝ) < q * ((N : ℝ) - 2 * m) := (div_lt_iff₀ hmN_pos).mp hq_gt
    linarith
  let lo : ℝ := max ((N : ℝ) / p) (2 * (m : ℝ) / (q - 1))
  have hlo_lt : lo < (N : ℝ) - 2 * m := max_lt hNp_lt hmq_lt
  have hlo_pos : 0 < lo := lt_of_lt_of_le (div_pos hN_pos hp) (le_max_left _ _)
  let β : ℝ := (lo + ((N : ℝ) - 2 * m)) / 2
  have hlo_β : lo < β := by dsimp [β]; linarith
  have hβ_hi : β < (N : ℝ) - 2 * m := by dsimp [β]; linarith
  have hβ_p : (N : ℝ) / p < β := lt_of_le_of_lt (le_max_left _ _) hlo_β
  have hβ_q : 2 * (m : ℝ) / (q - 1) < β := lt_of_le_of_lt (le_max_right _ _) hlo_β
  refine ⟨β, hlo_pos.trans hlo_β, by linarith, (div_lt_iff₀ hp).mp hβ_p, ?_⟩
  have h2m : 2 * (m : ℝ) < β * (q - 1) := (div_lt_iff₀ hq_sub_pos).mp hβ_q
  linarith

private lemma constOne_conv_bound_and_continuity {N : ℕ} {p β M : ℝ}
    (hβp : (N : ℝ) < β * p) (hM : 0 < M) {lam : ℝ → ℝ} (hlam_cont : Continuous lam)
    (hlam_ge : ∀ t, 1 ≤ lam t) :
    let u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦ M * (lam pt.2 + ‖pt.1‖ ^ 2) ^ (-β / 2)
    let C_rhs : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2)
    0 < C_rhs ∧
      (∀ t,
        Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ) * |u (y, t)| ^ p) volume) ∧
      (∀ x t, radialConv (fun _ ↦ 1) p u x t ≤ M ^ p * C_rhs) ∧
      Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        radialConv (fun _ ↦ 1) p u pt.1 pt.2) := by
  let u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦ M * (lam pt.2 + ‖pt.1‖ ^ 2) ^ (-β / 2)
  let C_rhs : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2)
  have hu_pos : ∀ pt, 0 < u pt := fun pt ↦
    mul_pos hM (Real.rpow_pos_of_pos (by linarith [hlam_ge pt.2, sq_nonneg ‖pt.1‖]) _)
  have hint_one : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2)) volume := by
    simpa only [neg_div] using integrable_one_add_norm_sq_rpow
      (E := EuclideanSpace ℝ (Fin N)) (μ := volume)
      (by simpa [finrank_euclideanSpace_fin] using hβp)
  have hC_rhs : 0 < C_rhs := by
    rw [show C_rhs = ∫ y : EuclideanSpace ℝ (Fin N), (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2) from rfl,
      integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hint_one]
    have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin N) ↦
        (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2)) = Set.univ := by
      ext y; simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2) _).ne']
    rw [hsupp]
    exact isOpen_univ.measure_pos volume ⟨0, mem_univ _⟩
  have hβp_pos : 0 < β * p := lt_of_le_of_lt (Nat.cast_nonneg N) hβp
  have hint_lam : ∀ t, Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      (lam t + ‖y‖ ^ 2) ^ (-(β * p) / 2)) volume := fun t ↦ by
    simpa only [neg_div] using integrable_lam_add_norm_sq_rpow
      (E := EuclideanSpace ℝ (Fin N)) (μ := volume)
      (by simpa [finrank_euclideanSpace_fin] using hβp) (by linarith [hlam_ge t])
  have hintegrand : ∀ t (y : EuclideanSpace ℝ (Fin N)),
      (1 : ℝ) * |u (y, t)| ^ p = M ^ p * (lam t + ‖y‖ ^ 2) ^ (-(β * p) / 2) := fun t y ↦ by
    rw [one_mul, abs_of_pos (hu_pos (y, t))]
    dsimp [u]
    rw [Real.mul_rpow hM.le (Real.rpow_nonneg (by linarith [hlam_ge t, sq_nonneg ‖y‖]) _),
      rpow_neg_half_mul_rpow' (by linarith [hlam_ge t, sq_nonneg ‖y‖])]
  have hint_u : ∀ t,
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ) * |u (y, t)| ^ p) volume :=
    fun t ↦ by
    simp_rw [hintegrand]
    exact (hint_lam t).const_mul _
  have hconv_eq : ∀ x t, radialConv (fun _ ↦ 1) p u x t =
      M ^ p * ∫ y : EuclideanSpace ℝ (Fin N), (lam t + ‖y‖ ^ 2) ^ (-(β * p) / 2) := fun x t ↦ by
    rw [radialConv_def]
    simp_rw [hintegrand]
    exact integral_const_mul _ _
  have hle_pt : ∀ t (y : EuclideanSpace ℝ (Fin N)),
      (lam t + ‖y‖ ^ 2) ^ (-(β * p) / 2) ≤ (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2) := fun t y ↦
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hlam_ge t]) (by linarith)
  have hconv_le : ∀ x t, radialConv (fun _ ↦ 1) p u x t ≤ M ^ p * C_rhs := fun x t ↦ by
    rw [hconv_eq]
    exact mul_le_mul_of_nonneg_left
      (integral_mono (hint_lam t) hint_one (hle_pt t)) (by positivity)
  have hcont_int : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      ∫ y : EuclideanSpace ℝ (Fin N), (lam pt.2 + ‖y‖ ^ 2) ^ (-(β * p) / 2)) := by
    refine continuous_of_dominated (bound := fun y : EuclideanSpace ℝ (Fin N) ↦
      (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2)) ?_ ?_ hint_one ?_
    · exact fun pt ↦ (Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2)) fun y ↦
        Or.inl (by dsimp; linarith [hlam_ge pt.2, sq_nonneg ‖y‖])).aestronglyMeasurable
    · intro pt
      refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hlam_ge pt.2, sq_nonneg ‖y‖]) _)]
      exact hle_pt pt.2 y
    · exact Eventually.of_forall fun y ↦ Continuous.rpow_const
        ((hlam_cont.comp continuous_snd).add continuous_const) fun pt ↦
        Or.inl (by dsimp; linarith [hlam_ge pt.2, sq_nonneg ‖y‖])
  have hcont_conv : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      radialConv (fun _ ↦ 1) p u pt.1 pt.2) := by
    rw [show (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ radialConv (fun _ ↦ 1) p u pt.1 pt.2) =
        fun pt ↦ M ^ p * ∫ y : EuclideanSpace ℝ (Fin N),
          (lam pt.2 + ‖y‖ ^ 2) ^ (-(β * p) / 2) from funext fun pt ↦ hconv_eq pt.1 pt.2]
    exact continuous_const.mul hcont_int
  exact ⟨hC_rhs, hint_u, hconv_le, hcont_conv⟩

private noncomputable def smoothPosShift' (t : ℝ) : ℝ :=
  1 / 4 + Real.smoothTransition (4 * t + 3) * (t + 3 / 4)

private lemma contDiff_smoothPosShift' : ContDiff ℝ ∞ smoothPosShift' :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

private lemma one_fourth_le_smoothPosShift' (t : ℝ) : 1 / 4 ≤ smoothPosShift' t := by
  dsimp [smoothPosShift']
  rcases le_or_gt t (-3 / 4) with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  · have h1 : 0 ≤ Real.smoothTransition (4 * t + 3) := Real.smoothTransition.nonneg _
    have h2 : 0 < t + 3 / 4 := by linarith
    linarith [mul_nonneg h1 h2.le]

private lemma smoothPosShift'_eq_of_ge {t : ℝ} (ht : -1 / 2 ≤ t) : smoothPosShift' t = 1 + t := by
  dsimp [smoothPosShift']
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  ring

private lemma neg_laplacian_one_add_norm_sq_rpow_dilated' {N : ℕ} (c b : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (-1 : ℝ) ^ 1 * iteratedLaplacian 1
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖c • y‖ ^ 2) ^ (-b)) x =
      c ^ 2 * (4 * b * ((N : ℝ) / 2 - 1 - b) * (1 + ‖c • x‖ ^ 2) ^ (-(b + 1)) +
        4 * b * (b + 1) * (1 + ‖c • x‖ ^ 2) ^ (-(b + 2))) := by
  have hdil := congrFun
    (iteratedLaplacian_comp_smul_right 1 c
      (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖z‖ ^ 2) ^ (-b))) x
  simp only [smul_eq_mul, mul_one] at hdil
  have hneg := neg_laplacian_one_add_norm_sq_rpow (E := EuclideanSpace ℝ (Fin N)) b (c • x)
  rw [finrank_euclideanSpace_fin, ← iteratedLaplacian_one] at hneg
  have hlhs : (-1 : ℝ) ^ 1 * (c ^ 2 * iteratedLaplacian 1
      (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖z‖ ^ 2) ^ (-b)) (c • x)) =
      c ^ 2 * (-iteratedLaplacian 1
        (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖z‖ ^ 2) ^ (-b)) (c • x)) := by
    ring
  rw [hdil, hlhs, hneg]

private lemma le_neg_laplacian_lam_add_norm_sq_rpow' {N : ℕ} {lam β : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin N)) :
    β * ((N : ℝ) - 2 - β) * (lam + ‖x‖ ^ 2) ^ (-(β + 2) / 2) ≤
      (-1 : ℝ) ^ 1 * iteratedLaplacian 1
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (lam + ‖y‖ ^ 2) ^ (-(β / 2))) x := by
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hc : 0 < (Real.sqrt lam)⁻¹ := inv_pos.mpr hsq_pos
  have hc_sq : ((Real.sqrt lam)⁻¹) ^ 2 = lam⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hlam.le]
  have hscale : ∀ y : EuclideanSpace ℝ (Fin N),
      lam + ‖y‖ ^ 2 = lam * (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) := by
    intro y
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, hc_sq, mul_add, mul_one, ← mul_assoc,
      mul_inv_cancel₀ hlam.ne', one_mul]
  have hfun_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ (lam + ‖y‖ ^ 2) ^ (-(β / 2))) =
      lam ^ (-(β / 2)) • fun y ↦ (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) ^ (-(β / 2)) := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hscale y, Real.mul_rpow hlam.le (by positivity)]
  have hfc_cd : ContDiffAt ℝ (2 * 1 : ℕ)
      (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) ^ (-(β / 2))) x := by
    have hcd : ContDiff ℝ ⊤
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) ^ (-(β / 2))) :=
      (contDiff_one_add_norm_sq_rpow (-(β / 2))).comp (contDiff_id.const_smul (Real.sqrt lam)⁻¹)
    exact (hcd.of_le le_top).contDiffAt
  have hsmul := (iteratedLaplacian_smul_nhds (m := 1) (lam ^ (-(β / 2))) hfc_cd).self_of_nhds
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul
  have hdil := neg_laplacian_one_add_norm_sq_rpow_dilated' (Real.sqrt lam)⁻¹ (β / 2) x
  have hterm2_nn : 0 ≤ 4 * (β / 2) * (β / 2 + 1) *
      (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β / 2 + 2)) := by
    positivity
  have hpow_comb : lam ^ (-(β / 2)) * ((Real.sqrt lam)⁻¹) ^ 2 *
      (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β + 2) / 2) =
      (lam + ‖x‖ ^ 2) ^ (-(β + 2) / 2) := by
    have hlam_pow : lam ^ (-(β / 2)) * ((Real.sqrt lam)⁻¹) ^ 2 = lam ^ (-(β + 2) / 2) := by
      rw [hc_sq, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
      congr 1; ring
    rw [hlam_pow, ← Real.mul_rpow hlam.le (by positivity), ← hscale x]
  rw [hfun_eq, hsmul]
  have hlhs_eq : (-1 : ℝ) ^ 1 * (lam ^ (-(β / 2)) * iteratedLaplacian 1
      (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) ^ (-(β / 2))) x) =
      lam ^ (-(β / 2)) * ((-1 : ℝ) ^ 1 * iteratedLaplacian 1
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖(Real.sqrt lam)⁻¹ • y‖ ^ 2) ^ (-(β / 2))) x) := by
    ring
  rw [hlhs_eq, hdil]
  have hcoef : 4 * (β / 2) * ((N : ℝ) / 2 - 1 - β / 2) = β * ((N : ℝ) - 2 - β) := by ring
  have hexp : -(β / 2 + 1) = -(β + 2) / 2 := by ring
  have hle_in : β * ((N : ℝ) - 2 - β) * (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β + 2) / 2) ≤
      4 * (β / 2) * ((N : ℝ) / 2 - 1 - β / 2) * (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β / 2 + 1)) +
        4 * (β / 2) * (β / 2 + 1) * (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β / 2 + 2)) := by
    rw [hcoef, hexp]; linarith
  calc β * ((N : ℝ) - 2 - β) * (lam + ‖x‖ ^ 2) ^ (-(β + 2) / 2)
      = lam ^ (-(β / 2)) * (((Real.sqrt lam)⁻¹) ^ 2 *
          (β * ((N : ℝ) - 2 - β) * (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β + 2) / 2))) := by
        rw [← hpow_comb]; ring
    _ ≤ lam ^ (-(β / 2)) * (((Real.sqrt lam)⁻¹) ^ 2 *
          (4 * (β / 2) * ((N : ℝ) / 2 - 1 - β / 2) *
            (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β / 2 + 1)) +
          4 * (β / 2) * (β / 2 + 1) *
            (1 + ‖(Real.sqrt lam)⁻¹ • x‖ ^ 2) ^ (-(β / 2 + 2)))) := by
        gcongr

private lemma constOne_cor2_time_deriv_bounds {a β r t : ℝ} (ha : 0 < a) (hβ : 0 < β) (hr : 1 ≤ r)
    (ht : 0 ≤ t) :
    let w : ℝ → ℝ := fun s ↦ (1 + s) ^ (-a) + r
    deriv (fun s ↦ (w s) ^ (-β / 2)) t =
        (a * β / 2) * ((1 + t) ^ (-a - 1) * (w t) ^ (-(β + 2) / 2)) ∧
      -(a * (a + 1) * β / 2) * (w t) ^ (-(β + 2) / 2) ≤
        iteratedDeriv 2 (fun s ↦ (w s) ^ (-β / 2)) t := by
  let w : ℝ → ℝ := fun s ↦ (1 + s) ^ (-a) + r
  have hw_pos : ∀ s, -1 / 2 ≤ s → 0 < w s := fun s hs ↦ by
    dsimp [w]
    linarith [Real.rpow_pos_of_pos (by linarith : 0 < 1 + s) (-a)]
  have h1t_ge1 : 1 ≤ 1 + t := by linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have hw_deriv : ∀ s, -1 / 2 ≤ s → HasDerivAt w ((-a) * (1 + s) ^ (-a - 1)) s := fun s hs ↦ by
    have hpow := (Real.hasDerivAt_rpow_const (p := -a)
      (Or.inl (by dsimp; linarith))).comp s ((hasDerivAt_id s).const_add 1)
    simpa [w] using hpow.add_const r
  have hg_deriv : ∀ s, -1 / 2 ≤ s →
      HasDerivAt (fun s ↦ (w s) ^ (-β / 2))
        ((a * β / 2) * ((1 + s) ^ (-a - 1) * (w s) ^ (-(β + 2) / 2))) s := fun s hs ↦ by
    have hcomp := (Real.hasDerivAt_rpow_const (p := -β / 2) (Or.inl (hw_pos s hs).ne')).comp s
      (hw_deriv s hs)
    refine hcomp.congr_deriv ?_
    rw [show -β / 2 - 1 = -(β + 2) / 2 by ring]
    ring
  have hd1 := (hg_deriv t (by linarith)).deriv
  have hev : deriv (fun s ↦ (w s) ^ (-β / 2)) =ᶠ[𝓝 t]
      fun s ↦ (a * β / 2) * ((1 + s) ^ (-a - 1) * (w s) ^ (-(β + 2) / 2)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < t)] with s hs
    exact (hg_deriv s hs.le).deriv
  have hpow1_deriv : HasDerivAt (fun s ↦ (1 + s) ^ (-a - 1))
      ((-a - 1) * (1 + t) ^ (-a - 2)) t := by
    have h := (Real.hasDerivAt_rpow_const (p := -a - 1) (Or.inl h1t_pos.ne')).comp t
      ((hasDerivAt_id t).const_add 1)
    refine h.congr_deriv ?_
    rw [show -a - 1 - 1 = -a - 2 by ring, mul_one]
  have hpow2_deriv : HasDerivAt (fun s ↦ (w s) ^ (-(β + 2) / 2))
      ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) * ((-a) * (1 + t) ^ (-a - 1))) t :=
    (Real.hasDerivAt_rpow_const (p := -(β + 2) / 2)
      (Or.inl (hw_pos t (by linarith)).ne')).comp t (hw_deriv t (by linarith))
  have hprod : HasDerivAt (fun s ↦ (a * β / 2) * ((1 + s) ^ (-a - 1) * w s ^ (-(β + 2) / 2)))
      ((a * β / 2) * (((-a - 1) * (1 + t) ^ (-a - 2)) * (w t) ^ (-(β + 2) / 2) +
        (1 + t) ^ (-a - 1) * ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) *
          ((-a) * (1 + t) ^ (-a - 1))))) t :=
    (hpow1_deriv.mul hpow2_deriv).const_mul (a * β / 2)
  have hd2 : iteratedDeriv 2 (fun s ↦ (w s) ^ (-β / 2)) t =
      (a * β / 2) * (((-a - 1) * (1 + t) ^ (-a - 2)) * (w t) ^ (-(β + 2) / 2) +
        (1 + t) ^ (-a - 1) * ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) *
          ((-a) * (1 + t) ^ (-a - 1)))) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hprod.deriv]
  have h1t_le1 : (1 + t) ^ (-a - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1t_ge1 (by linarith)
  have hterm1 : -(a + 1) * (w t) ^ (-(β + 2) / 2) ≤
      ((-a - 1) * (1 + t) ^ (-a - 2)) * (w t) ^ (-(β + 2) / 2) := by
    have h_a1 : -(a + 1) ≤ (-a - 1) * (1 + t) ^ (-a - 2) := by
      have hmul : (a + 1) * (1 + t) ^ (-a - 2) ≤ (a + 1) * 1 :=
        mul_le_mul_of_nonneg_left h1t_le1 (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_right h_a1 (Real.rpow_nonneg (hw_pos t (by linarith)).le _)
  have hterm2 : 0 ≤ (1 + t) ^ (-a - 1) * ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) *
      ((-a) * (1 + t) ^ (-a - 1))) := by
    have heq : (1 + t) ^ (-a - 1) * ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) *
        ((-a) * (1 + t) ^ (-a - 1))) =
        (a * (β + 2) / 2) * ((1 + t) ^ (-a - 1)) ^ 2 * (w t) ^ (-(β + 2) / 2 - 1) := by ring
    rw [heq]
    have hwt_pos := hw_pos t (by linarith)
    positivity
  refine ⟨hd1, ?_⟩
  rw [hd2]
  calc -(a * (a + 1) * β / 2) * (w t) ^ (-(β + 2) / 2)
      = (a * β / 2) * (-(a + 1) * (w t) ^ (-(β + 2) / 2) + 0) := by ring
    _ ≤ (a * β / 2) * (((-a - 1) * (1 + t) ^ (-a - 2)) * (w t) ^ (-(β + 2) / 2) +
          (1 + t) ^ (-a - 1) * ((-(β + 2) / 2) * (w t) ^ (-(β + 2) / 2 - 1) *
            ((-a) * (1 + t) ^ (-a - 1)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)

end ConstOneHelpers

section ConstOneResults

/-- Nonexistence of nontrivial weak solutions for parabolic constant-potential inequalities
`∂_t u + (-Δ)^m u ≥ (∫_{ℝ^N} |u(y, t)|^p dy) |u|^q`: when `1 ≤ N, m`, `0 < p, q`,
`2 < p + q ≤ (2N + 2m) / N`, and either `u ≥ 0` a.e. on `ℝ^N × (0, ∞)`, `u_0 ≥ 0` a.e., or
`u_0 ∈ L^1` with `∫ u_0 > 0`, every weak solution vanishes a.e. on `ℝ^N × (0, ∞)`. -/
theorem cor1_const_one_nonexistence {N m : ℕ} {p q : ℝ}
    (hpq_lo : 2 < p + q) (hpq_hi : p + q ≤ (2 * (N : ℝ) + 2 * m) / (N : ℝ))
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSol m 1 p q (fun _ ↦ 1) uInit u)
    (hinit : (0 ≤ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] u) ∨
      (0 ≤ᵐ[volume] uInit 0) ∨ (Integrable (uInit 0) volume ∧ 0 < ∫ x, uInit 0 x)) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  have hN := hsol.one_le_dim
  have hK := isRadialDecreasingPotential_const_one (N := N)
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hpq_pos : 0 < p + q := by linarith
  have hmul : (p + q) * (N : ℝ) ≤ 2 * (N : ℝ) + 2 * m := (le_div_iff₀ hN_pos).mp hpq_hi
  have hexp_nn : 0 ≤ (2 * (N : ℝ) + 2 * m) / (p + q) - (N : ℝ) := by
    have h1 : (N : ℝ) ≤ (2 * (N : ℝ) + 2 * m) / (p + q) := (le_div_iff₀ hpq_pos).mpr (by linarith)
    linarith
  have hcongr : (fun R : ℝ ↦
      (((1 : ℝ) * R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / ((1 : ℕ) : ℝ)) / (p + q) - (N : ℝ) +
        2 * (m : ℝ) * (1 - 1 / ((1 : ℕ) : ℝ))) : ℝ) : EReal)) =ᶠ[atTop]
      fun R : ℝ ↦ ((R ^ ((2 * (N : ℝ) + 2 * m) / (p + q) - (N : ℝ)) : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
    congr 1
    simp only [one_mul, Nat.cast_one, div_one, sub_self, mul_zero, add_zero]
  have hlim : 0 < Filter.limsup (fun R : ℝ ↦
      (((1 : ℝ) * R ^ ((2 * (N : ℝ) + 2 * (m : ℝ) / ((1 : ℕ) : ℝ)) / (p + q) - (N : ℝ) +
        2 * (m : ℝ) * (1 - 1 / ((1 : ℕ) : ℝ))) : ℝ) : EReal)) atTop := by
    rw [Filter.limsup_congr hcongr]
    exact limsup_rpow_pos_of_nonneg hexp_nn
  rcases hinit with hu_nn | hinit
  · exact thmain1_nonexistence (hsol.zero_init_of_ae_nonneg hu_nn) hK hpq_lo hlim
      (Or.inl (Eventually.of_forall fun _ ↦ le_rfl))
  · exact thmain1_nonexistence hsol hK hpq_lo hlim (by simpa using hinit)

/-- Stationary positive `C^∞` weak solution for parabolic constant-potential inequalities
`∂_t u + (-Δ)^m u ≥ (∫_{ℝ^N} |u(y, t)|^p dy) |u|^q`: when `1 ≤ m`, `2m < N`, `0 < p, q`, and
`min p q > N / (N - 2m)`, there exists a strictly positive stationary `C^∞` weak solution. -/
theorem cor1_const_one_existence {N m : ℕ} (hm : 1 ≤ m) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hmN : 2 * (m : ℝ) < (N : ℝ)) (hmin : (N : ℝ) / ((N : ℝ) - 2 * m) < min p q) :
    ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
        IsWeakEvolutionSol m 1 p q (fun _ ↦ 1) (fun _ x ↦ u (x, 0)) u := by
  have hN : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact Nat.one_le_of_lt (by exact_mod_cast this)
  obtain ⟨β, hβ0, hβN, hβp, hβq⟩ := exists_constOne_exponent hm hmN hmin
  let c₀ : ℝ := polyharmonicRadialCoeff N m 0 (β / 2)
  have hc₀ : 0 < c₀ := polyharmonicRadialCoeff_zero_pos (by linarith) (by linarith)
  let I_p : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2)
  have hI_pos : 0 < I_p :=
    (constOne_conv_bound_and_continuity (N := N) (M := 1) (lam := fun _ ↦ 1) hβp one_pos
      continuous_const (fun _ ↦ le_rfl)).1
  have hpq1 : 1 < p + q := by
    have hmN_pos : 0 < (N : ℝ) - 2 * (m : ℝ) := by linarith
    have hgt1 : 1 < (N : ℝ) / ((N : ℝ) - 2 * m) := by
      rw [one_lt_div hmN_pos]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hp1 : 1 < p := hgt1.trans (lt_of_lt_of_le hmin (min_le_left _ _))
    linarith
  let M : ℝ := (c₀ / I_p) ^ ((p + q - 1)⁻¹)
  have hM : 0 < M := Real.rpow_pos_of_pos (div_pos hc₀ hI_pos) _
  have hM_pow : M ^ (p + q) * I_p = M * c₀ := by
    have hpq_ne : p + q - 1 ≠ 0 := by linarith
    have h1 : M ^ (p + q - 1) = c₀ / I_p := by
      dsimp [M]
      rw [← Real.rpow_mul (div_pos hc₀ hI_pos).le, inv_mul_cancel₀ hpq_ne, Real.rpow_one]
    calc M ^ (p + q) * I_p
        = M ^ (1 + (p + q - 1)) * I_p := by ring_nf
      _ = M * M ^ (p + q - 1) * I_p := by rw [Real.rpow_add hM, Real.rpow_one]
      _ = M * (c₀ / I_p) * I_p := by rw [h1]
      _ = M * c₀ := by field_simp
  let u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦ M * (1 + ‖pt.1‖ ^ 2) ^ (-β / 2)
  have hu_pos : ∀ pt, 0 < u pt := fun pt ↦
    mul_pos hM (Real.rpow_pos_of_pos (by positivity) _)
  have hf₀_cd_top : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2)) := by
    simpa only [neg_div] using contDiff_one_add_norm_sq_rpow (-(β / 2))
  have hf₀_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2)) :=
    hf₀_cd_top.of_le le_top
  have hu_cd : ContDiff ℝ ∞ u := contDiff_const.mul (hf₀_cd.comp contDiff_fst)
  obtain ⟨_, hint_u, hconv_le, hcont_conv⟩ :=
    constOne_conv_bound_and_continuity (N := N) (M := M) (lam := fun _ ↦ 1) hβp hM
      continuous_const (fun _ ↦ le_rfl)
  have hconv_ae : ∀ᵐ pt : EuclideanSpace ℝ (Fin N) × ℝ
        ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ (1 : ℝ) * |u (y, pt.2)| ^ p) volume :=
    Eventually.of_forall fun pt ↦ hint_u pt.2
  have hconv_loc : LocallyIntegrableOn
      (fun pt ↦ radialConv (fun _ ↦ 1) p u pt.1 pt.2 * |u pt| ^ q)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) :=
    (hcont_conv.mul ((continuous_abs.comp hu_cd.continuous).rpow_const fun _ ↦
      Or.inr hq.le)).locallyIntegrable.locallyIntegrableOn _
  have hineq : ∀ pt ∈ (univ ×ˢ Ioi (0 : ℝ)),
      radialConv (fun _ ↦ 1) p u pt.1 pt.2 * |u pt| ^ q ≤
        iteratedDeriv 1 (fun s ↦ u (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.2)) pt.1 := by
    rintro ⟨x, t⟩ _
    have hdt : iteratedDeriv 1 (fun s ↦ u (x, s)) t = 0 := by
      dsimp [u]; rw [iteratedDeriv_one, deriv_const]
    have hlap : M * c₀ * (1 + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) ≤
        (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, t)) x := by
      have hsmul := (iteratedLaplacian_smul_nhds (m := m) M
        ((hf₀_cd_top.of_le le_top).contDiffAt (x := x))).self_of_nhds
      change iteratedLaplacian m (fun y ↦ u (y, t)) x =
        M * iteratedLaplacian m (fun y ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2)) x at hsmul
      have hlow := le_iteratedNegLaplacian_one_add_norm_sq_rpow (E := EuclideanSpace ℝ (Fin N))
        (m := m) (b := β / 2) (by linarith)
        (by rw [finrank_euclideanSpace_fin]; linarith) x
      rw [finrank_euclideanSpace_fin] at hlow
      have hneg_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖y‖ ^ 2) ^ (-(β / 2))) =
          fun y ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2) := by
        simp_rw [neg_div]
      rw [hneg_eq] at hlow
      rw [show -(β / 2 + (m : ℝ)) = -(β + 2 * (m : ℝ)) / 2 by ring] at hlow
      rw [hsmul]
      calc M * c₀ * (1 + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2)
          = M * (c₀ * (1 + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2)) := by ring
        _ ≤ M * ((-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2)) x) :=
            mul_le_mul_of_nonneg_left hlow hM.le
        _ = (-1 : ℝ) ^ m * (M * iteratedLaplacian m (fun y ↦ (1 + ‖y‖ ^ 2) ^ (-β / 2)) x) := by
            ring
    have hrhs_le : radialConv (fun _ ↦ 1) p u x t * |u (x, t)| ^ q ≤
        M ^ (p + q) * I_p * (1 + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) := by
      have huq_eq : |u (x, t)| ^ q = M ^ q * (1 + ‖x‖ ^ 2) ^ (-(β * q) / 2) := by
        rw [abs_of_pos (hu_pos (x, t))]
        dsimp [u]
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg (by positivity) _),
          rpow_neg_half_mul_rpow' (by positivity)]
      have hpow_le : (1 + ‖x‖ ^ 2) ^ (-(β * q) / 2) ≤
          (1 + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith)
      calc radialConv (fun _ ↦ 1) p u x t * |u (x, t)| ^ q
          ≤ (M ^ p * I_p) * (M ^ q * (1 + ‖x‖ ^ 2) ^ (-(β * q) / 2)) := by
            rw [← huq_eq]
            exact mul_le_mul_of_nonneg_right (hconv_le x t) (by positivity)
        _ = M ^ (p + q) * I_p * (1 + ‖x‖ ^ 2) ^ (-(β * q) / 2) := by
            rw [Real.rpow_add hM]; ring
        _ ≤ M ^ (p + q) * I_p * (1 + ‖x‖ ^ 2) ^ (-(β + 2 * (m : ℝ)) / 2) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    rw [hdt, zero_add]
    exact hrhs_le.trans (by rw [hM_pow]; exact hlap)
  have hsol := isWeakEvolutionSol_of_classical hN hm le_rfl hp hq hu_cd hconv_ae hconv_loc hineq
  have hinit_eq : (fun i : Fin 1 ↦ fun x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) =
      (fun _ x ↦ u (x, 0)) := by
    ext i x; rw [Fin.eq_zero i, Fin.val_zero, iteratedDeriv_zero]
  rw [hinit_eq] at hsol
  exact ⟨u, hu_cd, hu_pos, hsol⟩

/-- Decreasing-at-zero positive `C^∞` weak solution for hyperbolic constant-potential inequalities
`∂_t^2 u - Δ u ≥ (∫_{ℝ^N} |u(y, t)|^p dy) |u|^q`: holds for all `1 ≤ N`, `0 < p`, `1 ≤ q`. -/
theorem cor2_const_one_existence_neg_dt {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 0 < p) (hq : 1 ≤ q) :
    ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
        IsWeakEvolutionSol 1 2 p q (fun _ ↦ 1)
          (fun i x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) u ∧
        ∀ x, deriv (fun s ↦ u (x, s)) 0 < 0 := by
  obtain ⟨u, hu_cd, hu_pos, hsol, hdt⟩ := thmain1_existence_even hN le_rfl (by omega : 1 ≤ 2)
    ⟨1, rfl⟩ hp hq isRadialDecreasingPotential_const_one
  refine ⟨u, hu_cd, hu_pos, hsol, fun x ↦ ?_⟩
  simpa [iteratedDeriv_one] using hdt x

/-- Nonexistence of nontrivial weak solutions for hyperbolic constant-potential inequalities
`∂_t^2 u - Δ u ≥ (∫_{ℝ^N} |u(y, t)|^p dy) |u|^q`: when `1 ≤ N`, `0 < p, q`, `2 < p + q`, and
additionally `p + q ≤ (2N + 1)/(N - 1)` when `2 ≤ N`, any weak solution with `u_1 ≥ 0` a.e. or
`u_1 ∈ L^1` with `∫ u_1 > 0` vanishes almost everywhere on `ℝ^N × (0, ∞)`. -/
theorem cor2_const_one_nonexistence {N : ℕ} {p q : ℝ}
    (hpq_lo : 2 < p + q) (hpq_hi : 2 ≤ N → p + q ≤ (2 * (N : ℝ) + 1) / ((N : ℝ) - 1))
    {uInit : Fin 2 → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSol 1 2 p q (fun _ ↦ 1) uInit u)
    (hinit : (0 ≤ᵐ[volume] uInit 1) ∨ (Integrable (uInit 1) volume ∧ 0 < ∫ x, uInit 1 x)) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  have hN := hsol.one_le_dim
  have hK := isRadialDecreasingPotential_const_one (N := N)
  have hpq_pos : 0 < p + q := by linarith
  have hexp_nn : 0 ≤ (2 * (N : ℝ) + 1) / (p + q) - (N : ℝ) + 1 := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · push_cast; ring_nf; positivity
    · have hN1_pos : 0 < (N : ℝ) - 1 := by
        have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      have hmul : (p + q) * ((N : ℝ) - 1) ≤ 2 * (N : ℝ) + 1 :=
        (le_div_iff₀ hN1_pos).mp (hpq_hi hN2)
      have h1 : (N : ℝ) - 1 ≤ (2 * (N : ℝ) + 1) / (p + q) :=
        (le_div_iff₀ hpq_pos).mpr (by linarith)
      linarith
  have hcongr : (fun R : ℝ ↦
      (((1 : ℝ) * R ^ ((2 * (N : ℝ) + 2 * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) / (p + q) -
        (N : ℝ) + 2 * ((1 : ℕ) : ℝ) * (1 - 1 / ((2 : ℕ) : ℝ))) : ℝ) : EReal)) =ᶠ[atTop]
      fun R : ℝ ↦ ((R ^ ((2 * (N : ℝ) + 1) / (p + q) - (N : ℝ) + 1) : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
    congr 1
    norm_num
  have hlim : 0 < Filter.limsup (fun R : ℝ ↦
      (((1 : ℝ) * R ^ ((2 * (N : ℝ) + 2 * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) / (p + q) -
        (N : ℝ) + 2 * ((1 : ℕ) : ℝ) * (1 - 1 / ((2 : ℕ) : ℝ))) : ℝ) : EReal)) atTop := by
    rw [Filter.limsup_congr hcongr]
    exact limsup_rpow_pos_of_nonneg hexp_nn
  exact thmain1_nonexistence hsol hK hpq_lo hlim (by simpa using hinit)

/-- Growing-in-time positive `C^∞` weak solution for hyperbolic constant-potential inequalities
`∂_t^2 u - Δ u ≥ (∫_{ℝ^N} |u(y, t)|^p dy) |u|^q`: when `2 < N`, `0 < p, q`, and
`min p q > N / (N - 2)`, there exists a strictly positive `C^∞` weak solution satisfying
`∂_t u(x, t) > 0` for all `x ∈ ℝ^N` and all `t ≥ 0`. -/
theorem cor2_const_one_existence_pos_dt {N : ℕ} (hN : 2 < N) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hmin : (N : ℝ) / ((N : ℝ) - 2) < min p q) :
    ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ pt, 0 < u pt) ∧
        IsWeakEvolutionSol 1 2 p q (fun _ ↦ 1)
          (fun i x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) u ∧
        ∀ x t, 0 ≤ t → 0 < deriv (fun s ↦ u (x, s)) t := by
  have hmN : 2 * ((1 : ℕ) : ℝ) < (N : ℝ) := by push_cast; exact_mod_cast hN
  have hmin' : (N : ℝ) / ((N : ℝ) - 2 * ((1 : ℕ) : ℝ)) < min p q := by simpa using hmin
  obtain ⟨β, hβ0, hβN, hβp, hβq⟩ := exists_constOne_exponent (m := 1) le_rfl hmN hmin'
  have hβN2 : β + 2 < (N : ℝ) := by simpa using hβN
  let a : ℝ := min 1 (((N : ℝ) - 2 - β) / 2)
  have ha0 : 0 < a := lt_min zero_lt_one (by linarith)
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha_rem : a ≤ ((N : ℝ) - 2 - β) / 2 := min_le_right _ _
  let c_lhs : ℝ := β * ((N : ℝ) - 2 - β - a * (a + 1) / 2)
  have hc_lhs : 0 < c_lhs := by
    have ha_quad : a * (a + 1) / 2 ≤ ((N : ℝ) - 2 - β) / 2 := by nlinarith
    dsimp [c_lhs]
    exact mul_pos hβ0 (by linarith)
  let I_p : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), (1 + ‖y‖ ^ 2) ^ (-(β * p) / 2)
  have hI_pos : 0 < I_p :=
    (constOne_conv_bound_and_continuity (N := N) (M := 1) (lam := fun _ ↦ 1) hβp one_pos
      continuous_const (fun _ ↦ le_rfl)).1
  have hpq1 : 1 < p + q := by
    have hN2_pos : 0 < (N : ℝ) - 2 := by linarith
    have hgt1 : 1 < (N : ℝ) / ((N : ℝ) - 2) := by rw [one_lt_div hN2_pos]; linarith
    have hp1 : 1 < p := hgt1.trans (lt_of_lt_of_le hmin (min_le_left _ _))
    linarith
  let M : ℝ := (c_lhs / I_p) ^ ((p + q - 1)⁻¹)
  have hM : 0 < M := Real.rpow_pos_of_pos (div_pos hc_lhs hI_pos) _
  have hM_pow : M ^ (p + q) * I_p = M * c_lhs := by
    have hpq_ne : p + q - 1 ≠ 0 := by linarith
    have h1 : M ^ (p + q - 1) = c_lhs / I_p := by
      dsimp [M]
      rw [← Real.rpow_mul (div_pos hc_lhs hI_pos).le, inv_mul_cancel₀ hpq_ne, Real.rpow_one]
    calc M ^ (p + q) * I_p
        = M ^ (1 + (p + q - 1)) * I_p := by ring_nf
      _ = M * M ^ (p + q - 1) * I_p := by rw [Real.rpow_add hM, Real.rpow_one]
      _ = M * (c_lhs / I_p) * I_p := by rw [h1]
      _ = M * c_lhs := by field_simp
  let lam : ℝ → ℝ := fun t ↦ smoothPosShift' t ^ (-a) + 1
  have hlam_cont : Continuous lam :=
    (Continuous.rpow_const contDiff_smoothPosShift'.continuous fun t ↦
      Or.inl (by linarith [one_fourth_le_smoothPosShift' t])).add continuous_const
  have hlam_ge1 : ∀ t, 1 ≤ lam t := fun t ↦ by
    dsimp [lam]
    linarith [Real.rpow_pos_of_pos (by linarith [one_fourth_le_smoothPosShift' t] :
      0 < smoothPosShift' t) (-a)]
  let u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦ M * (lam pt.2 + ‖pt.1‖ ^ 2) ^ (-β / 2)
  have hu_pos : ∀ pt, 0 < u pt := fun pt ↦
    mul_pos hM (Real.rpow_pos_of_pos (by linarith [hlam_ge1 pt.2, sq_nonneg ‖pt.1‖]) _)
  have hlam_cd : ContDiff ℝ ∞ lam :=
    (contDiff_smoothPosShift'.rpow_const_of_ne fun t ↦
      (by linarith [one_fourth_le_smoothPosShift' t] : 0 < smoothPosShift' t).ne').add
      contDiff_const
  have hu_cd : ContDiff ℝ ∞ u :=
    contDiff_const.mul
      (((hlam_cd.comp contDiff_snd).add ((contDiff_norm_sq ℝ).comp contDiff_fst)).rpow_const_of_ne
        fun pt ↦ (by linarith [hlam_ge1 pt.2, sq_nonneg ‖pt.1‖] : 0 < lam pt.2 + ‖pt.1‖ ^ 2).ne')
  obtain ⟨_, hint_u, hconv_le, hcont_conv⟩ :=
    constOne_conv_bound_and_continuity (N := N) (M := M) (lam := lam) hβp hM hlam_cont hlam_ge1
  have hconv_ae : ∀ᵐ pt : EuclideanSpace ℝ (Fin N) × ℝ
        ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ (1 : ℝ) * |u (y, pt.2)| ^ p) volume :=
    Eventually.of_forall fun pt ↦ hint_u pt.2
  have hconv_loc : LocallyIntegrableOn
      (fun pt ↦ radialConv (fun _ ↦ 1) p u pt.1 pt.2 * |u pt| ^ q)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) :=
    (hcont_conv.mul ((continuous_abs.comp hu_cd.continuous).rpow_const fun _ ↦
      Or.inr hq.le)).locallyIntegrable.locallyIntegrableOn _
  have hu_ev : ∀ (x : EuclideanSpace ℝ (Fin N)) {t : ℝ}, 0 ≤ t →
      (fun s ↦ u (x, s)) =ᶠ[𝓝 t]
        fun s ↦ M * ((1 + s) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-β / 2) := by
    intro x t ht
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < t)] with s hs
    dsimp [u, lam]
    rw [smoothPosShift'_eq_of_ge hs.le]
    ring_nf
  have hdt_pos : ∀ x t, 0 ≤ t → 0 < deriv (fun s ↦ u (x, s)) t := by
    intro x t ht
    have hbounds := constOne_cor2_time_deriv_bounds (r := 1 + ‖x‖ ^ 2) ha0 hβ0
      (by linarith [sq_nonneg ‖x‖]) ht
    rw [(hu_ev x ht).deriv_eq, deriv_const_mul _ (by
      have h1t : 0 < 1 + t := by linarith
      have hw_pos : 0 < (1 + t) ^ (-a) + (1 + ‖x‖ ^ 2) := by positivity
      exact (Real.differentiableAt_rpow_const_of_ne _ hw_pos.ne').comp t
        (((Real.differentiableAt_rpow_const_of_ne _ h1t.ne').comp t
          ((differentiableAt_id).const_add 1)).add_const _)), hbounds.1]
    have h1t : 0 < 1 + t := by linarith
    positivity
  have hineq : ∀ pt ∈ (univ ×ˢ Ioi (0 : ℝ)),
      radialConv (fun _ ↦ 1) p u pt.1 pt.2 * |u pt| ^ q ≤
        iteratedDeriv 2 (fun s ↦ u (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ 1 * iteratedLaplacian 1 (fun y ↦ u (y, pt.2)) pt.1 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht0 : 0 ≤ t := ht.le
    have hlam1t : 1 ≤ lam t := hlam_ge1 t
    have hbounds := constOne_cor2_time_deriv_bounds (r := 1 + ‖x‖ ^ 2) ha0 hβ0
      (by linarith [sq_nonneg ‖x‖]) ht0
    have hw_eq : (1 + t) ^ (-a) + (1 + ‖x‖ ^ 2) = lam t + ‖x‖ ^ 2 := by
      dsimp [lam]; rw [smoothPosShift'_eq_of_ge (by linarith)]; ring
    have hdt2 : -M * (a * (a + 1) * β / 2) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) ≤
        iteratedDeriv 2 (fun s ↦ u (x, s)) t := by
      have hev_eq := (hu_ev x ht0).iteratedDeriv_eq 2
      have hconst : iteratedDeriv 2
          (fun s ↦ M * ((1 + s) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-β / 2)) t =
          M * iteratedDeriv 2 (fun s ↦ ((1 + s) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-β / 2)) t :=
        iteratedDeriv_const_mul_field (n := 2) M
          (fun s ↦ ((1 + s) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-β / 2))
      rw [hev_eq, hconst]
      calc -M * (a * (a + 1) * β / 2) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2)
          = M * (-(a * (a + 1) * β / 2) *
              ((1 + t) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-(β + 2) / 2)) := by rw [hw_eq]; ring
        _ ≤ M * iteratedDeriv 2 (fun s ↦ ((1 + s) ^ (-a) + (1 + ‖x‖ ^ 2)) ^ (-β / 2)) t :=
            mul_le_mul_of_nonneg_left hbounds.2 hM.le
    have hlap : M * (β * ((N : ℝ) - 2 - β)) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) ≤
        (-1 : ℝ) ^ 1 * iteratedLaplacian 1 (fun y ↦ u (y, t)) x := by
      have hlam_cd_y : ContDiffAt ℝ (2 * 1 : ℕ)
          (fun y : EuclideanSpace ℝ (Fin N) ↦ (lam t + ‖y‖ ^ 2) ^ (-(β / 2))) x := by
        have hcd : ContDiff ℝ ⊤
            (fun y : EuclideanSpace ℝ (Fin N) ↦ (lam t + ‖y‖ ^ 2) ^ (-(β / 2))) :=
          (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
            fun y ↦ (by linarith [hlam1t, sq_nonneg ‖y‖] : 0 < lam t + ‖y‖ ^ 2).ne'
        exact (hcd.of_le le_top).contDiffAt
      have hsmul := (iteratedLaplacian_smul_nhds (m := 1) M hlam_cd_y).self_of_nhds
      simp only [Pi.smul_apply, smul_eq_mul] at hsmul
      have hu_eq_y : (fun y : EuclideanSpace ℝ (Fin N) ↦ u (y, t)) =
          M • fun y ↦ (lam t + ‖y‖ ^ 2) ^ (-(β / 2)) := by
        ext y; simp only [u, Pi.smul_apply, smul_eq_mul, neg_div]
      rw [hu_eq_y, hsmul]
      have hlow := le_neg_laplacian_lam_add_norm_sq_rpow' (by linarith : 0 < lam t) hβ0 x
      calc M * (β * ((N : ℝ) - 2 - β)) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2)
          = M * (β * ((N : ℝ) - 2 - β) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2)) := by ring
        _ ≤ M * ((-1 : ℝ) ^ 1 *
              iteratedLaplacian 1 (fun y ↦ (lam t + ‖y‖ ^ 2) ^ (-(β / 2))) x) :=
            mul_le_mul_of_nonneg_left hlow hM.le
        _ = (-1 : ℝ) ^ 1 *
              (M * iteratedLaplacian 1 (fun y ↦ (lam t + ‖y‖ ^ 2) ^ (-(β / 2))) x) := by ring
    have hrhs_le : radialConv (fun _ ↦ 1) p u x t * |u (x, t)| ^ q ≤
        M ^ (p + q) * I_p * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) := by
      have hbase_ge1 : 1 ≤ lam t + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
      have huq_eq : |u (x, t)| ^ q = M ^ q * (lam t + ‖x‖ ^ 2) ^ (-(β * q) / 2) := by
        rw [abs_of_pos (hu_pos (x, t))]
        dsimp [u]
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg (by positivity) _),
          rpow_neg_half_mul_rpow' (by positivity)]
      have hpow_le : (lam t + ‖x‖ ^ 2) ^ (-(β * q) / 2) ≤
          (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge1
          (by linarith [show (2 : ℝ) * ((1 : ℕ) : ℝ) = 2 by norm_num])
      calc radialConv (fun _ ↦ 1) p u x t * |u (x, t)| ^ q
          ≤ (M ^ p * I_p) * (M ^ q * (lam t + ‖x‖ ^ 2) ^ (-(β * q) / 2)) := by
            rw [← huq_eq]
            exact mul_le_mul_of_nonneg_right (hconv_le x t) (by positivity)
        _ = M ^ (p + q) * I_p * (lam t + ‖x‖ ^ 2) ^ (-(β * q) / 2) := by
            rw [Real.rpow_add hM]; ring
        _ ≤ M ^ (p + q) * I_p * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    rw [hM_pow] at hrhs_le
    have hcomb : M * c_lhs * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) =
        -M * (a * (a + 1) * β / 2) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) +
          M * (β * ((N : ℝ) - 2 - β)) * (lam t + ‖x‖ ^ 2) ^ (-(β + 2) / 2) := by
      dsimp [c_lhs]; ring
    dsimp only
    linarith [hrhs_le, hcomb, hdt2, hlap]
  exact ⟨u, hu_cd, hu_pos,
    isWeakEvolutionSol_of_classical (by omega) le_rfl (by omega) hp hq hu_cd hconv_ae hconv_loc
      hineq,
    hdt_pos⟩

end ConstOneResults

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Joint non-vacuity witness for `cor1_nonexistence`: at `N = 2`, `m = 1`, `p = 1`, `q = 5 / 4`,
`α = 1 / 2`, all hypotheses of `cor1_nonexistence` hold simultaneously on `(uInit, u) = (0, 0)`. -/
theorem cor1_nonexistence_witness :
    ∃ (uInit : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ),
      (1 ≤ 2 ∧ 1 ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 5 / 4 ∧ (0 : ℝ) < 1 / 2 ∧
        (1 / 2 : ℝ) < 2 ∧ (1 / 2 : ℝ) < 1 ∧
        2 < (1 : ℝ) + 5 / 4 ∧
        (1 : ℝ) + 5 / 4 ≤ (2 * (2 : ℝ) + 2 * (1 : ℕ)) / ((2 : ℝ) + 1 / 2)) ∧
      IsWeakEvolutionSol (N := 2) 1 1 1 (5 / 4) (fun r ↦ r ^ (-(1 / 2 : ℝ))) uInit u ∧
      0 ≤ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] u := by
  refine ⟨0, 0, by norm_num,
    isWeakEvolutionSol_zero (by norm_num) le_rfl le_rfl zero_lt_one (by norm_num) _,
    Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Joint non-vacuity witness for `cor2_nonexistence`: at `N = 3`, `p = 1`, `q = 5 / 4`,
`α = 1 / 2`, all hypotheses of `cor2_nonexistence` hold simultaneously on `(uInit, u) = (0, 0)`. -/
theorem cor2_nonexistence_witness :
    ∃ (uInit : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) (u : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ),
      (1 ≤ 3 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 5 / 4 ∧ (0 : ℝ) < 1 / 2 ∧
        (1 / 2 : ℝ) < 3 ∧ (1 / 2 : ℝ) < 3 / 2 ∧
        2 < (1 : ℝ) + 5 / 4 ∧
        (1 : ℝ) + 5 / 4 ≤ (2 * (3 : ℝ) + 1) / ((3 : ℝ) + 1 / 2 - 1)) ∧
      IsWeakEvolutionSol (N := 3) 1 2 1 (5 / 4) (fun r ↦ r ^ (-(1 / 2 : ℝ))) uInit u ∧
      ((0 ≤ᵐ[volume] uInit 1) ∨ (Integrable (uInit 1) volume ∧ 0 < ∫ x, uInit 1 x)) := by
  refine ⟨0, 0, by norm_num,
    isWeakEvolutionSol_zero (by norm_num) le_rfl (by norm_num) zero_lt_one (by norm_num) _,
    Or.inl (Eventually.of_forall fun _ ↦ le_rfl)⟩

/-- Joint non-vacuity witness for `cor1_const_one_nonexistence`: at `N = 3`, `m = 1`, `p = 1`,
`q = 3 / 2`, `K ≡ 1`, all hypotheses of `cor1_const_one_nonexistence` hold simultaneously. -/
theorem cor1_const_one_nonexistence_witness :
    ∃ (uInit : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ) (u : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ),
      (1 ≤ 3 ∧ 1 ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 / 2 ∧
        2 < (1 : ℝ) + 3 / 2 ∧
        (1 : ℝ) + 3 / 2 ≤ (2 * (3 : ℝ) + 2 * (1 : ℕ)) / (3 : ℝ)) ∧
      IsWeakEvolutionSol (N := 3) 1 1 1 (3 / 2) (fun _ ↦ 1) uInit u ∧
      ((0 ≤ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] u) ∨
        (0 ≤ᵐ[volume] uInit 0) ∨ (Integrable (uInit 0) volume ∧ 0 < ∫ x, uInit 0 x)) := by
  refine ⟨0, 0, by norm_num,
    isWeakEvolutionSol_zero (by norm_num) le_rfl le_rfl zero_lt_one (by norm_num) _,
    Or.inl (Eventually.of_forall fun _ ↦ le_rfl)⟩

/-- Joint non-vacuity witness for `cor2_const_one_nonexistence`: at `N = 3`, `p = 1`, `q = 3 / 2`,
`K ≡ 1`, all hypotheses of `cor2_const_one_nonexistence` hold simultaneously. -/
theorem cor2_const_one_nonexistence_witness :
    ∃ (uInit : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) (u : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ),
      (1 ≤ 3 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 / 2 ∧
        2 < (1 : ℝ) + 3 / 2 ∧
        (2 ≤ 3 → (1 : ℝ) + 3 / 2 ≤ (2 * (3 : ℝ) + 1) / ((3 : ℝ) - 1))) ∧
      IsWeakEvolutionSol (N := 3) 1 2 1 (3 / 2) (fun _ ↦ 1) uInit u ∧
      ((0 ≤ᵐ[volume] uInit 1) ∨ (Integrable (uInit 1) volume ∧ 0 < ∫ x, uInit 1 x)) := by
  refine ⟨0, 0, by norm_num,
    isWeakEvolutionSol_zero (by norm_num) le_rfl (by norm_num) zero_lt_one (by norm_num) _,
    Or.inl (Eventually.of_forall fun _ ↦ le_rfl)⟩

end Witnesses

end Papers.arxiv_2203_10911

end
