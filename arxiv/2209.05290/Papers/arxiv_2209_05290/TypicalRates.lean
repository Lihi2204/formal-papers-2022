module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Aloisio, S. L. Carvalho, C. R. de
   Oliveira, E. Souza, "On spectral measures and convergence rates in von Neumann's Ergodic
   Theorem", arXiv:2209.05290, https://arxiv.org/abs/2209.05290, DOI:
   https://doi.org/10.1007/s00605-023-01928-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05290.BernoulliShift
public import Papers.arxiv_2209_05290.SpectralErgodic

import PaperLib.Analysis.InnerProductSpace.WeakOrbit
import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Typical Fluctuating Convergence Rates in von Neumann's Ergodic Theorem

For a unitary operator `U` on a complex Hilbert space `H` whose spectrum accumulates at `1` and
whose deflated operator `reducedUnitary U hU = U P^U(Circle \ {1})` converges to `0` in the weak
operator topology, this module proves that the irregular set `ergodicIrregularSet U hU` of vectors
with maximally fluctuating power-law ergodic convergence rates is a dense `G_δ` subset of `H`. We
then establish weak-operator decay of `reducedUnitary U hU` from local spectral absolute continuity
off `{1}`, deduce the Koopman ergodic irregularity theorem on probability spaces, and instantiate
it unconditionally on the bilateral `(1 / 2, 1 / 2)` Bernoulli shift, all proved under standard
Lean axioms.

## Main declarations

- Slow weak-orbit and ergodic decay witnesses, and fluctuating-rate sets:
  `exists_norm_lt_sqrt_iSup_add_and_re_inner_pow_gt`,
  `exists_norm_le_one_liminf_rpow_mul_ergodicAvgOp_sq_eq_top`, `upperFluctSet`,
  `upperFluctSet_def`, `mem_upperFluctSet_iff`, `upperFluctSet_mono`, `isGδ_upperFluctSet`,
  `dense_upperFluctSet`, `lowerFastSet`, `lowerFastSet_def`, `mem_lowerFastSet_iff`,
  `lowerFastSet_mono`, `isGδ_lowerFastSet`, `dense_lowerFastSet`, `isGδ_ergodicIrregularSet`,
  `dense_ergodicIrregularSet`, `isGδ_and_dense_ergodicIrregularSet`,
  `tendsto_wot_reducedUnitary_of_ac_compl_one`.
- Koopman application and bilateral Bernoulli shift realization:
  `isGδ_and_dense_ergodicIrregularSet_koopmanUnitary`,
  `isGδ_and_dense_ergodicIrregularSet_bilateralBernoulliShift`,
  `ergodicIrregularSet_bilateralBernoulliShift_nonempty`.

## Source correspondence

Corresponds to M. Aloisio, S. L. de Carvalho, C. R. de Oliveira, and E. Souza, *On spectral
measures and convergence rates in von Neumann's Ergodic Theorem*
(`sn-article.tex`, `arXiv:2209.05290`):
- `\label{Muller}` (repaired square-root norm bound, lines 454–456):
  `exists_norm_lt_sqrt_iSup_add_and_re_inner_pow_gt`.
- `\label{teclemma2}` (lines 458–495):
  `exists_norm_le_one_liminf_rpow_mul_ergodicAvgOp_sq_eq_top`.
- `\label{maintheorem2}` and Claim (lines 231–240 and 497–577):
  `upperFluctSet`, `lowerFastSet`, `isGδ_ergodicIrregularSet`, `dense_lowerFastSet`,
  `dense_upperFluctSet`, `dense_ergodicIrregularSet`, `isGδ_and_dense_ergodicIrregularSet`.
- `\label{tecprop}` (lines 305–333): `tendsto_wot_reducedUnitary_of_ac_compl_one`.
- `\label{application1}` and Section 2, Remark 6(i) (lines 283–298):
  `isGδ_and_dense_ergodicIrregularSet_koopmanUnitary`,
  `isGδ_and_dense_ergodicIrregularSet_bilateralBernoulliShift`,
  `ergodicIrregularSet_bilateralBernoulliShift_nonempty`.

## Formalization Notes

1. In `\label{Muller}` (`sn-article.tex`, lines 454–456, quoting Badea–Müller *Topology Appl.* 156,
   2009, Theorem 1), the norm bound is printed as `‖η‖ < sup_j a_j + δ` rather than the true
   square-root bound `‖η‖ < √(sup_j a_j) + δ`, which suffices unconditionally for
   `\label{teclemma2}`, and `\label{application1}`.
2. In Section 3.2 (`sn-article.tex`, line 505), `G^-(ε)` is displayed without the exponent `2` on
   `‖A_K ψ - ψ^*‖`, whereas lines 237, 521, and 574 use `‖A_K ψ - ψ^*‖^2` (`lowerFastSet`).
See `README.md#formalization-notes` and `Papers/arxiv_2209_05290/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2209_05290

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal Real ContinuousLinearMap

/-! ### `EReal` limit inferior and superior characterizations for real sequences -/

private lemma liminf_ereal_eq_top_of_eventually_ge {u v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (huv : ∀ᶠ K : ℕ in atTop, v K ≤ u K) :
    Filter.liminf (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop = ⊤ := by
  have hv_top : Filter.liminf (fun K : ℕ ↦ ((v K : ℝ) : EReal)) atTop = ⊤ :=
    (EReal.tendsto_coe_nhds_top_iff.2 hv).liminf_eq
  refine eq_top_iff.2 (hv_top ▸ Filter.liminf_le_liminf ?_)
  exact huv.mono fun _ h ↦ EReal.coe_le_coe_iff.2 h

private lemma liminf_ereal_eq_zero_of_eventually_le {u v : ℕ → ℝ}
    (hu₀ : ∀ᶠ K : ℕ in atTop, 0 ≤ u K) (hv : Tendsto v atTop (𝓝 0))
    (huv : ∀ᶠ K : ℕ in atTop, u K ≤ v K) :
    Filter.liminf (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop = 0 := by
  have hlo : (0 : EReal) ≤ Filter.liminf (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop := by
    rw [← Filter.liminf_const (f := (atTop : Filter ℕ)) (b := (0 : EReal))]
    exact Filter.liminf_le_liminf (hu₀.mono fun _ h ↦ EReal.coe_nonneg.2 h)
  have hhi : Filter.liminf (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop ≤ 0 := by
    have hv₀ : Filter.liminf (fun K : ℕ ↦ ((v K : ℝ) : EReal)) atTop = 0 :=
      (EReal.tendsto_coe.2 hv).liminf_eq
    exact hv₀ ▸ Filter.liminf_le_liminf (huv.mono fun _ h ↦ EReal.coe_le_coe_iff.2 h)
  exact le_antisymm hhi hlo

private lemma limsup_ereal_eq_top_iff (u : ℕ → ℝ) :
    Filter.limsup (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop = ⊤ ↔
      ∀ m l : ℕ, ∃ K ≥ max l 1, (m : ℝ) < u K := by
  refine ⟨fun h m l ↦ ?_, fun h ↦ eq_top_iff.2 ?_⟩
  · have hfreq : ∃ᶠ K : ℕ in atTop, ((m : ℝ) : EReal) < (u K : EReal) :=
      Filter.frequently_lt_of_lt_limsup (h := h ▸ EReal.coe_lt_top (m : ℝ))
    obtain ⟨K, hK, hlt⟩ := Filter.frequently_atTop.1 hfreq (max l 1)
    exact ⟨K, hK, EReal.coe_lt_coe_iff.1 hlt⟩
  · rw [Filter.le_limsup_iff]
    intro y hy
    by_cases hy_bot : y = ⊥
    · subst hy_bot
      exact Filter.Eventually.frequently (Eventually.of_forall fun K ↦ EReal.bot_lt_coe (u K))
    · lift y to ℝ using ⟨hy.ne, hy_bot⟩
      obtain ⟨m, hm⟩ := exists_nat_ge y
      refine Filter.frequently_atTop.2 fun l ↦ ?_
      obtain ⟨K, hK, hlt⟩ := h m l
      exact ⟨K, (le_max_left l 1).trans hK, EReal.coe_lt_coe_iff.2 (hm.trans_lt hlt)⟩

private lemma liminf_ereal_eq_zero_iff {u : ℕ → ℝ} (hu₀ : ∀ K : ℕ, 1 ≤ K → 0 ≤ u K) :
    Filter.liminf (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop = 0 ↔
      ∀ m l : ℕ, ∃ K ≥ max l 1, u K < 1 / ((m : ℝ) + 1) := by
  have hlo : (0 : EReal) ≤ Filter.liminf (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop := by
    rw [← Filter.liminf_const (f := (atTop : Filter ℕ)) (b := (0 : EReal))]
    exact Filter.liminf_le_liminf ((eventually_ge_atTop 1).mono fun K hK ↦
      EReal.coe_nonneg.2 (hu₀ K hK))
  refine ⟨fun h m l ↦ ?_, fun h ↦ le_antisymm ?_ hlo⟩
  · have hpos : (0 : EReal) < ((1 / ((m : ℝ) + 1) : ℝ) : EReal) :=
      EReal.coe_pos.2 (by positivity)
    have hfreq := Filter.frequently_lt_of_liminf_lt (h := h ▸ hpos)
    obtain ⟨K, hK, hlt⟩ := Filter.frequently_atTop.1 hfreq (max l 1)
    exact ⟨K, hK, EReal.coe_lt_coe_iff.1 hlt⟩
  · rw [Filter.liminf_le_iff]
    intro y hy
    by_cases hy_top : y = ⊤
    · subst hy_top
      exact Filter.Eventually.frequently (Eventually.of_forall fun K ↦ EReal.coe_lt_top (u K))
    · lift y to ℝ using ⟨hy_top, ((EReal.bot_lt_coe 0).trans hy).ne'⟩
      have hy_real : 0 < y := EReal.coe_pos.1 hy
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / y)
      have hm_le : 1 / ((m : ℝ) + 1) ≤ y := by
        rw [div_le_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ hy_real).1 hm]
      refine Filter.frequently_atTop.2 fun l ↦ ?_
      obtain ⟨K, hK, hlt⟩ := h m l
      exact ⟨K, (le_max_left l 1).trans hK, EReal.coe_lt_coe_iff.2 (hlt.trans_le hm_le)⟩

private lemma exists_eventually_le_of_limsup_ereal_ne_top {u : ℕ → ℝ}
    (h : Filter.limsup (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop ≠ ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ K : ℕ in atTop, u K ≤ M := by
  obtain ⟨M, hM₀, hLM⟩ :
      ∃ M : ℝ, 0 ≤ M ∧ Filter.limsup (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop < (M : EReal) := by
    rcases eq_or_ne (Filter.limsup (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop) ⊥ with hbot | hbot
    · exact ⟨1, zero_le_one, hbot ▸ EReal.bot_lt_coe 1⟩
    · lift (Filter.limsup (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop) to ℝ using ⟨h, hbot⟩ with r
      exact ⟨max r 0 + 1, by positivity, EReal.coe_lt_coe_iff.2 (by linarith [le_max_left r 0])⟩
  exact ⟨M, hM₀, (Filter.eventually_lt_of_limsup_lt hLM).mono fun _ hlt ↦
    (EReal.coe_lt_coe_iff.1 hlt).le⟩

/-! ### Badea–Müller slow ergodic decay and dense `G_δ` fluctuating-rate sets -/

section TypicalRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Badea–Müller weak-orbit lower bound** (with repaired square-root norm bound): if the powers
`L ^ j` of `L : H →L[ℂ] H` converge to `0` in the weak operator topology and `1 ∈ spectrum ℂ L`,
then for every positive null sequence `a : ℕ → ℝ` and every `δ > 0` there exists `η : H` satisfying
`‖η‖ < √(⨆ j, a j) + δ` and `∀ j, a j < (⟪(L ^ j) η, η⟫_ℂ).re`. -/
theorem exists_norm_lt_sqrt_iSup_add_and_re_inner_pow_gt (L : H →L[ℂ] H)
    (hwot : ∀ ψ φ : H, Tendsto (fun j : ℕ ↦ ⟪(L ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0))
    (hspec : (1 : ℂ) ∈ spectrum ℂ L) (a : ℕ → ℝ) (ha_pos : ∀ j : ℕ, 0 < a j)
    (ha_zero : Tendsto a atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : H, ‖η‖ < Real.sqrt (⨆ j : ℕ, a j) + δ ∧ ∀ j : ℕ, a j < (⟪(L ^ j) η, η⟫_ℂ).re :=
  L.badea_muller_exists_weak_orbit_lower_bound_left hwot hspec a ha_pos ha_zero hδ

private lemma ergodicAvgOp_sub_invariantProj_eq_sum_reducedUnitary (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (η : H) {K : ℕ} (hK : 1 ≤ K) :
    ergodicAvgOp U K η - invariantProj U hU η =
      (K : ℂ)⁻¹ • ((∑ j ∈ Finset.range K, ((reducedUnitary U hU) ^ j) η) -
        invariantProj U hU η) := by
  have hK₀ : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hK)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hK)
  have hproj : invariantProj U hU η =
      ((m + 1 : ℕ) : ℂ)⁻¹ • ∑ _j ∈ Finset.range (m + 1), invariantProj U hU η := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hK₀, one_smul]
  conv_lhs => rw [ergodicAvgOp_apply, hproj]
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_zero, one_apply_eq_self]
  have htail : ∑ k ∈ Finset.range m, ((U ^ (k + 1)) η - invariantProj U hU η) =
      ∑ k ∈ Finset.range m, ((reducedUnitary U hU) ^ (k + 1)) η :=
    Finset.sum_congr rfl fun k _ ↦ by rw [pow_reducedUnitary U hU (Nat.succ_pos k), sub_apply]
  rw [htail]; abel

/-- Slow ergodic decay witness from the Badea–Müller weak-orbit theorem: if the powers of
`reducedUnitary U hU` converge to `0` in the weak operator topology and `1` is an accumulation
point of `spectrum ℂ U`, then for every `0 < ε < 1` there exists `η : H` with `‖η‖ ≤ 1` such that
`liminf_{K → ∞} K^ε ‖ergodicAvgOp U K η - invariantProj U hU η‖^2 = ⊤`. -/
theorem exists_norm_le_one_liminf_rpow_mul_ergodicAvgOp_sq_eq_top (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H))
    (hwot : ∀ ψ φ : H, Tendsto (fun j : ℕ ↦ ⟪((reducedUnitary U hU) ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0))
    (hacc : AccPt (1 : ℂ) (𝓟 (spectrum ℂ U))) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ η : H, ‖η‖ ≤ 1 ∧
      Filter.liminf (fun K : ℕ ↦
        (((K : ℝ) ^ ε * ‖ergodicAvgOp U K η - invariantProj U hU η‖ ^ 2 : ℝ) : EReal))
        atTop = ⊤ := by
  let L := reducedUnitary U hU
  have hspec : (1 : ℂ) ∈ spectrum ℂ L := one_mem_spectrum_reducedUnitary_of_accPt U hU hacc
  let ε' : ℝ := ε / 3
  have hε'₀ : 0 < ε' := by positivity
  have hε'₁ : ε' < 1 := by dsimp only [ε']; linarith
  let a : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2) ^ ε'
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦ by dsimp only [a]; positivity
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hε'₀).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have ha_le : ∀ j : ℕ, a j ≤ a 0 := fun j ↦ by
    dsimp only [a]
    rw [Nat.cast_zero, zero_add]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow zero_le_two (by linarith [Nat.cast_nonneg (α := ℝ) j]) hε'₀.le)
  have hsup_le : (⨆ j : ℕ, a j) ≤ 1 / (2 : ℝ) ^ ε' := by
    have ha0 : a 0 = 1 / (2 : ℝ) ^ ε' := by simp [a]
    exact ha0 ▸ ciSup_le ha_le
  have ha0_lt_one : 1 / (2 : ℝ) ^ ε' < 1 :=
    (div_lt_one (by positivity)).2 (Real.one_lt_rpow one_lt_two hε'₀)
  have hsqrt_lt_one : Real.sqrt (1 / (2 : ℝ) ^ ε') < 1 :=
    (Real.sqrt_lt_sqrt (by positivity) ha0_lt_one).trans_eq Real.sqrt_one
  let δ : ℝ := 1 - Real.sqrt (1 / (2 : ℝ) ^ ε')
  have hδ : 0 < δ := sub_pos.2 hsqrt_lt_one
  obtain ⟨η, hη_lt, hη_orb⟩ :=
    exists_norm_lt_sqrt_iSup_add_and_re_inner_pow_gt L hwot hspec a ha_pos ha_zero hδ
  have hη_le : ‖η‖ ≤ 1 := by
    have hsqrt_sup : Real.sqrt (⨆ j : ℕ, a j) ≤ Real.sqrt (1 / (2 : ℝ) ^ ε') :=
      Real.sqrt_le_sqrt hsup_le
    linarith
  refine ⟨η, hη_le, ?_⟩
  have hgrow : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (1 - ε')) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hε'₁)).comp tendsto_natCast_atTop_atTop
  have htarget : Tendsto (fun K : ℕ ↦ (1 / 16 : ℝ) * (K : ℝ) ^ (ε / 3)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
  refine liminf_ereal_eq_top_of_eventually_ge htarget ?_
  filter_upwards [eventually_ge_atTop 2, hgrow.eventually_ge_atTop 4] with K hK₂ hK_pow
  have hK₁ : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hsum_orb : (K : ℝ) * (1 / ((K : ℝ) + 2) ^ ε') ≤
      ∑ j ∈ Finset.range K, (⟪(L ^ j) η, η⟫_ℂ).re := by
    have hterm : ∀ j ∈ Finset.range K, 1 / ((K : ℝ) + 2) ^ ε' ≤ (⟪(L ^ j) η, η⟫_ℂ).re := by
      intro j hj
      have hjK : (j : ℝ) + 2 ≤ (K : ℝ) + 2 := by
        have hlt : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 (Finset.mem_range.1 hj).le
        linarith
      have hmono : 1 / ((K : ℝ) + 2) ^ ε' ≤ a j :=
        one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow (by positivity) hjK hε'₀.le)
      exact hmono.trans (hη_orb j).le
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum (Finset.range K) _ _ hterm
  have hproj_re : (⟪invariantProj U hU η, η⟫_ℂ).re ≤ 1 := by
    have hproj_le : ‖invariantProj U hU η‖ ≤ ‖η‖ := by
      rw [invariantProj_def U hU]
      exact (U.circleSpectralPVM hU).norm_proj_apply_le _ _ η
    calc
      (⟪invariantProj U hU η, η⟫_ℂ).re ≤ ‖⟪invariantProj U hU η, η⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖invariantProj U hU η‖ * ‖η‖ := norm_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (hproj_le.trans hη_le) hη_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hre_avg : 1 / ((K : ℝ) + 2) ^ ε' - 1 / (K : ℝ) ≤
      (⟪ergodicAvgOp U K η - invariantProj U hU η, η⟫_ℂ).re := by
    rw [ergodicAvgOp_sub_invariantProj_eq_sum_reducedUnitary U hU η hK₁, inner_smul_left,
      map_inv₀, Complex.conj_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, inner_sub_left, sum_inner, Complex.sub_re, Complex.re_sum]
    have hsub : (K : ℝ) * (1 / ((K : ℝ) + 2) ^ ε') - 1 ≤
        (∑ j ∈ Finset.range K, (⟪(L ^ j) η, η⟫_ℂ).re) - (⟪invariantProj U hU η, η⟫_ℂ).re :=
      sub_le_sub hsum_orb hproj_re
    calc
      1 / ((K : ℝ) + 2) ^ ε' - 1 / (K : ℝ) =
          (K : ℝ)⁻¹ * ((K : ℝ) * (1 / ((K : ℝ) + 2) ^ ε') - 1) := by field_simp [hK_pos.ne']
      _ ≤ (K : ℝ)⁻¹ * ((∑ j ∈ Finset.range K, (⟪(L ^ j) η, η⟫_ℂ).re) -
          (⟪invariantProj U hU η, η⟫_ℂ).re) :=
        mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 hK_pos.le)
  have hK2_rpow : ((K : ℝ) + 2) ^ ε' ≤ 2 * (K : ℝ) ^ ε' := by
    have hle2K : (K : ℝ) + 2 ≤ 2 * (K : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.2 hK₂
      linarith
    have h2_le : (2 : ℝ) ^ ε' ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hε'₁.le).trans_eq (Real.rpow_one 2)
    calc
      ((K : ℝ) + 2) ^ ε' ≤ (2 * (K : ℝ)) ^ ε' :=
        Real.rpow_le_rpow (by positivity) hle2K hε'₀.le
      _ = (2 : ℝ) ^ ε' * (K : ℝ) ^ ε' := Real.mul_rpow zero_le_two hK_pos.le
      _ ≤ 2 * (K : ℝ) ^ ε' := mul_le_mul_of_nonneg_right h2_le (by positivity)
  have hinv_le : 1 / (K : ℝ) ≤ 1 / (4 * (K : ℝ) ^ ε') := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc
      4 * (K : ℝ) ^ ε' ≤ (K : ℝ) ^ (1 - ε') * (K : ℝ) ^ ε' :=
        mul_le_mul_of_nonneg_right hK_pow (by positivity)
      _ = (K : ℝ) ^ ((1 - ε') + ε') := (Real.rpow_add hK_pos _ _).symm
      _ = (K : ℝ) := by rw [sub_add_cancel, Real.rpow_one]
  have hnorm_ge : 1 / (4 * (K : ℝ) ^ ε') ≤ ‖ergodicAvgOp U K η - invariantProj U hU η‖ := by
    have hhalf : 1 / (2 * (K : ℝ) ^ ε') ≤ 1 / ((K : ℝ) + 2) ^ ε' :=
      one_div_le_one_div_of_le (by positivity) hK2_rpow
    have hcs : (⟪ergodicAvgOp U K η - invariantProj U hU η, η⟫_ℂ).re ≤
        ‖ergodicAvgOp U K η - invariantProj U hU η‖ := by
      calc
        (⟪ergodicAvgOp U K η - invariantProj U hU η, η⟫_ℂ).re
            ≤ ‖⟪ergodicAvgOp U K η - invariantProj U hU η, η⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖ergodicAvgOp U K η - invariantProj U hU η‖ * ‖η‖ := norm_inner_le_norm _ _
        _ ≤ ‖ergodicAvgOp U K η - invariantProj U hU η‖ * 1 :=
          mul_le_mul_of_nonneg_left hη_le (norm_nonneg _)
        _ = ‖ergodicAvgOp U K η - invariantProj U hU η‖ := mul_one _
    have hquarter : 1 / (4 * (K : ℝ) ^ ε') =
        1 / (2 * (K : ℝ) ^ ε') - 1 / (4 * (K : ℝ) ^ ε') := by ring
    linarith
  have hsq_ge : (K : ℝ) ^ ε * (1 / (4 * (K : ℝ) ^ ε')) ^ 2 ≤
      (K : ℝ) ^ ε * ‖ergodicAvgOp U K η - invariantProj U hU η‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm_ge 2) (by positivity)
  have halg : (1 / 16 : ℝ) * (K : ℝ) ^ (ε / 3) =
      (K : ℝ) ^ ε * (1 / (4 * (K : ℝ) ^ ε')) ^ 2 := by
    have hε_split : (K : ℝ) ^ ε = (K : ℝ) ^ (ε / 3) * ((K : ℝ) ^ ε') ^ 2 := by
      have h1 : ε = ε / 3 + (ε' + ε') := by dsimp only [ε']; ring
      nth_rw 1 [h1]
      rw [Real.rpow_add hK_pos, Real.rpow_add hK_pos, sq]
    have hne : (K : ℝ) ^ ε' ≠ 0 := (Real.rpow_pos_of_pos hK_pos ε').ne'
    rw [hε_split]; field_simp [hne]; ring
  exact halg ▸ hsq_ge

/-- Upper slow-fluctuation set `G^+(δ)` of vectors `ψ : H` satisfying
`limsup_{K → ∞} K^δ ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖^2 = ⊤`. -/
def upperFluctSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (δ : ℝ) : Set H :=
  {ψ : H | Filter.limsup (fun K : ℕ ↦
    (((K : ℝ) ^ δ * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal)) atTop = ⊤}

/-- Definitional characterization of `upperFluctSet`. -/
theorem upperFluctSet_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (δ : ℝ) :
    upperFluctSet U hU δ = {ψ : H | Filter.limsup (fun K : ℕ ↦
      (((K : ℝ) ^ δ * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
      atTop = ⊤} := (rfl)

/-- Membership characterization for `upperFluctSet U hU δ`. -/
@[simp, grind =] theorem mem_upperFluctSet_iff (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (δ : ℝ) (ψ : H) : ψ ∈ upperFluctSet U hU δ ↔ Filter.limsup (fun K : ℕ ↦
      (((K : ℝ) ^ δ * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
      atTop = ⊤ := Iff.rfl

/-- Lower fast-subsequence set `G^-(δ)` of vectors `ψ : H` satisfying
`liminf_{K → ∞} K^{2 - δ} ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖^2 = 0`. -/
def lowerFastSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (δ : ℝ) : Set H :=
  {ψ : H | Filter.liminf (fun K : ℕ ↦
    (((K : ℝ) ^ (2 - δ) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
    atTop = 0}

/-- Definitional characterization of `lowerFastSet`. -/
theorem lowerFastSet_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (δ : ℝ) :
    lowerFastSet U hU δ = {ψ : H | Filter.liminf (fun K : ℕ ↦
      (((K : ℝ) ^ (2 - δ) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
      atTop = 0} := (rfl)

/-- Membership characterization for `lowerFastSet U hU δ`. -/
@[simp, grind =] theorem mem_lowerFastSet_iff (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (δ : ℝ) (ψ : H) : ψ ∈ lowerFastSet U hU δ ↔ Filter.liminf (fun K : ℕ ↦
      (((K : ℝ) ^ (2 - δ) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
      atTop = 0 := Iff.rfl

/-- Monotonicity of `upperFluctSet U hU` in the exponent `δ`. -/
theorem upperFluctSet_mono (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : upperFluctSet U hU δ₁ ⊆ upperFluctSet U hU δ₂ := by
  intro ψ hψ
  rw [mem_upperFluctSet_iff] at hψ ⊢
  refine eq_top_iff.2 (hψ ▸ Filter.limsup_le_limsup ?_)
  filter_upwards [eventually_ge_atTop 1] with K hK
  rw [EReal.coe_le_coe_iff]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hK) hδ) (sq_nonneg _)

/-- Monotonicity of `lowerFastSet U hU` in the exponent `δ`. -/
theorem lowerFastSet_mono (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : lowerFastSet U hU δ₁ ⊆ lowerFastSet U hU δ₂ := by
  intro ψ hψ
  rw [mem_lowerFastSet_iff] at hψ ⊢
  have hlo : (0 : EReal) ≤ Filter.liminf (fun K : ℕ ↦
      (((K : ℝ) ^ (2 - δ₂) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
      atTop := by
    rw [← Filter.liminf_const (f := (atTop : Filter ℕ)) (b := (0 : EReal))]
    exact Filter.liminf_le_liminf ((eventually_ge_atTop 1).mono fun K _ ↦
      EReal.coe_nonneg.2 (by positivity))
  refine le_antisymm (hψ ▸ Filter.liminf_le_liminf ?_) hlo
  filter_upwards [eventually_ge_atTop 1] with K hK
  rw [EReal.coe_le_coe_iff]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hK) (sub_le_sub_left hδ 2)) (sq_nonneg _)

private lemma ergodicIrregularSet_eq_iInter (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    ergodicIrregularSet U hU =
      ⋂ n : ℕ, (upperFluctSet U hU (1 / ((n : ℝ) + 2)) ∩
        lowerFastSet U hU (1 / ((n : ℝ) + 2))) := by
  ext ψ
  rw [mem_ergodicIrregularSet_iff, Set.mem_iInter]
  refine ⟨fun h n ↦ h (1 / ((n : ℝ) + 2)) (by positivity), fun h ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / ε)
  have hle : 1 / ((n : ℝ) + 2) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hε).1 hn]
  exact ⟨upperFluctSet_mono U hU hle (h n).1, lowerFastSet_mono U hU hle (h n).2⟩

/-- For every unitary operator `U` and every `δ : ℝ`, `upperFluctSet U hU δ` is a `G_δ` set. -/
theorem isGδ_upperFluctSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (δ : ℝ) :
    IsGδ (upperFluctSet U hU δ) := by
  have heq : upperFluctSet U hU δ = ⋂ m : ℕ, ⋂ l : ℕ, ⋃ (K : ℕ) (_ : max l 1 ≤ K),
      {ψ : H | (m : ℝ) < (K : ℝ) ^ δ * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2} := by
    ext ψ
    rw [mem_upperFluctSet_iff, limsup_ereal_eq_top_iff]
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [heq]
  refine IsGδ.iInter fun m ↦ IsGδ.iInter fun l ↦
    (isOpen_iUnion fun K ↦ isOpen_iUnion fun _ ↦ ?_).isGδ
  exact isOpen_lt continuous_const (by fun_prop)

/-- For every unitary operator `U` and every `δ : ℝ`, `lowerFastSet U hU δ` is a `G_δ` set. -/
theorem isGδ_lowerFastSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (δ : ℝ) :
    IsGδ (lowerFastSet U hU δ) := by
  have heq : lowerFastSet U hU δ = ⋂ m : ℕ, ⋂ l : ℕ, ⋃ (K : ℕ) (_ : max l 1 ≤ K),
      {ψ : H | (K : ℝ) ^ (2 - δ) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 <
        1 / ((m : ℝ) + 1)} := by
    ext ψ
    rw [mem_lowerFastSet_iff, liminf_ereal_eq_zero_iff (fun K _ ↦ by positivity)]
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [heq]
  refine IsGδ.iInter fun m ↦ IsGδ.iInter fun l ↦
    (isOpen_iUnion fun K ↦ isOpen_iUnion fun _ ↦ ?_).isGδ
  exact isOpen_lt (by fun_prop) continuous_const

/-- For every unitary operator `U`, the fluctuating-rate set `ergodicIrregularSet U hU` is a
`G_δ` subset of `H`. -/
theorem isGδ_ergodicIrregularSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    IsGδ (ergodicIrregularSet U hU) := by
  rw [ergodicIrregularSet_eq_iInter U hU]
  exact IsGδ.iInter fun n ↦ (isGδ_upperFluctSet U hU _).inter (isGδ_lowerFastSet U hU _)

private lemma sin_quotient_sq_le_on_gap {γ : ℝ} (hγ₀ : 0 < γ) (K : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) (-γ) ∪ Set.Ioc γ Real.pi) :
    |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2 ≤ (4 / γ) ^ 2 := by
  have habs : γ / 2 ≤ |θ / 2| ∧ |θ / 2| ≤ Real.pi / 2 := by
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
    rw [abs_div, h2]; rcases hθ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hsin_γ : γ / 4 ≤ Real.sin (γ / 2) :=
    ((div_le_div_of_nonneg_left hγ₀.le Real.pi_pos Real.pi_le_four).trans_eq (by field_simp)).trans
      (Real.mul_le_sin (by positivity : 0 ≤ γ / 2) (habs.1.trans habs.2))
  have hsin_mono : Real.sin (γ / 2) ≤ |Real.sin (θ / 2)| := by
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg (θ / 2)) (by linarith [Real.pi_pos])
    have habs_sin : |Real.sin (θ / 2)| = Real.sin |θ / 2| := by
      rcases le_or_gt 0 (θ / 2) with h0 | h0
      · rw [abs_of_nonneg h0] at hnn ⊢; exact abs_of_nonneg hnn
      · rw [abs_of_neg h0] at hnn ⊢; rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg hnn]
    rw [habs_sin]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) habs.2 habs.1
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2; rw [abs_div]
  exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity)
    (hsin_γ.trans hsin_mono)).trans_eq (by field_simp [hγ₀.ne'])

/-- For every unitary operator `U` and every `0 < δ`, the fast-subsequence set
`lowerFastSet U hU δ` is dense in `H`. -/
theorem dense_lowerFastSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) {δ : ℝ}
    (hδ : 0 < δ) : Dense (lowerFastSet U hU δ) := by
  intro ψ
  let P := U.circleSpectralPVM hU
  let γ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ by dsimp only [γ]; positivity
  have hγ_le_pi : ∀ n : ℕ, γ n ≤ Real.pi := fun n ↦
    (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)).trans
      (by linarith [Real.two_le_pi])
  let E : ℕ → Set Circle := fun n ↦ halfOpenArc (γ n) \ {1}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
    (measurableSet_halfOpenArc (γ n)).diff (measurableSet_singleton 1)
  let ψ_seq : ℕ → H := fun n ↦ P.proj (E n)ᶜ (hE_meas n).compl ψ
  have hE_anti : Antitone E := fun m n hmn ↦ by
    refine Set.sdiff_subset_sdiff_left (halfOpenArc_mono ?_)
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
    linarith
  have hE_iInter : (⋂ n : ℕ, E n) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_
    have hz0 := Set.mem_iInter.1 hz 0
    have harg_ne : (z : ℂ).arg ≠ 0 := fun h0 ↦ hz0.2 (Circle.arg_eq_zero.1 h0)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |(z : ℂ).arg|)
    have hγ_lt : γ n < |(z : ℂ).arg| := by
      rw [div_lt_iff₀ (abs_pos.2 harg_ne)] at hn
      rw [show γ n = 1 / ((n : ℝ) + 1) from rfl, div_lt_iff₀ (by positivity)]
      linarith [abs_pos.2 harg_ne]
    have hmem := (mem_halfOpenArc_iff (hγ_le_pi n) z).1 (Set.mem_iInter.1 hz n).1
    exact (abs_le.2 ⟨hmem.1.le, hmem.2⟩).not_gt hγ_lt
  have hlim : Tendsto ψ_seq atTop (𝓝 ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmeas_tendsto : Tendsto (fun n : ℕ ↦ P.diag ψ (E n)) atTop (𝓝 0) := by
      have h := MeasureTheory.tendsto_measure_iInter_atTop
        (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti ⟨0, measure_ne_top (P.diag ψ) (E 0)⟩
      rwa [hE_iInter, measure_empty] at h
    have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt ((P.diag ψ (E n)).toReal))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp
          ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas_tendsto)
    refine hsqrt_tendsto.congr fun n ↦ ?_
    have hsub : ψ_seq n - ψ = -(P.proj (E n) (hE_meas n) ψ) := by
      dsimp only [ψ_seq]; rw [P.proj_compl (E n) (hE_meas n), sub_apply, id_apply]; abel
    rw [← P.norm_sq_proj_apply (E n) (hE_meas n) ψ, Real.sqrt_sq (norm_nonneg _), hsub, norm_neg]
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  rw [mem_lowerFastSet_iff]
  let φ_n : H := ψ_seq n - invariantProj U hU (ψ_seq n)
  let μ : Measure Circle := P.diag φ_n
  let ν : Measure ℝ := argPullbackMeasure μ
  have hφ_eq : φ_n = P.proj (halfOpenArc (γ n))ᶜ
      (measurableSet_halfOpenArc (γ n)).compl ψ := by
    have hset : ({1} : Set Circle)ᶜ ∩ (E n)ᶜ = (halfOpenArc (γ n))ᶜ := by
      rw [← Set.compl_union, Set.union_sdiff_cancel
        (Set.singleton_subset_iff.2 (one_mem_halfOpenArc (hγ_pos n)))]
    calc
      φ_n = P.proj ({1} : Set Circle)ᶜ (measurableSet_singleton 1).compl (ψ_seq n) := by
        dsimp only [φ_n]; rw [P.proj_compl, sub_apply, id_apply, invariantProj_def U hU]
      _ = (P.proj ({1} : Set Circle)ᶜ (measurableSet_singleton 1).compl *
          P.proj (E n)ᶜ (hE_meas n).compl) ψ := rfl
      _ = P.proj (({1} : Set Circle)ᶜ ∩ (E n)ᶜ)
          ((measurableSet_singleton 1).compl.inter (hE_meas n).compl) ψ := by rw [P.proj_inter]
      _ = P.proj (halfOpenArc (γ n))ᶜ
          (measurableSet_halfOpenArc (γ n)).compl ψ := by
        rw [P.proj_congr hset]
  have hμ_arc : μ (halfOpenArc (γ n)) = 0 := by
    dsimp only [μ]
    rw [hφ_eq, P.diag_proj (measurableSet_halfOpenArc (γ n)).compl ψ,
      Measure.restrict_apply (measurableSet_halfOpenArc (γ n)),
      Set.inter_compl_self, measure_empty]
  have hν_gap_compl : ν (Set.Ioc (-Real.pi) (-γ n) ∪ Set.Ioc (γ n) Real.pi)ᶜ = 0 := by
    have hcov : (Set.Ioc (-Real.pi) (-γ n) ∪ Set.Ioc (γ n) Real.pi)ᶜ ⊆
        (Set.Ioc (-Real.pi) Real.pi)ᶜ ∪ Set.Ioc (-γ n) (γ n) := fun θ hθ ↦ by
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Ioc, not_or, not_and] at hθ ⊢
      exact if hpi : -Real.pi < θ ∧ θ ≤ Real.pi then
        Or.inr ⟨lt_of_not_ge (hθ.1 hpi.1), le_of_not_gt fun hc ↦ hθ.2 hc hpi.2⟩
      else Or.inl fun h1 h2 ↦ hpi ⟨h1, h2⟩
    refine le_antisymm ((measure_mono hcov).trans ((measure_union_le _ _).trans ?_)) zero_le
    rw [argPullbackMeasure_compl_Ioc_pi μ, argPullbackMeasure_Ioc (hγ_le_pi n) μ,
      hμ_arc, add_zero]
  have hdecay : Tendsto
      (fun K : ℕ ↦ (‖φ_n‖ ^ 2 * (4 / γ n) ^ 2) * (K : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop)
  refine liminf_ereal_eq_zero_of_eventually_le
    ((eventually_ge_atTop 1).mono fun _ _ ↦ by positivity) hdecay ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  let g : ℝ → ℝ := fun θ ↦ |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2
  have hg_meas : Measurable g := by fun_prop
  have hae_bound : ∀ᵐ θ ∂ν, g θ ≤ (4 / γ n) ^ 2 :=
    (ae_iff.2 hν_gap_compl).mono fun _ hθ ↦ sin_quotient_sq_le_on_gap (hγ_pos n) K hθ
  have hg_int : Integrable g ν :=
    .of_bound hg_meas.aestronglyMeasurable ((4 / γ n) ^ 2)
      (hae_bound.mono fun _ hθ ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hsq_le : ‖ergodicAvgOp U K (ψ_seq n) - invariantProj U hU (ψ_seq n)‖ ^ 2 ≤
      (1 / (K : ℝ) ^ 2) * (‖φ_n‖ ^ 2 * (4 / γ n) ^ 2) := by
    rw [norm_sq_ergodicAvgOp_sub_invariantProj_eq_integral_sin U hU (ψ_seq n) hK,
      restrict_Ioc_pi_argPullbackMeasure]
    calc
      (1 / (K : ℝ) ^ 2) * ∫ θ : ℝ, g θ ∂ν
          ≤ (1 / (K : ℝ) ^ 2) * ∫ _ : ℝ, (4 / γ n) ^ 2 ∂ν :=
        mul_le_mul_of_nonneg_left (integral_mono_ae hg_int (integrable_const _) hae_bound)
          (by positivity)
      _ = (1 / (K : ℝ) ^ 2) * (‖φ_n‖ ^ 2 * (4 / γ n) ^ 2) := by
        rw [integral_const, smul_eq_mul, argPullbackMeasure_real_univ μ,
          P.diag_real_univ φ_n]
  have hrpow_id : (K : ℝ) ^ (2 - δ) * (1 / (K : ℝ) ^ 2) = (K : ℝ) ^ (-δ) := by
    have hsplit : (K : ℝ) ^ (2 - δ) = (K : ℝ) ^ 2 * (K : ℝ) ^ (-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hK_pos, Real.rpow_two]
    rw [hsplit]; field_simp [hK_pos.ne']
  calc
    (K : ℝ) ^ (2 - δ) * ‖ergodicAvgOp U K (ψ_seq n) - invariantProj U hU (ψ_seq n)‖ ^ 2
        ≤ (K : ℝ) ^ (2 - δ) * ((1 / (K : ℝ) ^ 2) * (‖φ_n‖ ^ 2 * (4 / γ n) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = (‖φ_n‖ ^ 2 * (4 / γ n) ^ 2) * (K : ℝ) ^ (-δ) := by
      rw [← mul_assoc, hrpow_id, mul_comm]

/-- If `1` is an accumulation point of `spectrum ℂ U` and the powers of `reducedUnitary U hU`
converge to `0` in the weak operator topology, then `upperFluctSet U hU δ` is dense in `H` for
every `0 < δ`. -/
theorem dense_upperFluctSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (hacc : AccPt (1 : ℂ) (𝓟 (spectrum ℂ U)))
    (hwot : ∀ ψ φ : H, Tendsto (fun j : ℕ ↦ ⟪((reducedUnitary U hU) ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Dense (upperFluctSet U hU δ) := by
  let δ₁ : ℝ := min δ (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁_half_lt : δ₁ / 2 < 1 := by dsimp only [δ₁]; linarith [min_le_right δ (1 / 2)]
  refine Dense.mono (upperFluctSet_mono U hU (min_le_left δ (1 / 2))) fun ψ ↦ ?_
  by_cases hψ : ψ ∈ upperFluctSet U hU δ₁
  · exact subset_closure hψ
  · rw [mem_upperFluctSet_iff] at hψ
    obtain ⟨M, hM₀, hM_ev⟩ := exists_eventually_le_of_limsup_ereal_ne_top hψ
    obtain ⟨η, -, hη_lim⟩ :=
      exists_norm_le_one_liminf_rpow_mul_ergodicAvgOp_sq_eq_top U hU hwot hacc
        (half_pos hδ₁_pos) hδ₁_half_lt
    have hη_ev : ∀ᶠ K : ℕ in atTop,
        1 ≤ (K : ℝ) ^ (δ₁ / 2) * ‖ergodicAvgOp U K η - invariantProj U hU η‖ ^ 2 := by
      have hlt : ((1 : ℝ) : EReal) < Filter.liminf (fun K : ℕ ↦
          (((K : ℝ) ^ (δ₁ / 2) * ‖ergodicAvgOp U K η - invariantProj U hU η‖ ^ 2 : ℝ) : EReal))
          atTop := hη_lim ▸ EReal.coe_lt_top 1
      exact (Filter.eventually_lt_of_lt_liminf hlt).mono fun _ h ↦ (EReal.coe_lt_coe_iff.1 h).le
    let c : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    let ψ_seq : ℕ → H := fun m ↦ ψ + (c m : ℂ) • η
    have hlim_seq : Tendsto ψ_seq atTop (𝓝 ψ) := by
      have hc0 : Tendsto (fun m : ℕ ↦ (c m : ℂ)) atTop (𝓝 0) := by
        rw [← Complex.ofReal_zero]
        exact (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa only [ψ_seq, zero_smul, add_zero] using tendsto_const_nhds.add (hc0.smul_const η)
    refine mem_closure_of_tendsto hlim_seq (Eventually.of_forall fun m ↦ ?_)
    rw [mem_upperFluctSet_iff]
    have hcm_pos : 0 < c m := by dsimp only [c]; positivity
    have hbase : Tendsto
        (fun K : ℕ ↦ c m * (K : ℝ) ^ (δ₁ / 4) - Real.sqrt M) atTop atTop :=
      (Tendsto.const_mul_atTop hcm_pos
        ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)).atTop_add
        tendsto_const_nhds
    have hsq_top : Tendsto
        (fun K : ℕ ↦ (c m * (K : ℝ) ^ (δ₁ / 4) - Real.sqrt M) ^ 2) atTop atTop := by
      simpa only [sq] using hbase.atTop_mul_atTop₀ hbase
    refine eq_top_iff.2
      ((liminf_ereal_eq_top_of_eventually_ge hsq_top ?_) ▸ Filter.liminf_le_limsup)
    filter_upwards [eventually_ge_atTop 1, hM_ev, hη_ev, hbase.eventually_ge_atTop 0] with
      K hK hKψ hKη hbase_nn
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
    have hrpow_sq (r : ℝ) : ((K : ℝ) ^ r) ^ 2 = (K : ℝ) ^ (2 * r) := by
      rw [sq, ← Real.rpow_add hK_pos, two_mul]
    let u_ψ : H := ergodicAvgOp U K ψ - invariantProj U hU ψ
    let u_η : H := ergodicAvgOp U K η - invariantProj U hU η
    let u_m : H := ergodicAvgOp U K (ψ_seq m) - invariantProj U hU (ψ_seq m)
    have hψ_root : (K : ℝ) ^ (δ₁ / 2) * ‖u_ψ‖ ≤ Real.sqrt M := by
      refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg M)).1 ?_
      rw [mul_pow, hrpow_sq (δ₁ / 2), mul_div_cancel₀ _ two_ne_zero, Real.sq_sqrt hM₀]
      exact hKψ
    have hη_root : (K : ℝ) ^ (δ₁ / 4) ≤ (K : ℝ) ^ (δ₁ / 2) * ‖u_η‖ := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      rw [mul_pow, hrpow_sq (δ₁ / 4), hrpow_sq (δ₁ / 2),
        show (2 : ℝ) * (δ₁ / 4) = δ₁ / 2 by ring, mul_div_cancel₀ _ two_ne_zero]
      calc
        (K : ℝ) ^ (δ₁ / 2) = (K : ℝ) ^ (δ₁ / 2) * 1 := (mul_one _).symm
        _ ≤ (K : ℝ) ^ (δ₁ / 2) * ((K : ℝ) ^ (δ₁ / 2) * ‖u_η‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hKη (by positivity)
        _ = (K : ℝ) ^ δ₁ * ‖u_η‖ ^ 2 := by
          rw [← mul_assoc, ← Real.rpow_add hK_pos, add_halves]
    have htri : c m * ‖u_η‖ - ‖u_ψ‖ ≤ ‖u_m‖ := by
      have hmap : u_m - u_ψ = (c m : ℂ) • u_η := by
        dsimp only [u_m, u_ψ, u_η, ψ_seq]
        rw [map_add, map_smul, map_add, map_smul, smul_sub]; abel
      have hsub := norm_sub_le u_m u_ψ
      rw [hmap, norm_smul, Complex.norm_of_nonneg hcm_pos.le] at hsub
      linarith
    have hroot_le : c m * (K : ℝ) ^ (δ₁ / 4) - Real.sqrt M ≤ (K : ℝ) ^ (δ₁ / 2) * ‖u_m‖ := by
      have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (K : ℝ) ^ (δ₁ / 2))
      have hrew : (K : ℝ) ^ (δ₁ / 2) * (c m * ‖u_η‖ - ‖u_ψ‖) =
          c m * ((K : ℝ) ^ (δ₁ / 2) * ‖u_η‖) - (K : ℝ) ^ (δ₁ / 2) * ‖u_ψ‖ := by ring
      rw [hrew] at hmul
      linarith [mul_le_mul_of_nonneg_left hη_root hcm_pos.le]
    calc
      (c m * (K : ℝ) ^ (δ₁ / 4) - Real.sqrt M) ^ 2 ≤ ((K : ℝ) ^ (δ₁ / 2) * ‖u_m‖) ^ 2 :=
        pow_le_pow_left₀ hbase_nn hroot_le 2
      _ = (K : ℝ) ^ δ₁ * ‖u_m‖ ^ 2 := by
        rw [mul_pow, hrpow_sq (δ₁ / 2), mul_div_cancel₀ _ two_ne_zero]

/-- If `1` is an accumulation point of `spectrum ℂ U` and the powers of `reducedUnitary U hU`
converge to `0` in the weak operator topology, then `ergodicIrregularSet U hU` is dense in `H`. -/
theorem dense_ergodicIrregularSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (hacc : AccPt (1 : ℂ) (𝓟 (spectrum ℂ U)))
    (hwot : ∀ ψ φ : H, Tendsto (fun j : ℕ ↦ ⟪((reducedUnitary U hU) ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0)) :
    Dense (ergodicIrregularSet U hU) := by
  rw [ergodicIrregularSet_eq_iInter U hU]
  exact dense_iInter_of_Gδ
    (fun n ↦ (isGδ_upperFluctSet U hU _).inter (isGδ_lowerFastSet U hU _))
    (fun n ↦ (dense_upperFluctSet U hU hacc hwot (by positivity)).inter_of_Gδ
      (isGδ_upperFluctSet U hU _) (isGδ_lowerFastSet U hU _)
      (dense_lowerFastSet U hU (by positivity)))

/-- **Genericity of Fluctuating Ergodic Convergence Rates**: for any unitary operator `U` on a
complex Hilbert space `H` such that `1` is an accumulation point of `spectrum ℂ U` and the powers
of `reducedUnitary U hU` converge to `0` in the weak operator topology, `ergodicIrregularSet U hU`
is a dense `G_δ` subset of `H`. -/
theorem isGδ_and_dense_ergodicIrregularSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (hacc : AccPt (1 : ℂ) (𝓟 (spectrum ℂ U)))
    (hwot : ∀ ψ φ : H, Tendsto (fun j : ℕ ↦ ⟪((reducedUnitary U hU) ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0)) :
    IsGδ (ergodicIrregularSet U hU) ∧ Dense (ergodicIrregularSet U hU) :=
  ⟨isGδ_ergodicIrregularSet U hU, dense_ergodicIrregularSet U hU hacc hwot⟩

/-- Weak-operator decay of `reducedUnitary U hU` under spectral absolute continuity on
`Circle \ {1}`: if `((U.circleSpectralPVM hU).diag ψ).restrict ({1} : Set Circle)ᶜ ≪
Circle.haarCircle` for every `ψ : H`, then `⟪((reducedUnitary U hU) ^ j) ψ, φ⟫_ℂ → 0` as `j → ∞`
for all `ψ φ : H`. -/
theorem tendsto_wot_reducedUnitary_of_ac_compl_one (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (hac : ∀ ψ : H, ((U.circleSpectralPVM hU).diag ψ).restrict ({1} : Set Circle)ᶜ ≪
      Circle.haarCircle)
    (ψ φ : H) :
    Tendsto (fun j : ℕ ↦ ⟪((reducedUnitary U hU) ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0) := by
  rw [reducedUnitary_def U hU]
  exact U.tendsto_inner_pow_comp_circleSpectralPVM_proj_zero_left hU
    (measurableSet_singleton 1).compl hac ψ φ

end TypicalRates

/-! ### Application to Koopman operators and the bilateral Bernoulli shift -/

/-- **Fluctuating Ergodic Convergence Rates for Koopman Operators**: for a measure-preserving
measurable equivalence `T : X ≃ᵐ X` on a probability space `(X, m)` with purely absolutely
continuous Koopman spectrum on zero-mean `L²` observables (`HasPurelyACKoopmanOnZeroMean T hT`)
such that `1` is an accumulation point of `spectrum ℂ (koopmanUnitary T hT)`, the irregular set
`ergodicIrregularSet (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT)` is a dense `G_δ`
subset of `Lp ℂ 2 m`. -/
theorem isGδ_and_dense_ergodicIrregularSet_koopmanUnitary {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] (T : X ≃ᵐ X) (hT : MeasurePreserving T m m)
    (hac : HasPurelyACKoopmanOnZeroMean T hT)
    (hacc : AccPt (1 : ℂ) (𝓟 (spectrum ℂ (koopmanUnitary T hT)))) :
    IsGδ (ergodicIrregularSet (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT)) ∧
      Dense (ergodicIrregularSet (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT)) :=
  isGδ_and_dense_ergodicIrregularSet (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT) hacc
    (tendsto_wot_reducedUnitary_of_ac_compl_one (koopmanUnitary T hT)
      (koopmanUnitary_mem_unitary T hT)
      (restrict_compl_one_diag_koopmanUnitary_ac_of_hasPurelyACKoopmanOnZeroMean T hT hac))

/-- Unconditional dense `G_δ` fluctuating ergodic convergence rates for the bilateral
`(1 / 2, 1 / 2)` Bernoulli shift on `(ℤ → Bool, bilateralBernoulliMeasure)`. -/
theorem isGδ_and_dense_ergodicIrregularSet_bilateralBernoulliShift :
    IsGδ (ergodicIrregularSet (koopmanUnitary bilateralBernoulliShift
        measurePreserving_bilateralBernoulliShift)
      (koopmanUnitary_mem_unitary bilateralBernoulliShift
        measurePreserving_bilateralBernoulliShift)) ∧
    Dense (ergodicIrregularSet (koopmanUnitary bilateralBernoulliShift
        measurePreserving_bilateralBernoulliShift)
      (koopmanUnitary_mem_unitary bilateralBernoulliShift
        measurePreserving_bilateralBernoulliShift)) :=
  isGδ_and_dense_ergodicIrregularSet_koopmanUnitary bilateralBernoulliShift
    measurePreserving_bilateralBernoulliShift
    hasPurelyACKoopmanOnZeroMean_bilateralBernoulliShift
    accPt_one_spectrum_koopmanUnitary_bilateralBernoulliShift

/-- The fluctuating-rate set of the bilateral `(1 / 2, 1 / 2)` Bernoulli shift is nonempty in
`Lp ℂ 2 bilateralBernoulliMeasure`. -/
theorem ergodicIrregularSet_bilateralBernoulliShift_nonempty :
    (ergodicIrregularSet (koopmanUnitary bilateralBernoulliShift
        measurePreserving_bilateralBernoulliShift)
      (koopmanUnitary_mem_unitary bilateralBernoulliShift
        measurePreserving_bilateralBernoulliShift)).Nonempty :=
  isGδ_and_dense_ergodicIrregularSet_bilateralBernoulliShift.2.nonempty

end Papers.arxiv_2209_05290
