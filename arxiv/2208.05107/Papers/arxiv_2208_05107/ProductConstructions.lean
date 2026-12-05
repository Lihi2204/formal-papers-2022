module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2208_05107.Defs

import PaperLib.Analysis.Fourier.CyclicPlancherel

/-!
# Product Constructions of Abelian Cayley Graphs with Fractional Revival

This module formalizes the product-group criteria over $\mathbb{Z}_2^s \times H$ and
$\mathbb{Z}_{2^s} \times H$ together with the connected spectrally integral counterexamples to the
unguarded product corollaries from Section 2 (`main.tex:466-495, 639-645`) of Xiwang Cao and
Gaojun Luo, *"Fractional revival on abelian Cayley graphs"*, `arXiv:2208.05107v1`, proved under
standard Lean axioms.

## Main declarations

- **Product criteria over $\mathbb{Z}_2^s \times H$ (`(Fin s → ZMod 2) × H`)**:
  `one_le_of_vec_ne_zero`, `exists_vec_ne_zero_of_one_le`,
  `elemTwoPowProd_quantumWalk_two_pi_div_spectralGcd`,
  `elemTwoPowProd_properFR_or_pst_or_periodic`,
  `elemTwoPowProd_exists_hasProperFractionalRevivalAt_iff`,
  `elemTwoPowProd_hasProperFractionalRevivalAt_phase`,
  `elemTwoPowProd_hasProperFractionalRevivalAt_cos_sin`.
- **Product criteria over $\mathbb{Z}_{2^s} \times H$ (`ZMod (2 ^ s) × H`)**:
  `zmodTwoPowProd_quantumWalk_two_pi_div_spectralGcd`,
  `zmodTwoPowProd_properFR_or_pst_or_periodic`,
  `zmodTwoPowProd_exists_hasProperFractionalRevivalAt_iff`,
  `zmodTwoPowProd_hasProperFractionalRevivalAt_phase`,
  `zmodTwoPowProd_hasProperFractionalRevivalAt_cos_sin`.
- **Connected counterexamples to unguarded product corollaries**:
  `counterexample26Set`, `neg_counterexample26Set`, `zero_notMem_counterexample26Set`,
  `connected_addCayley_counterexample26Set`, `cayleyDeg_counterexample26Set`,
  `isIntegral_addCayley_counterexample26Set`, `spectralGcd0_counterexample26Set`,
  `spectralGcd1_counterexample26Set`, `spectralGcd_counterexample26Set`,
  `cayleyDeg_div_spectralGcd_counterexample26Set_ne_quarter_int`,
  `not_hasFractionalRevivalAt_counterexample26Set`,
  `counterexample26VecSet`, `counterexample26_refutes_unguarded_elemTwoPowProd`,
  `counterexample26ZModPowSet`, `counterexample26_refutes_unguarded_zmodTwoPowProd`,
  `counterexample26_refutes_remark2_add_sign`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.05107v1`):
- `\label{thm-1.61}` (`main.tex:472-489`) and Remark 2 (`main.tex:491-495`):
  `elemTwoPowProd_quantumWalk_two_pi_div_spectralGcd`,
  `elemTwoPowProd_properFR_or_pst_or_periodic`,
  `elemTwoPowProd_exists_hasProperFractionalRevivalAt_iff`,
  `elemTwoPowProd_hasProperFractionalRevivalAt_phase`,
  `elemTwoPowProd_hasProperFractionalRevivalAt_cos_sin`.
- `\label{thm-2.81}` (`main.tex:641-645`):
  `zmodTwoPowProd_quantumWalk_two_pi_div_spectralGcd`,
  `zmodTwoPowProd_properFR_or_pst_or_periodic`,
  `zmodTwoPowProd_exists_hasProperFractionalRevivalAt_iff`,
  `zmodTwoPowProd_hasProperFractionalRevivalAt_phase`,
  `zmodTwoPowProd_hasProperFractionalRevivalAt_cos_sin`.

## Mathematical Discrepancies and Repairs

- In `\label{thm-1.61}`, Remark 2(1), and `\label{thm-2.81}` (`main.tex:472-495, 641-645`), the
  condition `|S| / M ∉ (1/4) ℤ` alone does not guarantee fractional revival at `t = 2π / M`:
  exact existence of proper fractional revival at `t = 2π / M` holds if and only if
  `¬ (M ∣ 2 * (d - λ_{χ₁}))`, and the unshifted `(cos(2π d / M), i sin(2π d / M))` form requires
  `M ∣ (d + λ_{χ₁})` (with `((d + λ_{χ₁}) / M) - 2v ∈ ℤ` and `d / M - v ∉ (1/4) ℤ` in the
  phase-shifted case; note `main.tex:488, 492` writes `+ v` instead of `- v`). The connected
  integral Cayley graph `counterexample26Set` on `ZMod 2 × ZMod 9` (`d = 11`, `M₀ = M₁ = M = 3`,
  `11 / 3 ∉ (1/4) ℤ`, transferred to `(Fin 1 → ZMod 2) × ZMod 9` via `counterexample26VecSet`
  and to `ZMod (2 ^ 1) × ZMod 9` via `counterexample26ZModPowSet`) satisfies all hypotheses of
  the unguarded statements while `quantumWalk (2π / 3) (0, 0) (1, 0) = 0`; with `v = 2 / 3` and
  `(α₀, β₀) = (1, 0)`, it also satisfies the repaired compatibility condition
  `(d + λ_{χ₁}) / M - 2 * v ∈ ℤ` and `d / M + v = 13 / 3 ∉ (1/4) ℤ` while failing proper FR
  (`counterexample26_refutes_remark2_add_sign`).
-/

public section

open scoped Matrix Polynomial Pointwise

namespace Papers.arxiv_2208_05107

/-! ### 1. Order-Two Spectral-GCD Criteria on Product Groups -/

section OrderTwoSpectralGcdCriteria

private lemma quantumWalk_apply_of_exp_eq_on_charFinset {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Set G} [DecidableRel (SimpleGraph.addCayley S).Adj]
    {a : G} (ha : addOrderOf a = 2) {t : ℝ} {z₀ z₁ : ℂ}
    (h0 : ∀ χ ∈ charFinset0 a,
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = z₀)
    (h1 : ∀ χ ∈ charFinset1 a,
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = z₁)
    (u : G) :
    (SimpleGraph.addCayley S).quantumWalk t u u = (z₀ + z₁) / 2 ∧
      (SimpleGraph.addCayley S).quantumWalk t u (u + a) = (z₀ - z₁) / 2 := by
  classical
  obtain ⟨-, ha_two⟩ := addOrderOf_eq_two_iff.mp ha
  obtain ⟨hc0, hc1, ⟨m, hm⟩, -⟩ := card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
  have hm_ne : (m : ℂ) ≠ 0 := by
    have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast (by omega : m ≠ 0)
  have hm_div : Fintype.card G / 2 = m := by omega
  have hunion := charFinset0_union_charFinset1_of_two_nsmul ha_two
  have hdisj := disjoint_charFinset0_charFinset1 a
  constructor
  · rw [SimpleGraph.addCayley_quantumWalk_apply, sub_self]
    simp_rw [AddChar.map_zero_eq_one, mul_one]
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun χ hχ ↦ h0 χ hχ,
      Finset.sum_congr rfl fun χ hχ ↦ h1 χ hχ,
      Finset.sum_const, Finset.sum_const, hc0, hc1, hm_div, hm]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hm_ne]
  · rw [SimpleGraph.addCayley_quantumWalk_apply', add_sub_cancel_left, ← hunion,
      Finset.sum_union hdisj]
    have hs0 : ∑ χ ∈ charFinset0 a,
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) * χ a =
        (m : ℂ) * z₀ := by
      rw [Finset.sum_congr rfl fun χ hχ ↦ by
        rw [h0 χ hχ, (mem_charFinset0_iff a χ).mp hχ, mul_one]]
      simp [hc0, hm_div]
    have hs1 : ∑ χ ∈ charFinset1 a,
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) * χ a =
        -((m : ℂ) * z₁) := by
      rw [Finset.sum_congr rfl fun χ hχ ↦ by
        rw [h1 χ hχ, (mem_charFinset1_iff a χ).mp hχ, mul_neg, mul_one]]
      simp [hc1, hm_div]
    rw [hs0, hs1, hm]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hm_ne]
    ring

private lemma norm_sq_half_add_add_norm_sq_half_sub {z₀ z₁ : ℂ}
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1) :
    ‖(z₀ + z₁) / 2‖ ^ 2 + ‖(z₀ - z₁) / 2‖ ^ 2 = 1 := by
  have hsq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h0 : z₀.re ^ 2 + z₀.im ^ 2 = 1 := by rw [← hsq, hz₀, one_pow]
  have h1 : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by rw [← hsq, hz₁, one_pow]
  rw [hsq, hsq]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  linear_combination (h0 + h1) / 2

private lemma exp_two_pi_div_eq_of_dvd_sub {M : ℕ} (hM : 0 < M) {b c : ℤ}
    (hdvd : (M : ℤ) ∣ b - c) :
    Complex.exp (Complex.I * ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * (c : ℂ)) =
      Complex.exp (Complex.I * (2 * Real.pi * (b : ℂ) / (M : ℂ))) := by
  obtain ⟨k, hk⟩ := hdvd
  have hc : (c : ℂ) = (b : ℂ) - (M : ℂ) * (k : ℂ) := by
    have hcz : c = b - (M : ℤ) * k := by omega
    exact_mod_cast hcz
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have harg : Complex.I * ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * (c : ℂ) =
      Complex.I * (2 * Real.pi * (b : ℂ) / (M : ℂ)) +
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hc]
    push_cast
    field_simp [hM_ne]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma quantumWalk_two_pi_div_spectralGcd_of_addOrderOf_eq_two {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {a : G} (ha : addOrderOf a = 2)
    (hM : 0 < spectralGcd S a) {χ₁ : AddChar G ℂ} (hχ₁ : χ₁ ∈ charFinset1 a) (u : G) :
    let M := spectralGcd S a
    let z₀ := Complex.exp (Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) / (M : ℂ)))
    let z₁ := Complex.exp (Complex.I * (2 * Real.pi * (intCayleyEig S χ₁ : ℂ) / (M : ℂ)))
    (SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) u u = (z₀ + z₁) / 2 ∧
      (SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) u (u + a) = (z₀ - z₁) / 2 ∧
      ‖(SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) u u‖ ^ 2 +
        ‖(SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) u (u + a)‖ ^ 2 = 1 := by
  set M := spectralGcd S a
  set z₀ := Complex.exp (Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) / (M : ℂ)))
  set z₁ := Complex.exp (Complex.I * (2 * Real.pi * (intCayleyEig S χ₁ : ℂ) / (M : ℂ)))
  have h0 : ∀ χ ∈ charFinset0 a,
      Complex.exp (Complex.I * ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) *
        (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = z₀ := by
    intro χ hχ
    rw [← coe_intCayleyEig hInt χ, Complex.ofReal_intCast]
    exact exp_two_pi_div_eq_of_dvd_sub hM (spectralGcd_dvd_deg_sub_eig hχ)
  have h1 : ∀ χ ∈ charFinset1 a,
      Complex.exp (Complex.I * ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) *
        (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = z₁ := by
    intro χ hχ
    rw [← coe_intCayleyEig hInt χ, Complex.ofReal_intCast]
    exact exp_two_pi_div_eq_of_dvd_sub hM (spectralGcd_dvd_eig_sub_eig hχ₁ hχ)
  obtain ⟨huu, hua⟩ := quantumWalk_apply_of_exp_eq_on_charFinset ha h0 h1 u
  have hz₀_norm : ‖z₀‖ = 1 := by
    dsimp only [z₀]
    have hexp : Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) / (M : ℂ)) =
        ((2 * Real.pi * (cayleyDeg S : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hz₁_norm : ‖z₁‖ = 1 := by
    dsimp only [z₁]
    have hexp : Complex.I * (2 * Real.pi * (intCayleyEig S χ₁ : ℂ) / (M : ℂ)) =
        ((2 * Real.pi * (intCayleyEig S χ₁ : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  refine ⟨huu, hua, ?_⟩
  rw [huu, hua]
  exact norm_sq_half_add_add_norm_sq_half_sub hz₀_norm hz₁_norm

private lemma properFR_or_pst_or_periodic_of_addOrderOf_eq_two {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {a : G} (ha : addOrderOf a = 2)
    (hM : 0 < spectralGcd S a) (u : G) :
    let t := 2 * Real.pi / (spectralGcd S a : ℝ)
    (∃ α β : ℂ, HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β u (u + a) t) ∨
      (SimpleGraph.addCayley S).HasPerfectStateTransferAt u (u + a) t ∨
      (SimpleGraph.addCayley S).IsPeriodicAt u t := by
  obtain ⟨ha_ne, -⟩ := addOrderOf_eq_two_iff.mp ha
  obtain ⟨-, -, -, ⟨χ₁, hχ₁⟩⟩ := card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
  obtain ⟨-, -, hnorm⟩ := quantumWalk_two_pi_div_spectralGcd_of_addOrderOf_eq_two hInt ha hM hχ₁ u
  set t := 2 * Real.pi / (spectralGcd S a : ℝ)
  have ht_pos : 0 < t := div_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hM)
  have hne : u ≠ u + a := fun h ↦ ha_ne (left_eq_add.mp h)
  set α := (SimpleGraph.addCayley S).quantumWalk t u u
  set β := (SimpleGraph.addCayley S).quantumWalk t u (u + a)
  by_cases hα : α = 0
  · right; left
    rw [SimpleGraph.hasPerfectStateTransferAt_iff_norm_eq_one]
    have hβ_sq : ‖β‖ ^ 2 = 1 := by simpa [α, β, hα] using hnorm
    refine ⟨hne, ht_pos, ?_⟩
    nlinarith [norm_nonneg β]
  · by_cases hβ : β = 0
    · right; right
      rw [SimpleGraph.isPeriodicAt_iff_norm_eq_one]
      have hα_sq : ‖α‖ ^ 2 = 1 := by simpa [α, β, hβ] using hnorm
      refine ⟨ht_pos, ?_⟩
      nlinarith [norm_nonneg α]
    · left
      refine ⟨α, β, ?_⟩
      rw [hasProperFractionalRevivalAt_iff_entries]
      exact ⟨hne, hα, hβ, hnorm, rfl, rfl⟩

private lemma exists_hasProperFractionalRevivalAt_two_pi_div_spectralGcd_iff_of_addOrderOf_eq_two
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {a : G} (ha : addOrderOf a = 2)
    (hM : 0 < spectralGcd S a) {χ₁ : AddChar G ℂ} (hχ₁ : χ₁ ∈ charFinset1 a) (u : G) :
    (∃ α β : ℂ, HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β u (u + a)
        (2 * Real.pi / (spectralGcd S a : ℝ))) ↔
      ¬ ((spectralGcd S a : ℤ) ∣ 2 * ((cayleyDeg S : ℤ) - intCayleyEig S χ₁)) := by
  set M := spectralGcd S a
  obtain ⟨ha_ne, -⟩ := addOrderOf_eq_two_iff.mp ha
  obtain ⟨huu, hua, hnorm⟩ :=
    quantumWalk_two_pi_div_spectralGcd_of_addOrderOf_eq_two hInt ha hM hχ₁ u
  set z₀ := Complex.exp (Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) / (M : ℂ)))
  set z₁ := Complex.exp (Complex.I * (2 * Real.pi * (intCayleyEig S χ₁ : ℂ) / (M : ℂ)))
  have hne_u : u ≠ u + a := fun h ↦ ha_ne (left_eq_add.mp h)
  have hexists_iff :
      (∃ α β : ℂ, HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β u (u + a)
        (2 * Real.pi / (M : ℝ))) ↔
        (z₀ + z₁) / 2 ≠ 0 ∧ (z₀ - z₁) / 2 ≠ 0 := by
    constructor
    · rintro ⟨α, β, hfr⟩
      rw [hasProperFractionalRevivalAt_iff_entries] at hfr
      obtain ⟨-, hα, hβ, -, hwalk_u, hwalk_ua⟩ := hfr
      dsimp only [M] at hwalk_u hwalk_ua
      rw [← huu, ← hua, hwalk_u, hwalk_ua]
      exact ⟨hα, hβ⟩
    · rintro ⟨hα, hβ⟩
      refine ⟨(z₀ + z₁) / 2, (z₀ - z₁) / 2, ?_⟩
      rw [hasProperFractionalRevivalAt_iff_entries]
      dsimp only [M]
      exact ⟨hne_u, hα, hβ, by rw [← huu, ← hua]; exact hnorm, huu, hua⟩
  rw [hexists_iff]
  set θ : ℝ := Real.pi * ((cayleyDeg S : ℝ) - (intCayleyEig S χ₁ : ℝ)) / (M : ℝ)
  set ψ : ℝ := Real.pi * ((cayleyDeg S : ℝ) + (intCayleyEig S χ₁ : ℝ)) / (M : ℝ)
  have hz₀_eq : z₀ = Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp only [z₀]; rw [← Complex.exp_add]; congr 1; simp only [θ, ψ]; push_cast; ring
  have hz₁_eq : z₁ =
      Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    dsimp only [z₁]; rw [← Complex.exp_add]; congr 1; simp only [θ, ψ]; push_cast; ring
  have hexp_pos : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-(θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  have hadd_eq : (z₀ + z₁) / 2 = Complex.exp ((ψ : ℂ) * Complex.I) * (Real.cos θ : ℂ) := by
    rw [hz₀_eq, hz₁_eq, hexp_pos, hexp_neg]; ring
  have hsub_eq : (z₀ - z₁) / 2 =
      Complex.exp ((ψ : ℂ) * Complex.I) * (Complex.I * (Real.sin θ : ℂ)) := by
    rw [hz₀_eq, hz₁_eq, hexp_pos, hexp_neg]; ring
  have hexp_ne : Complex.exp ((ψ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcos_sin_iff :
      ((z₀ + z₁) / 2 ≠ 0 ∧ (z₀ - z₁) / 2 ≠ 0) ↔ Real.sin (2 * θ) ≠ 0 := by
    rw [hadd_eq, hsub_eq]
    simp only [ne_eq, mul_eq_zero, hexp_ne, Complex.I_ne_zero, Complex.ofReal_eq_zero, false_or,
      Real.sin_two_mul, OfNat.ofNat_ne_zero]
    tauto
  rw [hcos_sin_iff, not_iff_not, Real.sin_eq_zero_iff]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hreal : (2 * ((cayleyDeg S : ℤ) - intCayleyEig S χ₁) : ℝ) = ((M : ℤ) * k : ℝ) := by
      have hk' : (k : ℝ) * Real.pi * (M : ℝ) =
          2 * (Real.pi * ((cayleyDeg S : ℝ) - (intCayleyEig S χ₁ : ℝ))) := by
        rw [hk]; simp only [θ]; field_simp [hM_ne]
      have hpi : (k : ℝ) * (M : ℝ) = 2 * ((cayleyDeg S : ℝ) - (intCayleyEig S χ₁ : ℝ)) :=
        mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hk')
      push_cast; linarith
    exact_mod_cast hreal
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hreal : 2 * ((cayleyDeg S : ℝ) - (intCayleyEig S χ₁ : ℝ)) = (M : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    simp only [θ]; rw [mul_div_assoc', eq_div_iff hM_ne]; linear_combination -Real.pi * hreal

private lemma hasProperFractionalRevivalAt_phase_of_addOrderOf_eq_two {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {a : G} (ha : addOrderOf a = 2)
    (hM : 0 < spectralGcd S a) {χ₁ : AddChar G ℂ} (hχ₁ : χ₁ ∈ charFinset1 a)
    {v : ℚ} {α₀ : ℝ} {β₀ : ℂ} (hβ₀_re : β₀.re = 0)
    (hexp : Complex.exp (Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) / (spectralGcd S a : ℂ))) =
      Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ))) * ((α₀ : ℂ) + β₀))
    (hshift : ∃ m : ℤ,
      ((cayleyDeg S : ℚ) + (intCayleyEig S χ₁ : ℚ)) / (spectralGcd S a : ℚ) - 2 * v = m)
    (hquarter : ∀ k : ℤ, (cayleyDeg S : ℚ) / (spectralGcd S a : ℚ) - v ≠ (k : ℚ) / 4)
    (u : G) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S)
      (Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ))) * (α₀ : ℂ))
      (Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ))) * β₀)
      u (u + a) (2 * Real.pi / (spectralGcd S a : ℝ)) := by
  set M := spectralGcd S a
  obtain ⟨ha_ne, -⟩ := addOrderOf_eq_two_iff.mp ha
  obtain ⟨huu, hua, hnorm⟩ :=
    quantumWalk_two_pi_div_spectralGcd_of_addOrderOf_eq_two hInt ha hM hχ₁ u
  set φ : ℝ := 2 * Real.pi * ((cayleyDeg S : ℝ) / (M : ℝ) - (v : ℝ))
  set w : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ)))
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hsum_ab : (α₀ : ℂ) + β₀ = Complex.exp ((φ : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ hw_ne
    dsimp only [w] at hexp ⊢
    rw [← hexp, ← Complex.exp_add]; congr 1; simp only [φ]; push_cast; ring
  have hβ₀_eq : β₀ = (β₀.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hβ₀_re]
  have hab_re_im : α₀ = Real.cos φ ∧ β₀.im = Real.sin φ := by
    have heq : (α₀ : ℂ) + (β₀.im : ℂ) * Complex.I =
        (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
      rw [← hβ₀_eq, hsum_ab, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add] at hre him
    exact ⟨hre, him⟩
  have hdiff_ab : (α₀ : ℂ) - β₀ = Complex.exp (-(φ : ℂ) * Complex.I) := by
    rw [hβ₀_eq, hab_re_im.1, hab_re_im.2, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  obtain ⟨m, hm⟩ := hshift
  have hM_qne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hM_cne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hz₁_eq : Complex.exp (Complex.I * (2 * Real.pi * (intCayleyEig S χ₁ : ℂ) / (M : ℂ))) =
      w * ((α₀ : ℂ) - β₀) := by
    dsimp only [w]
    rw [hdiff_ab, ← Complex.exp_add]
    have hm_q : (cayleyDeg S : ℚ) + (intCayleyEig S χ₁ : ℚ) - 2 * (M : ℚ) * v =
        (M : ℚ) * (m : ℚ) := by
      have h1 := congrArg (· * (M : ℚ)) hm
      field_simp [hM_qne] at h1
      linarith
    have heig_c : (intCayleyEig S χ₁ : ℂ) =
        (M : ℂ) * (m : ℂ) + 2 * (M : ℂ) * (v : ℂ) - (cayleyDeg S : ℂ) := by
      have hm_c : (cayleyDeg S : ℂ) + (intCayleyEig S χ₁ : ℂ) - 2 * (M : ℂ) * (v : ℂ) =
          (M : ℂ) * (m : ℂ) := by exact_mod_cast hm_q
      linear_combination hm_c
    have harg : Complex.I * (2 * Real.pi * (intCayleyEig S χ₁ : ℂ) / (M : ℂ)) =
        (Complex.I * (2 * Real.pi * (v : ℂ)) + -(φ : ℂ) * Complex.I) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [heig_c]
      simp only [φ]
      push_cast
      field_simp [hM_cne]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have huu_eq : (SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) u u =
      w * (α₀ : ℂ) := by
    dsimp only [M, w] at huu hexp hz₁_eq ⊢
    rw [huu, hexp, hz₁_eq]
    ring
  have hua_eq : (SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) u (u + a) =
      w * β₀ := by
    dsimp only [M, w] at hua hexp hz₁_eq ⊢
    rw [hua, hexp, hz₁_eq]
    ring
  have hsin2 : Real.sin (2 * φ) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    apply hquarter k
    have hM_rne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have h4r : 4 * ((cayleyDeg S : ℝ) - (M : ℝ) * (v : ℝ)) = (M : ℝ) * (k : ℝ) := by
      have hk' : (k : ℝ) * Real.pi =
          4 * ((cayleyDeg S : ℝ) / (M : ℝ) - (v : ℝ)) * Real.pi := by
        simp only [φ] at hk
        linear_combination hk
      have hpi : (k : ℝ) = 4 * ((cayleyDeg S : ℝ) / (M : ℝ) - (v : ℝ)) :=
        mul_right_cancel₀ Real.pi_ne_zero hk'
      have hmul := congrArg (· * (M : ℝ)) hpi
      field_simp [hM_rne] at hmul
      linarith
    have h4q : 4 * ((cayleyDeg S : ℚ) - (M : ℚ) * v) = (M : ℚ) * (k : ℚ) := by
      exact_mod_cast h4r
    field_simp [hM_qne]
    linarith
  have hcos_ne : α₀ ≠ 0 := by
    rw [hab_re_im.1]
    intro hc
    apply hsin2
    rw [Real.sin_two_mul, hc, mul_zero]
  have hsin_ne : β₀ ≠ 0 := by
    rw [hβ₀_eq]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
    rw [hab_re_im.2]
    intro hs
    apply hsin2
    rw [Real.sin_two_mul, hs, mul_zero, zero_mul]
  rw [hasProperFractionalRevivalAt_iff_entries]
  refine ⟨fun h ↦ ha_ne (left_eq_add.mp h),
    mul_ne_zero hw_ne (Complex.ofReal_ne_zero.mpr hcos_ne),
    mul_ne_zero hw_ne hsin_ne, ?_, huu_eq, hua_eq⟩
  dsimp only [M] at huu_eq hua_eq
  rw [← huu_eq, ← hua_eq]
  exact hnorm

private lemma hasProperFractionalRevivalAt_cos_sin_of_addOrderOf_eq_two {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) {a : G} (ha : addOrderOf a = 2)
    (hM : 0 < spectralGcd S a) {χ₁ : AddChar G ℂ} (hχ₁ : χ₁ ∈ charFinset1 a)
    (hdvd_sum : (spectralGcd S a : ℤ) ∣ ((cayleyDeg S : ℤ) + intCayleyEig S χ₁))
    (hquarter : ∀ k : ℤ, (cayleyDeg S : ℚ) / (spectralGcd S a : ℚ) ≠ (k : ℚ) / 4)
    (u : G) :
    let M := spectralGcd S a
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S)
      (Complex.cos (2 * Real.pi * (cayleyDeg S : ℝ) / (M : ℝ)))
      (Complex.I * Complex.sin (2 * Real.pi * (cayleyDeg S : ℝ) / (M : ℝ)))
      u (u + a) (2 * Real.pi / (M : ℝ)) := by
  set M := spectralGcd S a
  set φ : ℝ := 2 * Real.pi * (cayleyDeg S : ℝ) / (M : ℝ)
  obtain ⟨m, hm⟩ := hdvd_sum
  have hM_qne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hshift : ∃ m : ℤ,
      ((cayleyDeg S : ℚ) + (intCayleyEig S χ₁ : ℚ)) / (M : ℚ) - 2 * (0 : ℚ) = m := by
    refine ⟨m, ?_⟩
    have hmq : ((cayleyDeg S : ℚ) + (intCayleyEig S χ₁ : ℚ)) = (M : ℚ) * (m : ℚ) := by
      exact_mod_cast hm
    rw [hmq, mul_zero, sub_zero, mul_div_cancel_left₀ _ hM_qne]
  have hexp : Complex.exp (Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) / (M : ℂ))) =
      Complex.exp (Complex.I * (2 * Real.pi * ((0 : ℚ) : ℂ))) *
        ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) := by
    simp only [Rat.cast_zero, mul_zero, Complex.exp_zero, one_mul]
    have harg : Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) / (M : ℂ)) =
        (φ : ℂ) * Complex.I := by simp only [φ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hre : (Complex.I * (Real.sin φ : ℂ)).re = 0 := by simp
  have hq0 : ∀ k : ℤ, (cayleyDeg S : ℚ) / (M : ℚ) - (0 : ℚ) ≠ (k : ℚ) / 4 := by
    simpa only [sub_zero] using hquarter
  have hmain := hasProperFractionalRevivalAt_phase_of_addOrderOf_eq_two
    hInt ha hM hχ₁ hre hexp hshift hq0 u
  have hcos : (Real.cos φ : ℂ) =
      Complex.cos (2 * (Real.pi : ℂ) * ((cayleyDeg S : ℝ) : ℂ) / ((M : ℝ) : ℂ)) := by
    rw [Complex.ofReal_cos]
    congr 1
    simp only [φ]
    push_cast
    ring
  have hsin : (Real.sin φ : ℂ) =
      Complex.sin (2 * (Real.pi : ℂ) * ((cayleyDeg S : ℝ) : ℂ) / ((M : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sin]
    congr 1
    simp only [φ]
    push_cast
    ring
  simpa only [Rat.cast_zero, mul_zero, Complex.exp_zero, one_mul, hcos, hsin] using hmain

private lemma addOrderOf_elemTwoPowProd {s : ℕ} {H : Type*} [AddCommGroup H]
    {a : Fin s → ZMod 2} (ha : a ≠ 0) :
    addOrderOf (a, (0 : H)) = 2 := by
  rw [addOrderOf_eq_two_iff]
  refine ⟨fun h ↦ ha (congrArg Prod.fst h), ?_⟩
  apply Prod.ext
  · ext i
    exact (by decide : ∀ x : ZMod 2, 2 • x = 0) (a i)
  · simp

private lemma addOrderOf_zmodTwoPowProd {s : ℕ} (hs : 1 ≤ s) {H : Type*} [AddCommGroup H] :
    addOrderOf (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), (0 : H)) = 2 := by
  rw [addOrderOf_eq_two_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)) = 0 := congrArg Prod.fst h
    have hdvd : 2 ^ s ∣ 2 ^ (s - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hle : 2 ^ s ≤ 2 ^ (s - 1) := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd
    have hlt : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · apply Prod.ext
    · have hpow : 2 * 2 ^ (s - 1) = 2 ^ s := by
        cases s with
        | zero => omega
        | succ k => simp [pow_succ']
      simp only [Prod.smul_fst, Prod.fst_zero, nsmul_eq_mul, Nat.cast_ofNat]
      norm_cast
      rw [hpow, ZMod.natCast_self]
    · simp

/-- Any nonzero vector `a : Fin s → ZMod 2` forces `1 ≤ s`. -/
theorem one_le_of_vec_ne_zero {s : ℕ} {a : Fin s → ZMod 2} (ha : a ≠ 0) : 1 ≤ s :=
  Nat.pos_of_ne_zero fun hs ↦ ha (by subst hs; exact Subsingleton.elim a 0)

/-- Conversely, `1 ≤ s` guarantees a nonzero vector in `Fin s → ZMod 2`. -/
theorem exists_vec_ne_zero_of_one_le {s : ℕ} (hs : 1 ≤ s) : ∃ a : Fin s → ZMod 2, a ≠ 0 :=
  ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h ⟨0, hs⟩)⟩

/-- Exact diagonal and partner transition amplitudes and unit-norm identity on
`G = (Fin s → ZMod 2) × H` at time `t = 2π / M`, where `M = spectralGcd S (a, 0)`. -/
theorem elemTwoPowProd_quantumWalk_two_pi_div_spectralGcd {s : ℕ}
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {S : Set ((Fin s → ZMod 2) × H)} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    {a : Fin s → ZMod 2} (ha : a ≠ 0) (hM : 0 < spectralGcd S (a, 0))
    {χ₁ : AddChar ((Fin s → ZMod 2) × H) ℂ} (hχ₁ : χ₁ ∈ charFinset1 (a, 0))
    (x : Fin s → ZMod 2) (y : H) :
    let M := spectralGcd S (a, 0)
    let z₀ := Complex.exp (Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) / (M : ℂ)))
    let z₁ := Complex.exp (Complex.I * (2 * Real.pi * (intCayleyEig S χ₁ : ℂ) / (M : ℂ)))
    (SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) (x, y) (x, y) =
        (z₀ + z₁) / 2 ∧
      (SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) (x, y) (x + a, y) =
        (z₀ - z₁) / 2 ∧
      ‖(SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) (x, y) (x, y)‖ ^ 2 +
        ‖(SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) (x, y) (x + a, y)‖ ^ 2 =
          1 := by
  have hadd : ((x, y) + (a, (0 : H))) = (x + a, y) := by simp
  simpa only [hadd] using
    quantumWalk_two_pi_div_spectralGcd_of_addOrderOf_eq_two hInt
      (addOrderOf_elemTwoPowProd ha) hM hχ₁ (x, y)

/-- At `t = 2π / M` (`M = spectralGcd S (a, 0) > 0`), any integral Cayley graph on
`(Fin s → ZMod 2) × H` exhibits proper fractional revival, perfect state transfer, or periodicity
between `(x, y)` and `(x + a, y)`. -/
theorem elemTwoPowProd_properFR_or_pst_or_periodic {s : ℕ}
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {S : Set ((Fin s → ZMod 2) × H)} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    {a : Fin s → ZMod 2} (ha : a ≠ 0) (hM : 0 < spectralGcd S (a, 0))
    (x : Fin s → ZMod 2) (y : H) :
    let t := 2 * Real.pi / (spectralGcd S (a, 0) : ℝ)
    (∃ α β : ℂ, HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β (x, y) (x + a, y) t) ∨
      (SimpleGraph.addCayley S).HasPerfectStateTransferAt (x, y) (x + a, y) t ∨
      (SimpleGraph.addCayley S).IsPeriodicAt (x, y) t := by
  have hadd : ((x, y) + (a, (0 : H))) = (x + a, y) := by simp
  simpa only [hadd] using
    properFR_or_pst_or_periodic_of_addOrderOf_eq_two hInt
      (addOrderOf_elemTwoPowProd ha) hM (x, y)

/-- Necessary and sufficient condition for proper fractional revival on `(Fin s → ZMod 2) × H`
between `(x, y)` and `(x + a, y)` at `t = 2π / M`: `M` does not divide `2 * (d - λ_{χ₁})`. -/
theorem elemTwoPowProd_exists_hasProperFractionalRevivalAt_iff {s : ℕ}
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {S : Set ((Fin s → ZMod 2) × H)} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    {a : Fin s → ZMod 2} (ha : a ≠ 0) (hM : 0 < spectralGcd S (a, 0))
    {χ₁ : AddChar ((Fin s → ZMod 2) × H) ℂ} (hχ₁ : χ₁ ∈ charFinset1 (a, 0))
    (x : Fin s → ZMod 2) (y : H) :
    (∃ α β : ℂ, HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β (x, y) (x + a, y)
        (2 * Real.pi / (spectralGcd S (a, 0) : ℝ))) ↔
      ¬ ((spectralGcd S (a, 0) : ℤ) ∣ 2 * ((cayleyDeg S : ℤ) - intCayleyEig S χ₁)) := by
  have hadd : ((x, y) + (a, (0 : H))) = (x + a, y) := by simp
  simpa only [hadd] using
    exists_hasProperFractionalRevivalAt_two_pi_div_spectralGcd_iff_of_addOrderOf_eq_two
      hInt (addOrderOf_elemTwoPowProd ha) hM hχ₁ (x, y)

/-- Phase-shifted proper fractional revival on `(Fin s → ZMod 2) × H` at `t = 2π / M` when
`e^{i 2π d / M} = e^{i 2π v} (α₀ + β₀)` (`α₀` real, `β₀` purely imaginary),
`((d + λ_{χ₁}) / M) - 2v ∈ ℤ`, and `d / M - v ∉ (1/4) ℤ`. -/
theorem elemTwoPowProd_hasProperFractionalRevivalAt_phase {s : ℕ}
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {S : Set ((Fin s → ZMod 2) × H)} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    {a : Fin s → ZMod 2} (ha : a ≠ 0) (hM : 0 < spectralGcd S (a, 0))
    {χ₁ : AddChar ((Fin s → ZMod 2) × H) ℂ} (hχ₁ : χ₁ ∈ charFinset1 (a, 0))
    {v : ℚ} {α₀ : ℝ} {β₀ : ℂ} (hβ₀_re : β₀.re = 0)
    (hexp :
      Complex.exp (Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) / (spectralGcd S (a, 0) : ℂ))) =
        Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ))) * ((α₀ : ℂ) + β₀))
    (hshift : ∃ m : ℤ,
      ((cayleyDeg S : ℚ) + (intCayleyEig S χ₁ : ℚ)) / (spectralGcd S (a, 0) : ℚ) - 2 * v = m)
    (hquarter : ∀ k : ℤ, (cayleyDeg S : ℚ) / (spectralGcd S (a, 0) : ℚ) - v ≠ (k : ℚ) / 4)
    (x : Fin s → ZMod 2) (y : H) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S)
      (Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ))) * (α₀ : ℂ))
      (Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ))) * β₀)
      (x, y) (x + a, y) (2 * Real.pi / (spectralGcd S (a, 0) : ℝ)) := by
  have hadd : ((x, y) + (a, (0 : H))) = (x + a, y) := by simp
  simpa only [hadd] using
    hasProperFractionalRevivalAt_phase_of_addOrderOf_eq_two
      hInt (addOrderOf_elemTwoPowProd ha) hM hχ₁ hβ₀_re hexp hshift hquarter (x, y)

/-- Unshifted `(cos(2π d / M), i sin(2π d / M))` proper fractional revival on
`(Fin s → ZMod 2) × H` at `t = 2π / M` under `M ∣ (d + λ_{χ₁})` and `d / M ∉ (1/4) ℤ`. -/
theorem elemTwoPowProd_hasProperFractionalRevivalAt_cos_sin {s : ℕ}
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {S : Set ((Fin s → ZMod 2) × H)} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    {a : Fin s → ZMod 2} (ha : a ≠ 0) (hM : 0 < spectralGcd S (a, 0))
    {χ₁ : AddChar ((Fin s → ZMod 2) × H) ℂ} (hχ₁ : χ₁ ∈ charFinset1 (a, 0))
    (hdvd_sum : (spectralGcd S (a, 0) : ℤ) ∣ ((cayleyDeg S : ℤ) + intCayleyEig S χ₁))
    (hquarter : ∀ k : ℤ, (cayleyDeg S : ℚ) / (spectralGcd S (a, 0) : ℚ) ≠ (k : ℚ) / 4)
    (x : Fin s → ZMod 2) (y : H) :
    let M := spectralGcd S (a, 0)
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S)
      (Complex.cos (2 * Real.pi * (cayleyDeg S : ℝ) / (M : ℝ)))
      (Complex.I * Complex.sin (2 * Real.pi * (cayleyDeg S : ℝ) / (M : ℝ)))
      (x, y) (x + a, y) (2 * Real.pi / (M : ℝ)) := by
  have hadd : ((x, y) + (a, (0 : H))) = (x + a, y) := by simp
  simpa only [hadd] using
    hasProperFractionalRevivalAt_cos_sin_of_addOrderOf_eq_two
      hInt (addOrderOf_elemTwoPowProd ha) hM hχ₁ hdvd_sum hquarter (x, y)

/-- Exact diagonal and partner transition amplitudes and unit-norm identity on
`G = ZMod (2 ^ s) × H` at time `t = 2π / M`, where `M = spectralGcd S (2 ^ (s - 1), 0)`. -/
theorem zmodTwoPowProd_quantumWalk_two_pi_div_spectralGcd {s : ℕ} (hs : 1 ≤ s)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {S : Set (ZMod (2 ^ s) × H)} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    (hM : 0 < spectralGcd S (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0))
    {χ₁ : AddChar (ZMod (2 ^ s) × H) ℂ}
    (hχ₁ : χ₁ ∈ charFinset1 (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0))
    (x : ZMod (2 ^ s)) (y : H) :
    let a : ZMod (2 ^ s) := (2 ^ (s - 1) : ℕ)
    let M := spectralGcd S (a, 0)
    let z₀ := Complex.exp (Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) / (M : ℂ)))
    let z₁ := Complex.exp (Complex.I * (2 * Real.pi * (intCayleyEig S χ₁ : ℂ) / (M : ℂ)))
    (SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) (x, y) (x, y) =
        (z₀ + z₁) / 2 ∧
      (SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) (x, y) (x + a, y) =
        (z₀ - z₁) / 2 ∧
      ‖(SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) (x, y) (x, y)‖ ^ 2 +
        ‖(SimpleGraph.addCayley S).quantumWalk (2 * Real.pi / (M : ℝ)) (x, y) (x + a, y)‖ ^ 2 =
          1 := by
  have hadd : ((x, y) + (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), (0 : H))) =
      (x + ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), y) := by simp
  simpa only [hadd] using
    quantumWalk_two_pi_div_spectralGcd_of_addOrderOf_eq_two hInt
      (addOrderOf_zmodTwoPowProd hs) hM hχ₁ (x, y)

/-- At `t = 2π / M` (`M = spectralGcd S (2 ^ (s - 1), 0) > 0`), any integral Cayley graph on
`ZMod (2 ^ s) × H` exhibits proper fractional revival, perfect state transfer, or
periodicity between `(x, y)` and `(x + 2 ^ (s - 1), y)`. -/
theorem zmodTwoPowProd_properFR_or_pst_or_periodic {s : ℕ} (hs : 1 ≤ s)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {S : Set (ZMod (2 ^ s) × H)} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    (hM : 0 < spectralGcd S (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0))
    (x : ZMod (2 ^ s)) (y : H) :
    let a : ZMod (2 ^ s) := (2 ^ (s - 1) : ℕ)
    let t := 2 * Real.pi / (spectralGcd S (a, 0) : ℝ)
    (∃ α β : ℂ, HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β (x, y) (x + a, y) t) ∨
      (SimpleGraph.addCayley S).HasPerfectStateTransferAt (x, y) (x + a, y) t ∨
      (SimpleGraph.addCayley S).IsPeriodicAt (x, y) t := by
  have hadd : ((x, y) + (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), (0 : H))) =
      (x + ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), y) := by simp
  simpa only [hadd] using
    properFR_or_pst_or_periodic_of_addOrderOf_eq_two hInt
      (addOrderOf_zmodTwoPowProd hs) hM (x, y)

/-- Necessary and sufficient condition for proper fractional revival on `ZMod (2 ^ s) × H`
between `(x, y)` and `(x + 2 ^ (s - 1), y)` at `t = 2π / M`. -/
theorem zmodTwoPowProd_exists_hasProperFractionalRevivalAt_iff {s : ℕ} (hs : 1 ≤ s)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {S : Set (ZMod (2 ^ s) × H)} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    (hM : 0 < spectralGcd S (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0))
    {χ₁ : AddChar (ZMod (2 ^ s) × H) ℂ}
    (hχ₁ : χ₁ ∈ charFinset1 (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0))
    (x : ZMod (2 ^ s)) (y : H) :
    let a : ZMod (2 ^ s) := (2 ^ (s - 1) : ℕ)
    (∃ α β : ℂ, HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β (x, y) (x + a, y)
        (2 * Real.pi / (spectralGcd S (a, 0) : ℝ))) ↔
      ¬ ((spectralGcd S (a, 0) : ℤ) ∣ 2 * ((cayleyDeg S : ℤ) - intCayleyEig S χ₁)) := by
  have hadd : ((x, y) + (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), (0 : H))) =
      (x + ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), y) := by simp
  simpa only [hadd] using
    exists_hasProperFractionalRevivalAt_two_pi_div_spectralGcd_iff_of_addOrderOf_eq_two
      hInt (addOrderOf_zmodTwoPowProd hs) hM hχ₁ (x, y)

/-- Phase-shifted proper fractional revival on `ZMod (2 ^ s) × H` between `(x, y)` and
`(x + 2 ^ (s - 1), y)` at `t = 2π / M` when `e^{i 2π d / M} = e^{i 2π v} (α₀ + β₀)` (`α₀` real,
`β₀` purely imaginary), `((d + λ_{χ₁}) / M) - 2v ∈ ℤ`, and `d / M - v ∉ (1/4) ℤ`. -/
theorem zmodTwoPowProd_hasProperFractionalRevivalAt_phase {s : ℕ} (hs : 1 ≤ s)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {S : Set (ZMod (2 ^ s) × H)} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    (hM : 0 < spectralGcd S (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0))
    {χ₁ : AddChar (ZMod (2 ^ s) × H) ℂ}
    (hχ₁ : χ₁ ∈ charFinset1 (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0))
    {v : ℚ} {α₀ : ℝ} {β₀ : ℂ} (hβ₀_re : β₀.re = 0)
    (hexp :
      Complex.exp (Complex.I * (2 * Real.pi * (cayleyDeg S : ℂ) /
        (spectralGcd S (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0) : ℂ))) =
        Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ))) * ((α₀ : ℂ) + β₀))
    (hshift : ∃ m : ℤ,
      ((cayleyDeg S : ℚ) + (intCayleyEig S χ₁ : ℚ)) /
        (spectralGcd S (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0) : ℚ) - 2 * v = m)
    (hquarter : ∀ k : ℤ,
      (cayleyDeg S : ℚ) /
        (spectralGcd S (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0) : ℚ) - v ≠ (k : ℚ) / 4)
    (x : ZMod (2 ^ s)) (y : H) :
    let a : ZMod (2 ^ s) := (2 ^ (s - 1) : ℕ)
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S)
      (Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ))) * (α₀ : ℂ))
      (Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ))) * β₀)
      (x, y) (x + a, y) (2 * Real.pi / (spectralGcd S (a, 0) : ℝ)) := by
  have hadd : ((x, y) + (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), (0 : H))) =
      (x + ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), y) := by simp
  simpa only [hadd] using
    hasProperFractionalRevivalAt_phase_of_addOrderOf_eq_two
      hInt (addOrderOf_zmodTwoPowProd hs) hM hχ₁ hβ₀_re hexp hshift hquarter (x, y)

/-- Unshifted `(cos(2π d / M), i sin(2π d / M))` proper fractional revival on `ZMod (2 ^ s) × H`
between `(x, y)` and `(x + 2 ^ (s - 1), y)` at `t = 2π / M` under `M ∣ (d + λ_{χ₁})` and
`d / M ∉ (1/4) ℤ`. -/
theorem zmodTwoPowProd_hasProperFractionalRevivalAt_cos_sin {s : ℕ} (hs : 1 ≤ s)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {S : Set (ZMod (2 ^ s) × H)} [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral)
    (hM : 0 < spectralGcd S (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0))
    {χ₁ : AddChar (ZMod (2 ^ s) × H) ℂ}
    (hχ₁ : χ₁ ∈ charFinset1 (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0))
    (hdvd_sum :
      (spectralGcd S (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0) : ℤ) ∣
        ((cayleyDeg S : ℤ) + intCayleyEig S χ₁))
    (hquarter : ∀ k : ℤ,
      (cayleyDeg S : ℚ) /
        (spectralGcd S (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), 0) : ℚ) ≠ (k : ℚ) / 4)
    (x : ZMod (2 ^ s)) (y : H) :
    let a : ZMod (2 ^ s) := (2 ^ (s - 1) : ℕ)
    let M := spectralGcd S (a, 0)
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S)
      (Complex.cos (2 * Real.pi * (cayleyDeg S : ℝ) / (M : ℝ)))
      (Complex.I * Complex.sin (2 * Real.pi * (cayleyDeg S : ℝ) / (M : ℝ)))
      (x, y) (x + a, y) (2 * Real.pi / (M : ℝ)) := by
  have hadd : ((x, y) + (((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), (0 : H))) =
      (x + ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)), y) := by simp
  simpa only [hadd] using
    hasProperFractionalRevivalAt_cos_sin_of_addOrderOf_eq_two
      hInt (addOrderOf_zmodTwoPowProd hs) hM hχ₁ hdvd_sum hquarter (x, y)

end OrderTwoSpectralGcdCriteria

/-! ### 2. Connected Counterexamples on `ZMod 2 × ZMod 9`, `(Fin 1 → ZMod 2) × ZMod 9`, and
`ZMod (2 ^ 1) × ZMod 9` -/

section CounterexampleProductCorollaries

/-- Symmetric, loopless 11-element connection set on `ZMod 2 × ZMod 9` whose Cayley graph is
connected and spectrally integral with `cayleyDeg = 11` and `spectralGcd = 3`, yet has zero
off-diagonal transition amplitude between `(0, 0)` and `(1, 0)` at `t = 2π / 3`. -/
def counterexample26Set : Set (ZMod 2 × ZMod 9) :=
  {p | (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 3 ∨ p.2 = 6))}

theorem counterexample26Set_def :
    counterexample26Set =
      {p : ZMod 2 × ZMod 9 |
        (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 3 ∨ p.2 = 6))} := by
  rfl

@[simp, grind =]
theorem mem_counterexample26Set_iff (p : ZMod 2 × ZMod 9) :
    p ∈ counterexample26Set ↔
      (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 3 ∨ p.2 = 6)) := by
  rfl

/-- Membership in `counterexample26Set` is decidable. -/
instance instDecidableMemCounterexample26Set : DecidablePred (· ∈ counterexample26Set) :=
  fun p ↦ decidable_of_iff' _ (mem_counterexample26Set_iff p)

private def counterexample26Finset : Finset (ZMod 2 × ZMod 9) :=
  ({0} ×ˢ ((Finset.univ : Finset (ZMod 9)).erase 0)) ∪ {(1, 0), (1, 3), (1, 6)}

private lemma coe_counterexample26Finset :
    (counterexample26Finset : Set (ZMod 2 × ZMod 9)) = counterexample26Set := by
  ext ⟨x, y⟩
  simp only [Finset.mem_coe, counterexample26Finset, Finset.mem_union, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
    mem_counterexample26Set_iff]
  revert x y
  decide

private lemma symm_counterexample26Finset :
    ∀ s ∈ counterexample26Finset, -s ∈ counterexample26Finset := by
  decide

private lemma zero_notMem_counterexample26Finset :
    (0 : ZMod 2 × ZMod 9) ∉ counterexample26Finset := by
  decide

/-- `counterexample26Set` is closed under negation. -/
theorem neg_counterexample26Set : -counterexample26Set = counterexample26Set := by
  rw [← coe_counterexample26Finset]
  ext p
  simp only [Set.mem_neg, Finset.mem_coe]
  exact ⟨fun hp ↦ by simpa only [neg_neg] using symm_counterexample26Finset (-p) hp,
    fun hp ↦ symm_counterexample26Finset p hp⟩

/-- `counterexample26Set` is loopless (`(0, 0) ∉ counterexample26Set`). -/
theorem zero_notMem_counterexample26Set : (0 : ZMod 2 × ZMod 9) ∉ counterexample26Set := by
  simp [mem_counterexample26Set_iff]

/-- The Cayley graph `SimpleGraph.addCayley counterexample26Set` on `ZMod 2 × ZMod 9` is
connected. -/
theorem connected_addCayley_counterexample26Set :
    (SimpleGraph.addCayley counterexample26Set).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(0, 0), fun ⟨x, y⟩ ↦ ?_⟩
  have hadjSet := SimpleGraph.addCayleyAdjSet_eq_of_neg_eq
    neg_counterexample26Set zero_notMem_counterexample26Set
  have hadj_iff (u v : ZMod 2 × ZMod 9) :
      (SimpleGraph.addCayley counterexample26Set).Adj u v ↔ v - u ∈ counterexample26Set := by
    rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet, hadjSet]
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((hadj_iff _ _).mpr (by simp [hy]))
  · have hx1 : x = 1 := by fin_cases x <;> first | contradiction | rfl
    subst hx1
    have h01 : (SimpleGraph.addCayley counterexample26Set).Reachable (0, 0) (1, 0) :=
      SimpleGraph.Adj.reachable ((hadj_iff _ _).mpr (by simp))
    by_cases hy : y = 0
    · subst hy; exact h01
    · exact h01.trans (SimpleGraph.Adj.reachable ((hadj_iff _ _).mpr (by simp [hy])))

/-- `SimpleGraph.addCayley counterexample26Set` has effective degree `11`. -/
theorem cayleyDeg_counterexample26Set : cayleyDeg counterexample26Set = 11 := by
  rw [← coe_counterexample26Finset,
    cayleyDeg_finset symm_counterexample26Finset zero_notMem_counterexample26Finset]
  decide

private lemma addCayleyAdjEig_counterexample26Set_formula (χ : AddChar (ZMod 2 × ZMod 9) ℂ) :
    let χ₂ : AddChar (ZMod 9) ℂ := χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9))
    SimpleGraph.addCayleyAdjEig counterexample26Set χ =
      (if χ₂ = 0 then (8 : ℝ) else -1) +
        (if χ (1, 0) = 1 then (1 : ℝ) else -1) * (if χ₂ 3 = 1 then 3 else 0) := by
  classical
  set χ₂ : AddChar (ZMod 9) ℂ := χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9))
  have hc : (SimpleGraph.addCayleyAdjEig counterexample26Set χ : ℂ) =
      ∑ s ∈ counterexample26Finset, χ s := by
    rw [← coe_counterexample26Finset, SimpleGraph.ofReal_addCayleyAdjEig_finset
      symm_counterexample26Finset zero_notMem_counterexample26Finset]
  have hdisj : Disjoint
      (({0} : Finset (ZMod 2)) ×ˢ ((Finset.univ : Finset (ZMod 9)).erase 0))
      ({(1, 0), (1, 3), (1, 6)} : Finset (ZMod 2 × ZMod 9)) := by decide
  rw [counterexample26Finset, Finset.sum_union hdisj, Finset.sum_product,
    Finset.sum_singleton] at hc
  have hsum1 : ∑ y ∈ (Finset.univ : Finset (ZMod 9)).erase 0, χ (0, y) =
      if χ₂ = 0 then (8 : ℂ) else -1 := by
    have hch (y : ZMod 9) : χ (0, y) = χ₂ y := by simp [χ₂]
    simp_rw [hch]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), AddChar.sum_eq_ite, AddChar.map_zero_eq_one]
    split_ifs <;> norm_num
  have hpair : ({(1, 0), (1, 3), (1, 6)} : Finset (ZMod 2 × ZMod 9)).sum (⇑χ) =
      χ (1, 0) * (1 + χ₂ 3 + χ₂ 6) := by
    have h03 : ((1 : ZMod 2), (0 : ZMod 9)) ≠ (1, 3) := by decide
    have h06 : ((1 : ZMod 2), (0 : ZMod 9)) ≠ (1, 6) := by decide
    have h36 : ((1 : ZMod 2), (3 : ZMod 9)) ≠ (1, 6) := by decide
    have hmem : ((1 : ZMod 2), (0 : ZMod 9)) ∉ ({(1, 3), (1, 6)} : Finset (ZMod 2 × ZMod 9)) := by
      simp [h03, h06]
    rw [Finset.sum_insert hmem, Finset.sum_pair h36]
    have split_char (y : ZMod 9) : χ (1, y) = χ (1, 0) * χ₂ y := by
      have hp : ((1 : ZMod 2), y) = (1, 0) + (0, y) := by simp
      rw [hp, χ.map_add_eq_mul]
      simp [χ₂]
    rw [split_char 3, split_char 6]
    ring
  have hcube : 1 + χ₂ 3 + χ₂ 6 = if χ₂ 3 = 1 then (3 : ℂ) else 0 := by
    have h6 : χ₂ 6 = χ₂ 3 ^ 2 := by
      have h33 : (6 : ZMod 9) = 3 + 3 := by decide
      rw [h33, χ₂.map_add_eq_mul, sq]
    have hpow3 : χ₂ 3 ^ 3 = 1 := by
      rw [← χ₂.map_nsmul_eq_pow]
      have h30 : 3 • (3 : ZMod 9) = 0 := by decide
      rw [h30, χ₂.map_zero_eq_one]
    rw [h6]
    by_cases h1 : χ₂ 3 = 1
    · rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      have hfac : (χ₂ 3 - 1) * (1 + χ₂ 3 + χ₂ 3 ^ 2) = 0 := by linear_combination hpow3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
  have hsign : χ (1, 0) = if χ (1, 0) = 1 then (1 : ℂ) else -1 := by
    have h2 : 2 • ((1 : ZMod 2), (0 : ZMod 9)) = 0 := by decide
    rcases addChar_apply_eq_one_or_neg_one_of_two_nsmul h2 χ with hpos | hneg
    · simp [hpos]
    · simp [hneg]
  rw [hsum1, hpair, hcube] at hc
  conv_rhs at hc => rw [hsign]
  apply Complex.ofReal_injective
  rw [hc]
  split_ifs <;> norm_num

/-- `SimpleGraph.addCayley counterexample26Set` is integral, with every integer eigenvalue
congruent to `2` modulo `3`. -/
theorem isIntegral_addCayley_counterexample26Set :
    (SimpleGraph.addCayley counterexample26Set).IsIntegral := by
  rw [SimpleGraph.isIntegral_addCayley_iff]
  intro χ
  rw [addCayleyAdjEig_counterexample26Set_formula]
  split_ifs
  · exact ⟨11, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-4, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

private noncomputable def prodStdChar29 (u : ZMod 2) (v : ZMod 9) : AddChar (ZMod 2 × ZMod 9) ℂ :=
  (ZMod.stdAddCharHom u).compAddMonoidHom (AddMonoidHom.fst (ZMod 2) (ZMod 9)) +
    (ZMod.stdAddCharHom v).compAddMonoidHom (AddMonoidHom.snd (ZMod 2) (ZMod 9))

private lemma prodStdChar29_apply (u : ZMod 2) (v : ZMod 9) (x : ZMod 2) (y : ZMod 9) :
    prodStdChar29 u v (x, y) = ZMod.stdAddChar (x * u) * ZMod.stdAddChar (y * v) := by
  simp [prodStdChar29, AddChar.add_apply, ZMod.stdAddCharHom_apply]

private lemma stdAddChar_two_one_eq : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  simpa using ZMod.stdAddChar_half_period (L := 2) (h := 1) (by norm_num)

private lemma stdAddChar_nine_three_ne_one : ZMod.stdAddChar (3 : ZMod 9) ≠ 1 := by
  intro h
  have h0 : ZMod.stdAddChar (3 : ZMod 9) = ZMod.stdAddChar (0 : ZMod 9) := by simp [h]
  have heq : (3 : ZMod 9) = 0 := ZMod.injective_stdAddChar h0
  revert heq; decide

private lemma prodStdChar29_inr_ne_zero {u : ZMod 2} {v : ZMod 9} (hv : v = 1 ∨ v = 3) :
    (prodStdChar29 u v).compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9)) ≠ 0 := by
  intro h0
  apply stdAddChar_nine_three_ne_one
  rcases hv with rfl | rfl
  · simpa [prodStdChar29_apply] using DFunLike.congr_fun h0 3
  · simpa [prodStdChar29_apply] using DFunLike.congr_fun h0 1

private lemma prodStdChar29_inr_three_eq_one (u : ZMod 2) :
    (prodStdChar29 u 3).compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9)) 3 = 1 := by
  have h9 : (3 : ZMod 9) * 3 = 0 := by decide
  simp [prodStdChar29_apply, h9]

private lemma prodStdChar29_inr_one_three_ne_one (u : ZMod 2) :
    (prodStdChar29 u 1).compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9)) 3 ≠ 1 := by
  simp [prodStdChar29_apply, stdAddChar_nine_three_ne_one]

private lemma intCayleyEig_prodStdChar29_one_one :
    intCayleyEig counterexample26Set (prodStdChar29 1 1) = -1 := by
  apply intCayleyEig_eq_of_coe_eq
  rw [addCayleyAdjEig_counterexample26Set_formula,
    ite_eq_right_iff.mpr fun h ↦ absurd h (prodStdChar29_inr_ne_zero (Or.inl rfl)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (prodStdChar29_inr_one_three_ne_one 1)]
  norm_num

/-- On `counterexample26Set`, `spectralGcd0 counterexample26Set (1, 0) = 3`. -/
theorem spectralGcd0_counterexample26Set :
    spectralGcd0 counterexample26Set (1, 0) = 3 := by
  classical
  rw [spectralGcd0_def, cayleyDeg_counterexample26Set]
  apply Nat.dvd_antisymm
  · have hmem03 : prodStdChar29 0 3 ∈ charFinset0 (1, 0) := by simp [prodStdChar29_apply]
    have hmem01 : prodStdChar29 0 1 ∈ charFinset0 (1, 0) := by simp [prodStdChar29_apply]
    have heig03 : intCayleyEig counterexample26Set (prodStdChar29 0 3) = 2 := by
      apply intCayleyEig_eq_of_coe_eq
      have h10 : prodStdChar29 0 3 (1, 0) = 1 := by simp [prodStdChar29_apply]
      rw [addCayleyAdjEig_counterexample26Set_formula,
        ite_eq_right_iff.mpr fun h ↦ absurd h (prodStdChar29_inr_ne_zero (Or.inr rfl)),
        ite_eq_left_iff.mpr fun h ↦ absurd h10 h,
        ite_eq_left_iff.mpr fun h ↦ absurd (prodStdChar29_inr_three_eq_one 0) h]
      norm_num
    have heig01 : intCayleyEig counterexample26Set (prodStdChar29 0 1) = -1 := by
      apply intCayleyEig_eq_of_coe_eq
      rw [addCayleyAdjEig_counterexample26Set_formula,
        ite_eq_right_iff.mpr fun h ↦ absurd h (prodStdChar29_inr_ne_zero (Or.inl rfl)),
        ite_eq_right_iff.mpr fun h ↦ absurd h (prodStdChar29_inr_one_three_ne_one 0)]
      norm_num
    have hd9 : ((charFinset0 (1, 0)).gcd fun χ ↦
        ((11 : ℤ) - intCayleyEig counterexample26Set χ).natAbs) ∣ 9 := by
      simpa [heig03] using Finset.gcd_dvd hmem03 (f := fun χ ↦
        ((11 : ℤ) - intCayleyEig counterexample26Set χ).natAbs)
    have hd12 : ((charFinset0 (1, 0)).gcd fun χ ↦
        ((11 : ℤ) - intCayleyEig counterexample26Set χ).natAbs) ∣ 12 := by
      simpa [heig01] using Finset.gcd_dvd hmem01 (f := fun χ ↦
        ((11 : ℤ) - intCayleyEig counterexample26Set χ).natAbs)
    exact Nat.dvd_gcd hd9 hd12
  · refine Finset.dvd_gcd fun χ hχ ↦ ?_
    have h1 : χ (1, 0) = 1 := (mem_charFinset0_iff _ _).mp hχ
    have heig := addCayleyAdjEig_counterexample26Set_formula χ
    dsimp only at heig
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, one_mul] at heig
    by_cases hχ₂ : χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9)) = 0
    · have h3 : χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9)) 3 = 1 := by simp [hχ₂]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hχ₂ h,
        ite_eq_left_iff.mpr fun h ↦ absurd h3 h] at heig
      have hint : intCayleyEig counterexample26Set χ = 11 :=
        intCayleyEig_eq_of_coe_eq (by rw [heig]; norm_num)
      simp [hint]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hχ₂] at heig
      by_cases h3 : χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9)) 3 = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h] at heig
        have hint : intCayleyEig counterexample26Set χ = 2 :=
          intCayleyEig_eq_of_coe_eq (by rw [heig]; norm_num)
        rw [hint]; decide
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3] at heig
        have hint : intCayleyEig counterexample26Set χ = -1 :=
          intCayleyEig_eq_of_coe_eq (by rw [heig]; norm_num)
        rw [hint]; decide

private lemma intCayleyEig_counterexample26Set_mem_of_mem_charFinset1
    {χ : AddChar (ZMod 2 × ZMod 9) ℂ} (hχ : χ ∈ charFinset1 (1, 0)) :
    intCayleyEig counterexample26Set χ = 5 ∨
      intCayleyEig counterexample26Set χ = -4 ∨
      intCayleyEig counterexample26Set χ = -1 := by
  have h1 : χ (1, 0) = -1 := (mem_charFinset1_iff _ _).mp hχ
  have hne1 : χ (1, 0) ≠ 1 := by rw [h1]; norm_num
  have heig := addCayleyAdjEig_counterexample26Set_formula χ
  dsimp only at heig
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1] at heig
  by_cases hχ₂ : χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9)) = 0
  · have h3 : χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9)) 3 = 1 := by simp [hχ₂]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hχ₂ h,
      ite_eq_left_iff.mpr fun h ↦ absurd h3 h] at heig
    exact Or.inl (intCayleyEig_eq_of_coe_eq (by rw [heig]; norm_num))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hχ₂] at heig
    by_cases h3 : χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 2) (ZMod 9)) 3 = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h] at heig
      exact Or.inr (Or.inl (intCayleyEig_eq_of_coe_eq (by rw [heig]; norm_num)))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3] at heig
      exact Or.inr (Or.inr (intCayleyEig_eq_of_coe_eq (by rw [heig]; norm_num)))

/-- On `counterexample26Set`, `spectralGcd1 counterexample26Set (1, 0) = 3`. -/
theorem spectralGcd1_counterexample26Set :
    spectralGcd1 counterexample26Set (1, 0) = 3 := by
  classical
  have hmem13 : prodStdChar29 1 3 ∈ charFinset1 (1, 0) := by
    simp [prodStdChar29_apply, stdAddChar_two_one_eq]
  have hmem11 : prodStdChar29 1 1 ∈ charFinset1 (1, 0) := by
    simp [prodStdChar29_apply, stdAddChar_two_one_eq]
  rw [spectralGcd1_eq_gcd_of_mem counterexample26Set hmem13]
  have heig13 : intCayleyEig counterexample26Set (prodStdChar29 1 3) = -4 := by
    apply intCayleyEig_eq_of_coe_eq
    have hne1 : prodStdChar29 1 3 (1, 0) ≠ 1 := by
      rw [prodStdChar29_apply, one_mul, zero_mul, ZMod.stdAddChar.map_zero_eq_one, mul_one,
        stdAddChar_two_one_eq]
      norm_num
    rw [addCayleyAdjEig_counterexample26Set_formula,
      ite_eq_right_iff.mpr fun h ↦ absurd h (prodStdChar29_inr_ne_zero (Or.inr rfl)),
      ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
      ite_eq_left_iff.mpr fun h ↦ absurd (prodStdChar29_inr_three_eq_one 1) h]
    norm_num
  apply Nat.dvd_antisymm
  · have hd := Finset.gcd_dvd hmem11 (f := fun χ ↦
      (intCayleyEig counterexample26Set (prodStdChar29 1 3) -
        intCayleyEig counterexample26Set χ).natAbs)
    simpa [heig13, intCayleyEig_prodStdChar29_one_one] using hd
  · refine Finset.dvd_gcd fun χ hχ ↦ ?_
    rw [heig13]
    rcases intCayleyEig_counterexample26Set_mem_of_mem_charFinset1 hχ with h | h | h <;>
      (rw [h]; decide)

/-- On `counterexample26Set`, the combined spectral GCD invariant equals `3`. -/
theorem spectralGcd_counterexample26Set :
    spectralGcd counterexample26Set (1, 0) = 3 := by
  rw [spectralGcd_def, spectralGcd0_counterexample26Set, spectralGcd1_counterexample26Set]
  decide

/-- The degree-to-GCD ratio `11 / 3` of `counterexample26Set` does not belong to `(1 / 4) ℤ`. -/
theorem cayleyDeg_div_spectralGcd_counterexample26Set_ne_quarter_int (k : ℤ) :
    (cayleyDeg counterexample26Set : ℚ) / (spectralGcd counterexample26Set (1, 0) : ℚ) ≠
      (k : ℚ) / 4 := by
  rw [cayleyDeg_counterexample26Set, spectralGcd_counterexample26Set]
  intro h
  have h44 : (44 : ℚ) = 3 * (k : ℚ) := by linarith
  have hz : (44 : ℤ) = 3 * k := by exact_mod_cast h44
  omega

/-- Despite satisfying all hypotheses of the unguarded product corollaries (connected, integral,
`cayleyDeg / spectralGcd = 11 / 3 ∉ (1/4) ℤ`), `SimpleGraph.addCayley counterexample26Set` has no
fractional revival between `(0, 0)` and `(1, 0)` at `t = 2π / spectralGcd = 2π / 3` for any
amplitudes `α, β : ℂ`. -/
theorem not_hasFractionalRevivalAt_counterexample26Set (α β : ℂ) :
    ¬ (SimpleGraph.addCayley counterexample26Set).HasFractionalRevivalAt α β (0, 0) (1, 0)
        (2 * Real.pi / (spectralGcd counterexample26Set (1, 0) : ℝ)) := by
  rw [spectralGcd_counterexample26Set]
  intro hfr
  obtain ⟨-, hβ, -, -, h01⟩ :=
    ((SimpleGraph.addCayley counterexample26Set).hasFractionalRevivalAt_iff_entries
      α β (0, 0) (1, 0) (2 * Real.pi / (3 : ℝ))).mp hfr
  have hmem11 : prodStdChar29 1 1 ∈ charFinset1 (1, 0) := by
    simp [prodStdChar29_apply, stdAddChar_two_one_eq]
  have hM : 0 < spectralGcd counterexample26Set (1, 0) := by
    rw [spectralGcd_counterexample26Set]; decide
  have ha2 : addOrderOf ((1 : ZMod 2), (0 : ZMod 9)) = 2 :=
    addOrderOf_eq_two_iff.mpr ⟨by decide, by decide⟩
  obtain ⟨-, hua, -⟩ := quantumWalk_two_pi_div_spectralGcd_of_addOrderOf_eq_two
    isIntegral_addCayley_counterexample26Set ha2 hM hmem11 (0, 0)
  rw [cayleyDeg_counterexample26Set, spectralGcd_counterexample26Set,
    intCayleyEig_prodStdChar29_one_one] at hua
  have hexp_eq :
      Complex.exp (Complex.I * (2 * Real.pi * ((11 : ℕ) : ℂ) / ((3 : ℕ) : ℂ))) =
        Complex.exp (Complex.I * (2 * Real.pi * ((-1 : ℤ) : ℂ) / ((3 : ℕ) : ℂ))) := by
    have h11 : Complex.I * (2 * Real.pi * ((11 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) =
        Complex.I * (2 * Real.pi * ((-1 : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) +
          ((4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h11, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hzero : (SimpleGraph.addCayley counterexample26Set).quantumWalk
      (2 * Real.pi / (3 : ℝ)) (0, 0) (1, 0) = 0 := by
    have hadd : ((0 : ZMod 2), (0 : ZMod 9)) + (1, 0) = (1, 0) := by simp
    rw [hadd] at hua
    have hua' : (SimpleGraph.addCayley counterexample26Set).quantumWalk
        (2 * Real.pi / (3 : ℝ)) (0, 0) (1, 0) =
        (Complex.exp (Complex.I * (2 * Real.pi * ((11 : ℕ) : ℂ) / ((3 : ℕ) : ℂ))) -
          Complex.exp (Complex.I * (2 * Real.pi * ((-1 : ℤ) : ℂ) / ((3 : ℕ) : ℂ)))) / 2 := by
      simpa only [Nat.cast_ofNat] using hua
    rw [hua', hexp_eq, sub_self, zero_div]
  exact hβ (h01.symm.trans hzero)

private lemma pullback_counterexample26_of_addEquiv {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Set G} [DecidableRel (SimpleGraph.addCayley S).Adj] {g : G}
    (e : G ≃+ (ZMod 2 × ZMod 9)) (hS : ∀ p : G, p ∈ S ↔ e p ∈ counterexample26Set)
    (hg : e g = (1, 0)) :
    (SimpleGraph.addCayley S).Connected ∧
      (SimpleGraph.addCayley S).IsIntegral ∧
      cayleyDeg S = 11 ∧
      spectralGcd S g = 3 ∧
      (∀ k : ℤ, (cayleyDeg S : ℚ) / (spectralGcd S g : ℚ) ≠ (k : ℚ) / 4) ∧
      (∀ α β : ℂ,
        ¬ (SimpleGraph.addCayley S).HasFractionalRevivalAt α β 0 g
            (2 * Real.pi / (spectralGcd S g : ℝ))) := by
  classical
  have hmem_adj (p : G) :
      p ∈ SimpleGraph.addCayleyAdjSet S ↔
        e p ∈ SimpleGraph.addCayleyAdjSet counterexample26Set := by
    rw [SimpleGraph.mem_addCayleyAdjSet_iff, SimpleGraph.mem_addCayleyAdjSet_iff,
      ← map_neg e, ← hS, ← hS, ne_eq, ne_eq, map_eq_zero_iff e e.injective]
  let iso : SimpleGraph.addCayley S ≃g SimpleGraph.addCayley counterexample26Set :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {p q} ↦ by
        change (SimpleGraph.addCayley counterexample26Set).Adj (e p) (e q) ↔
          (SimpleGraph.addCayley S).Adj p q
        rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
          SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet, ← map_sub e, hmem_adj] }
  have hconn : (SimpleGraph.addCayley S).Connected :=
    iso.symm.connected_iff.mp connected_addCayley_counterexample26Set
  have hint : (SimpleGraph.addCayley S).IsIntegral :=
    iso.isIntegral_iff.mpr isIntegral_addCayley_counterexample26Set
  have hdeg : cayleyDeg S = 11 := by
    rw [cayleyDeg_def, ← cayleyDeg_counterexample26Set, cayleyDeg_def]
    refine Finset.card_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (hmem_adj p).mp hp
    · intro q hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rwa [hmem_adj, e.apply_symm_apply]
  let charEquiv : AddChar G ℂ ≃ AddChar (ZMod 2 × ZMod 9) ℂ :=
    { toFun := fun χ ↦ χ.compAddMonoidHom e.symm.toAddMonoidHom
      invFun := fun ψ ↦ ψ.compAddMonoidHom e.toAddMonoidHom
      left_inv := fun χ ↦ by ext p; simp
      right_inv := fun ψ ↦ by ext q; simp }
  have heig_tr (χ : AddChar G ℂ) :
      intCayleyEig S χ = intCayleyEig counterexample26Set (charEquiv χ) := by
    rw [intCayleyEig_def, intCayleyEig_def]
    congr 1
    apply Complex.ofReal_injective
    rw [SimpleGraph.ofReal_addCayleyAdjEig, SimpleGraph.ofReal_addCayleyAdjEig]
    refine Finset.sum_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      (fun _ _ ↦ by simp [charEquiv])
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (hmem_adj p).mp hp
    · intro q hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rwa [hmem_adj, e.apply_symm_apply]
  have heig_symm (ψ : AddChar (ZMod 2 × ZMod 9) ℂ) :
      intCayleyEig S (charEquiv.symm ψ) = intCayleyEig counterexample26Set ψ := by
    rw [heig_tr, charEquiv.apply_symm_apply]
  have hsymm_g : e.symm (1, 0) = g := e.symm_apply_eq.mpr hg.symm
  have hgcd0 : spectralGcd0 S g = 3 := by
    rw [spectralGcd0_def, hdeg, ← spectralGcd0_counterexample26Set, spectralGcd0_def,
      cayleyDeg_counterexample26Set]
    apply Nat.dvd_antisymm
    · refine Finset.dvd_gcd fun ψ hψ ↦ ?_
      have hmem : charEquiv.symm ψ ∈ charFinset0 g := by
        rw [mem_charFinset0_iff] at hψ ⊢; simpa [charEquiv, hg] using hψ
      have hd := Finset.gcd_dvd hmem (f := fun χ ↦ (((11 : ℕ) : ℤ) - intCayleyEig S χ).natAbs)
      simpa only [heig_symm ψ] using hd
    · refine Finset.dvd_gcd fun χ hχ ↦ ?_
      have hmem : charEquiv χ ∈ charFinset0 (1, 0) := by
        rw [mem_charFinset0_iff] at hχ ⊢; simpa [charEquiv, hsymm_g] using hχ
      have hd := Finset.gcd_dvd hmem (f := fun ψ ↦
        (((11 : ℕ) : ℤ) - intCayleyEig counterexample26Set ψ).natAbs)
      simpa only [← heig_tr χ] using hd
  have hgcd1 : spectralGcd1 S g = 3 := by
    rw [spectralGcd1_def, ← spectralGcd1_counterexample26Set, spectralGcd1_def]
    apply Nat.dvd_antisymm
    · refine Finset.dvd_gcd fun p hp ↦ ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hm1 : charEquiv.symm p.1 ∈ charFinset1 g := by
        rw [mem_charFinset1_iff] at hp1 ⊢; simpa [charEquiv, hg] using hp1
      have hm2 : charEquiv.symm p.2 ∈ charFinset1 g := by
        rw [mem_charFinset1_iff] at hp2 ⊢; simpa [charEquiv, hg] using hp2
      have hprod : (charEquiv.symm p.1, charEquiv.symm p.2) ∈ charFinset1 g ×ˢ charFinset1 g :=
        Finset.mem_product.mpr ⟨hm1, hm2⟩
      have hd := Finset.gcd_dvd hprod (f := fun q ↦
        (intCayleyEig S q.1 - intCayleyEig S q.2).natAbs)
      simpa only [heig_symm p.1, heig_symm p.2] using hd
    · refine Finset.dvd_gcd fun q hq ↦ ?_
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have hm1 : charEquiv q.1 ∈ charFinset1 (1, 0) := by
        rw [mem_charFinset1_iff] at hq1 ⊢; simpa [charEquiv, hsymm_g] using hq1
      have hm2 : charEquiv q.2 ∈ charFinset1 (1, 0) := by
        rw [mem_charFinset1_iff] at hq2 ⊢; simpa [charEquiv, hsymm_g] using hq2
      have hprod : (charEquiv q.1, charEquiv q.2) ∈ charFinset1 (1, 0) ×ˢ charFinset1 (1, 0) :=
        Finset.mem_product.mpr ⟨hm1, hm2⟩
      have hd := Finset.gcd_dvd hprod (f := fun p ↦
        (intCayleyEig counterexample26Set p.1 - intCayleyEig counterexample26Set p.2).natAbs)
      simpa only [← heig_tr q.1, ← heig_tr q.2] using hd
  have hgcd : spectralGcd S g = 3 := by
    rw [spectralGcd_def, hgcd0, hgcd1]; decide
  refine ⟨hconn, hint, hdeg, hgcd, ?_, ?_⟩
  · intro k
    rw [hdeg, hgcd, ← cayleyDeg_counterexample26Set, ← spectralGcd_counterexample26Set]
    exact cayleyDeg_div_spectralGcd_counterexample26Set_ne_quarter_int k
  · intro α β hfr
    rw [hgcd, ← spectralGcd_counterexample26Set] at hfr
    have hiso := (iso.hasFractionalRevivalAt_iff α β 0 g
      (2 * Real.pi / (spectralGcd counterexample26Set (1, 0) : ℝ))).mpr hfr
    have he0 : iso 0 = (0, 0) := map_zero e
    have heg : iso g = (1, 0) := hg
    rw [he0, heg] at hiso
    exact not_hasFractionalRevivalAt_counterexample26Set α β hiso

/-- Pulled-back connection set on `(Fin 1 → ZMod 2) × ZMod 9` transferring `counterexample26Set`
onto the exact `(Fin s → ZMod 2) × H` carrier (`s = 1`). -/
def counterexample26VecSet : Set ((Fin 1 → ZMod 2) × ZMod 9) :=
  {p | (p.1 0 = 0 ∧ p.2 ≠ 0) ∨ (p.1 0 = 1 ∧ (p.2 = 0 ∨ p.2 = 3 ∨ p.2 = 6))}

theorem counterexample26VecSet_def :
    counterexample26VecSet =
      {p : (Fin 1 → ZMod 2) × ZMod 9 |
        (p.1 0 = 0 ∧ p.2 ≠ 0) ∨ (p.1 0 = 1 ∧ (p.2 = 0 ∨ p.2 = 3 ∨ p.2 = 6))} := by
  rfl

@[simp, grind =]
theorem mem_counterexample26VecSet_iff (p : (Fin 1 → ZMod 2) × ZMod 9) :
    p ∈ counterexample26VecSet ↔
      (p.1 0 = 0 ∧ p.2 ≠ 0) ∨ (p.1 0 = 1 ∧ (p.2 = 0 ∨ p.2 = 3 ∨ p.2 = 6)) := by
  rfl

/-- Membership in `counterexample26VecSet` is decidable. -/
instance instDecidableMemCounterexample26VecSet : DecidablePred (· ∈ counterexample26VecSet) :=
  fun p ↦ decidable_of_iff' _ (mem_counterexample26VecSet_iff p)

private def vecOneProdEquiv : ((Fin 1 → ZMod 2) × ZMod 9) ≃+ (ZMod 2 × ZMod 9) where
  toFun p := (p.1 0, p.2)
  invFun q := (fun _ ↦ q.1, q.2)
  left_inv p := by
    ext i
    · rw [Fin.eq_zero i]
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Complete refutation on `(Fin 1 → ZMod 2) × ZMod 9` (`s = 1`, `a = fun _ ↦ 1 ≠ 0`):
`SimpleGraph.addCayley counterexample26VecSet` is connected and integral with
`cayleyDeg = 11`, `spectralGcd = 3`, and `11 / 3 ∉ (1/4) ℤ`, yet exhibits no fractional revival
between `(0, 0)` and `(a, 0)` at `t = 2π / spectralGcd`. -/
theorem counterexample26_refutes_unguarded_elemTwoPowProd :
    let a : Fin 1 → ZMod 2 := fun _ ↦ 1
    a ≠ 0 ∧
      (SimpleGraph.addCayley counterexample26VecSet).Connected ∧
      (SimpleGraph.addCayley counterexample26VecSet).IsIntegral ∧
      cayleyDeg counterexample26VecSet = 11 ∧
      spectralGcd counterexample26VecSet (a, 0) = 3 ∧
      (∀ k : ℤ,
        (cayleyDeg counterexample26VecSet : ℚ) /
          (spectralGcd counterexample26VecSet (a, 0) : ℚ) ≠ (k : ℚ) / 4) ∧
      (∀ α β : ℂ,
        ¬ (SimpleGraph.addCayley counterexample26VecSet).HasFractionalRevivalAt α β
            (0, 0) (a, 0)
            (2 * Real.pi / (spectralGcd counterexample26VecSet (a, 0) : ℝ))) := by
  intro a
  have ha : a ≠ 0 := fun h ↦ by simpa [a] using congrFun h 0
  exact ⟨ha, pullback_counterexample26_of_addEquiv vecOneProdEquiv (fun _ ↦ Iff.rfl) rfl⟩

/-- Pulled-back connection set on `ZMod (2 ^ 1) × ZMod 9` transferring `counterexample26Set`
onto the exact `ZMod (2 ^ s) × H` carrier (`s = 1`, partner shift `2 ^ (1 - 1) = 1`). -/
def counterexample26ZModPowSet : Set (ZMod (2 ^ 1) × ZMod 9) :=
  {p | (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 3 ∨ p.2 = 6))}

theorem counterexample26ZModPowSet_def :
    counterexample26ZModPowSet =
      {p : ZMod (2 ^ 1) × ZMod 9 |
        (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 3 ∨ p.2 = 6))} := by
  rfl

@[simp, grind =]
theorem mem_counterexample26ZModPowSet_iff (p : ZMod (2 ^ 1) × ZMod 9) :
    p ∈ counterexample26ZModPowSet ↔
      (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 3 ∨ p.2 = 6)) := by
  rfl

/-- Membership in `counterexample26ZModPowSet` is decidable. -/
instance instDecidableMemCounterexample26ZModPowSet :
    DecidablePred (· ∈ counterexample26ZModPowSet) :=
  fun p ↦ decidable_of_iff' _ (mem_counterexample26ZModPowSet_iff p)

/-- Complete refutation on `ZMod (2 ^ 1) × ZMod 9` (`s = 1`, `a = (2 ^ (1 - 1) : ℕ)`):
`SimpleGraph.addCayley counterexample26ZModPowSet` is connected and integral with
`cayleyDeg = 11`, `spectralGcd = 3`, and `11 / 3 ∉ (1/4) ℤ`, yet exhibits no fractional revival
between `(0, 0)` and `(a, 0)` at `t = 2π / spectralGcd`. -/
theorem counterexample26_refutes_unguarded_zmodTwoPowProd :
    let a : ZMod (2 ^ 1) := (2 ^ (1 - 1) : ℕ)
    a ≠ 0 ∧
      (SimpleGraph.addCayley counterexample26ZModPowSet).Connected ∧
      (SimpleGraph.addCayley counterexample26ZModPowSet).IsIntegral ∧
      cayleyDeg counterexample26ZModPowSet = 11 ∧
      spectralGcd counterexample26ZModPowSet (a, 0) = 3 ∧
      (∀ k : ℤ,
        (cayleyDeg counterexample26ZModPowSet : ℚ) /
          (spectralGcd counterexample26ZModPowSet (a, 0) : ℚ) ≠ (k : ℚ) / 4) ∧
      (∀ α β : ℂ,
        ¬ (SimpleGraph.addCayley counterexample26ZModPowSet).HasFractionalRevivalAt α β
            (0, 0) (a, 0)
            (2 * Real.pi / (spectralGcd counterexample26ZModPowSet (a, 0) : ℝ))) := by
  intro a
  have ha : a ≠ 0 := by decide
  exact ⟨ha, pullback_counterexample26_of_addEquiv (AddEquiv.refl _) (fun _ ↦ Iff.rfl) rfl⟩

/-- Connected phase-sign counterexample on `(Fin 1 → ZMod 2) × ZMod 9` (`s = 1`,
`a = fun _ ↦ 1 ≠ 0`): for `counterexample26VecSet` (`cayleyDeg = 11`, `M = spectralGcd = 3 > 1`)
and `v = 2 / 3`, `(α₀, β₀) = (1, 0)`, `e^{i 2π d / M} = e^{i 2π v} (α₀ + β₀)` holds, the
compatibility condition `(d + intCayleyEig χ₁) / M - 2 * v ∈ ℤ` holds for every
`χ₁ ∈ charFinset1 (a, 0)`, and `d / M + v = 13 / 3 ∉ (1/4) ℤ` holds, yet `d / M - v = 3 ∈ (1/4) ℤ`
(`β₀ = 0`) and no fractional revival occurs at `t = 2π / M` (refuting `+ v` in place of `- v`). -/
theorem counterexample26_refutes_remark2_add_sign :
    let a : Fin 1 → ZMod 2 := fun _ ↦ 1
    let M : ℕ := spectralGcd counterexample26VecSet (a, 0)
    let v : ℚ := 2 / 3
    let α₀ : ℝ := 1
    let β₀ : ℂ := 0
    a ≠ 0 ∧
      (SimpleGraph.addCayley counterexample26VecSet).Connected ∧
      (SimpleGraph.addCayley counterexample26VecSet).IsIntegral ∧
      1 < M ∧
      β₀.re = 0 ∧
      Complex.exp (Complex.I * (2 * Real.pi * (cayleyDeg counterexample26VecSet : ℂ) / (M : ℂ))) =
        Complex.exp (Complex.I * (2 * Real.pi * (v : ℂ))) * ((α₀ : ℂ) + β₀) ∧
      (∀ χ₁ ∈ charFinset1 (a, 0), ∃ m : ℤ,
        ((cayleyDeg counterexample26VecSet : ℚ) +
          (intCayleyEig counterexample26VecSet χ₁ : ℚ)) / (M : ℚ) - 2 * v = m) ∧
      (∀ k : ℤ, (cayleyDeg counterexample26VecSet : ℚ) / (M : ℚ) + v ≠ (k : ℚ) / 4) ∧
      (∀ α β : ℂ,
        ¬ (SimpleGraph.addCayley counterexample26VecSet).HasFractionalRevivalAt α β
            (0, 0) (a, 0) (2 * Real.pi / (M : ℝ))) := by
  intro a M v α₀ β₀
  have ha : a ≠ 0 := fun h ↦ by simpa [a] using congrFun h 0
  obtain ⟨hconn, hint, hdeg, hgcd, -, hnofr⟩ :=
    pullback_counterexample26_of_addEquiv (S := counterexample26VecSet) (g := (a, 0))
      vecOneProdEquiv (fun _ ↦ Iff.rfl) rfl
  have hM_eq : M = 3 := hgcd
  refine ⟨ha, hconn, hint, by omega, rfl, ?_, ?_, ?_, hnofr⟩
  · rw [hdeg, hM_eq]
    have harg : Complex.I * (2 * Real.pi * ((11 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) =
        Complex.I * (2 * Real.pi * ((2 / 3 : ℚ) : ℂ)) +
          ((3 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [v, α₀, β₀]
  · intro χ₁ hχ₁
    classical
    let ψ : AddChar (ZMod 2 × ZMod 9) ℂ :=
      χ₁.compAddMonoidHom vecOneProdEquiv.symm.toAddMonoidHom
    have hψ_mem : ψ ∈ charFinset1 (1, 0) := by
      rw [mem_charFinset1_iff] at hχ₁ ⊢
      have hsymm10 : vecOneProdEquiv.symm (1, 0) = (a, 0) := by
        apply Prod.ext
        · ext i; rw [Fin.eq_zero i]; rfl
        · rfl
      simpa [ψ, hsymm10] using hχ₁
    have heig_eq : intCayleyEig counterexample26VecSet χ₁ =
        intCayleyEig counterexample26Set ψ := by
      have hmem_adj (p : (Fin 1 → ZMod 2) × ZMod 9) :
          p ∈ SimpleGraph.addCayleyAdjSet counterexample26VecSet ↔
            vecOneProdEquiv p ∈ SimpleGraph.addCayleyAdjSet counterexample26Set := by
        rw [SimpleGraph.mem_addCayleyAdjSet_iff, SimpleGraph.mem_addCayleyAdjSet_iff,
          ← map_neg vecOneProdEquiv, ne_eq, ne_eq,
          map_eq_zero_iff vecOneProdEquiv vecOneProdEquiv.injective]
        rfl
      rw [intCayleyEig_def, intCayleyEig_def]
      congr 1
      apply Complex.ofReal_injective
      rw [SimpleGraph.ofReal_addCayleyAdjEig, SimpleGraph.ofReal_addCayleyAdjEig]
      refine Finset.sum_bij (fun p _ ↦ vecOneProdEquiv p) ?_
        (fun _ _ _ _ h ↦ vecOneProdEquiv.injective h) ?_ (fun p _ ↦ by
          simp [ψ, vecOneProdEquiv.symm_apply_apply])
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact (hmem_adj p).mp hp
      · intro q hq
        refine ⟨vecOneProdEquiv.symm q, ?_, vecOneProdEquiv.apply_symm_apply q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rwa [hmem_adj, vecOneProdEquiv.apply_symm_apply]
    rw [heig_eq, hdeg, hM_eq]
    rcases intCayleyEig_counterexample26Set_mem_of_mem_charFinset1 hψ_mem with h | h | h
    · exact ⟨4, by rw [h]; norm_num [v]⟩
    · exact ⟨1, by rw [h]; norm_num [v]⟩
    · exact ⟨2, by rw [h]; norm_num [v]⟩
  · intro k h
    rw [hdeg, hM_eq] at h
    have h52 : (52 : ℚ) = 3 * (k : ℚ) := by dsimp only [v] at h; linarith
    have hz : (52 : ℤ) = 3 * k := by exact_mod_cast h52
    omega

end CounterexampleProductCorollaries

end Papers.arxiv_2208_05107
