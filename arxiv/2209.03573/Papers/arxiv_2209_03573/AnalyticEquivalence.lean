module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Nicholas Sieger, "Quasi-Random
   Influences of Boolean Functions", arXiv:2209.03573 (v1), https://arxiv.org/abs/2209.03573v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03573.QuasiRandomProperties

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Equivalence Cycle and Local Strong Regularity for Boolean Functions

This module formalizes the analytic quasi-randomness equivalence cycle
(`INF ⇔ SD ⇔ RF ⇔ RC ⇔ RI`), the restriction Walsh–Fourier and Parseval identities, the bipartite
Cayley common-neighbor correlation formula, the implications `RC → LSR` and `INF → LSR`, and
counterexamples documenting the statement discrepancies in `LSR` and `INF → LSR` from Section 5 of
`arXiv:2209.03573v1` (*Quasi-Random Influences of Boolean Functions* by Fan Chung and Nicholas
Sieger), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_03573.fourierCoeff_restrictSubcube`,
  `Papers.arxiv_2209_03573.expect_fourierCoeff_restrictSubcube_sq`,
  `Papers.arxiv_2209_03573.expect_fourierCoeff_restrictSubcube_sq_eq_spectralMass`:
  Walsh–Fourier coefficients and average squared Fourier mass of subcube restrictions.
- `Papers.arxiv_2209_03573.subcube_indicator_eq_expect_fourierChar`,
  `Papers.arxiv_2209_03573.spectralMass_subcube_eq_expect_boolConv`,
  `Papers.arxiv_2209_03573.HasBalancedInfluences.hasSpectralDiscrepancy`,
  `Papers.arxiv_2209_03573.quasiRandomImplies_inf_sd`: character indicator expansion of a
  subcube, convolution representation of subcube spectral mass, and `INF(d, ε / 2) → SD(d, ε)`.
- `Papers.arxiv_2209_03573.HasSpectralDiscrepancy.hasRestrictionFourier`,
  `Papers.arxiv_2209_03573.quasiRandomImplies_sd_rf`: `SD(d, ε) → RF(d, ε)`.
- `Papers.arxiv_2209_03573.HasRestrictionFourier.hasRestrictionConvolution`,
  `Papers.arxiv_2209_03573.quasiRandomImplies_rf_rc`: `RF(d, ε / 2^d) → RC(d, ε)`.
- `Papers.arxiv_2209_03573.HasRestrictionConvolution.hasRestrictionInfluences`,
  `Papers.arxiv_2209_03573.quasiRandomImplies_rc_ri`: `RC(d, 2 * ε) → RI(d, ε)`.
- `Papers.arxiv_2209_03573.expect_dirInfluence_restrictSubcube`,
  `Papers.arxiv_2209_03573.HasRestrictionInfluences.hasBalancedInfluences`,
  `Papers.arxiv_2209_03573.quasiRandomImplies_ri_inf`: subcube-averaged directional influence
  identity and `RI(d, ε) → INF(d, ε)`.
- `Papers.arxiv_2209_03573.commonNeighbors_div_sub_cayleyP`,
  `Papers.arxiv_2209_03573.expect_boolConv_self_restrictSubcube`,
  `Papers.arxiv_2209_03573.HasRestrictionConvolution.hasLocalStrongRegularity`,
  `Papers.arxiv_2209_03573.HasBalancedInfluences.hasLocalStrongRegularity`,
  `Papers.arxiv_2209_03573.HasBalancedInfluences.hasLocalStrongRegularity_four`,
  `Papers.arxiv_2209_03573.quasiRandomImplies_rc_lsr`,
  `Papers.arxiv_2209_03573.quasiRandomImplies_inf_lsr`: exact common-neighbor discrepancy via
  self-convolution and quantitative implications `RC(d, 4 * ε) → LSR(d, ε)` and
  `INF(d, 2 * ε) → LSR(d, ε)`.
- `Papers.arxiv_2209_03573.not_hasUnrestrictedLSR`,
  `Papers.arxiv_2209_03573.counterexample_inf_four_eps_not_lsr`: counterexamples to unrestricted
  `LSR` (`u = v`) for `ε ≤ 1 / 4` and to the unadjusted constant `INF(d, 4 * ε) → LSR(d, ε)`.
- `Papers.arxiv_2209_03573.quasiRandomEquiv_inf_sd`,
  `Papers.arxiv_2209_03573.quasiRandomEquiv_inf_rf`,
  `Papers.arxiv_2209_03573.quasiRandomEquiv_inf_rc`,
  `Papers.arxiv_2209_03573.quasiRandomEquiv_inf_ri`: uniform quasi-random equivalences between
  `INF` and `SD`, `RF`, `RC`, and `RI`.

## Source correspondence

`booleanqr-v1.tex` (`arXiv:2209.03573v1`):

- `\label{lem influences to spectral sample}` and `\label{eqn indicator function as exp sum}`
  (L697–727): `subcube_indicator_eq_expect_fourierChar`,
  `spectralMass_subcube_eq_expect_boolConv`, `HasBalancedInfluences.hasSpectralDiscrepancy`,
  `quasiRandomImplies_inf_sd`.
- `\label{lem Fouriercoeffs of restrictions}` (L731–736): `fourierCoeff_restrictSubcube`.
- `\label{lem spectral sample to restrictions fourier}`, and
  `\label{eqn sd to rf spectral sample def}` (L740–758): `expect_fourierCoeff_restrictSubcube_sq`,
  `expect_fourierCoeff_restrictSubcube_sq_eq_spectralMass`,
  `HasSpectralDiscrepancy.hasRestrictionFourier`, `quasiRandomImplies_sd_rf`.
- `\label{lem restriction Fourier to restriction convolution}` (L761–779):
  `HasRestrictionFourier.hasRestrictionConvolution`, `quasiRandomImplies_rf_rc`.
- `\label{thm restriction convolution to restriction influences}` (L782–794):
  `HasRestrictionConvolution.hasRestrictionInfluences`, `quasiRandomImplies_rc_ri`.
- `\label{thm restriction influences to influences}` (L797–811):
  `expect_dirInfluence_restrictSubcube`, `HasRestrictionInfluences.hasBalancedInfluences`,
  `quasiRandomImplies_ri_inf`.
- `\label{thm restriction convolution to local strong regularity}` (L814–834):
  `commonNeighbors_div_sub_cayleyP`, `expect_boolConv_self_restrictSubcube`,
  `HasRestrictionConvolution.hasLocalStrongRegularity`, `quasiRandomImplies_rc_lsr`.
- `\label{thm influence to local strong regularity}` (L836–847):
  `HasBalancedInfluences.hasLocalStrongRegularity`,
  `HasBalancedInfluences.hasLocalStrongRegularity_four`, `quasiRandomImplies_inf_lsr`.
- Analytic equivalence part of `\label{thm main result}` (L497–505, L696–811):
  `quasiRandomEquiv_inf_sd`, `quasiRandomEquiv_inf_rf`, `quasiRandomEquiv_inf_rc`,
  `quasiRandomEquiv_inf_ri`.

## Formalization Notes

- Property 6 (`\label{property local strong regularity}`, L449–454) omits `u ≠ v`, whereas the
  proofs of `\label{thm restriction convolution to local strong regularity}` (L818, L832) and
  `\label{thm influence to local strong regularity}` (L840) explicitly assume `0 < |u - v| ≤ d`;
  at `u = v`, the common-neighbor discrepancy equals `1 / 4`, refuting `HasUnrestrictedLSR` for
  every `ε ≤ 1 / 4` (`not_hasUnrestrictedLSR`).
- In `\label{thm influence to local strong regularity}` (L836–847), the autocorrelation identity
  `(f * f)(u + v) = 1 - 2 * dirInfluence (u + v) f` gives
  `|(f * f)(u + v)| / 4 = |dirInfluence (u + v) f - 1 / 2| / 2`, so `INF(d, 2 * ε)` implies
  `LSR(d, ε)` (`HasBalancedInfluences.hasLocalStrongRegularity`) and `INF(d, 4 * ε)` implies
  `LSR(d, 2 * ε)` (`HasBalancedInfluences.hasLocalStrongRegularity_four`), whereas
  `INF(d, 4 * ε)` does not imply `LSR(d, ε)` (`counterexample_inf_four_eps_not_lsr`).
- Minor label typos appear in statement prose at L762 (`SD(d, \epsilon / 2^d)` written for
  `RF(d, \epsilon / 2^d)`, used as `RF` in L765) and L783 (`SD(d, 2\epsilon) \implies
  RF(d, \epsilon)` written for `RC(d, 2\epsilon) \implies RI(d, \epsilon)`, used as `RC \implies
  RI` in L786–793).
-/

public section

namespace Papers.arxiv_2209_03573

open scoped BigOperators SimpleGraph

/-! ### Private Helpers -/

private lemma expect_sum_comm {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ) :
    (𝔼 x : α, ∑ y : β, g x y) = ∑ y : β, 𝔼 x : α, g x y := by
  simp_rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]; rw [Finset.sum_comm]

private lemma expect_comm {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ) :
    (𝔼 x : α, 𝔼 y : β, g x y) = 𝔼 y : β, 𝔼 x : α, g x y := by
  simp_rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

private lemma zmod2_add_ne_zero_iff (a b : ZMod 2) : a + b ≠ 0 ↔ a ≠ b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

private lemma hammingNorm_add_eq_hammingDist {I : Type*} [Fintype I] (u v : I → ZMod 2) :
    hammingNorm (u + v) = hammingDist u v := by
  simp only [hammingNorm, hammingDist, Pi.add_apply, zmod2_add_ne_zero_iff]

private lemma two_zpow_card_sub_eq_inv_compl {n : ℕ} (S : Finset (Fin n)) :
    (2 : ℝ) ^ ((S.card : ℤ) - (n : ℤ)) = ((2 : ℝ) ^ Sᶜ.card)⁻¹ := by
  have hcard := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hcard
  have hexp : (S.card : ℤ) - (n : ℤ) = -(Sᶜ.card : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast]

private lemma two_zpow_compl_card_sub_eq_inv {n : ℕ} (S : Finset (Fin n)) :
    (2 : ℝ) ^ ((Sᶜ.card : ℤ) - (n : ℤ)) = ((2 : ℝ) ^ S.card)⁻¹ := by
  have hcard := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hcard
  have hexp : (Sᶜ.card : ℤ) - (n : ℤ) = -(S.card : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast]

private def supportCoords {n : ℕ} (δ : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ δ i ≠ 0)

private lemma card_supportCoords {n : ℕ} (δ : Fin n → ZMod 2) :
    (supportCoords δ).card = hammingNorm δ := rfl

private lemma subcubeCombine_supportCoords {n : ℕ} (δ : Fin n → ZMod 2) :
    subcubeCombine (supportCoords δ) (fun i ↦ δ i.1) 0 = δ := by
  ext i; by_cases hi : i ∈ supportCoords δ
  · simp [hi]
  · have hzero : δ i = 0 := by simpa [supportCoords] using hi
    simp [hi, hzero]

private lemma restrict_supportCoords_ne_zero {n : ℕ} {δ : Fin n → ZMod 2} (hδ : δ ≠ 0) :
    (fun i : ↥(supportCoords δ) ↦ δ i.1) ≠ 0 :=
  fun h0 ↦ hδ (by rw [← subcubeCombine_supportCoords δ, h0, subcubeCombine_zero])

/-! ### 1. Restriction Walsh–Fourier Coefficients & Parseval on Restrictions -/

section RestrictionFourier
variable {n : ℕ}

/-- Walsh–Fourier coefficient of a subcube restriction `restrictSubcube f S z` expanded over the
complementary coordinates `Sᶜ`. -/
theorem fourierCoeff_restrictSubcube (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n))
    (z : ↥Sᶜ → ZMod 2) (γ : ↥S → ZMod 2) :
    fourierCoeff (restrictSubcube f S z) γ =
      ∑ δ : ↥Sᶜ → ZMod 2, fourierCoeff f (subcubeCombine S γ δ) * fourierChar δ z := by
  have hcoeff : ∀ δ : ↥Sᶜ → ZMod 2, fourierCoeff f (subcubeCombine S γ δ) =
      𝔼 x : ↥S → ZMod 2,
        fourierCoeff (fun y : ↥Sᶜ → ZMod 2 ↦ f (subcubeCombine S x y) * fourierChar γ x) δ := by
    intro δ; rw [fourierCoeff_apply, expect_subcubeCombine S]; congr 1; ext x
    rw [fourierCoeff_apply]; congr 1; ext y; rw [fourierChar_subcubeCombine]; ring
  simp_rw [hcoeff, Finset.expect_mul, ← expect_sum_comm]
  rw [fourierCoeff_apply]; congr 1; ext x
  rw [sum_fourierCoeff_mul_fourierChar, restrictSubcube_apply]

/-- Expectation over `z : ↥Sᶜ → ZMod 2` of `(fourierCoeff (restrictSubcube f S z) γ)^2` equals the
sum of squared Walsh–Fourier coefficients `∑ δ, (fourierCoeff f (subcubeCombine S γ δ))^2`. -/
theorem expect_fourierCoeff_restrictSubcube_sq (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n))
    (γ : ↥S → ZMod 2) :
    (𝔼 z : ↥Sᶜ → ZMod 2, (fourierCoeff (restrictSubcube f S z) γ) ^ 2) =
      ∑ δ : ↥Sᶜ → ZMod 2, (fourierCoeff f (subcubeCombine S γ δ)) ^ 2 := by
  simp_rw [fourierCoeff_restrictSubcube, sq, Finset.sum_mul, Finset.mul_sum]
  rw [expect_sum_comm]; refine Finset.sum_congr rfl fun δ₁ _ ↦ ?_
  rw [expect_sum_comm]
  have hterm : ∀ δ₂ : ↥Sᶜ → ZMod 2,
      (𝔼 z : ↥Sᶜ → ZMod 2, fourierCoeff f (subcubeCombine S γ δ₁) * fourierChar δ₁ z *
          (fourierCoeff f (subcubeCombine S γ δ₂) * fourierChar δ₂ z)) =
        if δ₁ = δ₂ then
          fourierCoeff f (subcubeCombine S γ δ₁) * fourierCoeff f (subcubeCombine S γ δ₂)
        else 0 := fun δ₂ ↦ by
    have rearr : ∀ z : ↥Sᶜ → ZMod 2,
        fourierCoeff f (subcubeCombine S γ δ₁) * fourierChar δ₁ z *
            (fourierCoeff f (subcubeCombine S γ δ₂) * fourierChar δ₂ z) =
          (fourierCoeff f (subcubeCombine S γ δ₁) * fourierCoeff f (subcubeCombine S γ δ₂)) *
            (fourierChar δ₁ z * fourierChar δ₂ z) := fun _ ↦ by ring
    simp_rw [rearr, ← Finset.mul_expect, expect_fourierChar_mul]; split_ifs <;> ring
  simp only [hterm, Finset.sum_ite_eq Finset.univ δ₁, Finset.mem_univ, ↓reduceIte]

/-- Expectation over `z : ↥Sᶜ → ZMod 2` of `(fourierCoeff (restrictSubcube f S z) γ)^2` equals the
spectral mass of `f` on the complementary subcube `C(Sᶜ, γ)`. -/
theorem expect_fourierCoeff_restrictSubcube_sq_eq_spectralMass (f : (Fin n → ZMod 2) → ℝ)
    (S : Finset (Fin n)) (γ : ↥S → ZMod 2) :
    (𝔼 z : ↥Sᶜ → ZMod 2, (fourierCoeff (restrictSubcube f S z) γ) ^ 2) =
      spectralMass f (subcube Sᶜ (fun i : ↥Sᶜᶜ ↦ γ ⟨i.1, by simpa using i.2⟩)) := by
  rw [expect_fourierCoeff_restrictSubcube_sq, spectralMass_subcube_compl]

/-! ### 2. Balanced Influences Implies Spectral Discrepancy (`INF → SD`) -/

/-- Exponential-sum representation of the indicator of membership in `subcube S z₀`. -/
theorem subcube_indicator_eq_expect_fourierChar (S : Finset (Fin n)) (z₀ : ↥Sᶜ → ZMod 2)
    (γ : Fin n → ZMod 2) :
    (if γ ∈ subcube S z₀ then (1 : ℝ) else 0) =
      𝔼 v : ↥Sᶜ → ZMod 2, fourierChar v (fun j ↦ γ j.1) * fourierChar v z₀ := by
  have hcomm : ∀ v : ↥Sᶜ → ZMod 2, fourierChar v (fun j ↦ γ j.1) * fourierChar v z₀ =
      fourierChar (fun j ↦ γ j.1) v * fourierChar z₀ v := fun v ↦ by
    rw [fourierChar_comm v (fun j ↦ γ j.1), fourierChar_comm v z₀]
  simp_rw [hcomm, expect_fourierChar_mul]
  have hmem : γ ∈ subcube S z₀ ↔ (fun j : ↥Sᶜ ↦ γ j.1) = z₀ := by
    rw [mem_subcube_iff, funext_iff]
    exact ⟨fun h ⟨i, hi⟩ ↦ h i (Finset.mem_compl.mp hi),
      fun h i hi ↦ h ⟨i, Finset.mem_compl.mpr hi⟩⟩
  by_cases h : (fun j : ↥Sᶜ ↦ γ j.1) = z₀
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hmem.mp h), ite_eq_right h]

/-- Spectral mass on `subcube S z₀` expressed as a character-weighted expectation of the
self-convolution `boolConv f f` on `Sᶜ`. -/
theorem spectralMass_subcube_eq_expect_boolConv (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n))
    (z₀ : ↥Sᶜ → ZMod 2) :
    spectralMass f (subcube S z₀) =
      𝔼 v : ↥Sᶜ → ZMod 2, fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v) := by
  rw [spectralMass_apply]
  have hmul : ∀ γ : Fin n → ZMod 2,
      (if γ ∈ subcube S z₀ then (fourierCoeff f γ) ^ 2 else 0) =
        (fourierCoeff f γ) ^ 2 * (if γ ∈ subcube S z₀ then (1 : ℝ) else 0) := fun _ ↦ by
    split_ifs <;> ring
  trans ∑ γ : Fin n → ZMod 2, (fourierCoeff f γ) ^ 2 * (if γ ∈ subcube S z₀ then (1 : ℝ) else 0)
  · simp_rw [← hmul]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  · simp_rw [subcube_indicator_eq_expect_fourierChar, Finset.mul_expect, ← expect_sum_comm]
    congr 1; ext v; rw [boolConv_self_eq_sum_fourierCoeff_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hγ : γ = subcubeCombine S (fun i ↦ γ i.1) (fun j ↦ γ j.1) := by
      ext i; by_cases hi : i ∈ S <;> simp [hi]
    have hch : fourierChar γ (subcubeCombine S 0 v) = fourierChar v (fun j ↦ γ j.1) := by
      conv_lhs => rw [hγ]
      rw [fourierChar_subcubeCombine, fourierChar_zero_right, one_mul, fourierChar_comm]
    rw [hch]; ring

/-- If `f` satisfies `HasBalancedInfluences d (ε / 2) f` with `0 < ε`, then `f` satisfies
`HasSpectralDiscrepancy d ε f`. -/
theorem HasBalancedInfluences.hasSpectralDiscrepancy {d : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : 0 < ε) (h : HasBalancedInfluences d (ε / 2) f) : HasSpectralDiscrepancy d ε f := by
  rcases hasBalancedInfluences_iff.mp h with ⟨hf, hf0, hinf⟩
  refine hasSpectralDiscrepancy_iff.mpr ⟨hf, hf0, fun S z₀ hS ↦ ?_⟩
  rw [spectralMass_subcube_eq_expect_boolConv, two_zpow_card_sub_eq_inv_compl,
    Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (↥Sᶜ → ZMod 2) : ℝ) = (2 : ℝ) ^ Sᶜ.card := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Sᶜ.card := by positivity
  rw [hcard, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ↥Sᶜ → ZMod 2)),
    fourierChar_zero_left, subcubeCombine_zero, hf.boolConv_self_zero, one_mul]
  have hdiff : (1 + ∑ v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0,
        fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v)) / (2 : ℝ) ^ Sᶜ.card -
      ((2 : ℝ) ^ Sᶜ.card)⁻¹ =
      (∑ v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0,
        fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v)) / (2 : ℝ) ^ Sᶜ.card := by
    have hne : ((2 : ℝ) ^ Sᶜ.card) ≠ 0 := hpos.ne'; field_simp; ring
  rw [hdiff, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have hterm_le : ∀ v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0,
      |fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v)| ≤ ε := fun v hv ↦ by
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have hcomb0 : subcubeCombine S 0 v ≠ 0 := fun hc ↦ hv0 <| by
      ext ⟨i, hi⟩; simpa [Finset.mem_compl.mp hi] using congrFun hc i
    have hSc_le : Sᶜ.card ≤ d := by
      have hcompl := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hcompl; omega
    have hnorm : hammingNorm (subcubeCombine S 0 v) ≤ d := by
      rw [hammingNorm_subcubeCombine_zero_left]
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_coe]; exact hSc_le)
    have hdir := hinf (subcubeCombine S 0 v) hcomb0 hnorm
    rw [abs_mul, abs_fourierChar, one_mul, hf.boolConv_self_eq_one_sub_two_dirInfluence]
    have heq : 1 - 2 * dirInfluence (subcubeCombine S 0 v) f =
        -(2 * (dirInfluence (subcubeCombine S 0 v) f - 1 / 2)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have herase_card : (((Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0).card : ℝ) ≤
      (2 : ℝ) ^ Sᶜ.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, hcard, Nat.cast_one]
  calc |∑ v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0,
          fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v)|
      ≤ ∑ v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0,
          |fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0, ε := Finset.sum_le_sum hterm_le
    _ = (((Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0).card : ℝ) * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ Sᶜ.card - 1) * ε := mul_le_mul_of_nonneg_right herase_card hε.le
    _ < ε * (2 : ℝ) ^ Sᶜ.card := by linarith

/-! ### 3. Spectral Discrepancy Implies Restriction Fourier (`SD → RF`) -/

/-- If `f` satisfies `HasSpectralDiscrepancy d ε f`, then `f` satisfies
`HasRestrictionFourier d ε f`. -/
theorem HasSpectralDiscrepancy.hasRestrictionFourier {d : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (h : HasSpectralDiscrepancy d ε f) : HasRestrictionFourier d ε f := by
  rcases hasSpectralDiscrepancy_iff.mp h with ⟨hf, hf0, hsd⟩
  refine hasRestrictionFourier_iff.mpr ⟨hf, hf0, fun S hS γ ↦ ?_⟩
  rw [expect_fourierCoeff_restrictSubcube_sq_eq_spectralMass, ← two_zpow_compl_card_sub_eq_inv]
  refine hsd Sᶜ (fun i : ↥Sᶜᶜ ↦ γ ⟨i.1, by simpa using i.2⟩) ?_
  have hcompl := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hcompl; omega

/-! ### 4. Restriction Fourier Implies Restriction Convolution (`RF → RC`) -/

/-- If `f` satisfies `HasRestrictionFourier d (ε / 2^d) f`, then `f` satisfies
`HasRestrictionConvolution d ε f`. -/
theorem HasRestrictionFourier.hasRestrictionConvolution {d : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (h : HasRestrictionFourier d (ε / (2 : ℝ) ^ d) f) : HasRestrictionConvolution d ε f := by
  rcases hasRestrictionFourier_iff.mp h with ⟨hf, hf0, hrf⟩
  refine hasRestrictionConvolution_iff.mpr ⟨hf, hf0, fun S hS x ↦ ?_⟩
  have hconv : (𝔼 z : ↥Sᶜ → ZMod 2, boolConv (restrictSubcube f S z) (restrictSubcube f S z) x) =
      ∑ δ : ↥S → ZMod 2,
        (𝔼 z : ↥Sᶜ → ZMod 2, (fourierCoeff (restrictSubcube f S z) δ) ^ 2) *
          fourierChar δ x := by
    simp_rw [boolConv_self_eq_sum_fourierCoeff_sq, expect_sum_comm, Finset.expect_mul]
  have hcard : (Fintype.card (↥S → ZMod 2) : ℝ) = (2 : ℝ) ^ S.card := by simp [ZMod.card]
  have hind : (if x = 0 then (1 : ℝ) else 0) =
      ∑ δ : ↥S → ZMod 2, ((2 : ℝ) ^ S.card)⁻¹ * fourierChar δ x := by
    rw [← expect_fourierChar x, Fintype.expect_eq_sum_div_card, hcard, div_eq_inv_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ ↦ by rw [fourierChar_comm]
  rw [hconv, hind, ← Finset.sum_sub_distrib]
  have hsub : ∀ δ : ↥S → ZMod 2,
      (𝔼 z : ↥Sᶜ → ZMod 2, (fourierCoeff (restrictSubcube f S z) δ) ^ 2) * fourierChar δ x -
        ((2 : ℝ) ^ S.card)⁻¹ * fourierChar δ x =
        ((𝔼 z : ↥Sᶜ → ZMod 2, (fourierCoeff (restrictSubcube f S z) δ) ^ 2) -
          ((2 : ℝ) ^ S.card)⁻¹) * fourierChar δ x := fun _ ↦ by ring
  simp_rw [hsub]
  have hε_pos : 0 < ε := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp
    ((abs_nonneg _).trans_lt (hrf S hS 0))
  have hpow : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hS
  calc |∑ δ : ↥S → ZMod 2,
          ((𝔼 z : ↥Sᶜ → ZMod 2, (fourierCoeff (restrictSubcube f S z) δ) ^ 2) -
            ((2 : ℝ) ^ S.card)⁻¹) * fourierChar δ x|
      ≤ ∑ δ : ↥S → ZMod 2,
          |((𝔼 z : ↥Sᶜ → ZMod 2, (fourierCoeff (restrictSubcube f S z) δ) ^ 2) -
            ((2 : ℝ) ^ S.card)⁻¹) * fourierChar δ x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ δ : ↥S → ZMod 2,
          |(𝔼 z : ↥Sᶜ → ZMod 2, (fourierCoeff (restrictSubcube f S z) δ) ^ 2) -
            ((2 : ℝ) ^ S.card)⁻¹| :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_fourierChar, mul_one]
    _ < ∑ _δ : ↥S → ZMod 2, (ε / (2 : ℝ) ^ d) :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ fun δ _ ↦ hrf S hS δ
    _ = (2 : ℝ) ^ S.card * (ε / (2 : ℝ) ^ d) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    _ ≤ (2 : ℝ) ^ d * (ε / (2 : ℝ) ^ d) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### 5. Restriction Convolution Implies Restriction Influences (`RC → RI`) -/

/-- If `f` satisfies `HasRestrictionConvolution d (2 * ε) f`, then `f` satisfies
`HasRestrictionInfluences d ε f`. -/
theorem HasRestrictionConvolution.hasRestrictionInfluences {d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (h : HasRestrictionConvolution d (2 * ε) f) :
    HasRestrictionInfluences d ε f := by
  rcases hasRestrictionConvolution_iff.mp h with ⟨hf, hf0, hrc⟩
  refine hasRestrictionInfluences_iff.mpr ⟨hf, hf0, fun S hS γ hγ ↦ ?_⟩
  have hrel : ∀ z : ↥Sᶜ → ZMod 2, dirInfluence γ (restrictSubcube f S z) =
      (1 : ℝ) / 2 - (1 / 2) * boolConv (restrictSubcube f S z) (restrictSubcube f S z) γ :=
    fun z ↦ by rw [(hf.restrictSubcube S z).dirInfluence_eq_one_sub_boolConv_self_div_two]; ring
  simp_rw [hrel, Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect]
  have hsub : (1 : ℝ) / 2 - 1 / 2 *
        (𝔼 z : ↥Sᶜ → ZMod 2, boolConv (restrictSubcube f S z) (restrictSubcube f S z) γ) -
      1 / 2 =
      -(1 / 2 * (𝔼 z : ↥Sᶜ → ZMod 2,
        boolConv (restrictSubcube f S z) (restrictSubcube f S z) γ)) := by ring
  rw [hsub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hbound := hrc S hS γ; rw [ite_eq_right hγ, sub_zero] at hbound; linarith

/-! ### 6. Restriction Influences Implies Balanced Influences (`RI → INF`) -/

/-- Uniform expectation of `dirInfluence γ (restrictSubcube f S z)` over `z : ↥Sᶜ → ZMod 2` equals
`dirInfluence (subcubeCombine S γ 0) f`. -/
theorem expect_dirInfluence_restrictSubcube (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n))
    (γ : ↥S → ZMod 2) :
    (𝔼 z : ↥Sᶜ → ZMod 2, dirInfluence γ (restrictSubcube f S z)) =
      dirInfluence (subcubeCombine S γ 0) f := by
  classical
  simp_rw [dirInfluence_def]; rw [expect_comm, expect_subcubeCombine S]
  congr 1; ext x; congr 1; ext z
  have hadd : subcubeCombine S x z + subcubeCombine S γ 0 = subcubeCombine S (x + γ) z := by
    rw [← subcubeCombine_add, add_zero]
  exact if_ctx_congr (by rw [hadd, restrictSubcube_apply, restrictSubcube_apply])
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- If `f` satisfies `HasRestrictionInfluences d ε f`, then `f` satisfies
`HasBalancedInfluences d ε f`. -/
theorem HasRestrictionInfluences.hasBalancedInfluences {d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (h : HasRestrictionInfluences d ε f) :
    HasBalancedInfluences d ε f := by
  rcases hasRestrictionInfluences_iff.mp h with ⟨hf, hf0, hri⟩
  refine hasBalancedInfluences_iff.mpr ⟨hf, hf0, fun δ hδ0 hδ ↦ ?_⟩
  let S := supportCoords δ
  rw [← subcubeCombine_supportCoords δ, ← expect_dirInfluence_restrictSubcube]
  exact hri S ((card_supportCoords δ).trans_le hδ) (fun i ↦ δ i.1)
    (restrict_supportCoords_ne_zero hδ0)

/-! ### 7. Bipartite Cayley Common Neighbors & Implications to `LSR` -/

/-- Exact common-neighbor discrepancy in `bipartiteCayleyGraph f` for `{1, -1}`-valued `f`: the
deviation from `cayleyP f` equals `boolConv f f (u + v) / 4`. -/
theorem commonNeighbors_div_sub_cayleyP {f : (Fin n → ZMod 2) → ℝ} (hf : IsBoolPM f)
    (u v : Fin n → ZMod 2) :
    (((bipartiteCayleyGraph f).neighborFinset (Sum.inl u) ∩
        (bipartiteCayleyGraph f).neighborFinset (Sum.inl v)).card : ℝ) / (2 : ℝ) ^ n -
      cayleyP f = boolConv f f (u + v) / 4 := by
  classical
  rw [commonNeighbors_bipartiteCayleyGraph_inl_card]
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by simp [ZMod.card]
  have hexp : (((@Finset.filter (Fin n → ZMod 2) (fun c ↦ f (u + c) = -1 ∧ f (v + c) = -1)
        (Classical.decPred _) Finset.univ).card : ℝ) / (2 : ℝ) ^ n) =
      𝔼 c : Fin n → ZMod 2, if f (u + c) = -1 ∧ f (v + c) = -1 then (1 : ℝ) else 0 := by
    rw [Fintype.expect_eq_sum_div_card, hcard, Finset.sum_boole]; congr 3; ext c; simp
  have hpt : ∀ c : Fin n → ZMod 2,
      (if f (u + c) = -1 ∧ f (v + c) = -1 then (1 : ℝ) else 0) =
        ((1 : ℝ) / 4 - (1 / 4) * f (u + c)) -
          (1 / 4) * f (v + c) + (1 / 4) * (f (u + c) * f (v + c)) := fun c ↦ by
    rcases isBoolPM_iff.mp hf (u + c) with huc | huc <;>
      rcases isBoolPM_iff.mp hf (v + c) with hvc | hvc <;> (rw [huc, hvc]; norm_num)
  have hshift : ∀ w : Fin n → ZMod 2, (𝔼 c : Fin n → ZMod 2, f (w + c)) = fourierCoeff f 0 :=
    fun w ↦ by
      rw [fourierCoeff_zero_right]
      exact Fintype.expect_equiv (Equiv.addLeft w) (fun c ↦ f (w + c)) f fun _ ↦ rfl
  have hprod : (𝔼 c : Fin n → ZMod 2, f (u + c) * f (v + c)) = boolConv f f (u + v) := by
    rw [boolConv_apply]
    refine Fintype.expect_equiv (Equiv.addLeft v)
      (fun c ↦ f (u + c) * f (v + c)) (fun y ↦ f (u + v + y) * f y) fun c ↦ ?_
    dsimp; rw [add_assoc u v (v + c), ← add_assoc v v c, pi_zmod2_add_self, zero_add]
  rw [hexp]; simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const, ← Finset.mul_expect, hshift u, hshift v, hprod, cayleyP_apply]; ring

/-- Uniform expectation of the restricted self-convolution over `z : ↥Sᶜ → ZMod 2` equals
`boolConv f f (subcubeCombine S γ 0)`. -/
theorem expect_boolConv_self_restrictSubcube (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n))
    (γ : ↥S → ZMod 2) :
    (𝔼 z : ↥Sᶜ → ZMod 2, boolConv (restrictSubcube f S z) (restrictSubcube f S z) γ) =
      boolConv f f (subcubeCombine S γ 0) := by
  simp_rw [boolConv_apply, restrictSubcube_apply]; rw [expect_comm, expect_subcubeCombine S]
  congr 1; ext w; congr 1; ext z; rw [← subcubeCombine_add, zero_add]

/-- If `f` satisfies `HasRestrictionConvolution d (4 * ε) f`, then `f` satisfies
`HasLocalStrongRegularity d ε f`. -/
theorem HasRestrictionConvolution.hasLocalStrongRegularity {d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (h : HasRestrictionConvolution d (4 * ε) f) :
    HasLocalStrongRegularity d ε f := by
  rcases hasRestrictionConvolution_iff.mp h with ⟨hf, hf0, hrc⟩
  refine hasLocalStrongRegularity_iff.mpr ⟨hf, hf0, fun u v huv hd ↦ ?_⟩
  let δ := u + v
  have hδ0 : δ ≠ 0 := fun h0 ↦ huv (pi_zmod2_add_eq_zero_iff.mp h0)
  have hScard : (supportCoords δ).card ≤ d :=
    (card_supportCoords δ).trans_le ((hammingNorm_add_eq_hammingDist u v).trans_le hd)
  have hbound := hrc (supportCoords δ) hScard (fun i ↦ δ i.1)
  rw [ite_eq_right (restrict_supportCoords_ne_zero hδ0), sub_zero,
    expect_boolConv_self_restrictSubcube, subcubeCombine_supportCoords] at hbound
  rw [commonNeighbors_div_sub_cayleyP hf u v, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- If `f` satisfies `HasBalancedInfluences d (2 * ε) f`, then `f` satisfies
`HasLocalStrongRegularity d ε f`. -/
theorem HasBalancedInfluences.hasLocalStrongRegularity {d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (h : HasBalancedInfluences d (2 * ε) f) :
    HasLocalStrongRegularity d ε f := by
  rcases hasBalancedInfluences_iff.mp h with ⟨hf, hf0, hinf⟩
  refine hasLocalStrongRegularity_iff.mpr ⟨hf, hf0, fun u v huv hd ↦ ?_⟩
  have hdir := hinf (u + v) (fun h0 ↦ huv (pi_zmod2_add_eq_zero_iff.mp h0))
    ((hammingNorm_add_eq_hammingDist u v).trans_le hd)
  rw [commonNeighbors_div_sub_cayleyP hf u v, hf.boolConv_self_eq_one_sub_two_dirInfluence]
  have heq : (1 - 2 * dirInfluence (u + v) f) / 4 =
      -(1 / 2 * (dirInfluence (u + v) f - 1 / 2)) := by ring
  rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith

/-- If `f` satisfies `HasBalancedInfluences d (4 * ε) f`, then `f` satisfies
`HasLocalStrongRegularity d (2 * ε) f`. -/
theorem HasBalancedInfluences.hasLocalStrongRegularity_four {d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (h : HasBalancedInfluences d (4 * ε) f) :
    HasLocalStrongRegularity d (2 * ε) f := by
  have heq : 4 * ε = 2 * (2 * ε) := by ring
  rw [heq] at h; exact h.hasLocalStrongRegularity

/-! ### 8. Errata Counterexamples -/

/-- No Boolean function satisfies `HasUnrestrictedLSR k ε f` when `ε ≤ 1 / 4`, because evaluating
at `u = 0` and `v = 0` gives discrepancy `1 / 4`. -/
theorem not_hasUnrestrictedLSR (k : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 4) (f : (Fin n → ZMod 2) → ℝ) :
    ¬ HasUnrestrictedLSR k ε f := by
  intro h
  have hf : IsBoolPM f := (hasUnrestrictedLSR_iff.mp h).1
  have h0 := (hasUnrestrictedLSR_iff.mp h).2.2 0 0 (by simp)
  rw [commonNeighbors_div_sub_cayleyP hf 0 0, pi_zmod2_add_self, hf.boolConv_self_zero] at h0
  norm_num at h0; linarith

end RestrictionFourier

/-- Counterexample showing that `HasBalancedInfluences d (4 * ε) f` does not imply
`HasLocalStrongRegularity d ε f` at `n = 2`, `d = 1`, `ε = 1 / 5`. -/
theorem counterexample_inf_four_eps_not_lsr :
    ∃ f : (Fin 2 → ZMod 2) → ℝ,
      HasBalancedInfluences 1 (4 * (1 / 5)) f ∧ ¬ HasLocalStrongRegularity 1 (1 / 5) f := by
  let e₀ : Fin 2 → ZMod 2 := Pi.single 0 1
  let e₁ : Fin 2 → ZMod 2 := Pi.single 1 1
  refine ⟨fourierChar e₀, ?_, ?_⟩
  · refine hasBalancedInfluences_iff.mpr ⟨isBoolPM_fourierChar e₀, ?_, fun _ _ _ ↦ ?_⟩
    · have he₀ : e₀ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [e₀] at h0
      rw [fourierCoeff_fourierChar, ite_eq_right he₀]; norm_num
    · rw [dirInfluence_fourierChar]; split_ifs <;> norm_num
  · intro hlsr
    have he₁_ne : (0 : Fin 2 → ZMod 2) ≠ e₁ := fun h ↦ by have h1 := congrFun h 1; simp [e₁] at h1
    have hdist : hammingDist (0 : Fin 2 → ZMod 2) e₁ ≤ 1 := by rw [hammingDist_zero_left]; decide
    have hbound := (hasLocalStrongRegularity_iff.mp hlsr).2.2 0 e₁ he₁_ne hdist
    rw [commonNeighbors_div_sub_cayleyP (isBoolPM_fourierChar e₀) 0 e₁, zero_add,
      (isBoolPM_fourierChar e₀).boolConv_self_eq_one_sub_two_dirInfluence,
      dirInfluence_fourierChar, ite_eq_left (by decide : e₀ ⬝ᵥ e₁ = 0)] at hbound
    norm_num at hbound

/-! ### 9. Uniform Quasi-Random Implications & Analytic Equivalence Cycle -/

/-- Uniform quasi-random implication `INF → SD`. -/
theorem quasiRandomImplies_inf_sd :
    QuasiRandomImplies (@HasBalancedInfluences) (@HasSpectralDiscrepancy) := by
  rw [quasiRandomImplies_def]
  exact fun _ _ ε hε ↦ ⟨ε / 2, half_pos hε, fun _ _ hf ↦ hf.hasSpectralDiscrepancy hε⟩

/-- Uniform quasi-random implication `SD → RF`. -/
theorem quasiRandomImplies_sd_rf :
    QuasiRandomImplies (@HasSpectralDiscrepancy) (@HasRestrictionFourier) := by
  rw [quasiRandomImplies_def]
  exact fun _ _ ε hε ↦ ⟨ε, hε, fun _ _ hf ↦ hf.hasRestrictionFourier⟩

/-- Uniform quasi-random implication `RF → RC`. -/
theorem quasiRandomImplies_rf_rc :
    QuasiRandomImplies (@HasRestrictionFourier) (@HasRestrictionConvolution) := by
  rw [quasiRandomImplies_def]
  exact fun d _ ε hε ↦ ⟨ε / (2 : ℝ) ^ d, by positivity, fun _ _ hf ↦ hf.hasRestrictionConvolution⟩

/-- Uniform quasi-random implication `RC → RI`. -/
theorem quasiRandomImplies_rc_ri :
    QuasiRandomImplies (@HasRestrictionConvolution) (@HasRestrictionInfluences) := by
  rw [quasiRandomImplies_def]
  exact fun _ _ ε hε ↦ ⟨2 * ε, by positivity, fun _ _ hf ↦ hf.hasRestrictionInfluences⟩

/-- Uniform quasi-random implication `RI → INF`. -/
theorem quasiRandomImplies_ri_inf :
    QuasiRandomImplies (@HasRestrictionInfluences) (@HasBalancedInfluences) := by
  rw [quasiRandomImplies_def]
  exact fun _ _ ε hε ↦ ⟨ε, hε, fun _ _ hf ↦ hf.hasBalancedInfluences⟩

/-- Uniform quasi-random implication `RC → LSR`. -/
theorem quasiRandomImplies_rc_lsr :
    QuasiRandomImplies (@HasRestrictionConvolution) (@HasLocalStrongRegularity) := by
  rw [quasiRandomImplies_def]
  exact fun _ _ ε hε ↦ ⟨4 * ε, by positivity, fun _ _ hf ↦ hf.hasLocalStrongRegularity⟩

/-- Uniform quasi-random implication `INF → LSR`. -/
theorem quasiRandomImplies_inf_lsr :
    QuasiRandomImplies (@HasBalancedInfluences) (@HasLocalStrongRegularity) := by
  rw [quasiRandomImplies_def]
  exact fun _ _ ε hε ↦ ⟨2 * ε, by positivity, fun _ _ hf ↦ hf.hasLocalStrongRegularity⟩

/-- Uniform quasi-random equivalence `INF ⇔ SD`. -/
theorem quasiRandomEquiv_inf_sd :
    QuasiRandomEquiv (@HasBalancedInfluences) (@HasSpectralDiscrepancy) := by
  rw [quasiRandomEquiv_def]
  exact ⟨quasiRandomImplies_inf_sd, quasiRandomImplies_sd_rf.trans
    (quasiRandomImplies_rf_rc.trans (quasiRandomImplies_rc_ri.trans quasiRandomImplies_ri_inf))⟩

/-- Uniform quasi-random equivalence `INF ⇔ RF`. -/
theorem quasiRandomEquiv_inf_rf :
    QuasiRandomEquiv (@HasBalancedInfluences) (@HasRestrictionFourier) := by
  rw [quasiRandomEquiv_def]
  exact ⟨quasiRandomImplies_inf_sd.trans quasiRandomImplies_sd_rf,
    quasiRandomImplies_rf_rc.trans (quasiRandomImplies_rc_ri.trans quasiRandomImplies_ri_inf)⟩

/-- Uniform quasi-random equivalence `INF ⇔ RC`. -/
theorem quasiRandomEquiv_inf_rc :
    QuasiRandomEquiv (@HasBalancedInfluences) (@HasRestrictionConvolution) := by
  rw [quasiRandomEquiv_def]
  exact ⟨quasiRandomImplies_inf_sd.trans
      (quasiRandomImplies_sd_rf.trans quasiRandomImplies_rf_rc),
    quasiRandomImplies_rc_ri.trans quasiRandomImplies_ri_inf⟩

/-- Uniform quasi-random equivalence `INF ⇔ RI`. -/
theorem quasiRandomEquiv_inf_ri :
    QuasiRandomEquiv (@HasBalancedInfluences) (@HasRestrictionInfluences) := by
  rw [quasiRandomEquiv_def]
  exact ⟨quasiRandomImplies_inf_sd.trans (quasiRandomImplies_sd_rf.trans
    (quasiRandomImplies_rf_rc.trans quasiRandomImplies_rc_ri)), quasiRandomImplies_ri_inf⟩

end Papers.arxiv_2209_03573
