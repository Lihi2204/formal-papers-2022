module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Tallman, Mike West, "On Entropic
   Tilting and Predictive Conditioning", arXiv:2207.10013 (v1),
   https://arxiv.org/abs/2207.10013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2207_10013.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Csiszár–Pythagorean Proof and Maximum Entropy Equivalence

This module formalizes Section 2.5 (`ET.tex` lines 264–277) and Section 1.8 (`ET.tex`
lines 162–172) of Tallman and West, *On Entropic Tilting and Predictive Conditioning*
(`arXiv:2207.10013v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **General Csiszár / Pythagorean proof (§2.5)**:
   `klDiv g p = klDiv g (scoreTiltedMeasure p score τ) + klDiv (scoreTiltedMeasure p score τ) p` via
   `TauCeti.klDiv_eq_klDiv_add_klDiv`, yielding global KL optimality and uniqueness of
   `scoreTiltedMeasure`.
2. **Entropic tilting and MaxEnt equivalence (§1.8)**: equivalence of KL minimization under a
   uniform baseline with maximizing `shannonEntropyReal` in the discrete case and
   `relDiffEntropy` in the general finite-reference case.

## Source correspondence

- `ET.tex` §1.8 (lines 162–172) and §2.5 (lines 264–277).
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2207_10013

/-! ### §2.5 General Csiszár / Pythagorean Proof -/

section CsiszarPythagorean

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- **Csiszár–Pythagorean identity for Entropic Tilting** (`ET.tex` §2.5, lines 267–274):
for any probability measure $g$ matching the tilted expected score along $\boldsymbol{\tau}$
whenever $g \ll p$,
$\mathrm{KL}_{p \mid g} = \mathrm{KL}_{f_\tau \mid g} + \mathrm{KL}_{p \mid f_\tau}$. -/
theorem klDiv_eq_klDiv_scoreTiltedMeasure_add {p g : Measure Ω}
    [IsProbabilityMeasure p] [IsProbabilityMeasure g]
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint_f : Integrable score (scoreTiltedMeasure p score τ))
    (hmoment : g ≪ p →
      Integrable (fun y ↦ ⟪τ, score y⟫_ℝ) g ∧
        ∫ y, ⟪τ, score y⟫_ℝ ∂g = ⟪τ, scoreMean p score τ⟫_ℝ) :
    klDiv g p =
      klDiv g (scoreTiltedMeasure p score τ) + klDiv (scoreTiltedMeasure p score τ) p := by
  set f := scoreTiltedMeasure p score τ
  have _ : IsProbabilityMeasure f := isProbabilityMeasure_scoreTiltedMeasure hτ
  have hac_fp : f ≪ p := (scoreTiltedMeasure_ac_and_symm hτ).1
  have hac_pf : p ≪ f := (scoreTiltedMeasure_ac_and_symm hτ).2
  by_cases hgp : g ≪ p
  · obtain ⟨hint_g_inner, hmean_g⟩ := hmoment hgp
    have hgf : g ≪ f := hgp.trans hac_pf
    have hllr_ae_p : llr f p =ᵐ[p] fun y ↦ ⟪τ, score y⟫_ℝ - scoreCumulant p score τ :=
      llr_scoreTiltedMeasure hτ
    have hllr_ae_g : llr f p =ᵐ[g] fun y ↦ ⟪τ, score y⟫_ℝ - scoreCumulant p score τ :=
      hgp.ae_le hllr_ae_p
    have hllr_ae_f : llr f p =ᵐ[f] fun y ↦ ⟪τ, score y⟫_ℝ - scoreCumulant p score τ :=
      llr_scoreTiltedMeasure_ae_tilted hτ
    have hint_llr_g : Integrable (llr f p) g :=
      (integrable_congr hllr_ae_g).2 (hint_g_inner.sub (integrable_const _))
    have hint_llr_f : Integrable (llr f p) f :=
      (integrable_congr hllr_ae_f).2
        ((show Integrable (fun y ↦ ⟪τ, score y⟫_ℝ) f from
          (innerSL ℝ τ).integrable_comp hint_f).sub (integrable_const _))
    have heq_int : ∫ y, llr f p y ∂g = ∫ y, llr f p y ∂f := by
      have hint_f_inner : Integrable (fun y ↦ ⟪τ, score y⟫_ℝ) f :=
        (innerSL ℝ τ).integrable_comp hint_f
      have hcomp : ∫ y, ⟪τ, score y⟫_ℝ ∂f = ⟪τ, scoreMean p score τ⟫_ℝ := by
        simpa [scoreMean_def] using (innerSL ℝ τ).integral_comp_comm hint_f
      rw [integral_congr_ae hllr_ae_g, integral_congr_ae hllr_ae_f,
        integral_sub hint_g_inner (integrable_const _),
        integral_sub hint_f_inner (integrable_const _),
        integral_const, integral_const, probReal_univ, probReal_univ,
        hmean_g, hcomp]
    exact TauCeti.klDiv_eq_klDiv_add_klDiv hgf hac_fp hint_llr_g hint_llr_f heq_int
  · have hngf : ¬ (g ≪ f) := fun hgf ↦ hgp (hgf.trans hac_fp)
    rw [klDiv_of_not_ac hgp, klDiv_of_not_ac hngf, top_add]

/-- Csiszár–Pythagorean identity under full moment feasibility
$E_g[\mathbf{s}(y)] = E_{f_\tau}[\mathbf{s}(y)]$. -/
theorem klDiv_eq_klDiv_scoreTiltedMeasure_add_of_integral_eq {p g : Measure Ω}
    [IsProbabilityMeasure p] [IsProbabilityMeasure g]
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint_f : Integrable score (scoreTiltedMeasure p score τ))
    (hint_g : Integrable score g)
    (hmoment : ∫ y, score y ∂g = scoreMean p score τ) :
    klDiv g p =
      klDiv g (scoreTiltedMeasure p score τ) + klDiv (scoreTiltedMeasure p score τ) p := by
  refine klDiv_eq_klDiv_scoreTiltedMeasure_add hτ hint_f fun _ ↦
    ⟨(innerSL ℝ τ).integrable_comp hint_g, ?_⟩
  have hcomm : ∫ y, ⟪τ, score y⟫_ℝ ∂g = ⟪τ, ∫ y, score y ∂g⟫_ℝ :=
    (innerSL ℝ τ).integral_comp_comm hint_g
  rw [hcomm, hmoment]

/-- Global KL optimality of `scoreTiltedMeasure` (`ET.tex` §2.5, line 276):
$\mathrm{KL}_{p \mid f_\tau} \le \mathrm{KL}_{p \mid g}$ for every moment-feasible $g$. -/
theorem klDiv_scoreTiltedMeasure_le {p g : Measure Ω}
    [IsProbabilityMeasure p] [IsProbabilityMeasure g]
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint_f : Integrable score (scoreTiltedMeasure p score τ))
    (hmoment : g ≪ p →
      Integrable (fun y ↦ ⟪τ, score y⟫_ℝ) g ∧
        ∫ y, ⟪τ, score y⟫_ℝ ∂g = ⟪τ, scoreMean p score τ⟫_ℝ) :
    klDiv (scoreTiltedMeasure p score τ) p ≤ klDiv g p := by
  rw [klDiv_eq_klDiv_scoreTiltedMeasure_add hτ hint_f hmoment]
  exact le_add_self

/-- Uniqueness of the KL minimizer (`ET.tex` §2.5, lines 275–276):
among moment-feasible probability measures $g$, $\mathrm{KL}_{p \mid g} = \mathrm{KL}_{p \mid
f_\tau}$ if and only if $g = f_\tau$. -/
theorem klDiv_eq_klDiv_scoreTiltedMeasure_iff {p g : Measure Ω}
    [IsProbabilityMeasure p] [IsProbabilityMeasure g]
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint_f : Integrable score (scoreTiltedMeasure p score τ))
    (hmoment : g ≪ p →
      Integrable (fun y ↦ ⟪τ, score y⟫_ℝ) g ∧
        ∫ y, ⟪τ, score y⟫_ℝ ∂g = ⟪τ, scoreMean p score τ⟫_ℝ) :
    klDiv g p = klDiv (scoreTiltedMeasure p score τ) p ↔
      g = scoreTiltedMeasure p score τ := by
  set f := scoreTiltedMeasure p score τ
  have _ : IsProbabilityMeasure f := isProbabilityMeasure_scoreTiltedMeasure hτ
  have hfp_ne_top : klDiv f p ≠ ⊤ := by
    rw [klDiv_scoreTiltedMeasure hτ hint_f]
    exact ENNReal.ofReal_ne_top
  rw [klDiv_eq_klDiv_scoreTiltedMeasure_add hτ hint_f hmoment]
  constructor
  · intro heq
    have hgf_zero : klDiv g f = 0 := by
      have h1 : klDiv g f + klDiv f p = 0 + klDiv f p := by simpa using heq
      exact (ENNReal.add_left_inj hfp_ne_top).1 h1
    exact klDiv_eq_zero_iff.1 hgf_zero
  · intro hgf
    subst hgf
    rw [klDiv_self, zero_add]

end CsiszarPythagorean

/-! ### §1.8 Entropic Tilting and Maximum Entropy (MaxEnt) Equivalence -/

section MaxEntEquivalence

/-- Discrete KL-entropy identity under a uniform baseline (`ET.tex` §1.8, lines 164–171):
on a finite nonempty measurable singleton space $\alpha$,
$D(g \Vert u_\alpha) = \log |\alpha| - H_{\mathbb{R}}(g)$. -/
theorem klDiv_uniformFintype_eq_ofReal_log_card_sub_shannonEntropyReal
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (g : Measure α) [IsProbabilityMeasure g] :
    klDiv g (PMF.uniformFintype α).toMeasure =
      ENNReal.ofReal (Real.log (Fintype.card α) - shannonEntropyReal g) := by
  set u := (PMF.uniformFintype α).toMeasure
  have hu_pos : ∀ x : α, u {x} ≠ 0 := fun x ↦ by
    simp [u, PMF.uniformFintype_apply, ENNReal.natCast_ne_top]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hu_pos, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1
  have hu_real : ∀ x : α, u.real {x} = (Fintype.card α : ℝ)⁻¹ := fun x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsum_g : ∑ x : α, g.real {x} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hterm : ∀ x : α, g.real {x} * Real.log (g.real {x} / u.real {x}) =
      g.real {x} * Real.log (Fintype.card α) - Real.negMulLog (g.real {x}) := fun x ↦ by
    rw [hu_real x, Real.negMulLog_def]
    by_cases hgx : g.real {x} = 0
    · simp [hgx]
    · rw [div_inv_eq_mul, Real.log_mul hgx (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_g, one_mul, shannonEntropyReal_def]

/-- Discrete MaxEnt equivalence (`ET.tex` §1.8, line 171): minimizing KL divergence from the
uniform distribution is equivalent to maximizing discrete Shannon entropy. -/
theorem klDiv_uniformFintype_le_iff_shannonEntropyReal_le
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (g₁ g₂ : Measure α) [IsProbabilityMeasure g₁] [IsProbabilityMeasure g₂] :
    klDiv g₁ (PMF.uniformFintype α).toMeasure ≤ klDiv g₂ (PMF.uniformFintype α).toMeasure ↔
      shannonEntropyReal g₂ ≤ shannonEntropyReal g₁ := by
  rw [klDiv_uniformFintype_eq_ofReal_log_card_sub_shannonEntropyReal g₁,
    klDiv_uniformFintype_eq_ofReal_log_card_sub_shannonEntropyReal g₂]
  have hnn : 0 ≤ Real.log (Fintype.card α) - shannonEntropyReal g₂ :=
    sub_nonneg.2 (shannonEntropyReal_le_log_card g₂)
  rw [ENNReal.ofReal_le_ofReal_iff hnn]
  constructor <;> intro h <;> linarith

/-- Entropic tilting under a discrete uniform baseline maximizes `shannonEntropyReal` subject to
the score moment constraint (`ET.tex` §1.8, line 171). -/
theorem shannonEntropyReal_le_scoreTiltedMeasure_uniformFintype
    {α ι : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype ι] {score : α → EuclideanSpace ℝ ι} (τ : EuclideanSpace ℝ ι)
    (g : Measure α) [IsProbabilityMeasure g]
    (hmoment : ∫ y, score y ∂g =
      scoreMean (PMF.uniformFintype α).toMeasure score τ) :
    shannonEntropyReal g ≤
        shannonEntropyReal (scoreTiltedMeasure (PMF.uniformFintype α).toMeasure score τ) ∧
      (shannonEntropyReal g =
          shannonEntropyReal (scoreTiltedMeasure (PMF.uniformFintype α).toMeasure score τ) ↔
        g = scoreTiltedMeasure (PMF.uniformFintype α).toMeasure score τ) := by
  set u := (PMF.uniformFintype α).toMeasure
  have hτ : τ ∈ tiltedIntegrableExpSet u score :=
    (mem_tiltedIntegrableExpSet_iff u score τ).2 Integrable.of_finite
  have _ : IsProbabilityMeasure (scoreTiltedMeasure u score τ) :=
    isProbabilityMeasure_scoreTiltedMeasure hτ
  have hfeas : g ≪ u → Integrable (fun y ↦ ⟪τ, score y⟫_ℝ) g ∧
      ∫ y, ⟪τ, score y⟫_ℝ ∂g = ⟪τ, scoreMean u score τ⟫_ℝ := fun _ ↦ by
    have hcomm : ∫ y, ⟪τ, score y⟫_ℝ ∂g = ⟪τ, ∫ y, score y ∂g⟫_ℝ :=
      (innerSL ℝ τ).integral_comp_comm Integrable.of_finite
    exact ⟨Integrable.of_finite, by rw [hcomm, hmoment]⟩
  have hle_kl : klDiv (scoreTiltedMeasure u score τ) u ≤ klDiv g u :=
    klDiv_scoreTiltedMeasure_le hτ Integrable.of_finite hfeas
  have hle_ent : shannonEntropyReal g ≤ shannonEntropyReal (scoreTiltedMeasure u score τ) :=
    (klDiv_uniformFintype_le_iff_shannonEntropyReal_le (scoreTiltedMeasure u score τ) g).1 hle_kl
  refine ⟨hle_ent, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have heq_kl : klDiv g u = klDiv (scoreTiltedMeasure u score τ) u := by
    rw [klDiv_uniformFintype_eq_ofReal_log_card_sub_shannonEntropyReal g,
      klDiv_uniformFintype_eq_ofReal_log_card_sub_shannonEntropyReal (scoreTiltedMeasure u score τ),
      heq]
  exact (klDiv_eq_klDiv_scoreTiltedMeasure_iff hτ Integrable.of_finite hfeas).1 heq_kl

/-- General finite-reference MaxEnt equivalence (`ET.tex` §1.8, line 171):
for any finite nonzero reference measure $m$ and probability measures $g_1, g_2$,
$D(g_1 \Vert m(X)^{-1} m) \le D(g_2 \Vert m(X)^{-1} m) \iff h_m(g_2) \le h_m(g_1)$. -/
theorem klDiv_normalized_le_iff_relDiffEntropy_le
    {Ω : Type*} [MeasurableSpace Ω] (m g₁ g₂ : Measure Ω)
    [IsFiniteMeasure m] [NeZero m] [IsProbabilityMeasure g₁] [IsProbabilityMeasure g₂] :
    klDiv g₁ ((m Set.univ)⁻¹ • m) ≤ klDiv g₂ ((m Set.univ)⁻¹ • m) ↔
      relDiffEntropy m g₂ ≤ relDiffEntropy m g₁ := by
  rw [relDiffEntropy_eq_log_measureReal_univ_sub_klDiv m g₁,
    relDiffEntropy_eq_log_measureReal_univ_sub_klDiv m g₂]
  set L : EReal := (Real.log (m.real Set.univ) : EReal)
  set d₁ := klDiv g₁ ((m Set.univ)⁻¹ • m)
  set d₂ := klDiv g₂ ((m Set.univ)⁻¹ • m)
  constructor
  · intro hle
    exact EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2 hle)
  · intro hle
    by_cases hd₁ : d₁ = ⊤
    · rw [hd₁, EReal.coe_ennreal_top, EReal.sub_top] at hle
      have htop : L - (d₂ : EReal) = ⊥ := le_bot_iff.1 hle
      by_cases hd₂ : d₂ = ⊤
      · simp [hd₁, hd₂]
      · exfalso
        rw [← EReal.coe_ennreal_toReal hd₂, ← EReal.coe_sub] at htop
        exact EReal.coe_ne_bot _ htop
    · by_cases hd₂ : d₂ = ⊤
      · simp [hd₂]
      · rw [← EReal.coe_ennreal_toReal hd₁, ← EReal.coe_ennreal_toReal hd₂,
          ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
        rw [← ENNReal.ofReal_toReal hd₁, ← ENNReal.ofReal_toReal hd₂,
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
        linarith

/-- Rescaling a finite nonzero baseline measure $m$ to the normalized probability measure
$m(X)^{-1} m$ leaves `scoreTiltedMeasure` invariant. -/
theorem scoreTiltedMeasure_smul_inv_univ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (m : Measure Ω) [IsFiniteMeasure m] [NeZero m]
    (score : Ω → EuclideanSpace ℝ ι) (τ : EuclideanSpace ℝ ι) :
    scoreTiltedMeasure ((m Set.univ)⁻¹ • m) score τ = scoreTiltedMeasure m score τ := by
  have hc0 : (m Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top m Set.univ)
  have hctop : (m Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (NeZero.ne (m Set.univ))
  ext s hs
  rw [scoreTiltedMeasure_def, scoreTiltedMeasure_def, tilted_apply' _ _ hs, tilted_apply' _ _ hs,
    Measure.restrict_smul, lintegral_smul_measure, integral_smul_measure]
  have hreal_pos : 0 < ((m Set.univ)⁻¹).toReal := ENNReal.toReal_pos hc0 hctop
  have hcoef : (m Set.univ)⁻¹ = ENNReal.ofReal ((m Set.univ)⁻¹).toReal :=
    (ENNReal.ofReal_toReal hctop).symm
  rw [hcoef, smul_eq_mul, ENNReal.toReal_ofReal hreal_pos.le,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_mul hreal_pos.le]
  congr 1
  simp only [smul_eq_mul]
  field_simp [hreal_pos.ne']

/-- General finite-reference MaxEnt theorem (`ET.tex` §1.8, line 171):
under any finite nonzero baseline measure $m$, `scoreTiltedMeasure m score τ` maximizes
`relDiffEntropy m` over all probability measures $g$ satisfying the score moment constraint
$E_g[\mathbf{s}(y)] = E_{f_\tau}[\mathbf{s}(y)]$, uniquely on the feasible set. -/
theorem relDiffEntropy_le_scoreTiltedMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (m : Measure Ω) [IsFiniteMeasure m] [NeZero m]
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ tiltedIntegrableExpSet m score)
    (hint_f : Integrable score (scoreTiltedMeasure m score τ))
    (g : Measure Ω) [IsProbabilityMeasure g]
    (hint_g : Integrable score g)
    (hmoment : ∫ y, score y ∂g = scoreMean m score τ) :
    relDiffEntropy m g ≤ relDiffEntropy m (scoreTiltedMeasure m score τ) ∧
      (relDiffEntropy m g = relDiffEntropy m (scoreTiltedMeasure m score τ) ↔
        g = scoreTiltedMeasure m score τ) := by
  set m₀ := (m Set.univ)⁻¹ • m
  have hm₀_prob : IsProbabilityMeasure m₀ := ⟨by
    rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top m Set.univ)]⟩
  have hτ₀ : τ ∈ tiltedIntegrableExpSet m₀ score := by
    rw [mem_tiltedIntegrableExpSet_iff] at hτ ⊢
    exact hτ.smul_measure (ENNReal.inv_ne_top.2 (NeZero.ne (m Set.univ)))
  have htilt_eq : scoreTiltedMeasure m₀ score τ = scoreTiltedMeasure m score τ :=
    scoreTiltedMeasure_smul_inv_univ m score τ
  have hmean_eq : scoreMean m₀ score τ = scoreMean m score τ := by
    rw [scoreMean_def, scoreMean_def, htilt_eq]
  have hint_f₀ : Integrable score (scoreTiltedMeasure m₀ score τ) := htilt_eq ▸ hint_f
  have _ : IsProbabilityMeasure (scoreTiltedMeasure m₀ score τ) :=
    isProbabilityMeasure_scoreTiltedMeasure hτ₀
  have hfeas : g ≪ m₀ → Integrable (fun y ↦ ⟪τ, score y⟫_ℝ) g ∧
      ∫ y, ⟪τ, score y⟫_ℝ ∂g = ⟪τ, scoreMean m₀ score τ⟫_ℝ := fun _ ↦ by
    have hcomm : ∫ y, ⟪τ, score y⟫_ℝ ∂g = ⟪τ, ∫ y, score y ∂g⟫_ℝ :=
      (innerSL ℝ τ).integral_comp_comm hint_g
    exact ⟨(innerSL ℝ τ).integrable_comp hint_g, by rw [hcomm, hmoment, hmean_eq]⟩
  have hle_kl : klDiv (scoreTiltedMeasure m₀ score τ) m₀ ≤ klDiv g m₀ :=
    klDiv_scoreTiltedMeasure_le hτ₀ hint_f₀ hfeas
  have hle_ent : relDiffEntropy m g ≤ relDiffEntropy m (scoreTiltedMeasure m score τ) := by
    rw [← htilt_eq]
    exact (klDiv_normalized_le_iff_relDiffEntropy_le m (scoreTiltedMeasure m₀ score τ) g).1 hle_kl
  refine ⟨hle_ent, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  rw [← htilt_eq] at heq ⊢
  have heq_kl : klDiv g m₀ = klDiv (scoreTiltedMeasure m₀ score τ) m₀ :=
    le_antisymm
      ((klDiv_normalized_le_iff_relDiffEntropy_le m g (scoreTiltedMeasure m₀ score τ)).2 heq.ge)
      hle_kl
  exact (klDiv_eq_klDiv_scoreTiltedMeasure_iff hτ₀ hint_f₀ hfeas).1 heq_kl

end MaxEntEquivalence

end Papers.arxiv_2207_10013
