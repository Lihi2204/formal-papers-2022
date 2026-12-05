module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nafy Ngom, Aladji Babacar Niang, Soumaila
   Dembele, Gane Samb Lo, "Elements of Randoms Analysis about the Gamma Generalized Hyperbolic
   Distribution Levy Stochastic Process", arXiv:2212.06268 (v1), https://arxiv.org/abs/2212.06268.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import PaperLib.Probability.LevyProcess.ParametricSubordinator
public import Papers.arxiv_2212_06268.Distributions
public import Papers.arxiv_2212_06268.Partitions

import PaperLib.Probability.LevyProcess.SubordinatorFourier
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Lévy Processes, Gamma-GH Realizations, and Path-Variation Analysis

This module formalizes Subsections 1.3–1.4 and Section 2 of Nafy Ngom, Aladji Babacar Niang,
Soumaila Dembelé, and Gane Samb Lo, *Elements of Random Analysis about the Gamma Generalized
Hyperbolic Distribution Lévy Stochastic Process* (`arXiv:2212.06268v1`), in Lean with standard
axioms: (1) `HasLevyMarginalLaws` (conditions `(ML)`, `(II)`, `(IS)`, `(CS)`), equivalence with
`IsLevyProcessInProb`, infinite divisibility (`IsInfinitelyDivisible`, `IsInfDivIIDSum`) of all
marginals, and classical Brownian, Poisson, and Gamma realizations; (2) `gammaGHSemigroupLaw`,
`IsGammaGHLevyProcess`, drift centering (`centeredProcess`), and the canonical càdlàg bilateral-
Gamma realization `canonicalGammaGHProcess` on `canonicalGammaGHLaw`; and (3) exact expectation and
variance of `partitionVariation`, vanishing-mesh limits (`varMeanBound`, `varLimConst`), finite-
prefix superposition Markov bounds, sequence-wise almost-sure asymptotic bounded variation, and
almost-sure classical bounded variation (`totalVariationSup < ⊤` with probability `1`) for every
right-continuous / càdlàg Gamma-GH Lévy process.

## Main declarations

* `HasLevyMarginalLaws`, `hasLevyMarginalLaws_iff_isLevyProcessInProb`,
  `HasLevyMarginalLaws.isInfinitelyDivisible`, `HasLevyMarginalLaws.isInfDivIIDSum`,
  `stdBrownianProcess`, `isLevyProcess_stdBrownianProcess`,
  `hasLevyMarginalLaws_stdBrownianProcess`, `isLevyProcess_unitPoissonProcess`,
  `hasLevyMarginalLaws_unitPoissonProcess`, `gammaSemigroupLaw`, `gammaLevyProcess`.
* `gammaGHSemigroupLaw`, `charFun_gammaGHSemigroupLaw`, `isConvSemigroup_gammaGHSemigroupLaw`,
  `IsGammaGHLevyProcess`, `centeredProcess`, `isGammaGHLevyProcess_centeredProcess_iff`,
  `canonicalGammaGHLaw`, `canonicalGammaGHProcess`, `isLevyProcess_canonicalGammaGHProcess`,
  `isGammaGHLevyProcess_canonicalGammaGHProcess`, `boundedVariationOn_canonicalGammaGHProcess`.
* `varMeanBound`, `varLimConst`, `IsGammaGHLevyProcess.integral_partitionVariation_zero`,
  `IsGammaGHLevyProcess.tendsto_integral_partitionVariation_zero`,
  `IsGammaGHLevyProcess.variance_partitionVariation_zero`,
  `IsGammaGHLevyProcess.tendsto_variance_partitionVariation_zero`,
  `IsGammaGHLevyProcess.measureReal_iSup_partitionVariation_ge_le`,
  `IsGammaGHLevyProcess.ae_hasAsymptoticBoundedVariationOnSeq`,
  `IsGammaGHLevyProcess.ae_boundedVariationOn_of_isLevyProcess`,
  `IsGammaGHLevyProcess.ae_hasAsymptoticBoundedVariation_of_isLevyProcess`,
  `measure_totalVariationSup_lt_top_canonicalGammaGHProcess_eq_one`.

## Source correspondence

* `2022_12_10_gmma-ghd-levy_stocchastic_process_NafyNiangSouma.tex`:
  * Subsection 1.3 (`\label{ss_01_03}`, lines 365–383):
    `HasLevyMarginalLaws`, `stdBrownianProcess`, `unitPoissonProcess`, `gammaLevyProcess`.
  * Subsection 1.4 (`\label{ss_01_04}`, lines 385–406): `gammaGHSemigroupLaw`,
    `IsGammaGHLevyProcess`, `canonicalGammaGHLaw`, `canonicalGammaGHProcess`.
  * Section 2 (`\label{nafy_01}`, lines 407–722): `varMeanBound`, `varLimConst`,
    `IsGammaGHLevyProcess.integral_partitionVariation_zero`,
    `IsGammaGHLevyProcess.variance_partitionVariation_zero`,
    `IsGammaGHLevyProcess.measureReal_iSup_partitionVariation_ge_le`,
    `IsGammaGHLevyProcess.ae_hasAsymptoticBoundedVariationOnSeq`,
    `IsGammaGHLevyProcess.ae_boundedVariationOn_of_isLevyProcess`.

## Formalization Notes

In `arXiv:2212.06268v1`, lines 401 and 430–433 assert that a `gamma-gh(a, b, 0, μ, σ)` Lévy process
has nowhere bounded total variation (`P(V_T < ∞) = 0`). Because `gamma-gh(a, b, 0, μ, σ)` is the law
of a bilateral Gamma process plus linear drift `μ t`, every right-continuous (càdlàg)
`gamma-gh(a, b, 0, μ, σ)` Lévy process in fact has classical bounded total variation on `[0, T]`
almost surely (`P(V_T < ∞) = 1 ≠ 0`); see `ae_boundedVariationOn_of_isLevyProcess` and
`measure_totalVariationSup_lt_top_canonicalGammaGHProcess_eq_one`. Line 718 also contains the
typographical expression `P(limsup_{n → ∞} V_k) = 0` in place of `P(limsup_{k → ∞} V_k = +∞) = 0`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open PaperLib
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2212_06268

private theorem hasLaw_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {ν : Measure ℝ} {p : ℝ≥0∞} (hlaw : HasLaw X ν P) {f : ℝ → ℝ} (hf : Measurable f)
    (hLp : MemLp f p ν) : MemLp (fun ω ↦ f (X ω)) p P :=
  (memLp_map_measure_iff hf.aestronglyMeasurable hlaw.aemeasurable).mp (hlaw.map_eq.symm ▸ hLp)

private theorem hasLaw_integral_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {ν : Measure ℝ} (hlaw : HasLaw X ν P) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (X ω) ∂P = ∫ x, f x ∂ν := by
  have hm := integral_map hlaw.aemeasurable hf.aestronglyMeasurable
  rw [hlaw.map_eq] at hm; exact hm.symm

private theorem hasLaw_variance_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {ν : Measure ℝ} (hlaw : HasLaw X ν P) {f : ℝ → ℝ}
    (hf : Measurable f) (hLp : MemLp f 2 ν) : Var[fun ω ↦ f (X ω); P] = Var[f; ν] := by
  let := hlaw.isProbabilityMeasure_iff.mp (inferInstance : IsProbabilityMeasure P)
  rw [variance_eq_sub (hasLaw_memLp hlaw hf hLp), variance_eq_sub hLp]
  simp only [Pi.pow_apply]
  rw [hasLaw_integral_comp hlaw (hf.pow_const 2), hasLaw_integral_comp hlaw hf]

/-! ### Subsection 1.3: Lévy processes with prescribed marginal laws and classical examples -/

/-- A real stochastic process `L : ℝ → Ω → ℝ` on `(Ω, P)` has **Lévy marginal laws** `K : ℝ →
Measure ℝ` if `P` is a probability measure, each `L t` (`t ≥ 0`) is measurable, and:
* `(ML)` for all `t ≥ 0`, `L t` has law `K t` under `P`, with `L 0 = 0` `P`-almost surely;
* `(II)` for every strictly increasing grid `0 = t₀ < t₁ < ⋯ < t_k`, the increments
  `L(t_{j+1}) - L(t_j)` are mutually independent under `P`;
* `(IS)` for all `0 ≤ s < t`, `L t - L s` has law `K(t - s)` under `P`;
* `(CS)` `L` is stochastically continuous at `0` along `[0, ∞)`. -/
def HasLevyMarginalLaws {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ → Ω → ℝ)
    (K : ℝ → Measure ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (L t)) ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t → HasLaw (L t) (K t) P) ∧ (∀ᵐ ω ∂P, L 0 ω = 0) ∧
    (∀ (k : ℕ) (t : Fin (k + 1) → ℝ), t 0 = 0 → StrictMono t →
      iIndepFun (fun j : Fin k ↦ fun ω ↦ L (t j.succ) ω - L (t j.castSucc) ω) P) ∧
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → HasLaw (fun ω ↦ L t ω - L s ω) (K (t - s)) P) ∧
    (∀ ⦃ε : ℝ⦄, 0 < ε → Tendsto (fun t ↦ P {ω | ε < |L t ω|}) (𝓝[Ici 0] 0) (𝓝 0))
theorem hasLevyMarginalLaws_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ → Ω → ℝ)
    (K : ℝ → Measure ℝ) :
    HasLevyMarginalLaws P L K ↔
      IsProbabilityMeasure P ∧ (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (L t)) ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t → HasLaw (L t) (K t) P) ∧ (∀ᵐ ω ∂P, L 0 ω = 0) ∧
        (∀ (k : ℕ) (t : Fin (k + 1) → ℝ), t 0 = 0 → StrictMono t →
          iIndepFun (fun j : Fin k ↦ fun ω ↦ L (t j.succ) ω - L (t j.castSucc) ω) P) ∧
        (∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → HasLaw (fun ω ↦ L t ω - L s ω) (K (t - s)) P) ∧
        (∀ ⦃ε : ℝ⦄, 0 < ε → Tendsto (fun t ↦ P {ω | ε < |L t ω|}) (𝓝[Ici 0] 0) (𝓝 0)) := by rfl
@[simp, grind =] theorem hasLevyMarginalLaws_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {K : ℝ → Measure ℝ} :
    HasLevyMarginalLaws P L K ↔
      IsProbabilityMeasure P ∧ (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (L t)) ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t → HasLaw (L t) (K t) P) ∧ (∀ᵐ ω ∂P, L 0 ω = 0) ∧
        (∀ (k : ℕ) (t : Fin (k + 1) → ℝ), t 0 = 0 → StrictMono t →
          iIndepFun (fun j : Fin k ↦ fun ω ↦ L (t j.succ) ω - L (t j.castSucc) ω) P) ∧
        (∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → HasLaw (fun ω ↦ L t ω - L s ω) (K (t - s)) P) ∧
        (∀ ⦃ε : ℝ⦄, 0 < ε → Tendsto (fun t ↦ P {ω | ε < |L t ω|}) (𝓝[Ici 0] 0) (𝓝 0)) := by rfl

namespace HasLevyMarginalLaws
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {K : ℝ → Measure ℝ}

/-- The underlying measure `P` of `HasLevyMarginalLaws P L K` is a probability measure. -/
theorem isProbabilityMeasure (h : HasLevyMarginalLaws P L K) : IsProbabilityMeasure P := by
  exact h.1
/-- Measurability of `L t` for every `t ≥ 0`. -/
theorem measurable_eval (h : HasLevyMarginalLaws P L K) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (L t) := by exact h.2.1 ht
/-- Marginal law `HasLaw (L t) (K t) P` for every `t ≥ 0`. -/
theorem hasLaw_eval (h : HasLevyMarginalLaws P L K) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (L t) (K t) P := by exact h.2.2.1 ht
/-- Almost-sure vanishing `L 0 = 0` under `P`. -/
theorem ae_zero (h : HasLevyMarginalLaws P L K) : ∀ᵐ ω ∂P, L 0 ω = 0 := by exact h.2.2.2.1
/-- Mutual independence of increments over strictly increasing grids starting at `0`. -/
theorem iIndepFun_increments (h : HasLevyMarginalLaws P L K) (k : ℕ) (t : Fin (k + 1) → ℝ)
    (ht0 : t 0 = 0) (ht : StrictMono t) :
    iIndepFun (fun j : Fin k ↦ fun ω ↦ L (t j.succ) ω - L (t j.castSucc) ω) P := by
  exact h.2.2.2.2.1 k t ht0 ht
/-- Stationary increment law `HasLaw (L t - L s) (K (t - s)) P` for `0 ≤ s < t`. -/
theorem hasLaw_sub_of_lt (h : HasLevyMarginalLaws P L K) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    HasLaw (fun ω ↦ L t ω - L s ω) (K (t - s)) P := by exact h.2.2.2.2.2.1 hs hst
/-- Stochastic continuity at `0` along `[0, ∞)`. -/
theorem tendsto_measure_abs_gt (h : HasLevyMarginalLaws P L K) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ P {ω | ε < |L t ω|}) (𝓝[Ici 0] 0) (𝓝 0) := by exact h.2.2.2.2.2.2 hε
/-- Every marginal `K t` (`t ≥ 0`) of `HasLevyMarginalLaws P L K` is a probability measure. -/
theorem isProbabilityMeasure_marginal (h : HasLevyMarginalLaws P L K) {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (K t) :=
  (h.hasLaw_eval ht).isProbabilityMeasure_iff.mp h.isProbabilityMeasure
/-- At `t = 0`, the marginal law `K 0` equals `Measure.dirac 0`. -/
theorem map_zero_eq_dirac (h : HasLevyMarginalLaws P L K) : K 0 = Measure.dirac 0 := by
  let := h.isProbabilityMeasure
  rw [← (h.hasLaw_eval le_rfl).map_eq, Measure.map_congr h.ae_zero,
    Measure.map_const, measure_univ, one_smul]
/-- Stationary increment law `HasLaw (L t - L s) (K (t - s)) P` for all `0 ≤ s ≤ t`. -/
theorem hasLaw_sub (h : HasLevyMarginalLaws P L K) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ L t ω - L s ω) (K (t - s)) P := by
  let := h.isProbabilityMeasure
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp only [sub_self, h.map_zero_eq_dirac]
    exact { aemeasurable := measurable_const.aemeasurable, map_eq := by simp }
  · exact h.hasLaw_sub_of_lt hs hlt

private theorem hasIndepIncrements_of_strictMono (h : HasLevyMarginalLaws P L K) :
    HasIndepIncrements (fun t : ℝ≥0 ↦ L t) P := by
  let := h.isProbabilityMeasure
  intro n u hu
  classical
  let S : Finset ℝ := insert 0 (Finset.univ.image (fun m : Fin (n + 1) ↦ (u m : ℝ)))
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hS_nn : ∀ x ∈ S, 0 ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx'; exact (u m).2
  let k : ℕ := S.card - 1
  have hk_card : S.card = k + 1 := by
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0S⟩; omega
  let emb := S.orderEmbOfFin hk_card
  let t : Fin (k + 1) → ℝ := fun j ↦ emb j
  have ht_strict : StrictMono t := emb.strictMono
  have ht0 : t 0 = 0 := by
    have hz : 0 < k + 1 := Nat.succ_pos k
    change S.orderEmbOfFin hk_card ⟨0, hz⟩ = 0
    rw [Finset.orderEmbOfFin_zero hk_card hz]
    exact le_antisymm (S.min'_le 0 h0S) (Finset.le_min' S _ _ hS_nn)
  have hY : iIndepFun (fun j : Fin k ↦ fun ω ↦ L (t j.succ) ω - L (t j.castSucc) ω) P :=
    h.iIndepFun_increments k t ht0 ht_strict
  have hu_mem (m : Fin (n + 1)) : (u m : ℝ) ∈ Set.range t := by
    have hmS : (u m : ℝ) ∈ (S : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
    simpa [t, emb] using hmS
  have hadj : ∀ i : Fin n, u i.castSucc < u i.succ →
      ∃ j : Fin k, t j.castSucc = (u i.castSucc : ℝ) ∧ t j.succ = (u i.succ : ℝ) := by
    intro i hi
    obtain ⟨a, ha⟩ := hu_mem i.castSucc
    obtain ⟨b, hb⟩ := hu_mem i.succ
    have hab : a < b := ht_strict.lt_iff_lt.mp (by rw [ha, hb]; exact NNReal.coe_lt_coe.mpr hi)
    have hb_eq : b.val = a.val + 1 := by
      by_contra hne
      have hlt_mid : a.val + 1 < b.val := by omega
      let c : Fin (k + 1) := ⟨a.val + 1, hlt_mid.trans b.isLt⟩
      have hac : t a < t c := ht_strict (Fin.lt_def.mpr (Nat.lt_succ_self a.val))
      have hcb : t c < t b := ht_strict (Fin.lt_def.mpr hlt_mid)
      have hcS : t c ∈ S := Finset.orderEmbOfFin_mem S hk_card c
      rcases Finset.mem_insert.mp hcS with hc0 | hc_img
      · have hta : 0 ≤ t a := by rw [ha]; exact (u i.castSucc).2
        linarith
      · obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp hc_img
        rw [ha, ← hm_eq] at hac; rw [hb, ← hm_eq] at hcb
        have hm1 : u i.castSucc < u m := NNReal.coe_lt_coe.mp hac
        have hm2 : u m < u i.succ := NNReal.coe_lt_coe.mp hcb
        rcases le_or_gt m i.castSucc with hle | hgt
        · exact not_lt_of_ge (hu hle) hm1
        · exact not_lt_of_ge (hu (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt)))) hm2
    let j : Fin k := ⟨a.val, by omega⟩
    have hj_cast : j.castSucc = a := Fin.ext rfl
    have hj_succ : j.succ = b := Fin.ext hb_eq.symm
    exact ⟨j, hj_cast ▸ ha, hj_succ ▸ hb⟩
  let I : Set (Fin n) := {i : Fin n | u i.castSucc < u i.succ}
  let φ : I → Fin k := fun i ↦ (hadj i.1 i.2).choose
  have hφ_cast (i : I) : t (φ i).castSucc = (u i.1.castSucc : ℝ) := (hadj i.1 i.2).choose_spec.1
  have hφ_succ (i : I) : t (φ i).succ = (u i.1.succ : ℝ) := (hadj i.1 i.2).choose_spec.2
  have hφ_inj : Injective φ := by
    intro i₁ i₂ heq
    apply Subtype.ext; by_contra hne
    have hcast_eq : u i₁.1.castSucc = u i₂.1.castSucc :=
      NNReal.eq ((hφ_cast i₁).symm.trans ((congrArg (fun j : Fin k ↦ t j.castSucc) heq).trans
        (hφ_cast i₂)))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_ge ((hu (Fin.succ_le_castSucc_iff.mpr hlt)).trans_eq hcast_eq.symm) i₁.2
    · exact not_lt_of_ge ((hu (Fin.succ_le_castSucc_iff.mpr hgt)).trans_eq hcast_eq) i₂.2
  have hYI : iIndepFun (fun (i : I) ω ↦ L (u i.1.succ) ω - L (u i.1.castSucc) ω) P := by
    convert hY.precomp hφ_inj using 2 with i
    ext ω; rw [hφ_succ i, hφ_cast i]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro A s hs
  let A₁ : Finset (Fin n) := A.filter (fun i ↦ u i.castSucc < u i.succ)
  let A₂ : Finset (Fin n) := A.filter (fun i ↦ ¬ u i.castSucc < u i.succ)
  have hA_union : A = A₁ ∪ A₂ := (Finset.filter_union_filter_not_eq _ A).symm
  have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_filter_filter_not A A _
  have hzero_step : ∀ i ∈ A₂, ∀ ω, L (u i.succ) ω - L (u i.castSucc) ω = 0 := fun i hi ω ↦ by
    have heq := le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hu i.castSucc_le_succ)
    rw [heq, sub_self]
  by_cases h0_all : ∀ i ∈ A₂, (0 : ℝ) ∈ s i
  · have hA₂_univ : ∀ i ∈ A₂,
        (fun ω ↦ L (u i.succ) ω - L (u i.castSucc) ω) ⁻¹' s i = univ := fun i hi ↦ by
      ext ω; simp [hzero_step i hi ω, h0_all i hi]
    have hinter : (⋂ i ∈ A, (fun ω ↦ L (u i.succ) ω - L (u i.castSucc) ω) ⁻¹' s i) =
        ⋂ i ∈ A₁, (fun ω ↦ L (u i.succ) ω - L (u i.castSucc) ω) ⁻¹' s i := by
      ext ω; simp only [hA_union, Finset.mem_union, mem_iInter]
      refine ⟨fun h i hi ↦ h i (Or.inl hi), fun h i hi ↦ hi.elim (h i) fun hi₂ ↦ ?_⟩
      rw [hA₂_univ i hi₂]; trivial
    have hprod : (∏ i ∈ A, P ((fun ω ↦ L (u i.succ) ω - L (u i.castSucc) ω) ⁻¹' s i)) =
        ∏ i ∈ A₁, P ((fun ω ↦ L (u i.succ) ω - L (u i.castSucc) ω) ⁻¹' s i) := by
      have h2 : (∏ i ∈ A₂, P ((fun ω ↦ L (u i.succ) ω - L (u i.castSucc) ω) ⁻¹' s i)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by rw [hA₂_univ i hi, measure_univ]
      rw [hA_union, Finset.prod_union hA_disj, h2, mul_one]
    rw [hinter, hprod]
    let e : {x // x ∈ A₁} ↪ I := ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun x y hxy ↦ Subtype.ext (Subtype.mk.inj hxy)⟩
    let B : Finset I := A₁.attach.map e
    have hBI := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hYI) B (sets := fun i ↦ s i.1)
      (fun i hi ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi
        exact hs x.1 (Finset.mem_of_mem_filter x.1 x.2))
    have hinter_B : (⋂ i ∈ B, (fun ω ↦ L (u i.1.succ) ω - L (u i.1.castSucc) ω) ⁻¹' s i.1) =
        ⋂ i ∈ A₁, (fun ω ↦ L (u i.succ) ω - L (u i.castSucc) ω) ⁻¹' s i := by
      ext ω; refine ⟨fun hω ↦ mem_iInter₂.mpr fun i hi ↦ ?_, fun hω ↦ mem_iInter₂.mpr fun i hi ↦ ?_⟩
      · exact mem_iInter₂.mp hω (e ⟨i, hi⟩)
          (Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
      · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi; exact mem_iInter₂.mp hω x.1 x.2
    have hprod_B : (∏ i ∈ B, P ((fun ω ↦ L (u i.1.succ) ω - L (u i.1.castSucc) ω) ⁻¹' s i.1)) =
        ∏ i ∈ A₁, P ((fun ω ↦ L (u i.succ) ω - L (u i.castSucc) ω) ⁻¹' s i) := by
      rw [Finset.prod_map]
      exact A₁.prod_attach (fun i ↦ P ((fun ω ↦ L (u i.succ) ω - L (u i.castSucc) ω) ⁻¹' s i))
    rw [← hinter_B, ← hprod_B, hBI]
  · push Not at h0_all
    obtain ⟨i₀, hi₀A₂, h0_not⟩ := h0_all
    have hi₀A : i₀ ∈ A := Finset.mem_of_mem_filter i₀ hi₀A₂
    have hempty_i₀ : (fun ω ↦ L (u i₀.succ) ω - L (u i₀.castSucc) ω) ⁻¹' s i₀ = ∅ := by
      ext ω; simp [hzero_step i₀ hi₀A₂ ω, h0_not]
    have hinter_empty :
        (⋂ i ∈ A, (fun ω ↦ L (u i.succ) ω - L (u i.castSucc) ω) ⁻¹' s i) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have hmem := mem_iInter₂.mp hω i₀ hi₀A
        rw [hempty_i₀] at hmem; exact hmem
    rw [hinter_empty, measure_empty, Finset.prod_eq_zero hi₀A (by rw [hempty_i₀, measure_empty])]

/-- Every `HasLevyMarginalLaws` process is a Lévy process in probability. -/
theorem isLevyProcessInProb (h : HasLevyMarginalLaws P L K) :
    ProbabilityTheory.IsLevyProcessInProb P L := by
  refine ProbabilityTheory.isLevyProcessInProb_iff.mpr
    ⟨h.isProbabilityMeasure, fun _ ht ↦ h.measurable_eval ht, h.ae_zero,
      h.hasIndepIncrements_of_strictMono, fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩
  · exact (h.hasLaw_sub hs hst).map_eq.trans (h.hasLaw_eval (sub_nonneg.mpr hst)).map_eq.symm
  · have hmeas_set : MeasurableSet {x : ℝ | ε < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have heq_on : ∀ s : ℝ, 0 ≤ s →
        P {ω | ε < ‖L s ω - L t ω‖} = P {ω | ε < |L |s - t| ω|} := by
      intro s hs
      have hmap_eq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          P {ω | ε < |L b ω - L a ω|} = P {ω | ε < |L (b - a) ω|} := by
        intro a b ha hab
        have hm1 : Measurable (fun ω ↦ L b ω - L a ω) :=
          (h.measurable_eval (ha.trans hab)).sub (h.measurable_eval ha)
        have hm2 : Measurable (L (b - a)) := h.measurable_eval (sub_nonneg.mpr hab)
        have hcongr := congrArg (fun μ ↦ μ {x : ℝ | ε < |x|})
          ((h.hasLaw_sub ha hab).map_eq.trans (h.hasLaw_eval (sub_nonneg.mpr hab)).map_eq.symm)
        rwa [Measure.map_apply hm1 hmeas_set, Measure.map_apply hm2 hmeas_set] at hcongr
      simp_rw [Real.norm_eq_abs]
      rcases le_or_gt t s with hts | hst
      · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact hmap_eq ht hts
      · rw [abs_of_neg (sub_neg.mpr hst), neg_sub]
        have hcomm : {ω | ε < |L s ω - L t ω|} = {ω | ε < |L t ω - L s ω|} := by
          ext ω; simp only [mem_ofPred_eq, abs_sub_comm]
        rw [hcomm]; exact hmap_eq hs hst.le
    have hcont_abs : Continuous fun s : ℝ ↦ |s - t| := by fun_prop
    have hcont : Tendsto (fun s : ℝ ↦ |s - t|) (𝓝[Ici 0] t) (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (hcont_abs.tendsto t).mono_left nhdsWithin_le_nhds)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
    exact ((h.tendsto_measure_abs_gt hε).comp hcont).congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (heq_on s hs).symm)

/-- For every `t ≥ 0` and `n ≥ 1`, `(K (t / n)).convolutionPower n = K t`. -/
theorem convolutionPower_div_eq (h : HasLevyMarginalLaws P L K) {t : ℝ} (ht : 0 ≤ t)
    {n : ℕ} (hn : 1 ≤ n) : (K (t / n)).convolutionPower n = K t := by
  let := h.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_div, h.map_zero_eq_dirac]
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · simp
      · rw [Measure.convolutionPower_succ, ih hm, Measure.dirac_zero_conv]
  · let grid : Fin (n + 1) → ℝ := fun i ↦ (i : ℝ) * t / n
    have hgrid0 : grid 0 = 0 := by simp [grid]
    have hgrid_mono : StrictMono grid := fun i j hij ↦
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) ht_pos)
        (Nat.cast_pos.mpr hn)
    have hind : iIndepFun (fun j : Fin n ↦ fun ω ↦ L (grid j.succ) ω - L (grid j.castSucc) ω) P :=
      h.iIndepFun_increments n grid hgrid0 hgrid_mono
    have hstep_law : ∀ j : Fin n,
        HasLaw (fun ω ↦ L (grid j.succ) ω - L (grid j.castSucc) ω) (K (t / n)) P := fun j ↦ by
      have hdiff : grid j.succ - grid j.castSucc = t / n := by
        simp only [grid, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
      rw [← hdiff]
      exact h.hasLaw_sub_of_lt (hgrid0 ▸ hgrid_mono.monotone (Fin.zero_le j.castSucc))
        (hgrid_mono j.castSucc_lt_succ)
    have hsum_conv : HasLaw (∑ j : Fin n, fun ω ↦ L (grid j.succ) ω - L (grid j.castSucc) ω)
        ((K (t / n)).convolutionPower n) P := by
      simpa only [Fintype.card_fin] using hind.hasLaw_sum_convolutionPower hstep_law
    have htel : ∀ ω, (∑ j : Fin n, (L (grid j.succ) ω - L (grid j.castSucc) ω)) =
        L t ω - L 0 ω := fun ω ↦ by
      let g : ℕ → ℝ := fun m ↦ L ((m : ℝ) * t / n) ω
      have hcongr : (∑ j : Fin n, (L (grid j.succ) ω - L (grid j.castSucc) ω)) =
          ∑ j : Fin n, (g (j.val + 1) - g j.val) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [grid, g, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      rw [hcongr, Fin.sum_univ_eq_sum_range (fun m ↦ g (m + 1) - g m) n, Finset.sum_range_sub g n]
      have hgn : g n = L t ω := by
        dsimp [g]; rw [mul_div_cancel_left₀ t (Nat.cast_ne_zero.mpr (by omega))]
      rw [hgn]; simp [g]
    have hae_sum : (∑ j : Fin n, fun ω ↦ L (grid j.succ) ω - L (grid j.castSucc) ω) =ᵐ[P] L t := by
      filter_upwards [h.ae_zero] with ω hω0
      simp only [Finset.sum_apply, htel ω, hω0, sub_zero]
    exact hsum_conv.map_eq.symm.trans ((Measure.map_congr hae_sum).trans (h.hasLaw_eval ht).map_eq)

/-- **Infinite divisibility of Lévy marginal laws**: for every `t ≥ 0`, `K t` satisfies
`ProbabilityTheory.IsInfinitelyDivisible (K t)`. -/
theorem isInfinitelyDivisible (h : HasLevyMarginalLaws P L K) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsInfinitelyDivisible (K t) :=
  (ProbabilityTheory.isInfinitelyDivisible_iff (K t)).mpr
    ⟨h.isProbabilityMeasure_marginal ht, fun n hn ↦
      ⟨K (t / n), h.isProbabilityMeasure_marginal (div_nonneg ht (Nat.cast_nonneg n)),
        h.convolutionPower_div_eq ht hn⟩⟩

/-- **Decomposability of Lévy marginal laws into i.i.d. sums**: for every `t ≥ 0`, `K t` satisfies
`IsInfDivIIDSum (K t)`. -/
theorem isInfDivIIDSum (h : HasLevyMarginalLaws P L K) {t : ℝ} (ht : 0 ≤ t) :
    IsInfDivIIDSum (K t) :=
  (isInfDivIIDSum_iff_isInfinitelyDivisible (K t)).mpr (h.isInfinitelyDivisible ht)

end HasLevyMarginalLaws

/-- **Exact bridge between `HasLevyMarginalLaws` and `ProbabilityTheory.IsLevyProcessInProb`**:
`HasLevyMarginalLaws P L K` holds if and only if `L` is a Lévy process in probability under `P`
and `K t = P.map (L t)` for every `t ≥ 0`. -/
theorem hasLevyMarginalLaws_iff_isLevyProcessInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {K : ℝ → Measure ℝ} :
    HasLevyMarginalLaws P L K ↔
      ProbabilityTheory.IsLevyProcessInProb P L ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t → K t = P.map (L t) := by
  refine ⟨fun h ↦ ⟨h.isLevyProcessInProb, fun t ht ↦ (h.hasLaw_eval ht).map_eq.symm⟩, ?_⟩
  rintro ⟨hL, hK⟩
  refine hasLevyMarginalLaws_iff.mpr ⟨hL.isProbabilityMeasure, fun _ ht ↦ hL.measurable_eval ht,
    fun t ht ↦ { aemeasurable := (hL.measurable_eval ht).aemeasurable, map_eq := (hK ht).symm },
    hL.ae_zero, fun k t ht0 ht ↦ ?_, fun s t hs hst ↦ ?_, fun ε hε ↦ ?_⟩
  · let u : Fin (k + 1) → ℝ≥0 := fun i ↦ ⟨t i, ht0 ▸ ht.monotone (Fin.zero_le i)⟩
    exact hL.hasIndepIncrements k u fun _ _ hij ↦ ht.monotone hij
  · exact { aemeasurable :=
              ((hL.measurable_eval (hs.trans hst.le)).sub (hL.measurable_eval hs)).aemeasurable
            map_eq := (hL.map_sub_eq hs hst.le).trans (hK (sub_nonneg.mpr hst.le)).symm }
  · refine (hL.tendsto_measure_norm_sub_gt (le_rfl : (0 : ℝ) ≤ 0) hε).congr fun t ↦
      measure_congr ?_
    filter_upwards [hL.ae_zero] with ω hω0
    simp [Real.norm_eq_abs, hω0]

/-- Constructing `HasLevyMarginalLaws P L K` from `IsLevyProcessInProb P L` and marginal laws. -/
theorem hasLevyMarginalLaws_of_isLevyProcessInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {K : ℝ → Measure ℝ}
    (hL : ProbabilityTheory.IsLevyProcessInProb P L)
    (hK : ∀ ⦃t : ℝ⦄, 0 ≤ t → HasLaw (L t) (K t) P) : HasLevyMarginalLaws P L K :=
  hasLevyMarginalLaws_iff_isLevyProcessInProb.mpr ⟨hL, fun _ ht ↦ (hK ht).map_eq.symm⟩
/-- Constructing `HasLevyMarginalLaws P L K` from `IsLevyProcess P L` and marginal laws. -/
theorem hasLevyMarginalLaws_of_isLevyProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {K : ℝ → Measure ℝ}
    (hL : ProbabilityTheory.IsLevyProcess P L)
    (hK : ∀ ⦃t : ℝ⦄, 0 ≤ t → HasLaw (L t) (K t) P) : HasLevyMarginalLaws P L K :=
  hasLevyMarginalLaws_of_isLevyProcessInProb hL.isLevyProcessInProb hK

/-- Standard real-indexed Brownian process on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`,
extending `ProbabilityTheory.gluedWienerProcess` by `0` on `(-∞, 0)`. -/
def stdBrownianProcess (t : ℝ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  if 0 ≤ t then ProbabilityTheory.gluedWienerProcess t.toNNReal ω else 0
theorem stdBrownianProcess_def (t : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    stdBrownianProcess t ω =
      if 0 ≤ t then ProbabilityTheory.gluedWienerProcess t.toNNReal ω else 0 := by rfl
@[simp, grind =] theorem stdBrownianProcess_of_nonneg {t : ℝ} (ht : 0 ≤ t)
    (ω : ℕ → C(unitInterval, ℝ)) :
    stdBrownianProcess t ω = ProbabilityTheory.gluedWienerProcess t.toNNReal ω := by
  simp [stdBrownianProcess_def, ht]
@[simp, grind =] theorem stdBrownianProcess_of_neg {t : ℝ} (ht : t < 0)
    (ω : ℕ → C(unitInterval, ℝ)) : stdBrownianProcess t ω = 0 := by
  simp [stdBrownianProcess_def, not_le.mpr ht]
@[grind =] theorem stdBrownianProcess_zero (ω : ℕ → C(unitInterval, ℝ)) :
    stdBrownianProcess 0 ω = 0 := by simp

/-- Every sample path of `stdBrownianProcess` is continuous on `ℝ`. -/
theorem continuous_stdBrownianProcess (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous fun t : ℝ ↦ stdBrownianProcess t ω := by
  have heq : (fun t : ℝ ↦ stdBrownianProcess t ω) =
      fun t : ℝ ↦ ProbabilityTheory.gluedWienerProcess t.toNNReal ω := by
    ext t; rcases le_or_gt 0 t with ht | ht
    · exact stdBrownianProcess_of_nonneg ht ω
    · rw [stdBrownianProcess_of_neg ht ω, Real.toNNReal_of_nonpos ht.le,
        ProbabilityTheory.gluedWienerProcess_zero]
  rw [heq]; exact (ProbabilityTheory.continuous_gluedWienerProcess ω).comp continuous_real_toNNReal

/-- `stdBrownianProcess` is a càdlàg Lévy process under `ProbabilityTheory.stdWienerInfinitePi`. -/
theorem isLevyProcess_stdBrownianProcess :
    ProbabilityTheory.IsLevyProcess ProbabilityTheory.stdWienerInfinitePi stdBrownianProcess := by
  have hcoe (t : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
      stdBrownianProcess (t : ℝ) ω = ProbabilityTheory.gluedWienerProcess t ω := by
    rw [stdBrownianProcess_of_nonneg (t := (t : ℝ)) t.2, Real.toNNReal_coe]
  refine ProbabilityTheory.isLevyProcess_iff.mpr
    ⟨ProbabilityTheory.isLevyProcessInProb_iff.mpr
      ⟨inferInstance, fun t ht ↦ by
          rw [show stdBrownianProcess t = ProbabilityTheory.gluedWienerProcess t.toNNReal from
            funext (stdBrownianProcess_of_nonneg ht)]
          exact ProbabilityTheory.measurable_gluedWienerProcess t.toNNReal,
        ae_of_all _ stdBrownianProcess_zero, fun n u hu ↦ by
          convert ProbabilityTheory.hasIndepIncrements_gluedWienerProcess n u hu using 2 with i
          ext ω; dsimp only; rw [hcoe, hcoe],
        fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩,
      fun ω ↦ by
        rw [show (fun s : ℝ≥0 ↦ stdBrownianProcess (s : ℝ) ω) =
          fun s : ℝ≥0 ↦ ProbabilityTheory.gluedWienerProcess s ω from funext fun s ↦ hcoe s ω]
        exact (ProbabilityTheory.continuous_gluedWienerProcess ω).isCadlag,
      stdBrownianProcess_zero⟩
  · have hle : s.toNNReal ≤ t.toNNReal := Real.toNNReal_mono hst
    have hsub_nn : t.toNNReal - s.toNNReal = (t - s).toNNReal := by
      ext; rw [NNReal.coe_sub hle, Real.coe_toNNReal t (hs.trans hst), Real.coe_toNNReal s hs,
        Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst)]
    have hlaw1 := ProbabilityTheory.hasLaw_sub_gluedWienerProcess hle
    have hlaw2 := ProbabilityTheory.hasLaw_sub_gluedWienerProcess
      (zero_le : 0 ≤ (t - s).toNNReal)
    rw [tsub_zero] at hlaw2
    have heq1 : (fun ω ↦ stdBrownianProcess t ω - stdBrownianProcess s ω) =
        (ProbabilityTheory.gluedWienerProcess t.toNNReal -
          ProbabilityTheory.gluedWienerProcess s.toNNReal) :=
      funext fun _ ↦ by simp [stdBrownianProcess_of_nonneg hs,
        stdBrownianProcess_of_nonneg (hs.trans hst)]
    have heq2 : stdBrownianProcess (t - s) =
        ProbabilityTheory.gluedWienerProcess (t - s).toNNReal -
          ProbabilityTheory.gluedWienerProcess 0 :=
      funext fun _ ↦ by simp [stdBrownianProcess_of_nonneg (sub_nonneg.mpr hst)]
    rw [heq1, heq2, hlaw1.map_eq, hlaw2.map_eq, hsub_nn]
  · have hlim : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (|s - t| / ε ^ 2)) (𝓝[Ici 0] t) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
      have hc : Continuous fun s : ℝ ↦ |s - t| / ε ^ 2 := by fun_prop
      simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    let X : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦ stdBrownianProcess s ω - stdBrownianProcess t ω
    have hX_law : HasLaw X (ProbabilityTheory.gaussianReal 0 |s - t|.toNNReal)
        ProbabilityTheory.stdWienerInfinitePi := by
      rcases le_or_gt t s with hts | hst
      · have hle : t.toNNReal ≤ s.toNNReal := Real.toNNReal_mono hts
        have hsub : s.toNNReal - t.toNNReal = |s - t|.toNNReal := by
          ext; rw [NNReal.coe_sub hle, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht,
            abs_of_nonneg (sub_nonneg.mpr hts), Real.coe_toNNReal _ (sub_nonneg.mpr hts)]
        have hl := ProbabilityTheory.hasLaw_sub_gluedWienerProcess hle
        rw [hsub] at hl
        exact hl.congr (ae_of_all _ fun _ ↦ by
          simp [X, stdBrownianProcess_of_nonneg hs, stdBrownianProcess_of_nonneg ht])
      · have hle : s.toNNReal ≤ t.toNNReal := Real.toNNReal_mono hst.le
        have hsub : t.toNNReal - s.toNNReal = |s - t|.toNNReal := by
          ext; rw [NNReal.coe_sub hle, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht,
            abs_sub_comm, abs_of_pos (sub_pos.mpr hst),
            Real.coe_toNNReal _ (sub_nonneg.mpr hst.le)]
        have hl := (hasLaw_map (X := Neg.neg) measurable_neg.aemeasurable).comp
          (ProbabilityTheory.hasLaw_sub_gluedWienerProcess hle)
        have hneg_gauss :
            (ProbabilityTheory.gaussianReal 0 (t.toNNReal - s.toNNReal)).map Neg.neg =
              ProbabilityTheory.gaussianReal 0 |s - t|.toNNReal := by
          simpa [hsub] using ProbabilityTheory.gaussianReal_map_const_mul
            (μ := 0) (v := t.toNNReal - s.toNNReal) (-1 : ℝ)
        rw [hneg_gauss] at hl
        exact hl.congr (ae_of_all _ fun _ ↦ by
          simp [X, stdBrownianProcess_of_nonneg hs, stdBrownianProcess_of_nonneg ht])
    have hX_L2 : MemLp X 2 ProbabilityTheory.stdWienerInfinitePi :=
      hasLaw_memLp hX_law measurable_id (ProbabilityTheory.memLp_id_gaussianReal 2)
    have hX_mean : ProbabilityTheory.stdWienerInfinitePi[X] = 0 :=
      (hasLaw_integral_comp hX_law measurable_id).trans ProbabilityTheory.integral_id_gaussianReal
    have hX_var : Var[X; ProbabilityTheory.stdWienerInfinitePi] = |s - t| := by
      change Var[fun ω ↦ id (X ω); ProbabilityTheory.stdWienerInfinitePi] = |s - t|
      rw [hasLaw_variance_comp hX_law measurable_id (ProbabilityTheory.memLp_id_gaussianReal 2),
        ProbabilityTheory.variance_id_gaussianReal, Real.coe_toNNReal _ (abs_nonneg _)]
    have hcheb := meas_ge_le_variance_div_sq hX_L2 hε
    simp only [hX_mean, sub_zero, hX_var] at hcheb
    have hsub : {ω | ε < ‖stdBrownianProcess s ω - stdBrownianProcess t ω‖} ⊆
        {ω | ε ≤ |X ω|} := fun ω (hω : ε < ‖X ω‖) ↦ by rw [Real.norm_eq_abs] at hω; exact hω.le
    exact (measure_mono hsub).trans hcheb

/-- `stdBrownianProcess` has Lévy marginal laws `t ↦ gaussianReal 0 t.toNNReal`. -/
theorem hasLevyMarginalLaws_stdBrownianProcess :
    HasLevyMarginalLaws ProbabilityTheory.stdWienerInfinitePi stdBrownianProcess
      (fun t ↦ ProbabilityTheory.gaussianReal 0 t.toNNReal) := by
  refine hasLevyMarginalLaws_of_isLevyProcess isLevyProcess_stdBrownianProcess fun t ht ↦ ?_
  have hl := ProbabilityTheory.hasLaw_sub_gluedWienerProcess (zero_le : 0 ≤ t.toNNReal)
  rw [tsub_zero] at hl
  exact hl.congr (ae_of_all _ fun _ ↦ by simp [stdBrownianProcess_of_nonneg ht])

/-- `ProbabilityTheory.unitPoissonProcess` is a càdlàg Lévy process under its canonical Poisson
random measure law. -/
theorem isLevyProcess_unitPoissonProcess :
    ProbabilityTheory.IsLevyProcess
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)
      ProbabilityTheory.unitPoissonProcess :=
  (ProbabilityTheory.isSubordinator_prmSubordinator
    ProbabilityTheory.isSubordinatorLevyMeasure_dirac_one).isLevyProcess
/-- `ProbabilityTheory.unitPoissonProcess` satisfies `HasLevyMarginalLaws` with Poisson marginal
laws `t ↦ (poissonMeasure t.toNNReal).map Nat.cast`. -/
theorem hasLevyMarginalLaws_unitPoissonProcess :
    HasLevyMarginalLaws
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)
      ProbabilityTheory.unitPoissonProcess
      (fun t ↦ (ProbabilityTheory.poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ)) :=
  hasLevyMarginalLaws_of_isLevyProcess isLevyProcess_unitPoissonProcess fun _ ht ↦
    ProbabilityTheory.hasLaw_unitPoissonProcess ht

/-- Marginal semigroup law of the `γ(a, b)`-process (`a > 0` shape rate, `b > 0` rate parameter):
`Measure.dirac 0` at `t = 0` and `gammaMeasure (a * t) b` for `t ≠ 0`. -/
def gammaSemigroupLaw (a b t : ℝ) : Measure ℝ :=
  if t = 0 then Measure.dirac 0 else ProbabilityTheory.gammaMeasure (a * t) b
theorem gammaSemigroupLaw_def (a b t : ℝ) :
    gammaSemigroupLaw a b t =
      if t = 0 then Measure.dirac 0 else ProbabilityTheory.gammaMeasure (a * t) b := by rfl
@[simp, grind =] theorem gammaSemigroupLaw_zero (a b : ℝ) :
    gammaSemigroupLaw a b 0 = Measure.dirac 0 := by simp [gammaSemigroupLaw_def]
@[simp, grind =] theorem gammaSemigroupLaw_of_pos (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    gammaSemigroupLaw a b t = ProbabilityTheory.gammaMeasure (a * t) b := by
  simp [gammaSemigroupLaw_def, ht.ne']

/-- Canonical `γ(a, b)`-process (`a > 0` shape rate, `b > 0` rate parameter), realized as
`ProbabilityTheory.gammaProcess a b⁻¹` on its canonical Poisson random measure space. -/
def gammaLevyProcess (a b : ℝ) : ℝ → Measure (ℝ × ℝ) → ℝ := ProbabilityTheory.gammaProcess a b⁻¹
theorem gammaLevyProcess_def (a b : ℝ) :
    gammaLevyProcess a b = ProbabilityTheory.gammaProcess a b⁻¹ := by rfl
/-- For `0 < a` and `0 < b`, `gammaLevyProcess a b` is a subordinator. -/
theorem isSubordinator_gammaLevyProcess {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.IsSubordinator
      (((volume.restrict (Ioi (0 : ℝ))).prod (ProbabilityTheory.gammaLevyMeasure a b⁻¹)).poissonLaw)
      (gammaLevyProcess a b) := by
  rw [gammaLevyProcess_def]; exact ProbabilityTheory.isSubordinator_gammaProcess ha (inv_pos.mpr hb)
/-- For `0 < a` and `0 < b`, `gammaLevyProcess a b` is a càdlàg Lévy process. -/
theorem isLevyProcess_gammaLevyProcess {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.IsLevyProcess
      (((volume.restrict (Ioi (0 : ℝ))).prod (ProbabilityTheory.gammaLevyMeasure a b⁻¹)).poissonLaw)
      (gammaLevyProcess a b) :=
  (isSubordinator_gammaLevyProcess ha hb).isLevyProcess
/-- For `0 < a` and `0 < b`, `gammaLevyProcess a b` satisfies `HasLevyMarginalLaws` with marginal
laws `gammaSemigroupLaw a b`. -/
theorem hasLevyMarginalLaws_gammaLevyProcess {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasLevyMarginalLaws
      (((volume.restrict (Ioi (0 : ℝ))).prod (ProbabilityTheory.gammaLevyMeasure a b⁻¹)).poissonLaw)
      (gammaLevyProcess a b) (gammaSemigroupLaw a b) := by
  have hL := isLevyProcess_gammaLevyProcess ha hb
  let := hL.isProbabilityMeasure
  refine hasLevyMarginalLaws_of_isLevyProcess hL fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [gammaSemigroupLaw_zero, show gammaLevyProcess a b 0 = fun _ ↦ (0 : ℝ) from
      funext hL.zero_apply]
    exact { aemeasurable := measurable_const.aemeasurable, map_eq := by simp }
  · rw [gammaSemigroupLaw_of_pos a b ht_pos]
    simpa only [gammaLevyProcess_def, inv_inv] using
      ProbabilityTheory.hasLaw_gammaProcess ha (inv_pos.mpr hb) ht_pos

/-! ### Subsection 1.4: Gamma-GH convolution semigroup, processes, and canonical realization -/

/-- Marginal convolution semigroup law of a `gamma-gh(a, b, 0, μ, σ)` Lévy process:
`Measure.dirac 0` at `t = 0` and `gammaGHMeasure (a * t) b (μ * t) σ` for `t ≠ 0`. -/
def gammaGHSemigroupLaw (a b μ σ t : ℝ) : Measure ℝ :=
  if t = 0 then Measure.dirac 0 else gammaGHMeasure (a * t) b (μ * t) σ
theorem gammaGHSemigroupLaw_def (a b μ σ t : ℝ) :
    gammaGHSemigroupLaw a b μ σ t =
      if t = 0 then Measure.dirac 0 else gammaGHMeasure (a * t) b (μ * t) σ := by rfl
@[simp, grind =] theorem gammaGHSemigroupLaw_zero (a b μ σ : ℝ) :
    gammaGHSemigroupLaw a b μ σ 0 = Measure.dirac 0 := by simp [gammaGHSemigroupLaw_def]
theorem gammaGHSemigroupLaw_of_ne_zero (a b μ σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    gammaGHSemigroupLaw a b μ σ t = gammaGHMeasure (a * t) b (μ * t) σ := by
  simp [gammaGHSemigroupLaw_def, ht]
@[simp, grind =] theorem gammaGHSemigroupLaw_of_pos (a b μ σ : ℝ) {t : ℝ} (ht : 0 < t) :
    gammaGHSemigroupLaw a b μ σ t = gammaGHMeasure (a * t) b (μ * t) σ := by
  simp [gammaGHSemigroupLaw_def, ht.ne']

/-- For `0 < a`, `0 < b`, `0 < σ`, and `0 ≤ t`, `gammaGHSemigroupLaw a b μ σ t` is a probability
measure. -/
theorem isProbabilityMeasure_gammaGHSemigroupLaw {a b : ℝ} (μ : ℝ) {σ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (gammaGHSemigroupLaw a b μ σ t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [gammaGHSemigroupLaw_zero]; infer_instance
  · rw [gammaGHSemigroupLaw_of_pos a b μ σ ht_pos]
    exact isProbabilityMeasure_gammaGHMeasure (μ * t) (mul_pos ha ht_pos) hb hσ

/-- Characteristic function of `gammaGHSemigroupLaw a b μ σ t` for all `0 ≤ t`. -/
theorem charFun_gammaGHSemigroupLaw {a b : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) ⦃t : ℝ⦄ (ht : 0 ≤ t) (u : ℝ) :
    charFun (gammaGHSemigroupLaw a b μ σ t) u =
      Complex.exp (Complex.I * (μ * t) * u) *
        ((1 + σ ^ 2 * u ^ 2 / (2 * b) : ℝ) : ℂ) ^ (-((a * t : ℝ) : ℂ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [gammaGHSemigroupLaw_zero]
  · rw [gammaGHSemigroupLaw_of_pos a b μ σ ht_pos,
      charFun_gammaGHMeasure (μ * t) (mul_pos ha ht_pos) hb hσ u]
    push_cast; rfl

/-- For `0 < a`, `0 < b`, `0 < σ`, and `μ : ℝ`, `t ↦ gammaGHSemigroupLaw a b μ σ t` is a continuous
convolution semigroup on `ℝ`. -/
theorem isConvSemigroup_gammaGHSemigroupLaw {a b : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    ProbabilityTheory.IsConvSemigroup (fun t : ℝ≥0 ↦ gammaGHSemigroupLaw a b μ σ t) := by
  refine (ProbabilityTheory.isConvSemigroup_iff _).mpr
    ⟨by simp, fun t ↦ isProbabilityMeasure_gammaGHSemigroupLaw μ ha hb hσ t.2, fun s t ↦ ?_⟩
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs_pos
  · let := isProbabilityMeasure_gammaGHSemigroupLaw μ ha hb hσ (NNReal.coe_nonneg t)
    simp only [zero_add, NNReal.coe_zero, gammaGHSemigroupLaw_zero]
    exact (Measure.dirac_zero_conv _).symm
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht_pos
    · let := isProbabilityMeasure_gammaGHSemigroupLaw μ ha hb hσ (NNReal.coe_nonneg s)
      simp only [add_zero, NNReal.coe_zero, gammaGHSemigroupLaw_zero]
      rw [Measure.conv_comm]; exact (Measure.dirac_zero_conv _).symm
    · have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs_pos
      have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
      have hst' : 0 < ((s + t : ℝ≥0) : ℝ) := by exact_mod_cast add_pos hs_pos ht_pos
      rw [gammaGHSemigroupLaw_of_pos a b μ σ hs', gammaGHSemigroupLaw_of_pos a b μ σ ht',
        gammaGHSemigroupLaw_of_pos a b μ σ hst',
        gammaGHMeasure_conv_gammaGHMeasure (μ * s) (μ * t) (mul_pos ha hs') (mul_pos ha ht') hb hσ]
      congr 1 <;> (push_cast; ring)

/-- A stochastic process `Y : ℝ → Ω → ℝ` on `(Ω, P)` is a **`gamma-gh(a, b, 0, μ, σ)` Lévy
process** if it satisfies `HasLevyMarginalLaws P Y (gammaGHSemigroupLaw a b μ σ)`. -/
def IsGammaGHLevyProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ → Ω → ℝ)
    (a b μ σ : ℝ) : Prop :=
  HasLevyMarginalLaws P Y (gammaGHSemigroupLaw a b μ σ)
theorem isGammaGHLevyProcess_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ → Ω → ℝ)
    (a b μ σ : ℝ) :
    IsGammaGHLevyProcess P Y a b μ σ ↔ HasLevyMarginalLaws P Y (gammaGHSemigroupLaw a b μ σ) := by
  rfl
@[simp, grind =] theorem isGammaGHLevyProcess_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {a b μ σ : ℝ} :
    IsGammaGHLevyProcess P Y a b μ σ ↔ HasLevyMarginalLaws P Y (gammaGHSemigroupLaw a b μ σ) := by
  rfl

namespace IsGammaGHLevyProcess
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {a b μ σ : ℝ}

/-- Underlying `HasLevyMarginalLaws` structure of `IsGammaGHLevyProcess`. -/
theorem hasLevyMarginalLaws (hY : IsGammaGHLevyProcess P Y a b μ σ) :
    HasLevyMarginalLaws P Y (gammaGHSemigroupLaw a b μ σ) := by exact hY

private theorem params_pos (hY : IsGammaGHLevyProcess P Y a b μ σ) :
    0 < a ∧ 0 < b ∧ 0 < σ := by
  have hprob : IsProbabilityMeasure (gammaGHSemigroupLaw a b μ σ 1) :=
    hY.hasLevyMarginalLaws.isProbabilityMeasure_marginal zero_le_one
  rwa [gammaGHSemigroupLaw_of_pos a b μ σ one_pos, mul_one, mul_one,
    isProbabilityMeasure_gammaGHMeasure_iff] at hprob

/-- Automatic positivity `0 < a` extracted from `IsGammaGHLevyProcess P Y a b μ σ`. -/
theorem a_pos (hY : IsGammaGHLevyProcess P Y a b μ σ) : 0 < a := hY.params_pos.1
/-- Automatic positivity `0 < b` extracted from `IsGammaGHLevyProcess P Y a b μ σ`. -/
theorem b_pos (hY : IsGammaGHLevyProcess P Y a b μ σ) : 0 < b := hY.params_pos.2.1
/-- Automatic positivity `0 < σ` extracted from `IsGammaGHLevyProcess P Y a b μ σ`. -/
theorem sigma_pos (hY : IsGammaGHLevyProcess P Y a b μ σ) : 0 < σ := hY.params_pos.2.2
/-- Underlying probability measure instance from `IsGammaGHLevyProcess`. -/
theorem isProbabilityMeasure (hY : IsGammaGHLevyProcess P Y a b μ σ) :
    IsProbabilityMeasure P := hY.hasLevyMarginalLaws.isProbabilityMeasure
/-- Every `IsGammaGHLevyProcess` is a Lévy process in probability. -/
theorem isLevyProcessInProb (hY : IsGammaGHLevyProcess P Y a b μ σ) :
    ProbabilityTheory.IsLevyProcessInProb P Y := hY.hasLevyMarginalLaws.isLevyProcessInProb
/-- Measurability of `Y t` for `t ≥ 0`. -/
theorem measurable_eval (hY : IsGammaGHLevyProcess P Y a b μ σ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (Y t) := hY.hasLevyMarginalLaws.measurable_eval ht
/-- Almost-sure vanishing `Y 0 = 0` under `P`. -/
theorem ae_zero (hY : IsGammaGHLevyProcess P Y a b μ σ) : ∀ᵐ ω ∂P, Y 0 ω = 0 :=
  hY.hasLevyMarginalLaws.ae_zero
/-- Marginal law `HasLaw (Y t) (gammaGHMeasure (a * t) b (μ * t) σ) P` for `0 < t`. -/
theorem hasLaw_eval_of_pos (hY : IsGammaGHLevyProcess P Y a b μ σ) {t : ℝ} (ht : 0 < t) :
    HasLaw (Y t) (gammaGHMeasure (a * t) b (μ * t) σ) P := by
  simpa [gammaGHSemigroupLaw_of_pos a b μ σ ht] using hY.hasLevyMarginalLaws.hasLaw_eval ht.le
/-- Stationary increment law `HasLaw (Y t - Y s) (gammaGHMeasure (a * (t - s)) b (μ * (t - s)) σ) P`
for `0 ≤ s < t`. -/
theorem hasLaw_sub_of_lt (hY : IsGammaGHLevyProcess P Y a b μ σ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    HasLaw (fun ω ↦ Y t ω - Y s ω) (gammaGHMeasure (a * (t - s)) b (μ * (t - s)) σ) P := by
  simpa [gammaGHSemigroupLaw_of_pos a b μ σ (sub_pos.mpr hst)] using
    hY.hasLevyMarginalLaws.hasLaw_sub_of_lt hs hst
/-- Mutual independence of the increments of `Y` over any `π : IntervalPartition T`. -/
theorem iIndepFun_partition_increments (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ}
    (π : IntervalPartition T) :
    iIndepFun (fun j : Fin π.len ↦ fun ω ↦ Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω) P :=
  hY.hasLevyMarginalLaws.iIndepFun_increments π.len π.pts π.zero_eq π.strictMono
/-- Exact law `gammaGHMeasure (a * π.step j) b (μ * π.step j) σ` of the `j`-th partition increment
of `Y`. -/
theorem hasLaw_partition_step (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ}
    (π : IntervalPartition T) (j : Fin π.len) :
    HasLaw (fun ω ↦ Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω)
      (gammaGHMeasure (a * π.step j) b (μ * π.step j) σ) P :=
  π.step_def j ▸ hY.hasLaw_sub_of_lt (π.pts_nonneg j.castSucc) (π.strictMono j.castSucc_lt_succ)

end IsGammaGHLevyProcess

/-- Linear drift-centered process `centeredProcess Y μ t ω = Y t ω - μ * t`. -/
def centeredProcess {Ω : Type*} (Y : ℝ → Ω → ℝ) (μ : ℝ) (t : ℝ) (ω : Ω) : ℝ := Y t ω - μ * t
theorem centeredProcess_def {Ω : Type*} (Y : ℝ → Ω → ℝ) (μ : ℝ) :
    centeredProcess Y μ = fun t ω ↦ Y t ω - μ * t := by rfl
@[simp, grind =] theorem centeredProcess_apply {Ω : Type*} (Y : ℝ → Ω → ℝ) (μ t : ℝ) (ω : Ω) :
    centeredProcess Y μ t ω = Y t ω - μ * t := by rfl

private theorem isGammaGHLevyProcess_add_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {a b μ σ : ℝ} (hY : IsGammaGHLevyProcess P Y a b μ σ) (c : ℝ) :
    IsGammaGHLevyProcess P (fun t ω ↦ Y t ω + c * t) a b (μ + c) σ := by
  let := hY.isProbabilityMeasure
  refine isGammaGHLevyProcess_iff.mpr <| hasLevyMarginalLaws_iff.mpr
    ⟨hY.isProbabilityMeasure, fun t ht ↦ (hY.measurable_eval ht).add_const (c * t),
      fun t ht ↦ ?_, ?_, fun k t ht0 ht ↦ ?_, fun s t hs hst ↦ ?_, fun ε hε ↦ ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa [gammaGHSemigroupLaw_zero] using hY.hasLevyMarginalLaws.hasLaw_eval le_rfl
    · rw [gammaGHSemigroupLaw_of_pos a b (μ + c) σ ht_pos, add_mul,
        ← gammaGHMeasure_map_add_const]
      exact (hasLaw_map (X := fun x : ℝ ↦ x + c * t) (by fun_prop)).comp
        (hY.hasLaw_eval_of_pos ht_pos)
  · filter_upwards [hY.ae_zero] with ω hω; simp [hω]
  · convert (hY.hasLevyMarginalLaws.iIndepFun_increments k t ht0 ht).comp
      (fun (j : Fin k) (x : ℝ) ↦ x + c * (t j.succ - t j.castSucc))
      (fun _ ↦ measurable_id.add_const _) using 2 with j
    ext ω; simp only [comp_apply]; ring
  · rw [gammaGHSemigroupLaw_of_pos a b (μ + c) σ (sub_pos.mpr hst), add_mul,
      ← gammaGHMeasure_map_add_const]
    exact ((hasLaw_map (X := fun x : ℝ ↦ x + c * (t - s)) (by fun_prop)).comp
      (hY.hasLaw_sub_of_lt hs hst)).congr (ae_of_all _ fun ω ↦ by simp only [comp_apply]; ring)
  · have hc_cont : Tendsto (fun t : ℝ ↦ |c * t|) (𝓝[Ici 0] 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ ↦ |c * t| := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hY.hasLevyMarginalLaws.tendsto_measure_abs_gt (half_pos hε))
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hc_cont.eventually (gt_mem_nhds (half_pos hε))] with t ht_small
    refine measure_mono fun ω (hω : ε < |Y t ω + c * t|) ↦ ?_
    simp only [mem_ofPred_eq]; linarith [abs_add_le (Y t ω) (c * t)]

/-- Centering equivalence for `IsGammaGHLevyProcess`: `centeredProcess Y μ` is a centered
`gamma-gh(a, b, 0, 0, σ)` Lévy process iff `Y` is a `gamma-gh(a, b, 0, μ, σ)` Lévy process. -/
theorem isGammaGHLevyProcess_centeredProcess_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {a b μ σ : ℝ} :
    IsGammaGHLevyProcess P (centeredProcess Y μ) a b 0 σ ↔
      IsGammaGHLevyProcess P Y a b μ σ :=
  ⟨fun h0 ↦ by
      simpa [centeredProcess_def, sub_add_cancel] using isGammaGHLevyProcess_add_drift h0 μ,
    fun hY ↦ by
      simpa [centeredProcess_def, sub_eq_add_neg] using isGammaGHLevyProcess_add_drift hY (-μ)⟩

/-- Centering preserves càdlàg Lévy processes (`ProbabilityTheory.IsLevyProcess`). -/
theorem isLevyProcess_centeredProcess_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {μ : ℝ} :
    ProbabilityTheory.IsLevyProcess P (centeredProcess Y μ) ↔
      ProbabilityTheory.IsLevyProcess P Y := by
  refine ⟨fun h0 ↦ ?_, fun hY ↦ ?_⟩
  · convert ProbabilityTheory.isLevyProcess_add_mul_const h0 μ using 1
    ext t ω; simp [centeredProcess_apply, smul_eq_mul, mul_comm]
  · convert ProbabilityTheory.isLevyProcess_add_mul_const hY (-μ) using 1
    ext t ω; simp [centeredProcess_apply, smul_eq_mul, sub_eq_add_neg, mul_comm]

/-- Canonical product Poisson-random-measure law `P₀ ⊗ P₀` realizing the bilateral-Gamma
construction of the `gamma-gh(a, b, 0, μ, σ)` Lévy process. -/
def canonicalGammaGHLaw (a b σ : ℝ) : Measure (Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :=
  let P₀ := ((volume.restrict (Ioi (0 : ℝ))).prod
    (ProbabilityTheory.gammaLevyMeasure a (σ / Real.sqrt (2 * b)))).poissonLaw
  P₀.prod P₀
theorem canonicalGammaGHLaw_def (a b σ : ℝ) :
    canonicalGammaGHLaw a b σ =
      (((volume.restrict (Ioi (0 : ℝ))).prod
          (ProbabilityTheory.gammaLevyMeasure a (σ / Real.sqrt (2 * b)))).poissonLaw).prod
        (((volume.restrict (Ioi (0 : ℝ))).prod
          (ProbabilityTheory.gammaLevyMeasure a (σ / Real.sqrt (2 * b)))).poissonLaw) := by rfl

/-- Canonical càdlàg sample-path realization of the `gamma-gh(a, b, 0, μ, σ)` Lévy process on
`Measure (ℝ × ℝ) × Measure (ℝ × ℝ)` as the difference of two independent Gamma subordinators plus
linear drift `μ * t` on `[0, ∞)` (and `0` on `(-∞, 0)`). -/
def canonicalGammaGHProcess (a b μ σ : ℝ) (t : ℝ)
    (ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  if 0 ≤ t then
    (ProbabilityTheory.gammaProcess a (σ / Real.sqrt (2 * b)) t ω.1 -
      ProbabilityTheory.gammaProcess a (σ / Real.sqrt (2 * b)) t ω.2) + μ * t
  else 0
theorem canonicalGammaGHProcess_def (a b μ σ t : ℝ)
    (ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    canonicalGammaGHProcess a b μ σ t ω =
      if 0 ≤ t then
        (ProbabilityTheory.gammaProcess a (σ / Real.sqrt (2 * b)) t ω.1 -
          ProbabilityTheory.gammaProcess a (σ / Real.sqrt (2 * b)) t ω.2) + μ * t
      else 0 := by rfl
@[simp, grind =] theorem canonicalGammaGHProcess_of_nonneg (a b μ σ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    canonicalGammaGHProcess a b μ σ t ω =
      (ProbabilityTheory.gammaProcess a (σ / Real.sqrt (2 * b)) t ω.1 -
        ProbabilityTheory.gammaProcess a (σ / Real.sqrt (2 * b)) t ω.2) + μ * t := by
  simp [canonicalGammaGHProcess_def, ht]
@[simp, grind =] theorem canonicalGammaGHProcess_of_neg (a b μ σ : ℝ) {t : ℝ} (ht : t < 0)
    (ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    canonicalGammaGHProcess a b μ σ t ω = 0 := by
  simp [canonicalGammaGHProcess_def, not_le.mpr ht]
@[simp high, grind =] theorem canonicalGammaGHProcess_zero (a b μ σ : ℝ)
    (ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    canonicalGammaGHProcess a b μ σ 0 ω = 0 := by
  rw [canonicalGammaGHProcess_of_nonneg a b μ σ le_rfl, mul_zero, add_zero]
  have h0 (ν : Measure (ℝ × ℝ)) :
      ProbabilityTheory.gammaProcess a (σ / Real.sqrt (2 * b)) 0 ν = 0 := by
    rw [ProbabilityTheory.gammaProcess_def, ProbabilityTheory.prmSubordinator_def]
    classical split_ifs <;> simp
  rw [h0, h0, sub_self]

private theorem isLevyProcess_congr_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X X' : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsLevyProcess P X)
    (heq : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ω, X' t ω = X t ω) :
    ProbabilityTheory.IsLevyProcess P X' := by
  have heq_fn : ∀ ⦃t : ℝ⦄, 0 ≤ t → X' t = X t := fun _ ht ↦ funext (heq ht)
  refine ProbabilityTheory.isLevyProcess_iff.mpr
    ⟨ProbabilityTheory.isLevyProcessInProb_iff.mpr
      ⟨hX.isProbabilityMeasure,
        fun t ht ↦ heq_fn ht ▸ hX.measurable_eval ht,
        by filter_upwards [hX.isLevyProcessInProb.ae_zero] with ω hω; rw [heq le_rfl ω, hω],
        fun n u hu ↦ by
          convert hX.hasIndepIncrements n u hu using 2 with i
          ext ω; exact congrArg₂ (· - ·) (heq (NNReal.coe_nonneg _) ω)
            (heq (NNReal.coe_nonneg _) ω),
        fun s t hs hst ↦ by
          rw [show (fun ω ↦ X' t ω - X' s ω) = fun ω ↦ X t ω - X s ω from
            funext fun ω ↦ by rw [heq (hs.trans hst) ω, heq hs ω],
            heq_fn (sub_nonneg.mpr hst), hX.map_sub_eq hs hst],
        fun t ht ε hε ↦ (hX.tendsto_measure_norm_sub_gt ht hε).congr' (by
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
          congr 1; ext ω; simp only [mem_ofPred_eq, heq hs ω, heq ht ω])⟩,
      fun ω ↦ by
        rw [show (fun s : ℝ≥0 ↦ X' (s : ℝ) ω) = fun s : ℝ≥0 ↦ X (s : ℝ) ω from
          funext fun s ↦ heq s.2 ω]
        exact hX.isCadlag ω,
      fun ω ↦ by rw [heq le_rfl ω, hX.zero_apply ω]⟩

private theorem mul_cpow_of_re_pos {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re) (hz₂ : 0 < z₂.re) (p : ℂ) :
    z₁ ^ p * z₂ ^ p = (z₁ * z₂) ^ p := by
  have hne₁ : z₁ ≠ 0 := fun h ↦ by simp [h] at hz₁
  have hne₂ : z₂ ≠ 0 := fun h ↦ by simp [h] at hz₂
  have hne₁₂ : z₁ * z₂ ≠ 0 := mul_ne_zero hne₁ hne₂
  have harg₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₁))
  have harg₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₂))
  rw [Complex.cpow_def_of_ne_zero hne₁, Complex.cpow_def_of_ne_zero hne₂,
    Complex.cpow_def_of_ne_zero hne₁₂,
    Complex.log_mul hne₁ hne₂ ⟨by linarith, by linarith⟩, add_mul, Complex.exp_add]

/-- **Unconditional càdlàg Lévy realization**: for `0 < a`, `0 < b`, `0 < σ`, and `μ : ℝ`,
`canonicalGammaGHProcess a b μ σ` is a càdlàg Lévy process under `canonicalGammaGHLaw a b σ`. -/
theorem isLevyProcess_canonicalGammaGHProcess {a b : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    ProbabilityTheory.IsLevyProcess (canonicalGammaGHLaw a b σ)
      (canonicalGammaGHProcess a b μ σ) := by
  have hs : 0 < σ / Real.sqrt (2 * b) := div_pos hσ (Real.sqrt_pos.mpr (mul_pos two_pos hb))
  have hG := (ProbabilityTheory.isSubordinator_gammaProcess ha hs).isLevyProcess
  have hdiff := ProbabilityTheory.isLevyProcess_prod_add hG (ProbabilityTheory.isLevyProcess_neg hG)
  refine isLevyProcess_congr_nonneg (ProbabilityTheory.isLevyProcess_add_mul_const hdiff μ)
    fun t ht ω ↦ ?_
  rw [canonicalGammaGHProcess_of_nonneg a b μ σ ht ω]
  simp [sub_eq_add_neg, smul_eq_mul, mul_comm]

/-- **Unconditional Gamma-GH marginal-law realization**: for `0 < a`, `0 < b`, `0 < σ`, and
`μ : ℝ`, `canonicalGammaGHProcess a b μ σ` satisfies `IsGammaGHLevyProcess` under
`canonicalGammaGHLaw a b σ`. -/
theorem isGammaGHLevyProcess_canonicalGammaGHProcess {a b : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    IsGammaGHLevyProcess (canonicalGammaGHLaw a b σ) (canonicalGammaGHProcess a b μ σ) a b μ σ := by
  suffices h0 : IsGammaGHLevyProcess (canonicalGammaGHLaw a b σ)
      (canonicalGammaGHProcess a b 0 σ) a b 0 σ by
    have hshift := isGammaGHLevyProcess_add_drift h0 μ
    rw [zero_add] at hshift
    exact isGammaGHLevyProcess_iff.mpr <|
      hasLevyMarginalLaws_of_isLevyProcess (isLevyProcess_canonicalGammaGHProcess μ ha hb hσ)
        fun t ht ↦ (hshift.hasLevyMarginalLaws.hasLaw_eval ht).congr
          (ae_of_all _ fun _ ↦ by simp [canonicalGammaGHProcess_of_nonneg _ _ _ _ ht])
  have hs : 0 < σ / Real.sqrt (2 * b) := div_pos hσ (Real.sqrt_pos.mpr (mul_pos two_pos hb))
  let s := σ / Real.sqrt (2 * b)
  let r := s⁻¹
  have hr : 0 < r := inv_pos.mpr hs
  have hL0 := isLevyProcess_canonicalGammaGHProcess 0 ha hb hσ
  let := hL0.isProbabilityMeasure
  refine isGammaGHLevyProcess_iff.mpr <| hasLevyMarginalLaws_of_isLevyProcess hL0 fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [gammaGHSemigroupLaw_zero, show canonicalGammaGHProcess a b 0 σ 0 = fun _ ↦ (0 : ℝ) from
      funext (canonicalGammaGHProcess_zero a b 0 σ)]
    exact { aemeasurable := measurable_const.aemeasurable, map_eq := by simp }
  · rw [gammaGHSemigroupLaw_of_pos a b 0 σ ht_pos, zero_mul]
    have hmeas_t : Measurable (canonicalGammaGHProcess a b 0 σ t) := hL0.measurable_eval ht_pos.le
    refine { aemeasurable := hmeas_t.aemeasurable, map_eq := ?_ }
    let G := ProbabilityTheory.gammaProcess a s
    let P₀ := ((volume.restrict (Ioi (0 : ℝ))).prod
      (ProbabilityTheory.gammaLevyMeasure a s)).poissonLaw
    have hGt_law : HasLaw (G t) (ProbabilityTheory.gammaMeasure (a * t) r) P₀ :=
      ProbabilityTheory.hasLaw_gammaProcess ha hs ht_pos
    let := hGt_law.isProbabilityMeasure_iff.mp
      (ProbabilityTheory.isSubordinator_gammaProcess ha hs).isLevyProcess.isProbabilityMeasure
    let := isProbabilityMeasure_gammaGHMeasure 0 (mul_pos ha ht_pos) hb hσ
    have hG_meas : Measurable (G t) :=
      (ProbabilityTheory.isSubordinator_gammaProcess ha hs).isLevyProcess.measurable_eval ht_pos.le
    have hmap_conv : (canonicalGammaGHLaw a b σ).map (canonicalGammaGHProcess a b 0 σ t) =
        ProbabilityTheory.gammaMeasure (a * t) r ∗
          (ProbabilityTheory.gammaMeasure (a * t) r).map Neg.neg := by
      have hfn : canonicalGammaGHProcess a b 0 σ t =
          (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (G t) (Neg.neg ∘ G t) := by
        ext ω; simp [canonicalGammaGHProcess_of_nonneg a b 0 σ ht_pos.le, G, s, sub_eq_add_neg]
      change (P₀.prod P₀).map (canonicalGammaGHProcess a b 0 σ t) = _
      rw [hfn, ← Measure.map_map measurable_add (hG_meas.prodMap (measurable_neg.comp hG_meas)),
        ← Measure.map_prod_map P₀ P₀ hG_meas (measurable_neg.comp hG_meas),
        ← Measure.map_map measurable_neg hG_meas, hGt_law.map_eq, Measure.conv]
    let := (Measure.isProbabilityMeasure_map_iff (μ := ProbabilityTheory.gammaMeasure (a * t) r)
      measurable_neg.aemeasurable).mpr inferInstance
    let := (Measure.isProbabilityMeasure_map_iff (μ := canonicalGammaGHLaw a b σ)
      hmeas_t.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFun <| funext fun u ↦ ?_
    have hchar_neg : charFun ((ProbabilityTheory.gammaMeasure (a * t) r).map Neg.neg) u =
        charFun (ProbabilityTheory.gammaMeasure (a * t) r) (-u) := by
      rw [charFun_apply_real, charFun_apply_real,
        integral_map measurable_neg.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by push_cast; congr 1; ring)
    rw [hmap_conv, charFun_conv, hchar_neg,
      TauCeti.Probability.charFun_gammaMeasure (mul_pos ha ht_pos) hr u,
      TauCeti.Probability.charFun_gammaMeasure (mul_pos ha ht_pos) hr (-u),
      charFun_gammaGHMeasure 0 (mul_pos ha ht_pos) hb hσ u]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      Complex.ofReal_neg]
    set v : ℝ := u / r
    have hz1_eq : 1 - Complex.I * (u : ℂ) / (r : ℂ) = 1 - (v : ℂ) * Complex.I := by
      simp only [v, Complex.ofReal_div]; ring
    have hz2_eq : 1 - Complex.I * (-u : ℂ) / (r : ℂ) = 1 + (v : ℂ) * Complex.I := by
      simp only [v, Complex.ofReal_div]; ring
    rw [hz1_eq, hz2_eq, mul_cpow_of_re_pos (by simp) (by simp)]
    congr 1
    have hprod_z : (1 - (v : ℂ) * Complex.I) * (1 + (v : ℂ) * Complex.I) =
        ((1 + v ^ 2 : ℝ) : ℂ) := by
      calc (1 - (v : ℂ) * Complex.I) * (1 + (v : ℂ) * Complex.I)
          = 1 - (v : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = ((1 + v ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    rw [hprod_z]; congr 1
    have h2b : 0 < 2 * b := mul_pos two_pos hb
    dsimp only [v, r, s]
    rw [div_inv_eq_mul, mul_pow, div_pow, Real.sq_sqrt h2b.le]; ring

private theorem eVariationOn_sub_le_real (F G : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t ↦ F t - G t) s ≤ eVariationOn F s + eVariationOn G s := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc
    (∑ i ∈ Finset.range n, edist (F (u (i + 1)) - G (u (i + 1))) (F (u i) - G (u i))) ≤
        ∑ i ∈ Finset.range n,
          (edist (F (u (i + 1))) (F (u i)) + edist (G (u (i + 1))) (G (u i))) :=
      Finset.sum_le_sum fun i _ ↦ by
        simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        have heq : (F (u (i + 1)) - G (u (i + 1))) - (F (u i) - G (u i)) =
            (F (u (i + 1)) - F (u i)) + (-(G (u (i + 1)) - G (u i))) := by ring
        rw [heq]; exact ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans_eq (by rw [abs_neg]))
    _ = (∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))) +
          ∑ i ∈ Finset.range n, edist (G (u (i + 1))) (G (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn F s + eVariationOn G s :=
      add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

/-- Every sample path of `canonicalGammaGHProcess a b μ σ` (`0 < a`, `0 < b`, `0 < σ`) has classical
bounded total variation on `Set.Icc 0 T` for every `T : ℝ`. -/
theorem boundedVariationOn_canonicalGammaGHProcess {a b : ℝ} (μ : ℝ) {σ : ℝ} (T : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ)
    (ω : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    BoundedVariationOn (fun t ↦ canonicalGammaGHProcess a b μ σ t ω) (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hT_neg | hT_nn
  · rw [Set.Icc_eq_empty_of_lt hT_neg]
    exact BoundedVariationOn.of_subsingleton Set.subsingleton_empty
  · have hs : 0 < σ / Real.sqrt (2 * b) := div_pos hσ (Real.sqrt_pos.mpr (mul_pos two_pos hb))
    let G := ProbabilityTheory.gammaProcess a (σ / Real.sqrt (2 * b))
    have hsub := ProbabilityTheory.isSubordinator_gammaProcess ha hs
    have hbv_mono (ν : Measure (ℝ × ℝ)) : BoundedVariationOn (fun t ↦ G t ν) (Set.Icc 0 T) := by
      have hloc := (hsub.monotoneOn ν).locallyBoundedVariationOn 0 T
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT_nn)
      rwa [Set.inter_eq_right.mpr fun _ (hx : _ ∈ Set.Icc 0 T) ↦ hx.1] at hloc
    have hbv_diff : BoundedVariationOn (fun t ↦ G t ω.1 - G t ω.2) (Set.Icc 0 T) :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbv_mono ω.1, hbv_mono ω.2⟩)
        (eVariationOn_sub_le_real (fun t ↦ G t ω.1) (fun t ↦ G t ω.2) (Set.Icc 0 T))
    have hbv_drift : BoundedVariationOn (fun t ↦ (G t ω.1 - G t ω.2) + μ * t) (Set.Icc 0 T) := by
      rw [← boundedVariationOn_sub_mul_iff _ μ T]
      simpa only [add_sub_cancel_right] using hbv_diff
    rw [BoundedVariationOn, eVariationOn.eq_of_eqOn (s := Set.Icc 0 T) fun t ht ↦
      canonicalGammaGHProcess_of_nonneg a b μ σ ht.1 ω]
    exact hbv_drift

/-! ### Section 2: Variation moments, superposition tail bounds, and bounded variation -/

/-- Uniform expectation upper bound constant
`K₁ = σ * √(2 / (π * b)) * varUpperConst * a * T` for centered Gamma-GH partition variation. -/
def varMeanBound (a b σ T : ℝ) : ℝ :=
  σ * Real.sqrt (2 / (Real.pi * b)) * varUpperConst * a * T
theorem varMeanBound_def (a b σ T : ℝ) :
    varMeanBound a b σ T = σ * Real.sqrt (2 / (Real.pi * b)) * varUpperConst * a * T := by rfl
/-- Strict positivity of `varMeanBound a b σ T` for `0 < a`, `0 < b`, `0 < σ`, `0 < T`. -/
theorem varMeanBound_pos {a b σ T : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (hT : 0 < T) :
    0 < varMeanBound a b σ T := by
  rw [varMeanBound_def]
  have hE2 : 0 < varUpperConst := (Real.sqrt_pos.mpr Real.pi_pos).trans sqrt_pi_lt_varUpperConst
  positivity

/-- Asymptotic variance limit constant `K₂ = σ ^ 2 * (a * T / b)` for centered Gamma-GH partition
variation. -/
def varLimConst (a b σ T : ℝ) : ℝ := σ ^ 2 * (a * T / b)
theorem varLimConst_def (a b σ T : ℝ) : varLimConst a b σ T = σ ^ 2 * (a * T / b) := by rfl
/-- Strict positivity of `varLimConst a b σ T` for `0 < a`, `0 < b`, `0 < σ`, `0 < T`. -/
theorem varLimConst_pos {a b σ T : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (hT : 0 < T) :
    0 < varLimConst a b σ T := by rw [varLimConst_def]; positivity

namespace IsGammaGHLevyProcess

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {a b μ σ : ℝ}

/-- Measurability of `ω ↦ partitionVariation (fun t ↦ Y t ω) π` for any `π : IntervalPartition T`.
-/
theorem measurable_partitionVariation (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ}
    (π : IntervalPartition T) :
    Measurable (fun ω ↦ partitionVariation (fun t ↦ Y t ω) π) := by
  simp_rw [partitionVariation_def]
  exact Finset.measurable_sum _ fun j _ ↦ continuous_abs.measurable.comp
    ((hY.measurable_eval (π.pts_nonneg j.succ)).sub (hY.measurable_eval (π.pts_nonneg j.castSucc)))

/-- For any `IsGammaGHLevyProcess P Y a b μ σ` and any `π : IntervalPartition T`,
`ω ↦ partitionVariation (fun t ↦ Y t ω) π` belongs to `L²(P)`. -/
theorem memLp_partitionVariation_two (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ}
    (π : IntervalPartition T) :
    MemLp (fun ω ↦ partitionVariation (fun t ↦ Y t ω) π) 2 P := by
  rw [show (fun ω ↦ partitionVariation (fun t ↦ Y t ω) π) =
      ∑ j : Fin π.len, fun ω ↦ |Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω| by
    ext ω; simp [partitionVariation_def]]
  exact memLp_finsetSum' _ fun j _ ↦
    hasLaw_memLp (hY.hasLaw_partition_step π j) continuous_abs.measurable
      (memLp_id_gammaGHMeasure_two (a * π.step j) b (μ * π.step j) σ).abs

/-- For any `IsGammaGHLevyProcess P Y a b μ σ` and any `π : IntervalPartition T`,
`ω ↦ partitionVariation (fun t ↦ Y t ω) π` is `P`-integrable. -/
theorem integrable_partitionVariation (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ}
    (π : IntervalPartition T) :
    Integrable (fun ω ↦ partitionVariation (fun t ↦ Y t ω) π) P :=
  let := hY.isProbabilityMeasure
  (hY.memLp_partitionVariation_two π).integrable one_le_two

/-- Exact absolute-increment expectation for a centered `gamma-gh(a, b, 0, 0, σ)` Lévy process. -/
theorem integral_abs_step_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ) {T : ℝ}
    (π : IntervalPartition T) (j : Fin π.len) :
    ∫ ω, |Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω| ∂P =
      σ * Real.sqrt (2 / (Real.pi * b)) *
        (Real.Gamma (a * π.step j + 1 / 2) / Real.Gamma (a * π.step j)) := by
  have hlaw := hY.hasLaw_partition_step π j
  rw [zero_mul] at hlaw
  rw [hasLaw_integral_comp hlaw continuous_abs.measurable,
    integral_abs_gammaGHMeasure_zero (mul_pos hY.a_pos (π.step_pos j)) hY.b_pos hY.sigma_pos]

/-- **Exact expectation of partition variation** for a centered `gamma-gh(a, b, 0, 0, σ)` Lévy
process along any `π : IntervalPartition T`. -/
theorem integral_partitionVariation_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ) {T : ℝ}
    (π : IntervalPartition T) :
    ∫ ω, partitionVariation (fun t ↦ Y t ω) π ∂P =
      σ * Real.sqrt (2 / (Real.pi * b)) *
        ∑ j : Fin π.len, Real.Gamma (a * π.step j + 1 / 2) / Real.Gamma (a * π.step j) := by
  let := hY.isProbabilityMeasure
  simp_rw [partitionVariation_def]
  rw [integral_finsetSum _ fun j _ ↦
    (hasLaw_memLp (hY.hasLaw_partition_step π j) continuous_abs.measurable
      (memLp_id_gammaGHMeasure_two (a * π.step j) b (0 * π.step j) σ).abs).integrable one_le_two]
  simp_rw [hY.integral_abs_step_zero π, ← Finset.mul_sum]

/-- Uniform upper bound `E[V_T(π)] ≤ varMeanBound a b σ T` valid for every `π : IntervalPartition T`
on a centered `gamma-gh(a, b, 0, 0, σ)` Lévy process. -/
theorem integral_partitionVariation_zero_le_varMeanBound (hY : IsGammaGHLevyProcess P Y a b 0 σ)
    {T : ℝ} (π : IntervalPartition T) :
    ∫ ω, partitionVariation (fun t ↦ Y t ω) π ∂P ≤ varMeanBound a b σ T := by
  have hσ := hY.sigma_pos
  rw [hY.integral_partitionVariation_zero π, varMeanBound_def]
  calc σ * Real.sqrt (2 / (Real.pi * b)) *
        ∑ j : Fin π.len, Real.Gamma (a * π.step j + 1 / 2) / Real.Gamma (a * π.step j)
      ≤ σ * Real.sqrt (2 / (Real.pi * b)) * (varUpperConst * a * T) :=
        mul_le_mul_of_nonneg_left (sum_gamma_ratio_le_varUpperConst hY.a_pos π) (by positivity)
    _ = σ * Real.sqrt (2 / (Real.pi * b)) * varUpperConst * a * T := by ring

/-- Exact vanishing-mesh limit `E[V_T(π_k)] → σ * √(2 / b) * a * T` for a centered
`gamma-gh(a, b, 0, 0, σ)` Lévy process along any `IsVanishingPartitionSeq π`. -/
theorem tendsto_integral_partitionVariation_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ)
    {T : ℝ} {π : ℕ → IntervalPartition T} (hπ : IsVanishingPartitionSeq π) :
    Tendsto (fun k ↦ ∫ ω, partitionVariation (fun t ↦ Y t ω) (π k) ∂P)
      atTop (𝓝 (σ * Real.sqrt (2 / b) * a * T)) := by
  have hb := hY.b_pos
  have hlim := (tendsto_sum_gamma_ratio_of_vanishing hY.a_pos (π 0).pos_T hπ).const_mul
    (σ * Real.sqrt (2 / (Real.pi * b)))
  have hrad : Real.sqrt (2 / (Real.pi * b)) * Real.sqrt Real.pi = Real.sqrt (2 / b) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / (Real.pi * b))]
    congr 1; field_simp [Real.pi_pos.ne', hb.ne']
  have htarget : σ * Real.sqrt (2 / (Real.pi * b)) * (Real.sqrt Real.pi * a * T) =
      σ * Real.sqrt (2 / b) * a * T := by
    calc σ * Real.sqrt (2 / (Real.pi * b)) * (Real.sqrt Real.pi * a * T)
        = σ * (Real.sqrt (2 / (Real.pi * b)) * Real.sqrt Real.pi) * a * T := by ring
      _ = σ * Real.sqrt (2 / b) * a * T := by rw [hrad]
  rw [htarget] at hlim
  exact hlim.congr fun k ↦ (hY.integral_partitionVariation_zero (π k)).symm

/-- Eventual Euler-split sandwich
`σ * √(2 / (π * b)) * varLowerConst * a * T ≤ E[V_T(π_k)] ≤ varMeanBound a b σ T`
along any vanishing-mesh sequence `π`. -/
theorem eventually_integral_partitionVariation_zero_bounds (hY : IsGammaGHLevyProcess P Y a b 0 σ)
    {T : ℝ} {π : ℕ → IntervalPartition T} (hπ : IsVanishingPartitionSeq π) :
    ∀ᶠ k in atTop,
      σ * Real.sqrt (2 / (Real.pi * b)) * varLowerConst * a * T ≤
          ∫ ω, partitionVariation (fun t ↦ Y t ω) (π k) ∂P ∧
        ∫ ω, partitionVariation (fun t ↦ Y t ω) (π k) ∂P ≤ varMeanBound a b σ T := by
  have hσ := hY.sigma_pos
  have hpref : 0 ≤ σ * Real.sqrt (2 / (Real.pi * b)) := by positivity
  filter_upwards [eventually_sum_gamma_ratio_bounds hY.a_pos (π 0).pos_T hπ] with k hk
  refine ⟨?_, hY.integral_partitionVariation_zero_le_varMeanBound (π k)⟩
  rw [hY.integral_partitionVariation_zero (π k)]
  calc σ * Real.sqrt (2 / (Real.pi * b)) * varLowerConst * a * T
      = σ * Real.sqrt (2 / (Real.pi * b)) * (varLowerConst * a * T) := by ring
    _ ≤ σ * Real.sqrt (2 / (Real.pi * b)) *
          ∑ j : Fin (π k).len,
            Real.Gamma (a * (π k).step j + 1 / 2) / Real.Gamma (a * (π k).step j) :=
        mul_le_mul_of_nonneg_left hk.1 hpref

/-- **Exact variance of partition variation** for a centered `gamma-gh(a, b, 0, 0, σ)` Lévy process
along any `π : IntervalPartition T`. -/
theorem variance_partitionVariation_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ) {T : ℝ}
    (π : IntervalPartition T) :
    Var[fun ω ↦ partitionVariation (fun t ↦ Y t ω) π; P] =
      ∑ j : Fin π.len,
        (σ ^ 2 * (a * π.step j / b) -
          (σ * Real.sqrt (2 / (Real.pi * b)) *
            (Real.Gamma (a * π.step j + 1 / 2) / Real.Gamma (a * π.step j))) ^ 2) := by
  let := hY.isProbabilityMeasure
  let Δ : Fin π.len → Ω → ℝ := fun j ω ↦ |Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω|
  have hsum : (fun ω ↦ partitionVariation (fun t ↦ Y t ω) π) = ∑ j : Fin π.len, Δ j := by
    ext ω; simp [partitionVariation_def, Δ]
  have hind : iIndepFun Δ P :=
    (hY.iIndepFun_partition_increments π).comp (fun _ x ↦ |x|) (fun _ ↦ continuous_abs.measurable)
  have hΔ_L2 (j : Fin π.len) : MemLp (Δ j) 2 P :=
    hasLaw_memLp (hY.hasLaw_partition_step π j) continuous_abs.measurable
      (memLp_id_gammaGHMeasure_two (a * π.step j) b (0 * π.step j) σ).abs
  rw [hsum, IndepFun.variance_sum (fun j _ ↦ hΔ_L2 j) (fun i _ j _ hij ↦ hind.indepFun hij)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlaw := hY.hasLaw_partition_step π j
  rw [zero_mul] at hlaw
  rw [hasLaw_variance_comp hlaw continuous_abs.measurable
      (memLp_id_gammaGHMeasure_two (a * π.step j) b 0 σ).abs,
    variance_abs_gammaGHMeasure_zero (mul_pos hY.a_pos (π.step_pos j)) hY.b_pos hY.sigma_pos]

/-- **Asymptotic variance limit** `Var[V_T(π_k); P] → varLimConst a b σ T` along any vanishing-mesh
partition sequence `π`. -/
theorem tendsto_variance_partitionVariation_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ)
    {T : ℝ} {π : ℕ → IntervalPartition T} (hπ : IsVanishingPartitionSeq π) :
    Tendsto (fun k ↦ Var[fun ω ↦ partitionVariation (fun t ↦ Y t ω) (π k); P])
      atTop (𝓝 (varLimConst a b σ T)) := by
  set c : ℝ := (σ * Real.sqrt (2 / (Real.pi * b))) ^ 2
  have hlim_sq := (tendsto_sum_gamma_ratio_sq_zero_of_vanishing hY.a_pos hπ).const_mul c
  rw [mul_zero] at hlim_sq
  have hlim := tendsto_const_nhds (x := varLimConst a b σ T) |>.sub hlim_sq
  rw [sub_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [hY.variance_partitionVariation_zero (π k), Finset.sum_sub_distrib]
  have h1 : (∑ j : Fin (π k).len, σ ^ 2 * (a * (π k).step j / b)) = varLimConst a b σ T := by
    have hfactor : (∑ j : Fin (π k).len, σ ^ 2 * (a * (π k).step j / b)) =
        (σ ^ 2 * a / b) * ∑ j : Fin (π k).len, (π k).step j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor, (π k).sum_step, varLimConst_def]; ring
  have h2 : (∑ j : Fin (π k).len,
      (σ * Real.sqrt (2 / (Real.pi * b)) *
        (Real.Gamma (a * (π k).step j + 1 / 2) / Real.Gamma (a * (π k).step j))) ^ 2) =
      c * ∑ j : Fin (π k).len,
        (Real.Gamma (a * (π k).step j + 1 / 2) / Real.Gamma (a * (π k).step j)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c]; ring
  rw [h1, h2]

end Moments

section SuperpositionBound
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {a b μ σ : ℝ}

/-- Finite-prefix superposition Markov bound: for centered `IsGammaGHLevyProcess P Y a b 0 σ`,
any sequence `π : ℕ → IntervalPartition T`, `q : ℕ`, and `0 < p`,
`P.real {ω | ∃ k ≤ q, p ≤ V_k(ω)} ≤ P.real {ω | p ≤ V*_q(ω)} ≤ varMeanBound a b σ T / p`. -/
theorem measureReal_finsetSup_partitionVariation_ge_le (hY : IsGammaGHLevyProcess P Y a b 0 σ)
    {T : ℝ} (π : ℕ → IntervalPartition T) (q : ℕ) {p : ℝ} (hp : 0 < p) :
    P.real {ω | ∃ k ≤ q, p ≤ partitionVariation (fun t ↦ Y t ω) (π k)} ≤
        P.real {ω | p ≤ partitionVariation (fun t ↦ Y t ω) (superposePartitions π q)} ∧
      P.real {ω | p ≤ partitionVariation (fun t ↦ Y t ω) (superposePartitions π q)} ≤
        varMeanBound a b σ T / p := by
  let := hY.isProbabilityMeasure
  let Vstar : Ω → ℝ := fun ω ↦ partitionVariation (fun t ↦ Y t ω) (superposePartitions π q)
  have hsub : {ω | ∃ k ≤ q, p ≤ partitionVariation (fun t ↦ Y t ω) (π k)} ⊆
      {ω | p ≤ Vstar ω} := fun ω ⟨k, hkq, hpk⟩ ↦
    hpk.trans (partitionVariation_le_superposePartitions (fun t ↦ Y t ω) π hkq)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ partitionVariation_nonneg (fun t ↦ Y t ω) (superposePartitions π q))
    (hY.integrable_partitionVariation (superposePartitions π q)) p
  exact ⟨ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub),
    (le_div_iff₀' hp).mpr (hmarkov.trans
      (hY.integral_partitionVariation_zero_le_varMeanBound (superposePartitions π q)))⟩

private theorem measureReal_iSup_partitionVariation_gt_le (hY : IsGammaGHLevyProcess P Y a b 0 σ)
    {T : ℝ} (π : ℕ → IntervalPartition T) {r : ℝ} (hr : 0 < r) :
    P.real {ω | ENNReal.ofReal r < ⨆ k : ℕ, ENNReal.ofReal (partitionVariation (fun t ↦ Y t ω)
      (π k))} ≤ varMeanBound a b σ T / r := by
  let := hY.isProbabilityMeasure
  let V (k : ℕ) (ω : Ω) : ℝ := partitionVariation (fun t ↦ Y t ω) (π k)
  let C : ℕ → Set Ω := fun q ↦ ⋃ k ∈ Finset.Iic q, {ω | r < V k ω}
  have hC_mono : Monotone C := fun q₁ q₂ hq ω hω ↦ by
    simp only [C, mem_iUnion, Finset.mem_Iic] at hω ⊢
    obtain ⟨k, hkq, hrk⟩ := hω; exact ⟨k, hkq.trans hq, hrk⟩
  have hC_union : (⋃ q : ℕ, C q) =
      {ω | ENNReal.ofReal r < ⨆ k : ℕ, ENNReal.ofReal (V k ω)} := by
    ext ω; simp only [C, mem_iUnion, Finset.mem_Iic, mem_ofPred_eq, lt_iSup_iff]
    exact ⟨fun ⟨_, k, _, hrk⟩ ↦ ⟨k, (ENNReal.ofReal_lt_ofReal_iff (hr.trans hrk)).mpr hrk⟩,
      fun ⟨k, hrk⟩ ↦ ⟨k, k, le_rfl, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hrk⟩⟩
  have hlim_real : Tendsto (fun q ↦ P.real (C q)) atTop
      (𝓝 (P.real {ω | ENNReal.ofReal r < ⨆ k : ℕ, ENNReal.ofReal (V k ω)})) := by
    rw [← hC_union]; simp_rw [measureReal_def]
    exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
      (tendsto_measure_iUnion_atTop hC_mono)
  refine le_of_tendsto' hlim_real fun q ↦ ?_
  have hCq_sub : C q ⊆ {ω | ∃ k ≤ q, r ≤ V k ω} := fun ω hω ↦ by
    simp only [C, mem_iUnion, Finset.mem_Iic, mem_ofPred_eq] at hω
    obtain ⟨k, hkq, hrk⟩ := hω; exact ⟨k, hkq, hrk.le⟩
  have hstep := hY.measureReal_finsetSup_partitionVariation_ge_le π q hr
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hCq_sub)).trans
    (hstep.1.trans hstep.2)

/-- **Uniform superposition Markov bound**: for centered `IsGammaGHLevyProcess P Y a b 0 σ`, any
partition sequence `π : ℕ → IntervalPartition T`, and any `0 < p`,
`P.real {ω | ENNReal.ofReal p ≤ ⨆ k, ENNReal.ofReal (V_k(ω))} ≤ varMeanBound a b σ T / p`. -/
theorem measureReal_iSup_partitionVariation_ge_le (hY : IsGammaGHLevyProcess P Y a b 0 σ)
    {T : ℝ} (π : ℕ → IntervalPartition T) {p : ℝ} (hp : 0 < p) :
    P.real {ω | ENNReal.ofReal p ≤
      ⨆ k : ℕ, ENNReal.ofReal (partitionVariation (fun t ↦ Y t ω) (π k))} ≤
      varMeanBound a b σ T / p := by
  let := hY.isProbabilityMeasure
  let r : ℕ → ℝ := fun n ↦ p * (1 - ((n : ℝ) + 2)⁻¹)
  have hr_pos (n : ℕ) : 0 < r n :=
    mul_pos hp (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  have hr_lt (n : ℕ) : r n < p := mul_lt_of_lt_one_right hp (sub_lt_self 1 (by positivity))
  have hr_lim : Tendsto r atTop (𝓝 p) := by
    simpa [r] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_mul p
  refine ge_of_tendsto' ((tendsto_const_nhds (x := varMeanBound a b σ T)).div hr_lim hp.ne')
    fun n ↦ ?_
  have hsub : {ω | ENNReal.ofReal p ≤
      ⨆ k : ℕ, ENNReal.ofReal (partitionVariation (fun t ↦ Y t ω) (π k))} ⊆
      {ω | ENNReal.ofReal (r n) <
        ⨆ k : ℕ, ENNReal.ofReal (partitionVariation (fun t ↦ Y t ω) (π k))} :=
    fun _ hω ↦ ((ENNReal.ofReal_lt_ofReal_iff hp).mpr (hr_lt n)).trans_le hω
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans
    (hY.measureReal_iSup_partitionVariation_gt_le π (hr_pos n))

/-- For centered `IsGammaGHLevyProcess P Y a b 0 σ` and any `π : ℕ → IntervalPartition T`,
`P {ω | (⨆ k, ENNReal.ofReal (V_k(ω))) = ⊤} = 0`. -/
theorem measure_iSup_partitionVariation_eq_top_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ)
    {T : ℝ} (π : ℕ → IntervalPartition T) :
    P {ω | (⨆ k : ℕ, ENNReal.ofReal (partitionVariation (fun t ↦ Y t ω) (π k))) = ⊤} = 0 := by
  let := hY.isProbabilityMeasure
  let A : Set Ω := {ω | (⨆ k : ℕ, ENNReal.ofReal (partitionVariation (fun t ↦ Y t ω) (π k))) = ⊤}
  have hle_n : ∀ n : ℕ, P.real A ≤ varMeanBound a b σ T / ((n : ℝ) + 1) := fun n ↦ by
    have hsub : A ⊆ {ω | ENNReal.ofReal ((n : ℝ) + 1) ≤
        ⨆ k : ℕ, ENNReal.ofReal (partitionVariation (fun t ↦ Y t ω) (π k))} :=
      fun _ (hω : _ = ⊤) ↦ by simp [hω]
    exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans
      (hY.measureReal_iSup_partitionVariation_ge_le π (by positivity))
  have hlim0 : Tendsto (fun n : ℕ ↦ varMeanBound a b σ T / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_one_div (varMeanBound a b σ T)]
    simpa using (tendsto_const_nhds (x := varMeanBound a b σ T)).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hreal0 : P.real A = 0 := le_antisymm (ge_of_tendsto' hlim0 hle_n) measureReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff (P A)).mp hreal0 |>.resolve_right (measure_ne_top P A)

/-- For any `IsGammaGHLevyProcess P Y a b μ σ` (arbitrary drift `μ : ℝ`) and any
`π : ℕ → IntervalPartition T`, `P {ω | (⨆ k, ENNReal.ofReal (V_k(ω))) = ⊤} = 0`. -/
theorem measure_iSup_partitionVariation_eq_top (hY : IsGammaGHLevyProcess P Y a b μ σ)
    {T : ℝ} (π : ℕ → IntervalPartition T) :
    P {ω | (⨆ k : ℕ, ENNReal.ofReal (partitionVariation (fun t ↦ Y t ω) (π k))) = ⊤} = 0 := by
  have h0 : IsGammaGHLevyProcess P (centeredProcess Y μ) a b 0 σ :=
    isGammaGHLevyProcess_centeredProcess_iff.mpr hY
  have heq : {ω | (⨆ k : ℕ, ENNReal.ofReal (partitionVariation (fun t ↦ Y t ω) (π k))) = ⊤} =
      {ω | (⨆ k : ℕ, ENNReal.ofReal
        (partitionVariation (fun t ↦ centeredProcess Y μ t ω) (π k))) = ⊤} := by
    ext ω; simp only [mem_ofPred_eq, ← not_lt_top_iff,
      ← hasAsymptoticBoundedVariationOnSeq_iff_iSup_lt_top, centeredProcess_apply,
      hasAsymptoticBoundedVariationOnSeq_sub_mul_iff]
  rw [heq]; exact h0.measure_iSup_partitionVariation_eq_top_zero π

end SuperpositionBound

section MainVariationTheorems
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {a b μ σ : ℝ}

private theorem prob_eq_one_of_ae [IsProbabilityMeasure P] {s : Set Ω}
    (hs : ∀ᵐ ω ∂P, ω ∈ s) : P s = 1 := by
  have hcompl : P sᶜ = 0 := mem_ae_iff.mp hs
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
    _ = P (s ∪ sᶜ) := by rw [union_compl_self]
    _ ≤ P s + P sᶜ := measure_union_le s sᶜ
    _ = P s := by rw [hcompl, add_zero]

private theorem isCadlag_continuousWithinAt_Ici {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ici t) t := by
  let t' : ℝ≥0 := ⟨t, ht⟩
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ici t') t' :=
    continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous t')
  have hmap : Tendsto Real.toNNReal (𝓝[Ici t] t) (𝓝[Ici t'] t') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc := (continuous_real_toNNReal.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ici t))
        rwa [Real.toNNReal_of_nonneg ht] at hc)
      (by
        filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
        change t' ≤ Real.toNNReal s
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s (ht.trans hs)]; exact hs)
  exact (hrc.tendsto.comp hmap).congr' (by
    filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    simp [Real.coe_toNNReal s (ht.trans hs)])

/-- **Sequence-wise almost-sure asymptotic bounded variation**: for every
`IsGammaGHLevyProcess P Y a b μ σ` and every partition sequence `π : ℕ → IntervalPartition T`
(requiring zero sample-path regularity), `Y` has asymptotic bounded variation along `π` almost
surely under `P`. -/
theorem ae_hasAsymptoticBoundedVariationOnSeq (hY : IsGammaGHLevyProcess P Y a b μ σ)
    {T : ℝ} (π : ℕ → IntervalPartition T) :
    ∀ᵐ ω ∂P, HasAsymptoticBoundedVariationOnSeq (fun t ↦ Y t ω) π := by
  rw [ae_iff]
  have heq : {ω | ¬ HasAsymptoticBoundedVariationOnSeq (fun t ↦ Y t ω) π} =
      {ω | (⨆ k : ℕ, ENNReal.ofReal (partitionVariation (fun t ↦ Y t ω) (π k))) = ⊤} := by
    ext ω; simp [hasAsymptoticBoundedVariationOnSeq_iff_iSup_lt_top]
  rw [heq]; exact hY.measure_iSup_partitionVariation_eq_top π

/-- **Almost-sure classical bounded variation under right-continuity** on `[0, T]` (`0 < T`). -/
theorem ae_boundedVariationOn_of_rightContinuous (hY : IsGammaGHLevyProcess P Y a b μ σ)
    {T : ℝ} (hT : 0 < T)
    (hrc : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt (fun s ↦ Y s ω) (Set.Ici t) t) :
    ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ Y t ω) (Set.Icc 0 T) := by
  filter_upwards [hrc, hY.ae_hasAsymptoticBoundedVariationOnSeq (dyadicIntervalPartition hT)]
    with ω hω_rc hω_abv
  exact (boundedVariationOn_of_rightContinuous_dyadic hT hω_rc
    ((hasAsymptoticBoundedVariationOnSeq_iff_iSup_lt_top _ _).mp hω_abv)).1
/-- Under `ae_boundedVariationOn_of_rightContinuous`, `{ω | totalVariationSup (Y · ω) T < ⊤}` has
probability `1`. -/
theorem measure_totalVariationSup_lt_top_eq_one_of_rightContinuous
    (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ} (hT : 0 < T)
    (hrc : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt (fun s ↦ Y s ω) (Set.Ici t) t) :
    P {ω | totalVariationSup (fun t ↦ Y t ω) T < ⊤} = 1 := by
  let := hY.isProbabilityMeasure
  refine prob_eq_one_of_ae ?_
  filter_upwards [hY.ae_boundedVariationOn_of_rightContinuous hT hrc] with ω hω
  exact (totalVariationSup_lt_top_iff_boundedVariationOn (fun t ↦ Y t ω) hT).mpr hω
/-- **Almost-sure uniform asymptotic bounded variation under right-continuity**. -/
theorem ae_hasAsymptoticBoundedVariation_of_rightContinuous
    (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ} (hT : 0 < T)
    (hrc : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt (fun s ↦ Y s ω) (Set.Ici t) t) :
    ∀ᵐ ω ∂P, HasAsymptoticBoundedVariation (fun t ↦ Y t ω) T := by
  filter_upwards [hY.ae_boundedVariationOn_of_rightContinuous hT hrc] with ω hω
  exact BoundedVariationOn.hasAsymptoticBoundedVariation hω

/-- **Almost-sure classical bounded variation of càdlàg Gamma-GH Lévy processes** on `[0, T]`. -/
theorem ae_boundedVariationOn_of_isLevyProcess (hY : IsGammaGHLevyProcess P Y a b μ σ)
    (hL : ProbabilityTheory.IsLevyProcess P Y) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ Y t ω) (Set.Icc 0 T) :=
  hY.ae_boundedVariationOn_of_rightContinuous hT
    (ae_of_all _ fun ω _ ht ↦ isCadlag_continuousWithinAt_Ici (hL.isCadlag ω) ht.1)
/-- For any càdlàg `gamma-gh(a, b, 0, μ, σ)` Lévy process and `0 < T`,
`P {ω | totalVariationSup (fun t ↦ Y t ω) T < ⊤} = 1`. -/
theorem measure_totalVariationSup_lt_top_eq_one_of_isLevyProcess
    (hY : IsGammaGHLevyProcess P Y a b μ σ) (hL : ProbabilityTheory.IsLevyProcess P Y)
    {T : ℝ} (hT : 0 < T) :
    P {ω | totalVariationSup (fun t ↦ Y t ω) T < ⊤} = 1 :=
  hY.measure_totalVariationSup_lt_top_eq_one_of_rightContinuous hT
    (ae_of_all _ fun ω _ ht ↦ isCadlag_continuousWithinAt_Ici (hL.isCadlag ω) ht.1)
/-- **Uniform almost-sure asymptotic bounded variation of càdlàg Gamma-GH Lévy processes**. -/
theorem ae_hasAsymptoticBoundedVariation_of_isLevyProcess (hY : IsGammaGHLevyProcess P Y a b μ σ)
    (hL : ProbabilityTheory.IsLevyProcess P Y) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P, HasAsymptoticBoundedVariation (fun t ↦ Y t ω) T :=
  hY.ae_hasAsymptoticBoundedVariation_of_rightContinuous hT
    (ae_of_all _ fun ω _ ht ↦ isCadlag_continuousWithinAt_Ici (hL.isCadlag ω) ht.1)

end MainVariationTheorems
end IsGammaGHLevyProcess

/-- **Disproof of `P(V_T < ∞) = 0` on canonical càdlàg `gamma-gh` Lévy processes**: for all
`0 < a`, `0 < b`, `0 < σ`, `0 < T`, and `μ : ℝ`, `P(V_T < ∞) = 1 ≠ 0`. -/
theorem measure_totalVariationSup_lt_top_canonicalGammaGHProcess_eq_one
    {a b : ℝ} (μ : ℝ) {σ T : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (hT : 0 < T) :
    (canonicalGammaGHLaw a b σ)
        {ω | totalVariationSup (fun t ↦ canonicalGammaGHProcess a b μ σ t ω) T < ⊤} = 1 ∧
      (canonicalGammaGHLaw a b σ)
        {ω | totalVariationSup (fun t ↦ canonicalGammaGHProcess a b μ σ t ω) T < ⊤} ≠ 0 := by
  have hm := (isGammaGHLevyProcess_canonicalGammaGHProcess μ ha hb hσ)
    |>.measure_totalVariationSup_lt_top_eq_one_of_isLevyProcess
      (isLevyProcess_canonicalGammaGHProcess μ ha hb hσ) hT
  exact ⟨hm, hm.symm ▸ one_ne_zero⟩
/-- Concrete unit-parameter witness (`a = b = σ = T = 1`, `μ = 0`) showing `P(V_1 < ∞) = 1 ≠ 0`. -/
theorem measure_totalVariationSup_lt_top_canonicalGammaGHProcess_unit :
    (canonicalGammaGHLaw 1 1 1)
        {ω | totalVariationSup (fun t ↦ canonicalGammaGHProcess 1 1 0 1 t ω) 1 < ⊤} = 1 ∧
      (canonicalGammaGHLaw 1 1 1)
        {ω | totalVariationSup (fun t ↦ canonicalGammaGHProcess 1 1 0 1 t ω) 1 < ⊤} ≠ 0 :=
  measure_totalVariationSup_lt_top_canonicalGammaGHProcess_eq_one 0 one_pos one_pos one_pos one_pos

end Papers.arxiv_2212_06268
end
