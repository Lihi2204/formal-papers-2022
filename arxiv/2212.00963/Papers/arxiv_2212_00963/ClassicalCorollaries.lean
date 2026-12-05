module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makiko Sasada, Ryosuke Uozumi, "Yang-Baxter
   maps and independence preserving property", arXiv:2212.00963,
   https://arxiv.org/abs/2212.00963, DOI: https://doi.org/10.1214/24-ejp1107. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00963.Maps
public import Papers.arxiv_2212_00963.ClassicalMaps
public import Papers.arxiv_2212_00963.Distributions
public import Papers.arxiv_2212_00963.IndependencePreserving
public import Papers.arxiv_2212_00963.Reductions
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.MeasureTheory.Measure.FiniteMeasure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.InverseGamma.Basic

/-!
# Classical IP Corollaries and Zero-Temperature Tropical Limits

This module derives the historical coordinate independence preserving (IP) laws reviewed in
Section 3.2 of Sasada & Uozumi (`arXiv:2212.00963`, `Yang-Baxter_submit_ver2.tex`) and the four
zero-temperature tropical limits from the Section 1 unification diagram, all under standard Lean
axioms:

1. **Generalized Beta `\mathrm{Be}_\delta(a, b, c)` on `(0, 1)` and `F_{\mathrm{Be}}^\delta`,
   `F_{\mathrm{Be}}`**: pushforward `betaDeltaMeasure` under `oddsInvMap`, identification
   `betaDeltaMeasure a b c 1 = ProbabilityTheory.betaMeasure a b`, and IP laws for
   `F_{\mathrm{Be}}^\delta` and `F_{\mathrm{Be}}` on `(0, 1)^2`.
2. **Coordinate `F_{\mathrm{K-Ga},A}` and Lukacs `F_{\mathrm{Ga}}`**: pushforward and `IndepFun`
   laws on `\mathbb{R}_+^2 \to \mathbb{R}_+ \times (0, 1)` and `\mathbb{R}_+^2`.
3. **Normalized `F_{\mathrm{GIG-Ga}}^+ = F_{\mathrm{GIG}}^{+,1,0}` and Matsumoto–Yor
   `F_{\mathrm{GIG-Ga}}`**: `\beta \to 0^+` singular limit of `cor:ip (v)` via dominated
   convergence and Scheffé's lemma, conjugated by `I_d \times I`.
4. **Interval bijections and `HasIPProperty`** for the classical maps, plus **zero-temperature
   tropical limits** (`F_{\mathrm{Ga}}^+ \to F_{\mathrm{Exp}}`,
   `\pi \circ F_{\mathrm{Be}}^+ \circ \pi \to F_{\mathrm{Be,zero}}`,
   `F_{\mathrm{GIG}}^{\alpha,\beta} \to F_{\mathrm{GIG,zero}}^{\alpha,\beta}`, and
   `F_{\mathrm{GIG-Ga}}^+ \to F_{\mathrm{GIG,zero}}^{0,\infty}`).
-/

public section

namespace Papers.arxiv_2212_00963

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

/-! ### Private measure, dominated convergence, and tropical helpers -/

private lemma indepFun_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ × ℝ → ℝ × ℝ} (hFm : Measurable F)
    {μ ν μ' ν' : Measure ℝ} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    {X Y : Ω → ℝ} (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : IndepFun X Y P)
    (hmap : (μ.prod ν).map F = μ'.prod ν') :
    IndepFun (fun ω ↦ (F (X ω, Y ω)).1) (fun ω ↦ (F (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (F (X ω, Y ω)).1) μ' P ∧ HasLaw (fun ω ↦ (F (X ω, Y ω)).2) ν' P :=
  let ⟨hU, hV, hUV⟩ := (detailedBalance_iff_indepFun hFm hX hY hXY).mp hmap
  ⟨hUV, hU, hV⟩

private lemma map_prod_comp {μ ν : Measure ℝ} [SFinite ν] {F : ℝ × ℝ → ℝ × ℝ}
    {h₁ h₂ g₁ g₂ : ℝ → ℝ} (hFm : Measurable F) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    (μ.prod ν).map (fun z ↦ Prod.map h₁ h₂ (F (Prod.map g₁ g₂ z))) =
      (((μ.map g₁).prod (ν.map g₂)).map F).map (Prod.map h₁ h₂) := by
  have h1 : (μ.prod ν).map (fun z ↦ Prod.map h₁ h₂ (F (Prod.map g₁ g₂ z))) =
      ((μ.prod ν).map (F ∘ Prod.map g₁ g₂)).map (Prod.map h₁ h₂) :=
    (Measure.map_map (hh₁.prodMap hh₂) (hFm.comp (hg₁.prodMap hg₂))).symm
  rw [h1, ← Measure.map_map hFm (hg₁.prodMap hg₂), ← Measure.map_prod_map μ ν hg₁ hg₂]

private lemma ae_mem_prod {μ ν : Measure ℝ} {A B : Set ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ A) (hν : ∀ᵐ y ∂ν, y ∈ B) : ∀ᵐ z ∂(μ.prod ν), z ∈ A ×ˢ B :=
  (Measure.quasiMeasurePreserving_fst.ae hμ).and (Measure.quasiMeasurePreserving_snd.ae hν)

private lemma isNonDirac_gammaMeasure (a r : ℝ) : IsNonDirac (gammaMeasure a r) :=
  isNonDirac_of_eq_withDensity_volume
    (by rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, Measure.restrict_univ])

private lemma isNonDirac_betaMeasure (a b : ℝ) :
    IsNonDirac (ProbabilityTheory.betaMeasure a b) :=
  isNonDirac_of_eq_withDensity_volume
    (TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo a b)

private lemma isNonDirac_betaPrimeMeasure (a b : ℝ) :
    IsNonDirac (TauCeti.Probability.betaPrimeMeasure a b) := by
  rw [← betaPrimeDeltaMeasure_one a b 0]
  exact isNonDirac_of_nullSingletonClass _

private lemma isNonDirac_inverseGammaMeasure (a r : ℝ) :
    IsNonDirac (TauCeti.Probability.inverseGammaMeasure a r) :=
  isNonDirac_of_eq_withDensity_volume
    (by rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity, Measure.restrict_univ])

/-! ### Generalized Beta `\mathrm{Be}_\delta(a, b, c)` and `F_{\mathrm{Be}}^\delta`,
`F_{\mathrm{Be}}` -/

/-- Generalized Beta probability measure `\mathrm{Be}_\delta(a, b, c)` on `(0, 1)`, defined as the
pushforward of `\mathrm{Be}'_\delta(a, b, c)` under `oddsInvMap x = x / (1 + x)`. -/
def betaDeltaMeasure (a b c delta : ℝ) : Measure ℝ :=
  (betaPrimeDeltaMeasure a b c delta).map oddsInvMap

theorem betaDeltaMeasure_def (a b c delta : ℝ) :
    betaDeltaMeasure a b c delta = (betaPrimeDeltaMeasure a b c delta).map oddsInvMap := by rfl

instance (a b c delta : ℝ) : IsFiniteMeasure (betaDeltaMeasure a b c delta) := by
  unfold betaDeltaMeasure; infer_instance

instance (a b c delta : ℝ) : NullSingletonClass (betaDeltaMeasure a b c delta) := by
  refine ⟨fun x ↦ ?_⟩
  unfold betaDeltaMeasure
  rw [Measure.map_apply measurable_oddsInvMap (measurableSet_singleton x)]
  refine measure_mono_null (fun y hy ↦ ?_)
    (measure_union_null (ae_iff.mp (ae_mem_Ioi_betaPrimeDeltaMeasure a b c delta))
      (NullSingletonClass.measure_singleton (oddsMap x)))
  rw [mem_preimage, mem_singleton_iff] at hy
  by_cases hy0 : y ∈ Ioi (0 : ℝ)
  · right; rw [mem_singleton_iff, ← oddsMap_oddsInvMap hy0, hy]
  · left; exact hy0

theorem ae_mem_Ioo_betaDeltaMeasure (a b c delta : ℝ) :
    ∀ᵐ x ∂betaDeltaMeasure a b c delta, x ∈ Ioo 0 1 := by
  unfold betaDeltaMeasure
  exact (ae_map_iff measurable_oddsInvMap.aemeasurable measurableSet_Ioo).mpr
    ((ae_mem_Ioi_betaPrimeDeltaMeasure a b c delta).mono fun _ hx ↦ oddsInvMap_mapsTo_Ioo hx)

theorem isProbabilityMeasure_betaDeltaMeasure {a b c delta : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < delta) : IsProbabilityMeasure (betaDeltaMeasure a b c delta) :=
  have _ := isProbabilityMeasure_betaPrimeDeltaMeasure (c := c) ha hb hd
  ⟨by rw [betaDeltaMeasure, Measure.map_apply measurable_oddsInvMap MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem map_oddsMap_betaDeltaMeasure (a b c delta : ℝ) :
    (betaDeltaMeasure a b c delta).map oddsMap = betaPrimeDeltaMeasure a b c delta := by
  unfold betaDeltaMeasure
  rw [Measure.map_map measurable_oddsMap measurable_oddsInvMap]
  exact (Measure.map_congr ((ae_mem_Ioi_betaPrimeDeltaMeasure a b c delta).mono fun _ hx ↦
    oddsMap_oddsInvMap hx)).trans Measure.map_id

theorem map_oddsInvMap_betaPrimeMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (TauCeti.Probability.betaPrimeMeasure a b).map oddsInvMap =
      ProbabilityTheory.betaMeasure a b := by
  rw [← betaPrimeMeasure_eq_map_oddsMap ha hb,
    Measure.map_map measurable_oddsInvMap measurable_oddsMap]
  exact (Measure.map_congr ((TauCeti.Probability.ae_mem_Ioo_betaMeasure a b).mono fun _ hx ↦
    oddsInvMap_oddsMap hx)).trans Measure.map_id

theorem betaDeltaMeasure_one {a b : ℝ} (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    betaDeltaMeasure a b c 1 = ProbabilityTheory.betaMeasure a b := by
  rw [betaDeltaMeasure, betaPrimeDeltaMeasure_one, map_oddsInvMap_betaPrimeMeasure ha hb]

private lemma prod_oddsInvMap_FBeDeltaPlus {δ : ℝ} (hδ : 0 < δ) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1) :
    Prod.map oddsInvMap oddsInvMap (FBeDeltaPlus δ (Prod.map oddsMap oddsMap z)) =
      FBeDelta δ z := by
  have hw : Prod.map oddsMap oddsMap z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0 :=
    ⟨oddsMap_mapsTo_Ioi hz.1, oddsMap_mapsTo_Ioi hz.2⟩
  have hzw : Prod.map oddsInvMap oddsInvMap (Prod.map oddsMap oddsMap z) = z :=
    Prod.ext (oddsInvMap_oddsMap hz.1) (oddsInvMap_oddsMap hz.2)
  have hconj := FBeDeltaPlus_conj_FBeDelta hδ hw
  rw [hzw] at hconj
  have hbd := FBeDelta_mapsTo_IooProd hδ hz
  rw [hconj, Prod.map_map]
  exact Prod.ext (oddsInvMap_oddsMap hbd.1) (oddsInvMap_oddsMap hbd.2)

/-- Historical Koudou–Vallois Beta IP law (`sec:IP`) for `F_{\mathrm{Be}}^\delta` on `(0, 1)^2`:
`X \sim \mathrm{Be}_\delta(a + b, \lambda, -\lambda - b)` and `Y \sim \mathrm{Be}(a, b)` map to
`U \sim \mathrm{Be}_\delta(\lambda + b, a, -a - b)` and `V \sim \mathrm{Be}(\lambda, b)`. -/
theorem cor_ip_FBeDelta_map {δ a b lam : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b)
    (hlam : 0 < lam) :
    ((betaDeltaMeasure (a + b) lam (-lam - b) δ).prod (ProbabilityTheory.betaMeasure a b)).map
        (FBeDelta δ) =
      (betaDeltaMeasure (lam + b) a (-a - b) δ).prod (ProbabilityTheory.betaMeasure lam b) := by
  have _ := isProbabilityMeasure_betaDeltaMeasure (c := -lam - b) (add_pos ha hb) hlam hδ
  have _ := isProbabilityMeasureBeta ha hb
  have _ := isProbabilityMeasure_betaDeltaMeasure (c := -a - b) (add_pos hlam hb) ha hδ
  have _ := isProbabilityMeasureBeta hlam hb
  have _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure hlam hb
  have hae : ∀ᵐ z ∂((betaDeltaMeasure (a + b) lam (-lam - b) δ).prod
      (ProbabilityTheory.betaMeasure a b)),
      FBeDelta δ z = Prod.map oddsInvMap oddsInvMap
        (FBeDeltaPlus δ (Prod.map oddsMap oddsMap z)) :=
    (ae_mem_prod (ae_mem_Ioo_betaDeltaMeasure _ _ _ _)
      (TauCeti.Probability.ae_mem_Ioo_betaMeasure a b)).mono
      fun _ hz ↦ (prod_oddsInvMap_FBeDeltaPlus hδ hz).symm
  rw [Measure.map_congr hae,
    map_prod_comp (measurable_FBeDeltaPlus δ) measurable_oddsInvMap measurable_oddsInvMap
      measurable_oddsMap measurable_oddsMap,
    map_oddsMap_betaDeltaMeasure, betaPrimeMeasure_eq_map_oddsMap ha hb]
  have hc := cor_ip_i_FBeDeltaPlus_betaPrimeDelta_map (a := lam + b / 2) (b := a + b / 2)
    (lam := b) hδ (half_pos hb) (lt_min (by linarith) (by linarith))
  have h1 : a + b / 2 + b / 2 = a + b := by ring
  have h2 : lam + b / 2 - b / 2 = lam := by ring
  have h3 : -(lam + b / 2) - b / 2 = -lam - b := by ring
  have h4 : a + b / 2 - b / 2 = a := by ring
  have h5 : lam + b / 2 + b / 2 = lam + b := by ring
  have h6 : -(a + b / 2) - b / 2 = -a - b := by ring
  rw [h1, h2, h3, h4, h5, h6] at hc
  rw [hc, ← Measure.map_prod_map _ _ measurable_oddsInvMap measurable_oddsInvMap,
    map_oddsInvMap_betaPrimeMeasure hlam hb]; rfl

/-- Random-variable `IndepFun` form of `cor_ip_FBeDelta_map`. -/
theorem cor_ip_FBeDelta_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {δ a b lam : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b)
    (hlam : 0 < lam) {X Y : Ω → ℝ}
    (hX : HasLaw X (betaDeltaMeasure (a + b) lam (-lam - b) δ) P)
    (hY : HasLaw Y (ProbabilityTheory.betaMeasure a b) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FBeDelta δ (X ω, Y ω)).1) (fun ω ↦ (FBeDelta δ (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FBeDelta δ (X ω, Y ω)).1)
        (betaDeltaMeasure (lam + b) a (-a - b) δ) P ∧
      HasLaw (fun ω ↦ (FBeDelta δ (X ω, Y ω)).2) (ProbabilityTheory.betaMeasure lam b) P := by
  have _ := isProbabilityMeasure_betaDeltaMeasure (c := -a - b) (add_pos hlam hb) ha hδ
  have _ := isProbabilityMeasureBeta hlam hb
  exact indepFun_of_map (measurable_FBeDelta δ) hX hY hXY (cor_ip_FBeDelta_map hδ ha hb hlam)

/-- Historical Wesolowski Beta IP law (`sec:IP`) for `F_{\mathrm{Be}}` on `(0, 1)^2`:
`X \sim \mathrm{Be}(a, b)` and `Y \sim \mathrm{Be}(a + b, c)` map to
`U \sim \mathrm{Be}(c, b)` and `V \sim \mathrm{Be}(b + c, a)`. -/
theorem cor_ip_FBe_map {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((ProbabilityTheory.betaMeasure a b).prod (ProbabilityTheory.betaMeasure (a + b) c)).map FBe =
      (ProbabilityTheory.betaMeasure c b).prod (ProbabilityTheory.betaMeasure (b + c) a) := by
  have _ := isProbabilityMeasureBeta ha hb
  have _ := isProbabilityMeasureBeta (add_pos ha hb) hc
  have _ := isProbabilityMeasureBeta hc hb
  have _ := isProbabilityMeasureBeta (add_pos hb hc) ha
  have hae : ∀ᵐ z ∂((ProbabilityTheory.betaMeasure a b).prod
      (ProbabilityTheory.betaMeasure (a + b) c)),
      FBe z = swapMap (FBeDelta 1 (swapMap z)) :=
    (ae_mem_prod (TauCeti.Probability.ae_mem_Ioo_betaMeasure a b)
      (TauCeti.Probability.ae_mem_Ioo_betaMeasure (a + b) c)).mono
      fun _ hz ↦ FBe_eq_swap_FBeDelta_one_swap hz
  have h1 := cor_ip_FBeDelta_map zero_lt_one ha hb hc
  rw [betaDeltaMeasure_one (-c - b) (add_pos ha hb) hc,
    betaDeltaMeasure_one (-a - b) (add_pos hc hb) ha, add_comm c b] at h1
  have hcomp : ((ProbabilityTheory.betaMeasure a b).prod
      (ProbabilityTheory.betaMeasure (a + b) c)).map FBe =
      (((ProbabilityTheory.betaMeasure a b).prod (ProbabilityTheory.betaMeasure (a + b) c)).map
        ((swapMap ∘ FBeDelta 1) ∘ swapMap)) :=
    Measure.map_congr hae
  have hsw : swapMap = Prod.swap := funext fun _ ↦ by rw [swapMap_def]; rfl
  rw [hcomp, hsw,
    ← Measure.map_map (measurable_swap.comp (measurable_FBeDelta 1)) measurable_swap,
    Measure.prod_swap, ← Measure.map_map measurable_swap (measurable_FBeDelta 1),
    h1, Measure.prod_swap]

/-- Random-variable `IndepFun` form of `cor_ip_FBe_map`. -/
theorem cor_ip_FBe_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {X Y : Ω → ℝ} (hX : HasLaw X (ProbabilityTheory.betaMeasure a b) P)
    (hY : HasLaw Y (ProbabilityTheory.betaMeasure (a + b) c) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FBe (X ω, Y ω)).1) (fun ω ↦ (FBe (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FBe (X ω, Y ω)).1) (ProbabilityTheory.betaMeasure c b) P ∧
      HasLaw (fun ω ↦ (FBe (X ω, Y ω)).2) (ProbabilityTheory.betaMeasure (b + c) a) P := by
  have _ := isProbabilityMeasureBeta hc hb
  have _ := isProbabilityMeasureBeta (add_pos hb hc) ha
  exact indepFun_of_map measurable_FBe hX hY hXY (cor_ip_FBe_map ha hb hc)

/-! ### Classical `F_{\mathrm{K-Ga},A}` and Lukacs `F_{\mathrm{Ga}}` -/

private lemma prod_id_oddsInvMap_FKGaAPlus {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    Prod.map id oddsInvMap (FKGaAPlus z) = FKGaA z := by
  rw [FKGaAPlus_conj_FKGaA hz, Prod.map_map]
  exact Prod.ext rfl (oddsInvMap_oddsMap (FKGaA_mapsTo_Ioi_Ioo hz).2)

/-- Historical Koudou–Vallois IP law (`sec:IP`) for `F_{\mathrm{K-Ga},A}` on `\mathbb{R}_+^2 \to
\mathbb{R}_+ \times (0, 1)`: `X \sim \mathrm{K}^{(2)}(a, b, c)` and `Y \sim \mathrm{Ga}(b, c)`
map to `U \sim \mathrm{K}^{(2)}(a + b, -b, c)` and `V \sim \mathrm{Be}(a, b)`. -/
theorem cor_ip_FKGaA_map {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((kummerTypeTwoMeasure a b c).prod (gammaMeasure b c)).map FKGaA =
      (kummerTypeTwoMeasure (a + b) (-b) c).prod (ProbabilityTheory.betaMeasure a b) := by
  have _ := isProbabilityMeasure_kummerTypeTwoMeasure b ha hc
  have _ := isProbabilityMeasure_gammaMeasure hb hc
  have _ := isProbabilityMeasure_kummerTypeTwoMeasure (-b) (add_pos ha hb) hc
  have _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  have hae : ∀ᵐ z ∂((kummerTypeTwoMeasure a b c).prod (gammaMeasure b c)),
      FKGaA z = Prod.map id oddsInvMap (FKGaAPlus z) :=
    (ae_mem_prod (ae_mem_Ioi_kummerTypeTwoMeasure a b c)
      (TauCeti.Probability.ae_pos_gammaMeasure b c)).mono
      fun _ hz ↦ (prod_id_oddsInvMap_FKGaAPlus hz).symm
  have hcl := cor_ip_ii_FKGaAPlus_classical_map (a := c) (b := a + b / 2) (lam := -b) hc
    (neg_neg_iff_pos.mpr hb) (by linarith)
  have h1 : a + b / 2 + -b / 2 = a := by ring
  have h2 : -(-b) = b := by ring
  have h3 : a + b / 2 - -b / 2 = a + b := by ring
  rw [h1, h2, h3] at hcl
  rw [Measure.map_congr hae]
  change ((kummerTypeTwoMeasure a b c).prod (gammaMeasure b c)).map
    (Prod.map id oddsInvMap ∘ FKGaAPlus) = _
  rw [← Measure.map_map (measurable_id.prodMap measurable_oddsInvMap) measurable_FKGaAPlus, hcl,
    ← Measure.map_prod_map _ _ measurable_id measurable_oddsInvMap, Measure.map_id,
    map_oddsInvMap_betaPrimeMeasure ha hb]

/-- Random-variable `IndepFun` form of `cor_ip_FKGaA_map`. -/
theorem cor_ip_FKGaA_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {X Y : Ω → ℝ}
    (hX : HasLaw X (kummerTypeTwoMeasure a b c) P) (hY : HasLaw Y (gammaMeasure b c) P)
    (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FKGaA (X ω, Y ω)).1) (fun ω ↦ (FKGaA (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FKGaA (X ω, Y ω)).1) (kummerTypeTwoMeasure (a + b) (-b) c) P ∧
      HasLaw (fun ω ↦ (FKGaA (X ω, Y ω)).2) (ProbabilityTheory.betaMeasure a b) P := by
  have _ := isProbabilityMeasure_kummerTypeTwoMeasure (-b) (add_pos ha hb) hc
  have _ := isProbabilityMeasureBeta ha hb
  exact indepFun_of_map measurable_FKGaA hX hY hXY (cor_ip_FKGaA_map ha hb hc)

/-- Lukacs' gamma-beta prime IP law (`sec:IP`) for `F_{\mathrm{Ga}}(x, y) = (x + y, x / y)` in the
standard `(p, q, r)` parametrization (`X \sim \mathrm{Ga}(p, r)`, `Y \sim \mathrm{Ga}(q, r)`). -/
theorem cor_ip_FGa_map {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ((gammaMeasure p r).prod (gammaMeasure q r)).map FGa =
      (gammaMeasure (p + q) r).prod (TauCeti.Probability.betaPrimeMeasure p q) := by
  have hc := cor_ip_iv_FGaPlus_gamma_map (a := r) (b := p + q / 2) (lam := -q) hr
    (neg_neg_iff_pos.mpr hq) (by linarith)
  have h1 : p + q / 2 + -q / 2 = p := by ring
  have h2 : -(-q) = q := by ring
  have h3 : p + q / 2 - -q / 2 = p + q := by ring
  rwa [h1, h2, h3] at hc

/-- Random-variable `IndepFun` form of `cor_ip_FGa_map`. -/
theorem cor_ip_FGa_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {X Y : Ω → ℝ} (hX : HasLaw X (gammaMeasure p r) P) (hY : HasLaw Y (gammaMeasure q r) P)
    (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FGa (X ω, Y ω)).1) (fun ω ↦ (FGa (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FGa (X ω, Y ω)).1) (gammaMeasure (p + q) r) P ∧
      HasLaw (fun ω ↦ (FGa (X ω, Y ω)).2) (TauCeti.Probability.betaPrimeMeasure p q) P := by
  have _ := isProbabilityMeasure_gammaMeasure (add_pos hp hq) hr
  have _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure hp hq
  exact indepFun_of_map measurable_FGa hX hY hXY (cor_ip_FGa_map hp hq hr)

/-! ### Singular `\beta \to 0^+` limit: `F_{\mathrm{GIG-Ga}}^+` and Matsumoto–Yor
`F_{\mathrm{GIG-Ga}}` -/

private lemma tendsto_l1_gig5PDFReal_nhdsGT_zero_left (lam a b q : ℝ) (hlam : lam < 0)
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    Tendsto (fun β ↦ ∫ x, ‖gig5PDFReal lam a b β q x - gig5PDFReal lam a b 0 q x‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hK₀_int : IntegrableOn (gig5Kernel lam a b 0 q) (Ioi 0) :=
    (integrableOn_gig5Kernel_Ioi_iff lam a b 0 q).mpr
      (Or.inr (Or.inl ⟨mul_zero a, mul_pos hb hq, hlam⟩))
  have hZ₀_pos : 0 < ∫ t in Ioi (0 : ℝ), gig5Kernel lam a b 0 q t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (gig5Kernel_pos lam a b 0 q hx).le)
      hK₀_int]
    exact lt_of_lt_of_le (by simp)
      (measure_mono (fun x hx ↦ ⟨(gig5Kernel_pos lam a b 0 q hx).ne', hx⟩ :
        Ioi 0 ⊆ Function.support (gig5Kernel lam a b 0 q) ∩ Ioi 0))
  have hK_bound : ∀ᶠ β : ℝ in 𝓝[>] 0, ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖gig5Kernel lam a b β q x‖ ≤ gig5Kernel lam a b 0 q x := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (gig5Kernel_pos lam a b β q hx).le,
      gig5Kernel_of_pos lam a b β q hx, gig5Kernel_of_pos lam a b 0 q hx, mul_zero, zero_mul]
    gcongr; linarith [mul_pos (mul_pos ha hβ) hx]
  have hK_lim : ∀ x ∈ Ioi (0 : ℝ),
      Tendsto (fun β ↦ gig5Kernel lam a b β q x) (𝓝[>] 0) (𝓝 (gig5Kernel lam a b 0 q x)) := by
    intro x hx
    have hc : Continuous fun β : ℝ ↦ x ^ (lam - 1) * Real.exp (-a * β * x - b * q * x⁻¹) := by
      fun_prop
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by
      rw [gig5Kernel_of_pos lam a b 0 q hx, mul_zero])
    exact Eventually.of_forall fun β ↦ (gig5Kernel_of_pos lam a b β q hx).symm
  have hZ_lim : Tendsto (fun β ↦ ∫ t in Ioi (0 : ℝ), gig5Kernel lam a b β q t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), gig5Kernel lam a b 0 q t)) :=
    tendsto_integral_filter_of_dominated_convergence (gig5Kernel lam a b 0 q)
      (Eventually.of_forall fun β ↦ (measurable_gig5Kernel lam a b β q).aestronglyMeasurable)
      hK_bound hK₀_int ((ae_restrict_mem measurableSet_Ioi).mono hK_lim)
  have hp_lim : ∀ᵐ x ∂volume, Tendsto (fun β ↦ gig5PDFReal lam a b β q x) (𝓝[>] 0)
      (𝓝 (gig5PDFReal lam a b 0 q x)) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · exact (gig5PDFReal_of_nonpos lam a b 0 q hx.le).symm ▸ tendsto_const_nhds.congr'
        (Eventually.of_forall fun β ↦ (gig5PDFReal_of_nonpos lam a b β q hx.le).symm)
    · have hp_eq : ∀ᶠ β : ℝ in 𝓝[>] 0, gig5PDFReal lam a b β q x =
          gig5Kernel lam a b β q x / ∫ t in Ioi (0 : ℝ), gig5Kernel lam a b β q t := by
        filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
        exact gig5PDFReal_of_pos ha.le hb.le hβ.le hq.le
          ((integrableOn_gig5Kernel_Ioi_iff lam a b β q).mpr
            (Or.inl ⟨mul_pos ha hβ, mul_pos hb hq⟩)) hx
      rw [gig5PDFReal_of_pos ha.le hb.le le_rfl hq.le hK₀_int hx]
      exact ((hK_lim x hx).div hZ_lim hZ₀_pos.ne').congr' (hp_eq.mono fun _ h ↦ h.symm)
  have hp_mass : ∀ᶠ β : ℝ in 𝓝[>] 0, ∫ x, gig5PDFReal lam a b β q x = 1 := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    exact integral_gig5PDFReal_eq_one ha.le hb.le hβ.le hq.le
      ((integrableOn_gig5Kernel_Ioi_iff lam a b β q).mpr
        (Or.inl ⟨mul_pos ha hβ, mul_pos hb hq⟩))
  exact tendsto_integral_norm_sub_of_tendsto_integral
    (fun β ↦ integrable_gig5PDFReal lam a b β q) (integrable_gig5PDFReal lam a b 0 q)
    (fun β ↦ ae_of_all _ (gig5PDFReal_nonneg lam a b β q)) hp_lim
    ((integral_gig5PDFReal_eq_one ha.le hb.le le_rfl hq.le hK₀_int) ▸
      tendsto_const_nhds.congr' (hp_mass.mono fun _ h ↦ h.symm))

private lemma tendsto_probMeasure_gig5Measure_nhdsGT_zero_left {lam a b q : ℝ} (hlam : lam < 0)
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) {μs : ℝ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ β in 𝓝[>] 0, (μs β : Measure ℝ) = gig5Measure lam a b β q)
    (hν : (ν : Measure ℝ) = gig5Measure lam a b 0 q) :
    Tendsto μs (𝓝[>] 0) (𝓝 ν) := by
  have hfin : Tendsto (fun β ↦ (show FiniteMeasure ℝ from ⟨gig5Measure lam a b β q, inferInstance⟩))
      (𝓝[>] 0) (𝓝 (show FiniteMeasure ℝ from ⟨gig5Measure lam a b 0 q, inferInstance⟩)) :=
    FiniteMeasure.tendsto_of_tendsto_integral_norm_sub
      (fun β ↦ integrable_gig5PDFReal lam a b β q) (integrable_gig5PDFReal lam a b 0 q)
      (fun β ↦ ae_of_all _ (gig5PDFReal_nonneg lam a b β q))
      (ae_of_all _ (gig5PDFReal_nonneg lam a b 0 q))
      (fun β ↦ (gig5Measure_eq_withDensity _ _ _ _ _).trans
        (congrArg _ (funext (gig5PDF_eq_ofReal _ _ _ _ _))))
      ((gig5Measure_eq_withDensity _ _ _ _ _).trans
        (congrArg _ (funext (gig5PDF_eq_ofReal _ _ _ _ _))))
      (tendsto_l1_gig5PDFReal_nhdsGT_zero_left lam a b q hlam ha hb hq)
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds,
    show ν.toFiniteMeasure = ⟨gig5Measure lam a b 0 q, inferInstance⟩ from
      FiniteMeasure.toMeasure_injective hν]
  exact hfin.congr' (hμs.mono fun β hi ↦
    FiniteMeasure.toMeasure_injective (a₁ := ⟨gig5Measure lam a b β q, inferInstance⟩) hi.symm)

private def clampPosCC (ε : ℝ) : ℝ := if 0 < ε then ε else 1
private lemma clampPosCC_pos (ε : ℝ) : 0 < clampPosCC ε := by
  change 0 < if 0 < ε then ε else 1; split_ifs with h <;> [exact h; exact one_pos]
private lemma clampPosCC_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, clampPosCC ε = ε :=
  eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hε h

private lemma tendsto_FGIG_one_nhdsGT_FGIGGaPlus {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    Tendsto (fun β : ℝ ↦ FGIG 1 β z) (𝓝[>] 0) (𝓝 (FGIGGaPlus z)) := by
  rcases z with ⟨x, y⟩
  simp only [mem_prod, mem_Ioi] at hz
  have hden1 : 1 + (1 : ℝ) * x * y ≠ 0 := (by nlinarith [mul_pos hz.1 hz.2] :
    0 < 1 + (1 : ℝ) * x * y).ne'
  have hden2 : (1 : ℝ) + 0 * x * y ≠ 0 := by norm_num
  have h1 : ContinuousAt (fun β : ℝ ↦ y * (1 + β * x * y) / (1 + 1 * x * y)) 0 :=
    ((continuousAt_const.mul (continuousAt_const.add
      ((continuousAt_id.mul_const x).mul_const y))).div continuousAt_const hden1)
  have h2 : ContinuousAt (fun β : ℝ ↦ x * (1 + 1 * x * y) / (1 + β * x * y)) 0 :=
    continuousAt_const.div (continuousAt_const.add ((continuousAt_id.mul_const x).mul_const y))
      hden2
  have ht := (h1.prodMk h2).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [zero_mul, add_zero, mul_one, div_one] at ht
  simpa only [FGIG_apply, FGIGGaPlus_apply, one_mul] using ht

/-- Singular `\beta \to 0^+` limit of `cor:ip (v)` for `F_{\mathrm{GIG-Ga}}^+ =
F_{\mathrm{GIG}}^{+,1,0}` in terms of `gig5Measure`. -/
theorem cor_ip_FGIGGaPlus_gig5_map {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) :
    ((gig5Measure (-lam) a b 1 1).prod (gig5Measure (-lam) b a 0 1)).map FGIGGaPlus =
      (gig5Measure (-lam) b a 1 1).prod (gig5Measure (-lam) a b 0 1) := by
  have _ : IsProbabilityMeasure (gig5Measure (-lam) a b 1 1) :=
    (isProbabilityMeasure_gig5Measure_iff _ _ _ _ _).mpr
      ⟨ha.le, hb.le, zero_le_one, zero_le_one, Or.inl ⟨by positivity, by positivity⟩⟩
  have _ : IsProbabilityMeasure (gig5Measure (-lam) b a 0 1) :=
    (isProbabilityMeasure_gig5Measure_iff _ _ _ _ _).mpr
      ⟨hb.le, ha.le, le_rfl, zero_le_one, Or.inr (Or.inl ⟨by ring, by positivity, by linarith⟩)⟩
  have _ : IsProbabilityMeasure (gig5Measure (-lam) b a 1 1) :=
    (isProbabilityMeasure_gig5Measure_iff _ _ _ _ _).mpr
      ⟨hb.le, ha.le, zero_le_one, zero_le_one, Or.inl ⟨by positivity, by positivity⟩⟩
  have _ : IsProbabilityMeasure (gig5Measure (-lam) a b 0 1) :=
    (isProbabilityMeasure_gig5Measure_iff _ _ _ _ _).mpr
      ⟨ha.le, hb.le, le_rfl, zero_le_one, Or.inr (Or.inl ⟨by ring, by positivity, by linarith⟩)⟩
  have hprob (c d β : ℝ) (hc : 0 < c) (hd : 0 < d) (hβ : 0 < β) :
      IsProbabilityMeasure (gig5Measure (-lam) c d β 1) :=
    (isProbabilityMeasure_gig5Measure_iff _ _ _ _ _).mpr
      ⟨hc.le, hd.le, hβ.le, zero_le_one, Or.inl ⟨mul_pos hc hβ, mul_pos hd one_pos⟩⟩
  let _ (β : ℝ) := hprob b a (clampPosCC β) hb ha (clampPosCC_pos β)
  let _ (β : ℝ) := hprob a b (clampPosCC β) ha hb (clampPosCC_pos β)
  have hwd (c d p : ℝ) : gig5Measure (-lam) c d p 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gig5PDFReal (-lam) c d p 1 x)) :=
    (gig5Measure_eq_withDensity _ _ _ _ _).trans (congrArg _ (funext (gig5PDF_eq_ofReal _ _ _ _ _)))
  have hl1_0 : Tendsto (fun β : ℝ ↦ ∫ x, ‖gig5PDFReal (-lam) a b 1 1 x -
      gig5PDFReal (-lam) a b 1 1 x‖) (𝓝[>] 0) (𝓝 0) := by
    simp only [sub_self, norm_zero, integral_zero]; exact tendsto_const_nhds
  have hl1_y : Tendsto (fun β : ℝ ↦ ∫ y, ‖gig5PDFReal (-lam) b a (clampPosCC β) 1 y -
      gig5PDFReal (-lam) b a 0 1 y‖) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_l1_gig5PDFReal_nhdsGT_zero_left (-lam) b a 1 (neg_lt_zero.mpr hlam) hb ha
      one_pos).congr' (clampPosCC_ev.mono fun β hβ ↦ by dsimp only; rw [hβ])
  simpa only [Measure.coe_toProbabilityMeasure] using
    detailedBalance_of_tendsto_density_pointwise (m₁ := volume) (m₂ := volume)
      (μs := fun _ ↦ (gig5Measure (-lam) a b 1 1).toProbabilityMeasure)
      (νs := fun β ↦ (gig5Measure (-lam) b a (clampPosCC β) 1).toProbabilityMeasure)
      (μ's := fun _ ↦ (gig5Measure (-lam) b a 1 1).toProbabilityMeasure)
      (ν's := fun β ↦ (gig5Measure (-lam) a b (clampPosCC β) 1).toProbabilityMeasure)
      (μ₀ := (gig5Measure (-lam) a b 1 1).toProbabilityMeasure)
      (ν₀ := (gig5Measure (-lam) b a 0 1).toProbabilityMeasure)
      (μ'₀ := (gig5Measure (-lam) b a 1 1).toProbabilityMeasure)
      (ν'₀ := (gig5Measure (-lam) a b 0 1).toProbabilityMeasure)
      (fun _ ↦ integrable_gig5PDFReal _ _ _ _ _) (integrable_gig5PDFReal _ _ _ _ _)
      (fun _ ↦ integrable_gig5PDFReal _ _ _ _ _) (integrable_gig5PDFReal _ _ _ _ _)
      (fun _ ↦ ae_of_all _ (gig5PDFReal_nonneg _ _ _ _ _))
      (ae_of_all _ (gig5PDFReal_nonneg _ _ _ _ _))
      (fun _ ↦ ae_of_all _ (gig5PDFReal_nonneg _ _ _ _ _))
      (ae_of_all _ (gig5PDFReal_nonneg _ _ _ _ _))
      (fun _ ↦ hwd _ _ _) (hwd _ _ _) (fun _ ↦ hwd _ _ _) (hwd _ _ _)
      hl1_0 hl1_y tendsto_const_nhds
      (tendsto_probMeasure_gig5Measure_nhdsGT_zero_left (neg_lt_zero.mpr hlam) ha hb one_pos
        (clampPosCC_ev.mono fun β hβ ↦ by simp [hβ]) rfl)
      (fun β ↦ measurable_FGIG 1 (clampPosCC β)) measurable_FGIGGaPlus
      (fun β ↦ by
        simpa only [Measure.coe_toProbabilityMeasure] using
          cor_ip_v_FGIG_map (lam := -lam) one_pos (clampPosCC_pos β) ha hb)
      ((ae_mem_prod (ae_mem_Ioi_gig5Measure _ _ _ _ _)
        (ae_mem_Ioi_gig5Measure _ _ _ _ _)).mono fun z hz ↦
          (tendsto_FGIG_one_nhdsGT_FGIGGaPlus hz).congr'
            (clampPosCC_ev.mono fun β hβ ↦ by dsimp only; rw [hβ]))

/-- IP law for `F_{\mathrm{GIG-Ga}}^+ = F_{\mathrm{GIG}}^{+,1,0}` in terms of `gigPaperMeasure`
and `TauCeti.Probability.inverseGammaMeasure`. -/
theorem cor_ip_FGIGGaPlus_map {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) :
    ((gigPaperMeasure (-lam) a b).prod (TauCeti.Probability.inverseGammaMeasure lam a)).map
        FGIGGaPlus =
      (gigPaperMeasure (-lam) b a).prod (TauCeti.Probability.inverseGammaMeasure lam b) := by
  have h := cor_ip_FGIGGaPlus_gig5_map hlam ha hb
  rw [gig5Measure_zero_q (neg_lt_zero.mpr hlam) hb.le ha zero_lt_one,
    gig5Measure_zero_q (neg_lt_zero.mpr hlam) ha.le hb zero_lt_one,
    neg_neg, mul_one, mul_one] at h
  simpa only [gigPaperMeasure_def] using h

/-- Random-variable `IndepFun` form of `cor_ip_FGIGGaPlus_map`. -/
theorem cor_ip_FGIGGaPlus_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b)
    {X Y : Ω → ℝ} (hX : HasLaw X (gigPaperMeasure (-lam) a b) P)
    (hY : HasLaw Y (TauCeti.Probability.inverseGammaMeasure lam a) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FGIGGaPlus (X ω, Y ω)).1) (fun ω ↦ (FGIGGaPlus (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FGIGGaPlus (X ω, Y ω)).1) (gigPaperMeasure (-lam) b a) P ∧
      HasLaw (fun ω ↦ (FGIGGaPlus (X ω, Y ω)).2)
        (TauCeti.Probability.inverseGammaMeasure lam b) P := by
  have _ : IsProbabilityMeasure (gigPaperMeasure (-lam) b a) :=
    (isProbabilityMeasure_gigPaperMeasure_iff _ _ _).mpr ⟨hb.le, ha.le, Or.inl ⟨hb, ha⟩⟩
  have _ := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hlam hb
  exact indepFun_of_map measurable_FGIGGaPlus hX hY hXY (cor_ip_FGIGGaPlus_map hlam ha hb)

/-- Matsumoto–Yor IP law (`sec:IP`) for `F_{\mathrm{GIG-Ga}}(x, y) = (1/(x+y), y/(x(x+y)))` via
conjugation `F_{\mathrm{GIG-Ga}} = (I_d \times I) \circ F_{\mathrm{GIG}}^{1,0} \circ
(I_d \times I)`: `X \sim \mathrm{GIG}(-\lambda, a, b)` and `Y \sim \mathrm{Ga}(\lambda, a)` map
to `U \sim \mathrm{GIG}(-\lambda, b, a)` and `V \sim \mathrm{Ga}(\lambda, b)`. -/
theorem cor_ip_FGIGGa_map {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) :
    ((gigPaperMeasure (-lam) a b).prod (gammaMeasure lam a)).map FGIGGa =
      (gigPaperMeasure (-lam) b a).prod (gammaMeasure lam b) := by
  have _ : IsProbabilityMeasure (gigPaperMeasure (-lam) a b) :=
    (isProbabilityMeasure_gigPaperMeasure_iff _ _ _).mpr ⟨ha.le, hb.le, Or.inl ⟨ha, hb⟩⟩
  have _ := isProbabilityMeasure_gammaMeasure hlam ha
  have _ : IsProbabilityMeasure (gigPaperMeasure (-lam) b a) :=
    (isProbabilityMeasure_gigPaperMeasure_iff _ _ _).mpr ⟨hb.le, ha.le, Or.inl ⟨hb, ha⟩⟩
  have _ := isProbabilityMeasure_gammaMeasure hlam hb
  have _ := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hlam ha
  have _ := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hlam hb
  have hae : ∀ᵐ z ∂((gigPaperMeasure (-lam) a b).prod (gammaMeasure lam a)),
      FGIGGa z = Prod.map id invMap (FGIGGaPlus (Prod.map id invMap z)) := by
    rw [gigPaperMeasure_def]
    exact (ae_mem_prod (ae_mem_Ioi_gig5Measure _ _ _ _ _)
      (TauCeti.Probability.ae_pos_gammaMeasure lam a)).mono fun z hz ↦ by
        rw [FGIGGa_eq_conj_FGIG hz, FGIGGaPlus_eq_FGIG_one_zero]
  have hinv_gam (c : ℝ) (hc : 0 < c) :
      (TauCeti.Probability.inverseGammaMeasure lam c).map invMap = gammaMeasure lam c := by
    rw [TauCeti.Probability.inverseGammaMeasure_of_pos hlam hc,
      Measure.map_map measurable_invMap measurable_inv,
      show invMap ∘ (Inv.inv : ℝ → ℝ) = id from funext fun x ↦ by simp [invMap_apply],
      Measure.map_id]
  have hgam_inv :
      (gammaMeasure lam a).map invMap = TauCeti.Probability.inverseGammaMeasure lam a := by
    rw [invMap_def]; exact (TauCeti.Probability.inverseGammaMeasure_of_pos hlam ha).symm
  rw [Measure.map_congr hae,
    map_prod_comp measurable_FGIGGaPlus measurable_id measurable_invMap measurable_id
      measurable_invMap,
    Measure.map_id, hgam_inv, cor_ip_FGIGGaPlus_map hlam ha hb,
    ← Measure.map_prod_map _ _ measurable_id measurable_invMap, Measure.map_id, hinv_gam b hb]

/-- Matsumoto–Yor IP law (`cor_ip_FGIGGa_map`) for Mathlib `ProbabilityTheory.gigMeasure`. -/
theorem cor_ip_FGIGGa_gigMeasure_map {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) :
    ((ProbabilityTheory.gigMeasure (-lam) (2 * a) (2 * b)).prod (gammaMeasure lam a)).map FGIGGa =
      (ProbabilityTheory.gigMeasure (-lam) (2 * b) (2 * a)).prod (gammaMeasure lam b) := by
  simpa only [← gigPaperMeasure_eq_gigMeasure ha hb, ← gigPaperMeasure_eq_gigMeasure hb ha] using
    cor_ip_FGIGGa_map hlam ha hb

/-- Random-variable `IndepFun` form of Matsumoto–Yor (`cor_ip_FGIGGa_gigMeasure_map`). -/
theorem cor_ip_FGIGGa_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b)
    {X Y : Ω → ℝ} (hX : HasLaw X (ProbabilityTheory.gigMeasure (-lam) (2 * a) (2 * b)) P)
    (hY : HasLaw Y (gammaMeasure lam a) P) (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ (FGIGGa (X ω, Y ω)).1) (fun ω ↦ (FGIGGa (X ω, Y ω)).2) P ∧
      HasLaw (fun ω ↦ (FGIGGa (X ω, Y ω)).1)
        (ProbabilityTheory.gigMeasure (-lam) (2 * b) (2 * a)) P ∧
      HasLaw (fun ω ↦ (FGIGGa (X ω, Y ω)).2) (gammaMeasure lam b) P := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gigMeasure (-lam)
    (mul_pos two_pos hb) (mul_pos two_pos ha)
  have _ := isProbabilityMeasure_gammaMeasure hlam hb
  exact indepFun_of_map measurable_FGIGGa hX hY hXY (cor_ip_FGIGGa_gigMeasure_map hlam ha hb)

/-! ### Classical `IntervalBijection` carriers and `HasIPProperty` -/

private def openIntervalUnit : OpenInterval := openIntervalIoo zero_lt_one

@[simp] private lemma openIntervalUnit_carrier : openIntervalUnit.carrier = Ioo 0 1 := by
  unfold openIntervalUnit; exact openIntervalIoo_carrier zero_lt_one

private lemma FBe_involutive {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1) :
    FBe (FBe z) = z := by
  have hz' : FBe z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1 := FBe_mapsTo_IooProd hz
  have hsw : swapMap z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1 := by rw [swapMap_def]; exact ⟨hz.2, hz.1⟩
  have hsw' : swapMap (FBe z) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1 := by
    rw [swapMap_def]; exact ⟨hz'.2, hz'.1⟩
  rw [FBe_eq_swap_FBeDelta_one_swap hz', FBe_eq_swap_FBeDelta_one_swap hz, swapMap_swapMap,
    FBeDelta_involutive zero_lt_one hsw, swapMap_swapMap]

private lemma FBePlus_involutive {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    FBePlus (FBePlus z) = z := by
  have hz' := FBePlus_mapsTo_IoiProd hz
  rw [FBePlus_eq_FBeDeltaPlus_one hz', FBePlus_eq_FBeDeltaPlus_one hz]
  exact FBeDeltaPlus_involutive zero_lt_one hz

private lemma FGIGGaPlus_mapsTo_IoiProd : MapsTo FGIGGaPlus (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  simpa only [funext FGIGGaPlus_eq_FGIG_one_zero] using FGIG_mapsTo_IoiProd zero_le_one le_rfl

private lemma FGIGGaPlus_involutive {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    FGIGGaPlus (FGIGGaPlus z) = z := by
  rw [FGIGGaPlus_eq_FGIG_one_zero, FGIGGaPlus_eq_FGIG_one_zero]
  exact FGIG_involutive zero_le_one le_rfl hz

/-- Inverse of `F_{\mathrm{K-Ga},A}` on `\mathbb{R}_+ \times (0, 1)`. -/
def FKGaAInv (z : ℝ × ℝ) : ℝ × ℝ := FKGaAPlusInv (Prod.map id oddsMap z)

@[fun_prop] theorem measurable_FKGaAInv : Measurable FKGaAInv := by
  unfold FKGaAInv; fun_prop

theorem FKGaAInv_mapsTo_IoiProd : MapsTo FKGaAInv (Ioi 0 ×ˢ Ioo 0 1) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact FKGaAPlusInv_mapsTo_IoiProd ⟨hx, oddsMap_mapsTo_Ioi hy⟩

theorem FKGaAInv_FKGaA {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) : FKGaAInv (FKGaA z) = z := by
  unfold FKGaAInv; rw [← FKGaAPlus_conj_FKGaA hz, FKGaAPlusInv_FKGaAPlus hz]

theorem FKGaA_FKGaAInv {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioo 0 1) : FKGaA (FKGaAInv z) = z := by
  have hw : Prod.map id oddsMap z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0 := ⟨hz.1, oddsMap_mapsTo_Ioi hz.2⟩
  have hinv := FKGaAPlusInv_mapsTo_IoiProd hw
  have hconj := FKGaAPlus_conj_FKGaA hinv
  unfold FKGaAInv; rw [FKGaAPlus_FKGaAPlusInv hw] at hconj
  have ha := congrArg (Prod.map id oddsInvMap) hconj
  simp only [Prod.map_map, Function.id_comp] at ha
  have h1 : Prod.map id (oddsInvMap ∘ oddsMap) z = z :=
    Prod.ext rfl (oddsInvMap_oddsMap hz.2)
  have h2 : Prod.map id (oddsInvMap ∘ oddsMap) (FKGaA (FKGaAPlusInv (Prod.map id oddsMap z))) =
      FKGaA (FKGaAPlusInv (Prod.map id oddsMap z)) :=
    Prod.ext rfl (oddsInvMap_oddsMap (FKGaA_mapsTo_Ioi_Ioo hinv).2)
  rw [h1, h2] at ha
  exact ha.symm

private def mkIntBijection (I₁ I₂ J₁ J₂ : OpenInterval) (F Finv : ℝ × ℝ → ℝ × ℝ)
    (hFm : Measurable F) (hFinvm : Measurable Finv)
    (hmap : MapsTo F (I₁.carrier ×ˢ I₂.carrier) (J₁.carrier ×ˢ J₂.carrier))
    (hmap_inv : MapsTo Finv (J₁.carrier ×ˢ J₂.carrier) (I₁.carrier ×ˢ I₂.carrier))
    (hleft : ∀ z ∈ I₁.carrier ×ˢ I₂.carrier, Finv (F z) = z)
    (hright : ∀ w ∈ J₁.carrier ×ˢ J₂.carrier, F (Finv w) = w) : IntervalBijection :=
  ⟨I₁, I₂, J₁, J₂, {
    toFun := fun z ↦ ⟨F z.1, hmap z.2⟩
    invFun := fun w ↦ ⟨Finv w.1, hmap_inv w.2⟩
    left_inv := fun z ↦ Subtype.ext (hleft z.1 z.2)
    right_inv := fun w ↦ Subtype.ext (hright w.1 w.2)
    measurable_toFun := (hFm.comp measurable_subtype_coe).subtype_mk
    measurable_invFun := (hFinvm.comp measurable_subtype_coe).subtype_mk }⟩

private lemma mkIntBijection_toFun (I₁ I₂ J₁ J₂ : OpenInterval) (F Finv : ℝ × ℝ → ℝ × ℝ)
    (hFm : Measurable F) (hFinvm : Measurable Finv)
    (hmap : MapsTo F (I₁.carrier ×ˢ I₂.carrier) (J₁.carrier ×ˢ J₂.carrier))
    (hmap_inv : MapsTo Finv (J₁.carrier ×ˢ J₂.carrier) (I₁.carrier ×ˢ I₂.carrier))
    (hleft : ∀ z ∈ I₁.carrier ×ˢ I₂.carrier, Finv (F z) = z)
    (hright : ∀ w ∈ J₁.carrier ×ˢ J₂.carrier, F (Finv w) = w) {z : ℝ × ℝ}
    (hz : z ∈ I₁.carrier ×ˢ I₂.carrier) :
    (mkIntBijection I₁ I₂ J₁ J₂ F Finv hFm hFinvm hmap hmap_inv hleft hright).toFun z = F z := by
  rw [IntervalBijection.toFun_eq _ hz]; rfl

private lemma hasIPProperty_of_mkDB (I₁ I₂ J₁ J₂ : OpenInterval) (F Finv : ℝ × ℝ → ℝ × ℝ)
    (hFm : Measurable F) (hFinvm : Measurable Finv)
    (hmap : MapsTo F (I₁.carrier ×ˢ I₂.carrier) (J₁.carrier ×ˢ J₂.carrier))
    (hmap_inv : MapsTo Finv (J₁.carrier ×ˢ J₂.carrier) (I₁.carrier ×ˢ I₂.carrier))
    (hleft : ∀ z ∈ I₁.carrier ×ˢ I₂.carrier, Finv (F z) = z)
    (hright : ∀ w ∈ J₁.carrier ×ˢ J₂.carrier, F (Finv w) = w)
    {μ ν μ' ν' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] (hμnd : IsNonDirac μ) (hνnd : IsNonDirac ν)
    (hμ'nd : IsNonDirac μ') (hν'nd : IsNonDirac ν') (hμs : ∀ᵐ x ∂μ, x ∈ I₁.carrier)
    (hνs : ∀ᵐ y ∂ν, y ∈ I₂.carrier) (hDB : (μ.prod ν).map F = μ'.prod ν') :
    HasIPProperty (mkIntBijection I₁ I₂ J₁ J₂ F Finv hFm hFinvm hmap hmap_inv hleft hright) := by
  let B := mkIntBijection I₁ I₂ J₁ J₂ F Finv hFm hFinvm hmap hmap_inv hleft hright
  have hmapB : (μ.prod ν).map B.toFun = μ'.prod ν' :=
    (Measure.map_congr ((ae_mem_prod hμs hνs).mono fun _ hz ↦
      mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _ hz)).trans hDB
  rw [hasIPProperty_def]
  exact ⟨μ, ν, μ', ν', isDetailedBalanceIntervalSolution_of_domain_support B
    (by
      rw [isDetailedBalanceSolution_def]
      exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
        hμnd, hνnd, hμ'nd, hν'nd, hmapB⟩)
    (ae_iff.mp hμs) (ae_iff.mp hνs)⟩

private lemma hasIPProperty_of_posDB (F Finv : ℝ × ℝ → ℝ × ℝ) (hFm : Measurable F)
    (hFinvm : Measurable Finv) (hmap : MapsTo F (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0))
    (hmap_inv : MapsTo Finv (Ioi 0 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0))
    (hleft : ∀ z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0, Finv (F z) = z)
    (hright : ∀ w ∈ Ioi (0 : ℝ) ×ˢ Ioi 0, F (Finv w) = w)
    {μ ν μ' ν' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] (hμnd : IsNonDirac μ) (hνnd : IsNonDirac ν)
    (hμ'nd : IsNonDirac μ') (hν'nd : IsNonDirac ν') (hμs : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ))
    (hνs : ∀ᵐ y ∂ν, y ∈ Ioi (0 : ℝ)) (hDB : (μ.prod ν).map F = μ'.prod ν') :
    HasIPProperty (mkIntBijection openIntervalPos openIntervalPos openIntervalPos openIntervalPos
      F Finv hFm hFinvm (by simpa only [openIntervalPos_carrier] using hmap)
      (by simpa only [openIntervalPos_carrier] using hmap_inv)
      (by simpa only [openIntervalPos_carrier] using hleft)
      (by simpa only [openIntervalPos_carrier] using hright)) :=
  hasIPProperty_of_mkDB openIntervalPos openIntervalPos openIntervalPos openIntervalPos F Finv hFm
    hFinvm (by simpa only [openIntervalPos_carrier] using hmap)
    (by simpa only [openIntervalPos_carrier] using hmap_inv)
    (by simpa only [openIntervalPos_carrier] using hleft)
    (by simpa only [openIntervalPos_carrier] using hright) hμnd hνnd hμ'nd hν'nd
    (by simpa only [openIntervalPos_carrier] using hμs)
    (by simpa only [openIntervalPos_carrier] using hνs) hDB

/-- `F_{\mathrm{Be}}^\delta` as an `IntervalBijection` on `(0, 1)^2`. -/
def FBeDeltaIntervalBijection {δ : ℝ} (hδ : 0 < δ) : IntervalBijection :=
  mkIntBijection openIntervalUnit openIntervalUnit openIntervalUnit openIntervalUnit
    (FBeDelta δ) (FBeDelta δ) (measurable_FBeDelta δ) (measurable_FBeDelta δ)
    (by simpa only [openIntervalUnit_carrier] using FBeDelta_mapsTo_IooProd hδ)
    (by simpa only [openIntervalUnit_carrier] using FBeDelta_mapsTo_IooProd hδ)
    (by simpa only [openIntervalUnit_carrier] using fun _ hz ↦ FBeDelta_involutive hδ hz)
    (by simpa only [openIntervalUnit_carrier] using fun _ hz ↦ FBeDelta_involutive hδ hz)

@[simp] theorem FBeDeltaIntervalBijection_I₁ {δ : ℝ} (hδ : 0 < δ) :
    (FBeDeltaIntervalBijection hδ).I₁ = openIntervalIoo zero_lt_one := by rfl
@[simp] theorem FBeDeltaIntervalBijection_I₂ {δ : ℝ} (hδ : 0 < δ) :
    (FBeDeltaIntervalBijection hδ).I₂ = openIntervalIoo zero_lt_one := by rfl
@[simp] theorem FBeDeltaIntervalBijection_J₁ {δ : ℝ} (hδ : 0 < δ) :
    (FBeDeltaIntervalBijection hδ).J₁ = openIntervalIoo zero_lt_one := by rfl
@[simp] theorem FBeDeltaIntervalBijection_J₂ {δ : ℝ} (hδ : 0 < δ) :
    (FBeDeltaIntervalBijection hδ).J₂ = openIntervalIoo zero_lt_one := by rfl
@[simp] theorem FBeDeltaIntervalBijection_toFun {δ : ℝ} (hδ : 0 < δ) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1) :
    (FBeDeltaIntervalBijection hδ).toFun z = FBeDelta δ z := by
  unfold FBeDeltaIntervalBijection
  exact mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [openIntervalUnit_carrier] using hz)

theorem FBeDelta_hasIPProperty {δ : ℝ} (hδ : 0 < δ) :
    HasIPProperty (FBeDeltaIntervalBijection hδ) := by
  have _ := isProbabilityMeasure_betaDeltaMeasure (c := -1 - 1)
    (by norm_num : (0 : ℝ) < 1 + 1) zero_lt_one hδ
  have _ := isProbabilityMeasureBeta zero_lt_one zero_lt_one
  unfold FBeDeltaIntervalBijection
  exact hasIPProperty_of_mkDB _ _ _ _ _ _ _ _ _ _ _ _
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_betaMeasure _ _)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_betaMeasure _ _)
    (by
      simpa only [openIntervalUnit_carrier] using
        ae_mem_Ioo_betaDeltaMeasure (1 + 1) 1 (-1 - 1) δ)
    (by simpa only [openIntervalUnit_carrier] using TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 1)
    (cor_ip_FBeDelta_map hδ zero_lt_one zero_lt_one zero_lt_one)

/-- `F_{\mathrm{Be}}` as an `IntervalBijection` on `(0, 1)^2`. -/
def FBeIntervalBijection : IntervalBijection :=
  mkIntBijection openIntervalUnit openIntervalUnit openIntervalUnit openIntervalUnit
    FBe FBe measurable_FBe measurable_FBe
    (by simpa only [openIntervalUnit_carrier] using FBe_mapsTo_IooProd)
    (by simpa only [openIntervalUnit_carrier] using FBe_mapsTo_IooProd)
    (by simpa only [openIntervalUnit_carrier] using fun _ hz ↦ FBe_involutive hz)
    (by simpa only [openIntervalUnit_carrier] using fun _ hz ↦ FBe_involutive hz)

@[simp] theorem FBeIntervalBijection_I₁ :
    FBeIntervalBijection.I₁ = openIntervalIoo zero_lt_one := by rfl
@[simp] theorem FBeIntervalBijection_I₂ :
    FBeIntervalBijection.I₂ = openIntervalIoo zero_lt_one := by rfl
@[simp] theorem FBeIntervalBijection_J₁ :
    FBeIntervalBijection.J₁ = openIntervalIoo zero_lt_one := by rfl
@[simp] theorem FBeIntervalBijection_J₂ :
    FBeIntervalBijection.J₂ = openIntervalIoo zero_lt_one := by rfl
@[simp] theorem FBeIntervalBijection_toFun {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1) :
    FBeIntervalBijection.toFun z = FBe z := by
  unfold FBeIntervalBijection
  exact mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [openIntervalUnit_carrier] using hz)

theorem FBe_hasIPProperty : HasIPProperty FBeIntervalBijection := by
  have _ := isProbabilityMeasureBeta zero_lt_one zero_lt_one
  have _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 + 1) zero_lt_one
  unfold FBeIntervalBijection
  exact hasIPProperty_of_mkDB _ _ _ _ _ _ _ _ _ _ _ _
    (isNonDirac_betaMeasure _ _) (isNonDirac_betaMeasure _ _)
    (isNonDirac_betaMeasure _ _) (isNonDirac_betaMeasure _ _)
    (by simpa only [openIntervalUnit_carrier] using TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 1)
    (by simpa only [openIntervalUnit_carrier] using
      TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 + 1) 1)
    (cor_ip_FBe_map zero_lt_one zero_lt_one zero_lt_one)

/-- `F_{\mathrm{Be}}^{+,\delta}` as an `IntervalBijection` on `(0, \infty)^2`. -/
def FBeDeltaPlusIntervalBijection {δ : ℝ} (hδ : 0 < δ) : IntervalBijection :=
  mkIntBijection openIntervalPos openIntervalPos openIntervalPos openIntervalPos
    (FBeDeltaPlus δ) (FBeDeltaPlus δ) (measurable_FBeDeltaPlus δ) (measurable_FBeDeltaPlus δ)
    (by simpa only [openIntervalPos_carrier] using FBeDeltaPlus_mapsTo_IoiProd hδ)
    (by simpa only [openIntervalPos_carrier] using FBeDeltaPlus_mapsTo_IoiProd hδ)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FBeDeltaPlus_involutive hδ hz)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FBeDeltaPlus_involutive hδ hz)

@[simp] theorem FBeDeltaPlusIntervalBijection_I₁ {δ : ℝ} (hδ : 0 < δ) :
    (FBeDeltaPlusIntervalBijection hδ).I₁ = openIntervalPos := by rfl
@[simp] theorem FBeDeltaPlusIntervalBijection_I₂ {δ : ℝ} (hδ : 0 < δ) :
    (FBeDeltaPlusIntervalBijection hδ).I₂ = openIntervalPos := by rfl
@[simp] theorem FBeDeltaPlusIntervalBijection_J₁ {δ : ℝ} (hδ : 0 < δ) :
    (FBeDeltaPlusIntervalBijection hδ).J₁ = openIntervalPos := by rfl
@[simp] theorem FBeDeltaPlusIntervalBijection_J₂ {δ : ℝ} (hδ : 0 < δ) :
    (FBeDeltaPlusIntervalBijection hδ).J₂ = openIntervalPos := by rfl
@[simp] theorem FBeDeltaPlusIntervalBijection_toFun {δ : ℝ} (hδ : 0 < δ) {z : ℝ × ℝ}
    (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    (FBeDeltaPlusIntervalBijection hδ).toFun z = FBeDeltaPlus δ z := by
  unfold FBeDeltaPlusIntervalBijection
  exact mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [openIntervalPos_carrier] using hz)

theorem FBeDeltaPlus_hasIPProperty {δ : ℝ} (hδ : 0 < δ) :
    HasIPProperty (FBeDeltaPlusIntervalBijection hδ) := by
  have _ := isProbabilityMeasure_betaPrimeDeltaMeasure (c := -1 - 1 / 2)
    (by norm_num : (0 : ℝ) < 1 + 1 / 2) (by norm_num : (0 : ℝ) < 1 - 1 / 2) hδ
  have _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure
    (by norm_num : (0 : ℝ) < 1 - 1 / 2) zero_lt_one
  unfold FBeDeltaPlusIntervalBijection
  exact hasIPProperty_of_posDB _ _ _ _ (FBeDeltaPlus_mapsTo_IoiProd hδ)
    (FBeDeltaPlus_mapsTo_IoiProd hδ) (fun _ hz ↦ FBeDeltaPlus_involutive hδ hz)
    (fun _ hz ↦ FBeDeltaPlus_involutive hδ hz)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_betaPrimeMeasure _ _)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_betaPrimeMeasure _ _)
    (ae_mem_Ioi_betaPrimeDeltaMeasure _ _ _ _) (TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure _ _)
    (cor_ip_i_FBeDeltaPlus_betaPrimeDelta_map (a := 1) (b := 1) (lam := 1) hδ
      (by norm_num) (by norm_num))

/-- `F_{\mathrm{Be}}^+` as an `IntervalBijection` on `(0, \infty)^2`. -/
def FBePlusIntervalBijection : IntervalBijection :=
  mkIntBijection openIntervalPos openIntervalPos openIntervalPos openIntervalPos
    FBePlus FBePlus measurable_FBePlus measurable_FBePlus
    (by simpa only [openIntervalPos_carrier] using FBePlus_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using FBePlus_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FBePlus_involutive hz)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FBePlus_involutive hz)

@[simp] theorem FBePlusIntervalBijection_I₁ : FBePlusIntervalBijection.I₁ = openIntervalPos := by
  rfl
@[simp] theorem FBePlusIntervalBijection_I₂ : FBePlusIntervalBijection.I₂ = openIntervalPos := by
  rfl
@[simp] theorem FBePlusIntervalBijection_J₁ : FBePlusIntervalBijection.J₁ = openIntervalPos := by
  rfl
@[simp] theorem FBePlusIntervalBijection_J₂ : FBePlusIntervalBijection.J₂ = openIntervalPos := by
  rfl
@[simp] theorem FBePlusIntervalBijection_toFun {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    FBePlusIntervalBijection.toFun z = FBePlus z := by
  unfold FBePlusIntervalBijection
  exact mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [openIntervalPos_carrier] using hz)

theorem FBePlus_hasIPProperty : HasIPProperty FBePlusIntervalBijection := by
  have _ := isProbabilityMeasure_betaPrimeDeltaMeasure (c := -1 - 1 / 2)
    (by norm_num : (0 : ℝ) < 1 + 1 / 2) (by norm_num : (0 : ℝ) < 1 - 1 / 2) zero_lt_one
  have _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure
    (by norm_num : (0 : ℝ) < 1 - 1 / 2) zero_lt_one
  unfold FBePlusIntervalBijection
  exact hasIPProperty_of_posDB _ _ _ _ FBePlus_mapsTo_IoiProd FBePlus_mapsTo_IoiProd
    (fun _ hz ↦ FBePlus_involutive hz) (fun _ hz ↦ FBePlus_involutive hz)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_betaPrimeMeasure _ _)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_betaPrimeMeasure _ _)
    (ae_mem_Ioi_betaPrimeDeltaMeasure _ _ _ _) (TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure _ _)
    ((Measure.map_congr ((ae_mem_prod (ae_mem_Ioi_betaPrimeDeltaMeasure _ _ _ _)
      (TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure _ _)).mono fun _ hz ↦
        FBePlus_eq_FBeDeltaPlus_one hz)).trans
      (cor_ip_i_FBeDeltaPlus_betaPrimeDelta_map (a := 1) (b := 1) (lam := 1) zero_lt_one
        (by norm_num) (by norm_num)))

/-- `F_{\mathrm{K-Ga},A}^+` as an `IntervalBijection` on `(0, \infty)^2`. -/
def FKGaAPlusIntervalBijection : IntervalBijection :=
  mkIntBijection openIntervalPos openIntervalPos openIntervalPos openIntervalPos
    FKGaAPlus FKGaAPlusInv measurable_FKGaAPlus measurable_FKGaAPlusInv
    (by simpa only [openIntervalPos_carrier] using FKGaAPlus_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using FKGaAPlusInv_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FKGaAPlusInv_FKGaAPlus hz)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FKGaAPlus_FKGaAPlusInv hz)

@[simp] theorem FKGaAPlusIntervalBijection_I₁ :
    FKGaAPlusIntervalBijection.I₁ = openIntervalPos := by rfl
@[simp] theorem FKGaAPlusIntervalBijection_I₂ :
    FKGaAPlusIntervalBijection.I₂ = openIntervalPos := by rfl
@[simp] theorem FKGaAPlusIntervalBijection_J₁ :
    FKGaAPlusIntervalBijection.J₁ = openIntervalPos := by rfl
@[simp] theorem FKGaAPlusIntervalBijection_J₂ :
    FKGaAPlusIntervalBijection.J₂ = openIntervalPos := by rfl
@[simp] theorem FKGaAPlusIntervalBijection_toFun {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    FKGaAPlusIntervalBijection.toFun z = FKGaAPlus z := by
  unfold FKGaAPlusIntervalBijection
  exact mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [openIntervalPos_carrier] using hz)

theorem FKGaAPlus_hasIPProperty : HasIPProperty FKGaAPlusIntervalBijection := by
  have _ := isProbabilityMeasure_kummerTypeTwoMeasure (-(-1)) (by norm_num : (0 : ℝ) < 1 + -1 / 2)
    zero_lt_one
  have _ := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < -(-1)) zero_lt_one
  have _ := isProbabilityMeasure_kummerTypeTwoMeasure (-1) (by norm_num : (0 : ℝ) < 1 - -1 / 2)
    zero_lt_one
  have _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure
    (by norm_num : (0 : ℝ) < 1 + -1 / 2) (by norm_num : (0 : ℝ) < -(-1))
  unfold FKGaAPlusIntervalBijection
  exact hasIPProperty_of_posDB _ _ _ _ FKGaAPlus_mapsTo_IoiProd FKGaAPlusInv_mapsTo_IoiProd
    (fun _ hz ↦ FKGaAPlusInv_FKGaAPlus hz) (fun _ hz ↦ FKGaAPlus_FKGaAPlusInv hz)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_gammaMeasure _ _)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_betaPrimeMeasure _ _)
    (ae_mem_Ioi_kummerTypeTwoMeasure _ _ _) (TauCeti.Probability.ae_pos_gammaMeasure _ _)
    (cor_ip_ii_FKGaAPlus_classical_map (a := 1) (b := 1) (lam := -1) zero_lt_one (by norm_num)
      (by norm_num))

/-- `F_{\mathrm{K-Ga},A}` as an `IntervalBijection` from `(0, \infty)^2` to `(0, \infty) \times
(0, 1)`. -/
def FKGaAIntervalBijection : IntervalBijection :=
  mkIntBijection openIntervalPos openIntervalPos openIntervalPos openIntervalUnit
    FKGaA FKGaAInv measurable_FKGaA measurable_FKGaAInv
    (by simpa only [openIntervalPos_carrier, openIntervalUnit_carrier] using FKGaA_mapsTo_Ioi_Ioo)
    (by simpa only [openIntervalPos_carrier, openIntervalUnit_carrier] using
      FKGaAInv_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FKGaAInv_FKGaA hz)
    (by simpa only [openIntervalPos_carrier, openIntervalUnit_carrier] using
      fun _ hz ↦ FKGaA_FKGaAInv hz)

@[simp] theorem FKGaAIntervalBijection_I₁ : FKGaAIntervalBijection.I₁ = openIntervalPos := by rfl
@[simp] theorem FKGaAIntervalBijection_I₂ : FKGaAIntervalBijection.I₂ = openIntervalPos := by rfl
@[simp] theorem FKGaAIntervalBijection_J₁ : FKGaAIntervalBijection.J₁ = openIntervalPos := by rfl
@[simp] theorem FKGaAIntervalBijection_J₂ :
    FKGaAIntervalBijection.J₂ = openIntervalIoo zero_lt_one := by rfl
@[simp] theorem FKGaAIntervalBijection_toFun {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    FKGaAIntervalBijection.toFun z = FKGaA z := by
  unfold FKGaAIntervalBijection
  exact mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [openIntervalPos_carrier] using hz)

theorem FKGaA_hasIPProperty : HasIPProperty FKGaAIntervalBijection := by
  have _ := isProbabilityMeasure_kummerTypeTwoMeasure 1 zero_lt_one zero_lt_one
  have _ := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have _ := isProbabilityMeasure_kummerTypeTwoMeasure (-1)
    (by norm_num : (0 : ℝ) < 1 + 1) zero_lt_one
  have _ := isProbabilityMeasureBeta zero_lt_one zero_lt_one
  unfold FKGaAIntervalBijection
  exact hasIPProperty_of_mkDB _ _ _ _ _ _ _ _ _ _ _ _
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_gammaMeasure _ _)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_betaMeasure _ _)
    (by simpa only [openIntervalPos_carrier] using ae_mem_Ioi_kummerTypeTwoMeasure 1 1 1)
    (by
      simpa only [openIntervalPos_carrier, mem_Ioi] using
        TauCeti.Probability.ae_pos_gammaMeasure 1 1)
    (cor_ip_FKGaA_map zero_lt_one zero_lt_one zero_lt_one)

/-- `F_{\mathrm{K-Ga},B}` as an `IntervalBijection` on `(0, \infty)^2`. -/
def FKGaBIntervalBijection : IntervalBijection :=
  mkIntBijection openIntervalPos openIntervalPos openIntervalPos openIntervalPos
    FKGaB FKGaB measurable_FKGaB measurable_FKGaB
    (by simpa only [openIntervalPos_carrier] using FKGaB_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using FKGaB_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FKGaB_involutive hz)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FKGaB_involutive hz)

@[simp] theorem FKGaBIntervalBijection_I₁ : FKGaBIntervalBijection.I₁ = openIntervalPos := by rfl
@[simp] theorem FKGaBIntervalBijection_I₂ : FKGaBIntervalBijection.I₂ = openIntervalPos := by rfl
@[simp] theorem FKGaBIntervalBijection_J₁ : FKGaBIntervalBijection.J₁ = openIntervalPos := by rfl
@[simp] theorem FKGaBIntervalBijection_J₂ : FKGaBIntervalBijection.J₂ = openIntervalPos := by rfl
@[simp] theorem FKGaBIntervalBijection_toFun {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    FKGaBIntervalBijection.toFun z = FKGaB z := by
  unfold FKGaBIntervalBijection
  exact mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [openIntervalPos_carrier] using hz)

theorem FKGaB_hasIPProperty : HasIPProperty FKGaBIntervalBijection := by
  have _ := isProbabilityMeasure_kummerTypeTwoMeasure (0 : ℝ) zero_lt_one zero_lt_one
  have _ := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  unfold FKGaBIntervalBijection
  exact hasIPProperty_of_posDB _ _ _ _ FKGaB_mapsTo_IoiProd FKGaB_mapsTo_IoiProd
    (fun _ hz ↦ FKGaB_involutive hz) (fun _ hz ↦ FKGaB_involutive hz)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_gammaMeasure _ _)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_gammaMeasure _ _)
    (ae_mem_Ioi_kummerTypeTwoMeasure _ _ _) (TauCeti.Probability.ae_pos_gammaMeasure _ _)
    (by
      simpa only [zero_div, add_zero, sub_zero, neg_zero] using
        cor_ip_iii_FKGaB_classical_map (a := 1) (b := 1) (lam := 0) zero_lt_one (by norm_num)
          (by norm_num))

/-- `F_{\mathrm{Ga}}` as an `IntervalBijection` on `(0, \infty)^2`. -/
def FGaIntervalBijection : IntervalBijection :=
  mkIntBijection openIntervalPos openIntervalPos openIntervalPos openIntervalPos
    FGa FGaInv measurable_FGa measurable_FGaInv
    (by simpa only [openIntervalPos_carrier] using FGa_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using FGaInv_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FGaInv_FGa hz)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FGa_FGaInv hz)

@[simp] theorem FGaIntervalBijection_I₁ : FGaIntervalBijection.I₁ = openIntervalPos := by rfl
@[simp] theorem FGaIntervalBijection_I₂ : FGaIntervalBijection.I₂ = openIntervalPos := by rfl
@[simp] theorem FGaIntervalBijection_J₁ : FGaIntervalBijection.J₁ = openIntervalPos := by rfl
@[simp] theorem FGaIntervalBijection_J₂ : FGaIntervalBijection.J₂ = openIntervalPos := by rfl
@[simp] theorem FGaIntervalBijection_toFun {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    FGaIntervalBijection.toFun z = FGa z := by
  unfold FGaIntervalBijection
  exact mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [openIntervalPos_carrier] using hz)

theorem FGa_hasIPProperty : HasIPProperty FGaIntervalBijection := by
  have _ := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have _ := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 1 + 1) zero_lt_one
  have _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure zero_lt_one zero_lt_one
  unfold FGaIntervalBijection
  exact hasIPProperty_of_posDB _ _ _ _ FGa_mapsTo_IoiProd FGaInv_mapsTo_IoiProd
    (fun _ hz ↦ FGaInv_FGa hz) (fun _ hz ↦ FGa_FGaInv hz)
    (isNonDirac_gammaMeasure _ _) (isNonDirac_gammaMeasure _ _)
    (isNonDirac_gammaMeasure _ _) (isNonDirac_betaPrimeMeasure _ _)
    (TauCeti.Probability.ae_pos_gammaMeasure _ _) (TauCeti.Probability.ae_pos_gammaMeasure _ _)
    (cor_ip_FGa_map zero_lt_one zero_lt_one zero_lt_one)

/-- `F_{\mathrm{GIG-Ga}}^+` as an `IntervalBijection` on `(0, \infty)^2`. -/
def FGIGGaPlusIntervalBijection : IntervalBijection :=
  mkIntBijection openIntervalPos openIntervalPos openIntervalPos openIntervalPos
    FGIGGaPlus FGIGGaPlus measurable_FGIGGaPlus measurable_FGIGGaPlus
    (by simpa only [openIntervalPos_carrier] using FGIGGaPlus_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using FGIGGaPlus_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FGIGGaPlus_involutive hz)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FGIGGaPlus_involutive hz)

@[simp] theorem FGIGGaPlusIntervalBijection_I₁ :
    FGIGGaPlusIntervalBijection.I₁ = openIntervalPos := by rfl
@[simp] theorem FGIGGaPlusIntervalBijection_I₂ :
    FGIGGaPlusIntervalBijection.I₂ = openIntervalPos := by rfl
@[simp] theorem FGIGGaPlusIntervalBijection_J₁ :
    FGIGGaPlusIntervalBijection.J₁ = openIntervalPos := by rfl
@[simp] theorem FGIGGaPlusIntervalBijection_J₂ :
    FGIGGaPlusIntervalBijection.J₂ = openIntervalPos := by rfl
@[simp] theorem FGIGGaPlusIntervalBijection_toFun {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    FGIGGaPlusIntervalBijection.toFun z = FGIGGaPlus z := by
  unfold FGIGGaPlusIntervalBijection
  exact mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [openIntervalPos_carrier] using hz)

theorem FGIGGaPlus_hasIPProperty : HasIPProperty FGIGGaPlusIntervalBijection := by
  have _ : IsProbabilityMeasure (gigPaperMeasure (-1) 1 1) :=
    (isProbabilityMeasure_gigPaperMeasure_iff _ _ _).mpr
      ⟨zero_le_one, zero_le_one, Or.inl ⟨zero_lt_one, zero_lt_one⟩⟩
  have _ := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure zero_lt_one zero_lt_one
  have hmem : ∀ᵐ x ∂gigPaperMeasure (-1) 1 1, x ∈ Ioi (0 : ℝ) := by
    rw [gigPaperMeasure_def]; exact ae_mem_Ioi_gig5Measure _ _ _ _ _
  unfold FGIGGaPlusIntervalBijection
  exact hasIPProperty_of_posDB _ _ _ _ FGIGGaPlus_mapsTo_IoiProd FGIGGaPlus_mapsTo_IoiProd
    (fun _ hz ↦ FGIGGaPlus_involutive hz) (fun _ hz ↦ FGIGGaPlus_involutive hz)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_inverseGammaMeasure _ _)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_inverseGammaMeasure _ _)
    hmem (TauCeti.Probability.ae_pos_inverseGammaMeasure _ _)
    (cor_ip_FGIGGaPlus_map zero_lt_one zero_lt_one zero_lt_one)

/-- `F_{\mathrm{GIG-Ga}}` as an `IntervalBijection` on `(0, \infty)^2`. -/
def FGIGGaIntervalBijection : IntervalBijection :=
  mkIntBijection openIntervalPos openIntervalPos openIntervalPos openIntervalPos
    FGIGGa FGIGGa measurable_FGIGGa measurable_FGIGGa
    (by simpa only [openIntervalPos_carrier] using FGIGGa_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using FGIGGa_mapsTo_IoiProd)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FGIGGa_involutive hz)
    (by simpa only [openIntervalPos_carrier] using fun _ hz ↦ FGIGGa_involutive hz)

@[simp] theorem FGIGGaIntervalBijection_I₁ : FGIGGaIntervalBijection.I₁ = openIntervalPos := by rfl
@[simp] theorem FGIGGaIntervalBijection_I₂ : FGIGGaIntervalBijection.I₂ = openIntervalPos := by rfl
@[simp] theorem FGIGGaIntervalBijection_J₁ : FGIGGaIntervalBijection.J₁ = openIntervalPos := by rfl
@[simp] theorem FGIGGaIntervalBijection_J₂ : FGIGGaIntervalBijection.J₂ = openIntervalPos := by rfl
@[simp] theorem FGIGGaIntervalBijection_toFun {z : ℝ × ℝ} (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi 0) :
    FGIGGaIntervalBijection.toFun z = FGIGGa z := by
  unfold FGIGGaIntervalBijection
  exact mkIntBijection_toFun _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [openIntervalPos_carrier] using hz)

theorem FGIGGa_hasIPProperty : HasIPProperty FGIGGaIntervalBijection := by
  have _ : IsProbabilityMeasure (gigPaperMeasure (-1) 1 1) :=
    (isProbabilityMeasure_gigPaperMeasure_iff _ _ _).mpr
      ⟨zero_le_one, zero_le_one, Or.inl ⟨zero_lt_one, zero_lt_one⟩⟩
  have _ := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hmem : ∀ᵐ x ∂gigPaperMeasure (-1) 1 1, x ∈ Ioi (0 : ℝ) := by
    rw [gigPaperMeasure_def]; exact ae_mem_Ioi_gig5Measure _ _ _ _ _
  unfold FGIGGaIntervalBijection
  exact hasIPProperty_of_posDB _ _ _ _ FGIGGa_mapsTo_IoiProd FGIGGa_mapsTo_IoiProd
    (fun _ hz ↦ FGIGGa_involutive hz) (fun _ hz ↦ FGIGGa_involutive hz)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_gammaMeasure _ _)
    (isNonDirac_of_nullSingletonClass _) (isNonDirac_gammaMeasure _ _)
    hmem (TauCeti.Probability.ae_pos_gammaMeasure _ _)
    (cor_ip_FGIGGa_map zero_lt_one zero_lt_one zero_lt_one)

/-! ### Zero-temperature tropical limits (`sec:intro` diagram and `sec:IP`) -/

private lemma tendsto_mul_log_add_exp_div (a b : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε)))
      (𝓝[>] 0) (𝓝 (max a b)) := by
  have hupper : Tendsto (fun ε : ℝ ↦ max a b + ε * Real.log 2) (𝓝[>] 0) (𝓝 (max a b)) := by
    have hz : Tendsto (fun ε : ℝ ↦ ε * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ ↦ ε * Real.log 2 := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [add_zero] using (tendsto_const_nhds (x := max a b)).add hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_ <;>
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hlo : Real.exp (max a b / ε) ≤ Real.exp (a / ε) + Real.exp (b / ε) := by
      rcases max_choice a b with hm | hm <;> rw [hm]
      · exact le_add_of_nonneg_right (Real.exp_pos _).le
      · exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hhi : Real.exp (a / ε) + Real.exp (b / ε) ≤ 2 * Real.exp (max a b / ε) := by
      have ha : Real.exp (a / ε) ≤ Real.exp (max a b / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left a b) hε.le)
      have hb : Real.exp (b / ε) ≤ Real.exp (max a b / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right a b) hε.le)
      linarith
    first
    | exact calc max a b = ε * (max a b / ε) := by field_simp [hε.ne']
        _ = ε * Real.log (Real.exp (max a b / ε)) := by rw [Real.log_exp]
        _ ≤ ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos _) hlo) hε.le
    | exact calc ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε))
          ≤ ε * Real.log (2 * Real.exp (max a b / ε)) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hhi) hε.le
        _ = max a b + ε * Real.log 2 := by
            rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
            field_simp [hε.ne']; ring

private lemma tendsto_neg_mul_log_add_exp_neg_div (a b : ℝ) :
    Tendsto (fun ε : ℝ ↦ -ε * Real.log (Real.exp (-a / ε) + Real.exp (-b / ε)))
      (𝓝[>] 0) (𝓝 (min a b)) := by
  have h := (tendsto_mul_log_add_exp_div (-a) (-b)).neg
  rw [show -max (-a) (-b) = min a b by rcases le_total a b with h1 | h1 <;> simp [h1]] at h
  exact h.congr (fun ε ↦ by simp only [neg_mul])

private lemma tendsto_mul_log_one_add_exp_div (a : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (1 + Real.exp (a / ε))) (𝓝[>] 0) (𝓝 (max 0 a)) := by
  simpa only [zero_div, Real.exp_zero] using tendsto_mul_log_add_exp_div 0 a

private lemma tendsto_neg_mul_log_one_add_exp_neg_div (a : ℝ) :
    Tendsto (fun ε : ℝ ↦ -ε * Real.log (1 + Real.exp (-a / ε))) (𝓝[>] 0) (𝓝 (min a 0)) := by
  simpa only [neg_zero, zero_div, Real.exp_zero, add_comm (Real.exp (-a / _))] using
    tendsto_neg_mul_log_add_exp_neg_div a 0

private lemma tendsto_neg_mul_log_one_add_two_exp_neg_div (a b : ℝ) :
    Tendsto (fun ε : ℝ ↦ -ε * Real.log (1 + Real.exp (-a / ε) + Real.exp (-b / ε)))
      (𝓝[>] 0) (𝓝 (min (min a b) 0)) := by
  set m := min (min a b) 0
  have hlower : Tendsto (fun ε : ℝ ↦ m - ε * Real.log 3) (𝓝[>] 0) (𝓝 m) := by
    have hz : Tendsto (fun ε : ℝ ↦ ε * Real.log 3) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ ↦ ε * Real.log 3 := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [sub_zero] using (tendsto_const_nhds (x := m)).sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_ <;>
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hm1 : Real.exp (-m / ε) ≤ 1 + Real.exp (-a / ε) + Real.exp (-b / ε) := by
      rcases le_total a b with hab | hab <;> rcases le_total (min a b) 0 with hmin | hmin
      · have : m = a := by simp only [m, min_eq_left hmin, min_eq_left hab]
        rw [this]; linarith [Real.exp_pos (-b / ε)]
      · have : m = 0 := by simp only [m, min_eq_right hmin]
        rw [this, neg_zero, zero_div, Real.exp_zero]
        linarith [Real.exp_pos (-a / ε), Real.exp_pos (-b / ε)]
      · have : m = b := by simp only [m, min_eq_left hmin, min_eq_right hab]
        rw [this]; linarith [Real.exp_pos (-a / ε)]
      · have : m = 0 := by simp only [m, min_eq_right hmin]
        rw [this, neg_zero, zero_div, Real.exp_zero]
        linarith [Real.exp_pos (-a / ε), Real.exp_pos (-b / ε)]
    have hm3 : 1 + Real.exp (-a / ε) + Real.exp (-b / ε) ≤ 3 * Real.exp (-m / ε) := by
      have h1 : (1 : ℝ) ≤ Real.exp (-m / ε) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (div_nonneg (neg_nonneg.mpr (min_le_right _ _)) hε.le)
      have ha : Real.exp (-a / ε) ≤ Real.exp (-m / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) hε.le)
      have hb : Real.exp (-b / ε) ≤ Real.exp (-m / ε) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))) hε.le)
      linarith
    first
    | exact calc m - ε * Real.log 3
          = -(ε * (Real.log 3 + -m / ε)) := by field_simp [hε.ne']; ring
        _ = -ε * Real.log (3 * Real.exp (-m / ε)) := by
            rw [Real.log_mul three_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
        _ ≤ -ε * Real.log (1 + Real.exp (-a / ε) + Real.exp (-b / ε)) :=
            mul_le_mul_of_nonpos_left (Real.log_le_log (by positivity) hm3) (neg_nonpos.mpr hε.le)
    | exact calc -ε * Real.log (1 + Real.exp (-a / ε) + Real.exp (-b / ε))
          ≤ -ε * Real.log (Real.exp (-m / ε)) :=
            mul_le_mul_of_nonpos_left (Real.log_le_log (Real.exp_pos _) hm1) (neg_nonpos.mpr hε.le)
        _ = m := by rw [Real.log_exp]; field_simp [hε.ne']

/-- Zero-temperature tropical limit `F_{\mathrm{Ga}}^+ \to F_{\mathrm{Exp}}` (`sec:intro`
diagram, `sec:IP`). -/
theorem tendsto_FGaPlus_tropical_FExp (z : ℝ × ℝ) :
    Tendsto (fun ε : ℝ ↦ Prod.map (fun u ↦ -ε * Real.log u) (fun v ↦ -ε * Real.log v)
        (FGaPlus (Real.exp (-z.1 / ε), Real.exp (-z.2 / ε))))
      (𝓝[>] 0) (𝓝 (FExp z)) := by
  rcases z with ⟨x, y⟩
  have h1 := tendsto_neg_mul_log_add_exp_neg_div x y
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      -ε * Real.log (Real.exp (-x / ε) / Real.exp (-y / ε)) = x - y := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    field_simp [hε.ne']; ring
  simpa only [FGa_apply, FExp_apply, Prod.map_apply] using
    h1.prodMk_nhds (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))

/-- Zero-temperature tropical limit `\pi \circ F_{\mathrm{Be}}^+ \circ \pi \to F_{\mathrm{Be,zero}}`
(`sec:intro` diagram, `sec:IP`). -/
theorem tendsto_FBePlus_tropical_FBeZero (z : ℝ × ℝ) :
    Tendsto (fun ε : ℝ ↦ Prod.map (fun u ↦ -ε * Real.log u) (fun v ↦ -ε * Real.log v)
        (swapMap (FBePlus (swapMap (Real.exp (-z.1 / ε), Real.exp (-z.2 / ε))))))
      (𝓝[>] 0) (𝓝 (FBeZero z)) := by
  rcases z with ⟨x, y⟩
  have h1 : Tendsto (fun ε : ℝ ↦ -ε * Real.log ((1 + Real.exp (-x / ε)) / Real.exp (-y / ε)))
      (𝓝[>] 0) (𝓝 (min x 0 - y)) := by
    refine ((tendsto_neg_mul_log_one_add_exp_neg_div x).sub_const y).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hε.ne']; ring
  have h2 : Tendsto (fun ε : ℝ ↦ -ε * Real.log
      ((1 + Real.exp (-y / ε) + Real.exp (-x / ε)) / (Real.exp (-y / ε) * Real.exp (-x / ε))))
      (𝓝[>] 0) (𝓝 (min (min x y) 0 - x - y)) := by
    refine (((tendsto_neg_mul_log_one_add_two_exp_neg_div x y).sub_const x).sub_const y).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [show 1 + Real.exp (-y / ε) + Real.exp (-x / ε) =
        1 + Real.exp (-x / ε) + Real.exp (-y / ε) by ring,
      Real.log_div (by positivity) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    field_simp [hε.ne']; ring
  simpa only [swapMap_apply, FBePlus_apply, FBeZero_apply, Prod.map_apply] using h1.prodMk_nhds h2

/-- Zero-temperature tropical limit `F_{\mathrm{GIG}}^{\alpha,\beta} \to
F_{\mathrm{GIG,zero}}^{\alpha,\beta}` (`sec:intro` diagram, `sec:IP`). -/
theorem tendsto_FGIG_tropical_FGIGZero (α β : ℝ) (z : ℝ × ℝ) :
    Tendsto (fun ε : ℝ ↦ Prod.map (fun u ↦ ε * Real.log u) (fun v ↦ ε * Real.log v)
        (FGIG (Real.exp (-α / ε)) (Real.exp (-β / ε))
          (Real.exp (z.1 / ε), Real.exp (z.2 / ε))))
      (𝓝[>] 0) (𝓝 (FGIGZero α β z)) := by
  rcases z with ⟨x, y⟩
  have hmax_a : max (0 : ℝ) (x + y - α) = y - min y (α - x) := by
    rcases le_total y (α - x) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h, sub_self]
    · rw [max_eq_right (by linarith), min_eq_right h]; ring
  have hmax_b : max (0 : ℝ) (x + y - β) = x - min x (β - y) := by
    rcases le_total x (β - y) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h, sub_self]
    · rw [max_eq_right (by linarith), min_eq_right h]; ring
  have h1 : Tendsto (fun ε : ℝ ↦ ε * Real.log (Real.exp (y / ε) *
      (1 + Real.exp (-β / ε) * Real.exp (x / ε) * Real.exp (y / ε)) /
      (1 + Real.exp (-α / ε) * Real.exp (x / ε) * Real.exp (y / ε))))
      (𝓝[>] 0) (𝓝 (x + min y (α - x) - min x (β - y))) := by
    have hlim : Tendsto (fun ε : ℝ ↦ y + ε * Real.log (1 + Real.exp ((x + y - β) / ε)) -
        ε * Real.log (1 + Real.exp ((x + y - α) / ε)))
        (𝓝[>] 0) (𝓝 (x + min y (α - x) - min x (β - y))) := by
      have h0 := ((tendsto_const_nhds (x := y)).add
        (tendsto_mul_log_one_add_exp_div (x + y - β))).sub
        (tendsto_mul_log_one_add_exp_div (x + y - α))
      rwa [hmax_b, hmax_a, show y + (x - min x (β - y)) - (y - min y (α - x)) =
        x + min y (α - x) - min x (β - y) by ring] at h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmul_b : Real.exp (-β / ε) * Real.exp (x / ε) * Real.exp (y / ε) =
        Real.exp ((x + y - β) / ε) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hmul_a : Real.exp (-α / ε) * Real.exp (x / ε) * Real.exp (y / ε) =
        Real.exp ((x + y - α) / ε) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hmul_b, hmul_a, Real.log_div (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    field_simp [hε.ne']
  have h2 : Tendsto (fun ε : ℝ ↦ ε * Real.log (Real.exp (x / ε) *
      (1 + Real.exp (-α / ε) * Real.exp (x / ε) * Real.exp (y / ε)) /
      (1 + Real.exp (-β / ε) * Real.exp (x / ε) * Real.exp (y / ε))))
      (𝓝[>] 0) (𝓝 (y - min y (α - x) + min x (β - y))) := by
    have hlim : Tendsto (fun ε : ℝ ↦ x + ε * Real.log (1 + Real.exp ((x + y - α) / ε)) -
        ε * Real.log (1 + Real.exp ((x + y - β) / ε)))
        (𝓝[>] 0) (𝓝 (y - min y (α - x) + min x (β - y))) := by
      have h0 := ((tendsto_const_nhds (x := x)).add
        (tendsto_mul_log_one_add_exp_div (x + y - α))).sub
        (tendsto_mul_log_one_add_exp_div (x + y - β))
      rwa [hmax_a, hmax_b, show x + (y - min y (α - x)) - (x - min x (β - y)) =
        y - min y (α - x) + min x (β - y) by ring] at h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmul_b : Real.exp (-β / ε) * Real.exp (x / ε) * Real.exp (y / ε) =
        Real.exp ((x + y - β) / ε) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hmul_a : Real.exp (-α / ε) * Real.exp (x / ε) * Real.exp (y / ε) =
        Real.exp ((x + y - α) / ε) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hmul_b, hmul_a, Real.log_div (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    field_simp [hε.ne']
  simpa only [FGIG_apply, FGIGZero_apply, Prod.map_apply] using h1.prodMk_nhds h2

/-- Zero-temperature tropical limit `F_{\mathrm{GIG-Ga}}^+ \to F_{\mathrm{GIG,zero}}^{0,\infty}`
(`sec:IP`). -/
theorem tendsto_FGIGGaPlus_tropical_FGIGZero0Inf (z : ℝ × ℝ) :
    Tendsto (fun ε : ℝ ↦ Prod.map (fun u ↦ ε * Real.log u) (fun v ↦ ε * Real.log v)
        (FGIGGaPlus (Real.exp (z.1 / ε), Real.exp (z.2 / ε))))
      (𝓝[>] 0) (𝓝 (FGIGZero0Inf z)) := by
  rcases z with ⟨x, y⟩
  have hmax : max (0 : ℝ) (x + y) = y - min y (-x) := by
    rcases le_total y (-x) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h, sub_self]
    · rw [max_eq_right (by linarith), min_eq_right h]; ring
  have h1 : Tendsto (fun ε : ℝ ↦ ε * Real.log (Real.exp (y / ε) /
      (1 + Real.exp (x / ε) * Real.exp (y / ε)))) (𝓝[>] 0) (𝓝 (min y (-x))) := by
    have hlim : Tendsto (fun ε : ℝ ↦ y - ε * Real.log (1 + Real.exp ((x + y) / ε)))
        (𝓝[>] 0) (𝓝 (min y (-x))) := by
      have h0 := (tendsto_const_nhds (x := y)).sub (tendsto_mul_log_one_add_exp_div (x + y))
      rwa [hmax, sub_sub_cancel] at h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← Real.exp_add, show x / ε + y / ε = (x + y) / ε by ring,
      Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    field_simp [hε.ne']
  have h2 : Tendsto (fun ε : ℝ ↦ ε * Real.log (Real.exp (x / ε) *
      (1 + Real.exp (x / ε) * Real.exp (y / ε))))
      (𝓝[>] 0) (𝓝 (y + x - min y (-x))) := by
    have hlim : Tendsto (fun ε : ℝ ↦ x + ε * Real.log (1 + Real.exp ((x + y) / ε)))
        (𝓝[>] 0) (𝓝 (y + x - min y (-x))) := by
      have h0 := (tendsto_const_nhds (x := x)).add (tendsto_mul_log_one_add_exp_div (x + y))
      rwa [hmax, show x + (y - min y (-x)) = y + x - min y (-x) by ring] at h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← Real.exp_add, show x / ε + y / ε = (x + y) / ε by ring,
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    field_simp [hε.ne']
  simpa only [FGIGGaPlus_apply, FGIGZero0Inf_apply, Prod.map_apply] using h1.prodMk_nhds h2

end

end Papers.arxiv_2212_00963
