module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Papers.arxiv_2208_07610.Amenability
public import Papers.arxiv_2208_07610.GroupFactorization
public import Papers.arxiv_2208_07610.GrowDuality
public import Papers.arxiv_2208_07610.InvarianceSufficiency
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.MeasureTheory.Measure.WithDensity

/-! # Main KL Minimization Theorem, GROW Optimality, and REGROW Equivalence
Headline theorems (`arXiv:2208.07610`, Sections 3 & 9): `main_theorem_kl_inf_eq`,
`main_theorem_kl_inf_eq_of_bondarAmenable` (`theo:main_theorem`), `main_corollary_grow`
(`cor:main_corollary`), and `also_regrow_of_moment` (`prop:relgrow_is_grow`, `cor:also_regrow`).
Errata (`HaarPaper.tex` L2007–2015): MCT on `-Q^m[log P_m^H(L_i)]` lacks initial integrability
(`bound_for_A_mct_integrability_counterexample`); we truncate to `E_i = {m | 1 / 2 ≤ P_m^H(L_i)}`.
-/
public section
noncomputable section
open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped ENNReal NNReal Pointwise MeasureTheory ProbabilityTheory
namespace Papers.arxiv_2208_07610
section Helpers
private lemma integrable_abs_llr_rpow_of_measurableEmbedding {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} (hf : MeasurableEmbedding f) {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) {p : ℝ}
    (hmom : Integrable (fun y ↦ |llr (μ.map f) (ν.map f) y| ^ p) (μ.map f)) :
    Integrable (fun x ↦ |llr μ ν x| ^ p) μ :=
  ((integrable_map_measure ((continuous_abs.measurable.comp (measurable_llr _ _)).pow_const
    p).aestronglyMeasurable hf.measurable.aemeasurable).mp hmom).congr <| by
      filter_upwards [hμν.ae_le (hf.rnDeriv_map μ ν)] with _ hx
      exact congrArg (fun r ↦ |Real.log r.toReal| ^ p) hx
private lemma abs_le_one_add_abs_rpow {p : ℝ} (hp : 1 ≤ p) (x : ℝ) : |x| ≤ 1 + |x| ^ p := by
  rcases le_total |x| 1 with h | h
  · linarith [Real.rpow_nonneg (abs_nonneg x) p]
  · linarith [(Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h hp)]
private lemma abs_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a - b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
  have h1 : |a - b| ≤ 2 * max |a| |b| := by
    have := abs_sub a b; have := le_max_left |a| |b|; have := le_max_right |a| |b|; linarith
  refine (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans ((Real.mul_rpow zero_le_two
    (le_trans (abs_nonneg a) (le_max_left _ _))).trans_le ?_); gcongr
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg a) p]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg b) p]
private lemma integrable_of_lintegral_rpow_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p)
    (hlt : ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ < ⊤) :
    Integrable (fun x ↦ |f x| ^ p) μ ∧ Integrable f μ := by
  have hrp : Integrable (fun x ↦ |f x| ^ p) μ := ⟨((continuous_abs.measurable.comp hf).pow_const
    p).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun x ↦ ‖|f x| ^ p‖ₑ) = fun x ↦ ENNReal.ofReal (|f x| ^ p) from
        funext fun _ ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]; exact hlt⟩
  exact ⟨hrp, ((integrable_const (1 : ℝ)).add hrp).mono' hf.aestronglyMeasurable
    (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_le_one_add_abs_rpow hp _)⟩
private lemma memLp_of_integrable_abs_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ} (hp : 0 < p) (hf_meas : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ |f x| ^ p) μ) : MemLp f (ENNReal.ofReal p) μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hp.le, show (fun x ↦ ‖f x‖ₑ ^ p) =
      fun x ↦ ‖|f x| ^ p‖ₑ from funext fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]]; exact hint.hasFiniteIntegral
private lemma holderConjugate_one_add {ε : ℝ} (hε : 0 < ε) :
    (1 + ε).HolderConjugate ((1 + ε) / ε) :=
  Real.holderConjugate_iff.mpr ⟨by linarith, by field_simp [show (1 + ε) ≠ 0 by linarith, hε.ne']⟩
/-- **Finite KL and Hölder bound from a `(1 + ε)` log-likelihood moment (`cor:also_regrow`)**:
if `ν ≪ μ` and `|llr ν μ| ^ (1 + ε)` is `ν`-integrable (`0 < ε`), then `klDiv ν μ ≠ ⊤` and
`(klDiv ν μ).toReal ≤ (∫ x, |llr ν μ x| ^ (1 + ε) ∂ν) ^ (1 / (1 + ε))`. -/
theorem klDiv_ne_top_of_integrable_abs_llr_rpow {Ω : Type*} [MeasurableSpace Ω] {ν μ : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) {ε : ℝ} (hε : 0 < ε)
    (hmom : Integrable (fun x ↦ |llr ν μ x| ^ (1 + ε)) ν) : Integrable (llr ν μ) ν ∧
      klDiv ν μ ≠ ⊤ ∧ (klDiv ν μ).toReal ≤ (∫ x, |llr ν μ x| ^ (1 + ε) ∂ν) ^ (1 / (1 + ε)) := by
  have hllr_int := ((integrable_const (1 : ℝ)).add hmom).mono' (measurable_llr ν μ
    ).aestronglyMeasurable (.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_le_one_add_abs_rpow (by linarith) _)
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg (holderConjugate_one_add hε) (.of_forall fun _ ↦
    abs_nonneg _) (.of_forall fun _ ↦ zero_le_one) (memLp_of_integrable_abs_rpow (p := 1 + ε)
      (by linarith) (continuous_abs.measurable.comp (measurable_llr ν μ)).aestronglyMeasurable
      (hmom.congr (.of_forall fun _ ↦ by simp))) (memLp_const 1)
  simp only [mul_one, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul] at hhold
  refine ⟨hllr_int, klDiv_ne_top hνμ hllr_int, ?_⟩; rw [toReal_klDiv_of_measure_eq hνμ (by simp)]
  exact (integral_mono hllr_int hllr_int.abs fun _ ↦ le_abs_self _).trans hhold
private lemma integrable_negPart_llr {Ω : Type*} [MeasurableSpace Ω] {ν μ : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) :
    Integrable (fun x ↦ max (-llr ν μ x) 0) ν := by
  rw [← integrable_toReal_rnDeriv_mul_iff hνμ]; refine (integrable_const (1 : ℝ)).mono'
    (((Measure.measurable_rnDeriv ν μ).ennreal_toReal.mul ((measurable_llr ν μ).neg.max
      measurable_const)).aestronglyMeasurable) ?_
  filter_upwards [Measure.rnDeriv_lt_top ν μ] with x _; set r := (ν.rnDeriv μ x).toReal
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))]
  rcases ENNReal.toReal_nonneg (a := ν.rnDeriv μ x).eq_or_lt with hr0 | _
  · simp [← hr0]
  · rcases le_total (-Real.log r) 0 with hle | hle
    · simp [llr_def, r, max_eq_right hle]
    · rw [llr_def, max_eq_left hle]
      have hkl := klFun_nonneg (x := r) ENNReal.toReal_nonneg; rw [klFun_apply] at hkl; linarith
private lemma ae_pos_lt_top_of_withDensity {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [SigmaFinite ν] {f : α → ℝ≥0∞} (hf : Measurable f)
    (hμ : μ = ν.withDensity f) : (∀ᵐ x ∂μ, 0 < f x) ∧ (∀ᵐ x ∂ν, f x < ⊤) := by
  have hac : μ ≪ ν := by rw [hμ]; exact withDensity_absolutelyContinuous ν f
  have hu : μ univ = 1 := measure_univ; rw [hμ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hu; refine ⟨?_, ae_lt_top hf (hu.symm ▸ ENNReal.one_ne_top)⟩
  filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (hμ ▸ Measure.rnDeriv_withDensity ν hf)]
    with _ hx heq; rwa [← heq]
private lemma llr_eq_log_div_of_withDensity {α : Type*} [MeasurableSpace α] {μ ν base : Measure α}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite base] {q p : α → ℝ≥0∞} (hq : Measurable q)
    (hp : Measurable p) (hμ : μ = base.withDensity q) (hν : ν = base.withDensity p) (hμν : μ ≪ ν) :
    (fun x ↦ Real.log ((q x).toReal / (p x).toReal)) =ᵐ[μ] llr μ ν := by
  have hμ_ac : μ ≪ base := by nth_rw 1 [hμ]; exact withDensity_absolutelyContinuous base q
  have hν_ac : ν ≪ base := by nth_rw 1 [hν]; exact withDensity_absolutelyContinuous base p
  filter_upwards [hμν.ae_le (Measure.rnDeriv_eq_div hμ_ac hν_ac), hμ_ac.ae_le (hμ ▸
    Measure.rnDeriv_withDensity base hq), hμ_ac.ae_le (hν ▸ Measure.rnDeriv_withDensity base hp)]
    with x hr hqx hpx; rw [llr_def]; dsimp only; rw [hr, hqx, hpx, ENNReal.toReal_div]
private lemma toReal_mul_pos {a b : ℝ≥0∞} (hpos : 0 < a * b) (htop : a * b < ⊤) :
    0 < a.toReal ∧ 0 < b.toReal := ⟨ENNReal.toReal_pos (fun h ↦ by simp [h] at hpos) (fun ht ↦
  htop.ne <| by rw [ht, ENNReal.top_mul (fun h ↦ by simp [h] at hpos)]), ENNReal.toReal_pos
  (fun h ↦ by simp [h] at hpos) (fun ht ↦ htop.ne <| by rw [ht, ENNReal.mul_top (fun h ↦ by
    simp [h] at hpos)])⟩
end Helpers
section ProductSpaceConvergence
private theorem exists_markov_densityKernel {Q H : Type*} [MeasurableSpace Q] [MeasurableSpace H]
    (lam : Measure H) [SFinite lam] {f : Q × H → ℝ≥0∞} (hf : Measurable f)
    (hf1 : ∀ m, ∫⁻ h, f (m, h) ∂lam = 1) : ∃ κ : Kernel Q H, IsMarkovKernel κ ∧
      (∀ μ : Measure Q, SFinite μ → μ ⊗ₘ κ = (μ.prod lam).withDensity f) ∧
      ∀ m s, MeasurableSet s → κ m s = ∫⁻ h in s, f (m, h) ∂lam := by
  let κ : Kernel Q H :=
    { toFun := fun m ↦ lam.withDensity (fun h ↦ f (m, h)),
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        rw [show (fun m : Q ↦ lam.withDensity (fun h ↦ f (m, h)) s) = fun m ↦ ∫⁻ h,
          (univ ×ˢ s).indicator f (m, h) ∂lam from funext fun m ↦ (withDensity_apply _ hs).trans <|
            (lintegral_indicator hs _).symm.trans <| lintegral_congr fun h ↦ by
              by_cases hh : h ∈ s <;> simp [hh]]
        exact (hf.indicator (MeasurableSet.univ.prod hs)).lintegral_prod_right' }
  have hmk : IsMarkovKernel κ := ⟨fun m ↦ ⟨by rw [Kernel.coe_mk, withDensity_apply _
    MeasurableSet.univ, Measure.restrict_univ, hf1 m]⟩⟩
  refine ⟨κ, hmk, fun μ _ ↦ Measure.ext fun s hs ↦ ?_, fun _ _ hs ↦ withDensity_apply _ hs⟩
  rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_prod _
    (hf.indicator hs).aemeasurable]; refine lintegral_congr fun m ↦ ?_
  rw [Kernel.coe_mk, withDensity_apply _ (hs.preimage measurable_prodMk_left), ← lintegral_indicator
    (hs.preimage measurable_prodMk_left)]; exact lintegral_congr fun h ↦ by
      by_cases hp : (m, h) ∈ s <;> simp [hp]
variable {G Q : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Q]
private theorem exists_condDensity_disintegration [TopologicalSpace G] [LocallyCompactSpace G]
    [PolishSpace G] [BorelSpace G] (lam : Measure G) [lam.IsHaarMeasure] (β : Measure Q)
    [SigmaFinite β] (R : Measure (Q × G)) [IsProbabilityMeasure R] (hR_ac : R ≪ β.prod lam) :
    ∃ (rCond : Q → G → ℝ≥0∞) (κ : Kernel Q G), (Measurable fun p : Q × G ↦ rCond p.1 p.2) ∧
      (∀ m, ∫⁻ h, rCond m h ∂lam = 1) ∧ IsMarkovKernel κ ∧ R.fst ⊗ₘ κ = R ∧
      (∀ μ : Measure Q, SFinite μ → μ ⊗ₘ κ = (μ.prod lam).withDensity (fun p ↦ rCond p.1 p.2)) ∧
      (∀ m s, MeasurableSet s → κ m s = ∫⁻ h in s, rCond m h ∂lam) := by
  obtain ⟨U₀, hU₀c, hU₀nhds⟩ := exists_compact_mem_nhds (1 : G); have hU₀pos :=
    Measure.measure_pos_of_nonempty_interior lam ⟨1, mem_interior_iff_mem_nhds.mpr hU₀nhds⟩
  let u₀ : G → ℝ≥0∞ := fun h ↦ (lam U₀)⁻¹ * U₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) h
  have hu₀_meas : Measurable u₀ := measurable_const.mul (measurable_const.indicator
    hU₀c.isClosed.measurableSet); have hu₀_int : ∫⁻ h, u₀ h ∂lam = 1 := by
    dsimp only [u₀]; rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hU₀pos.ne'),
      lintegral_indicator hU₀c.isClosed.measurableSet, setLIntegral_one,
      ENNReal.inv_mul_cancel hU₀pos.ne' hU₀c.measure_lt_top.ne]
  set r₁ : Q × G → ℝ≥0∞ := R.rnDeriv (β.prod lam); have hr₁ : Measurable r₁ :=
    Measure.measurable_rnDeriv _ _; have hR : R = (β.prod lam).withDensity r₁ :=
      (Measure.withDensity_rnDeriv_eq _ _ hR_ac).symm
  have hrM : Measurable fun m : Q ↦ ∫⁻ h, r₁ (m, h) ∂lam := hr₁.lintegral_prod_right'
  have hRM : R.fst = β.withDensity (fun m ↦ ∫⁻ h, r₁ (m, h) ∂lam) := Measure.ext fun s hs ↦ by
    rw [Measure.fst_apply hs, hR, withDensity_apply _ (hs.preimage measurable_fst),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage measurable_fst),
      ← lintegral_indicator hs, lintegral_prod _ (hr₁.indicator (hs.preimage measurable_fst
        )).aemeasurable]; exact lintegral_congr fun m ↦ by by_cases hm : m ∈ s <;> simp [hm]
  let rCond : Q → G → ℝ≥0∞ := fun m h ↦ if 0 < ∫⁻ h', r₁ (m, h') ∂lam ∧ (∫⁻ h', r₁ (m, h') ∂lam) <
    ⊤ then (∫⁻ h', r₁ (m, h') ∂lam)⁻¹ * r₁ (m, h) else u₀ h
  have hrCond : Measurable fun p : Q × G ↦ rCond p.1 p.2 := Measurable.ite (((measurableSet_lt
    measurable_const hrM).inter (measurableSet_lt hrM measurable_const)).preimage measurable_fst)
    ((hrM.comp measurable_fst).inv.mul hr₁) (hu₀_meas.comp measurable_snd)
  have hrCond1 : ∀ m, ∫⁻ h, rCond m h ∂lam = 1 := fun m ↦ by
    dsimp only [rCond]; split_ifs with hm
    · rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hm.1.ne')]
      exact ENNReal.inv_mul_cancel hm.1.ne' hm.2.ne
    · exact hu₀_int
  obtain ⟨κ, hmk, hcp, happ⟩ := exists_markov_densityKernel lam hrCond hrCond1
  have hmf : Measurable fun p : Q × G ↦ (∫⁻ h, r₁ (p.1, h) ∂lam) * rCond p.1 p.2 := (hrM.comp
    measurable_fst).mul hrCond; have hwd_prod : ((β.withDensity fun m ↦ ∫⁻ h, r₁ (m, h) ∂lam).prod
      lam).withDensity (fun p ↦ rCond p.1 p.2) = (β.prod lam).withDensity (fun p ↦
        (∫⁻ h, r₁ (p.1, h) ∂lam) * rCond p.1 p.2) := by
    have hprod1 := prod_withDensity (μ := β) (ν := lam) hrM (measurable_const (a := (1 : ℝ≥0∞)))
    rw [show (lam.withDensity fun _ ↦ (1 : ℝ≥0∞)) = lam by simp] at hprod1
    simp_rw [mul_one] at hprod1
    exact hprod1 ▸ (withDensity_mul _ (hrM.comp measurable_fst) hrCond).symm
  refine ⟨rCond, κ, hrCond, hrCond1, hmk, ?_, hcp, happ⟩; rw [hRM, hcp _ inferInstance, hwd_prod,
    hR]; refine withDensity_congr_ae <| (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmf
      hr₁)).mpr ?_; filter_upwards [(ae_pos_lt_top_of_withDensity hrM hRM).2] with m hm_top
  rcases eq_or_lt_of_le (zero_le (a := ∫⁻ h, r₁ (m, h) ∂lam)) with hm0 | hm_pos
  · filter_upwards [(lintegral_eq_zero_iff (hr₁.comp measurable_prodMk_left)).mp hm0.symm] with h hh
    dsimp only [Function.comp_def, Pi.zero_apply] at hh; rw [← hm0, zero_mul, hh]
  · exact .of_forall fun h ↦ by dsimp only [rCond]; rw [ite_eq_left ⟨hm_pos, hm_top⟩, ← mul_assoc,
      ENNReal.mul_inv_cancel hm_pos.ne' hm_top.ne, one_mul]
private lemma meas_shift [MeasurableMul₂ G] [MeasurableInv G] {α : Type*} [MeasurableSpace α]
    {f : Q × G → α} (hf : Measurable f) : Measurable fun x : (Q × G) × G ↦ f (x.1.1, x.2⁻¹ * x.1.2)
    := hf.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.inv.mul
      (measurable_snd.comp measurable_fst)))
private lemma meas_shift_g [MeasurableMul₂ G] [MeasurableInv G] {α : Type*} [MeasurableSpace α]
    {f : Q × G → α} (hf : Measurable f) (p : Q × G) : Measurable fun g : G ↦ f (p.1, g⁻¹ * p.2) :=
  hf.comp (measurable_const.prodMk (measurable_inv.mul measurable_const))
private lemma meas_shift_p [MeasurableMul₂ G] {α : Type*} [MeasurableSpace α] {f : Q × G → α}
    (hf : Measurable f) (g : G) : Measurable fun p : Q × G ↦ f (p.1, g⁻¹ * p.2) :=
  hf.comp (measurable_fst.prodMk ((measurable_const_mul g⁻¹).comp measurable_snd))
private lemma meas_prod_mul_left [MeasurableMul₂ G] (g : G) : Measurable fun p : Q × G ↦ (p.1, g *
    p.2) := measurable_fst.prodMk ((measurable_const_mul g).comp measurable_snd)
private def shiftKernel [MeasurableMul₂ G] (P : Measure (Q × G)) [SFinite P] : Kernel G (Q × G) :=
  { toFun := fun g ↦ P.map (fun p : Q × G ↦ (p.1, g * p.2)),
    measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      have hmul : Measurable fun gp : G × (Q × G) ↦ (gp.2.1, gp.1 * gp.2.2) := (measurable_fst.comp
        measurable_snd).prodMk (measurable_fst.mul (measurable_snd.comp measurable_snd))
      have hEq : (fun g : G ↦ P.map (fun p : Q × G ↦ (p.1, g * p.2)) s) = fun g ↦ ∫⁻ p,
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, g * p.2) ∂P := funext fun g ↦ by
        rw [Measure.map_apply (meas_prod_mul_left g) hs, ← setLIntegral_one,
          ← lintegral_indicator (hs.preimage (meas_prod_mul_left g))]
        exact lintegral_congr fun p ↦ by by_cases hp : (p.1, g * p.2) ∈ s <;> simp [hp]
      rw [hEq]; exact ((measurable_const.indicator hs).comp hmul).lintegral_prod_right' }
private lemma isMarkovKernel_shiftKernel [MeasurableMul₂ G] (P : Measure (Q × G))
    [IsProbabilityMeasure P] : IsMarkovKernel (shiftKernel P) := ⟨fun g ↦ ⟨by rw [shiftKernel,
  Kernel.coe_mk, Measure.map_apply (meas_prod_mul_left g) MeasurableSet.univ]; simp⟩⟩
private lemma mixtureMeasure_shiftKernel_eq_withDensity_fst [MeasurableMul₂ G] [MeasurableInv G]
    (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] {R : Measure (Q × G)}
    [IsProbabilityMeasure R] {rCond : Q → G → ℝ≥0∞} (hrCond : Measurable fun p : Q × G ↦ rCond p.1
      p.2) (hR : R = (R.fst.prod lam).withDensity (fun p ↦ rCond p.1 p.2)) (ν : Measure G)
    [IsProbabilityMeasure ν] : mixtureMeasure (shiftKernel R) ν =
      (R.fst.prod lam).withDensity (fun p ↦ ∫⁻ g, rCond p.1 (g⁻¹ * p.2) ∂ν) := Measure.ext
  fun S hS ↦ by
    rw [mixtureMeasure_apply _ _ hS, withDensity_apply _ hS, ← lintegral_indicator hS]
    have hrew : (fun p : Q × G ↦ S.indicator (fun p ↦ ∫⁻ g, rCond p.1 (g⁻¹ * p.2) ∂ν) p) =
        fun p ↦ ∫⁻ g, S.indicator (fun p' ↦ rCond p'.1 (g⁻¹ * p'.2)) p ∂ν := funext fun p ↦ by
      by_cases hp : p ∈ S <;> simp [hp]
    have hm_unc : Measurable (Function.uncurry fun (p : Q × G) (g : G) ↦ S.indicator (fun p' ↦
        rCond p'.1 (g⁻¹ * p'.2)) p) := by
      have heq : (Function.uncurry fun (p : Q × G) (g : G) ↦ S.indicator (fun p' ↦ rCond p'.1
          (g⁻¹ * p'.2)) p) = (Prod.fst ⁻¹' S).indicator (fun x : (Q × G) × G ↦ rCond x.1.1
            (x.2⁻¹ * x.1.2)) := funext fun x ↦ by by_cases hx : x.1 ∈ S <;>
              simp [Function.uncurry, hx]
      rw [heq]; exact (meas_shift hrCond).indicator (hS.preimage measurable_fst)
    rw [hrew, lintegral_lintegral_swap hm_unc.aemeasurable]; refine lintegral_congr fun g ↦ ?_
    have hmg := meas_prod_mul_left (Q := Q) g; rw [shiftKernel, Kernel.coe_mk,
      Measure.map_apply hmg hS]; nth_rw 1 [hR]
    rw [withDensity_apply _ (hS.preimage hmg), ← lintegral_indicator (hS.preimage hmg),
      lintegral_prod _ (hrCond.indicator (hS.preimage hmg)).aemeasurable,
      lintegral_prod _ ((meas_shift_p hrCond g).indicator hS).aemeasurable]
    refine lintegral_congr fun m ↦ ?_; rw [← lintegral_mul_left_eq_self (μ := lam) (fun h ↦
      S.indicator (fun p ↦ rCond p.1 (g⁻¹ * p.2)) (m, h)) g]; exact lintegral_congr fun h ↦ by
        by_cases hh : (m, g * h) ∈ S <;> simp [hh, mem_preimage, inv_mul_cancel_left]
private lemma lintegral_posterior_eq [MeasurableMul₂ G] [MeasurableInv G] (lam : Measure G)
    [SigmaFinite lam] [lam.IsMulLeftInvariant] {Q₁ Qmix : Measure (Q × G)} [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Qmix] {qCond qMixI : Q → G → ℝ≥0∞}
    (hqCond_meas : Measurable fun p : Q × G ↦ qCond p.1 p.2)
    (hqMixI_meas : Measurable fun p : Q × G ↦ qMixI p.1 p.2)
    (hQ₁_comp : Q₁ = (Q₁.fst.prod lam).withDensity (fun p ↦ qCond p.1 p.2))
    (hQmix_wd : Qmix = (Q₁.fst.prod lam).withDensity (fun p ↦ qMixI p.1 p.2)) {ν : Measure G}
    [IsProbabilityMeasure ν] (hqMixI_def : ∀ p : Q × G, qMixI p.1 p.2 = ∫⁻ g, qCond p.1 (g⁻¹ * p.2)
      ∂ν) {f : Q × G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, (qMixI p.1 p.2)⁻¹ * ∫⁻ g, qCond p.1 (g⁻¹ * p.2) * f (p.1, g⁻¹ * p.2) ∂ν ∂Qmix =
      ∫⁻ p, f p ∂Q₁ := by
  have hgf_m : Measurable fun p : Q × G ↦ (qMixI p.1 p.2)⁻¹ * ∫⁻ g, qCond p.1 (g⁻¹ * p.2) *
      f (p.1, g⁻¹ * p.2) ∂ν := hqMixI_meas.inv.mul (meas_shift
        (hqCond_meas.mul hf)).lintegral_prod_right'
  rw [hQmix_wd, lintegral_withDensity_eq_lintegral_mul _ hqMixI_meas hgf_m]
  have hcongr : ((fun p : Q × G ↦ qMixI p.1 p.2) * fun p : Q × G ↦ (qMixI p.1 p.2)⁻¹ *
        ∫⁻ g, qCond p.1 (g⁻¹ * p.2) * f (p.1, g⁻¹ * p.2) ∂ν) =ᵐ[Q₁.fst.prod lam]
      fun p ↦ ∫⁻ g, qCond p.1 (g⁻¹ * p.2) * f (p.1, g⁻¹ * p.2) ∂ν := by
    filter_upwards [(ae_pos_lt_top_of_withDensity hqMixI_meas hQmix_wd).2] with p hpt
    dsimp only [Pi.mul_apply]; rcases eq_or_ne (qMixI p.1 p.2) 0 with h0 | hne
    · rw [h0, zero_mul]; rw [hqMixI_def p] at h0; exact ((lintegral_eq_zero_iff (meas_shift_g
        (hqCond_meas.mul hf) p)).mpr (((lintegral_eq_zero_iff (meas_shift_g hqCond_meas p)).mp
          h0).mono fun _ hg ↦ by simp [hg])).symm
    · rw [← mul_assoc, ENNReal.mul_inv_cancel hne hpt.ne, one_mul]
  rw [lintegral_congr_ae hcongr, lintegral_lintegral_swap
    (show Measurable (Function.uncurry fun (p : Q × G) (g : G) ↦ qCond p.1 (g⁻¹ * p.2) *
      f (p.1, g⁻¹ * p.2)) from meas_shift (hqCond_meas.mul hf)).aemeasurable]
  have hshift : ∀ g : G, ∫⁻ p, qCond p.1 (g⁻¹ * p.2) * f (p.1, g⁻¹ * p.2) ∂(Q₁.fst.prod lam) =
      ∫⁻ p, f p ∂Q₁ := fun g ↦ by
    have hqfg : Measurable fun p : Q × G ↦ qCond p.1 (g⁻¹ * p.2) * f (p.1, g⁻¹ * p.2) :=
      (meas_shift_p hqCond_meas g).mul (meas_shift_p hf g)
    have hqf : Measurable fun p : Q × G ↦ qCond p.1 p.2 * f p := hqCond_meas.mul hf
    rw [lintegral_prod _ hqfg.aemeasurable, lintegral_congr fun m ↦ lintegral_mul_left_eq_self
      (μ := lam) (fun h ↦ qCond m h * f (m, h)) g⁻¹, ← lintegral_prod _ hqf.aemeasurable]
    nth_rw 2 [hQ₁_comp]; exact (lintegral_withDensity_eq_lintegral_mul _ hqCond_meas hf).symm
  simp_rw [hshift]; simp
/-- Core product-space convergence proof for `theo:main_theorem` (`sec:proof-main-theorem`). -/
private theorem klDiv_mixture_prod_tendsto [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PolishSpace G] [BorelSpace G] (lam : Measure G) [lam.IsHaarMeasure]
    (β : Measure Q) [SigmaFinite β] (P₁ Q₁ : Measure (Q × G)) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q₁] (hP₁_ac : P₁ ≪ β.prod lam) (hQ₁_ac : Q₁ ≪ β.prod lam) (hQP : Q₁ ≪ P₁)
    {ε : ℝ} (hε : 0 < ε) (hmom : Integrable (fun p ↦ |llr Q₁ P₁ p| ^ (1 + ε)) Q₁)
    (hmomM : Integrable (fun m ↦ |llr Q₁.fst P₁.fst m| ^ (1 + ε)) Q₁.fst) {J K L : ℕ → Set G}
    (hJc : ∀ i, IsCompact (J i)) (hJpos : ∀ i, 0 < lam.inv (J i)) (hKmono : Monotone K)
    (hKc : ∀ i, IsCompact (K i)) (h1K : ∀ i, (1 : G) ∈ K i) (hKcov : ⋃ i, K i = univ)
    (hLmono : Monotone L) (hKcL : ∀ i, IsCompact (L i)) (hLsymm : ∀ i, (L i)⁻¹ = L i)
    (h1L : ∀ i, (1 : G) ∈ L i) (hLcov : ⋃ i, L i = univ) (hratio : Tendsto (fun i ↦
      (lam.inv (J i)).toReal / (lam.inv (J i * K i * L i)).toReal) atTop (𝓝 1)) :
    let π : ℕ → Measure G := fun i ↦ normalizedRestriction lam.inv (J i * K i * L i)
    (∀ i, IsProbabilityMeasure (π i)) ∧ Tendsto (fun i ↦ klDiv (mixtureMeasure (shiftKernel Q₁)
      (π i)) (mixtureMeasure (shiftKernel P₁) (π i))) atTop (𝓝 (klDiv Q₁.fst P₁.fst)) := by
  let π : ℕ → Measure G := fun i ↦ normalizedRestriction lam.inv (J i * K i * L i)
  have hCpos : ∀ i, 0 < lam.inv (J i * K i * L i) := fun i ↦ (hJpos i).trans_le (measure_mono
    fun x hx ↦ Set.mem_mul.mpr ⟨x * 1, Set.mem_mul.mpr ⟨x, hx, 1, h1K i, rfl⟩, 1, h1L i, by simp⟩)
  have hCneTop : ∀ i, lam.inv (J i * K i * L i) ≠ ⊤ := fun i ↦ by
    have hc := ((hJc i).mul (hKc i)).mul (hKcL i); rw [Measure.inv_def, Measure.map_apply
      measurable_inv hc.isClosed.measurableSet]; exact hc.inv.measure_lt_top.ne
  have hπ_prob : ∀ i, IsProbabilityMeasure (π i) := fun i ↦
    isProbabilityMeasure_normalizedRestriction (hCpos i).ne' (hCneTop i)
  obtain ⟨pCond, κP, hpCond_meas, hpCond_one, _, hP₁_cp, hκP_cp, hκP_apply⟩ :=
    exists_condDensity_disintegration lam β P₁ hP₁_ac; obtain ⟨qCond, κQ, hqCond_meas, hqCond_one,
      _, hQ₁_cp, hκQ_cp, _⟩ := exists_condDensity_disintegration lam β Q₁ hQ₁_ac
  have hP₁_comp := hP₁_cp.symm.trans (hκP_cp P₁.fst inferInstance)
  have hQ₁_comp := hQ₁_cp.symm.trans (hκQ_cp Q₁.fst inferInstance)
  let Q₁P : Measure (Q × G) := Q₁.fst ⊗ₘ κP; have hQ₁P_wd := hκP_cp Q₁.fst inferInstance
  have hQ₁_ac_Q₁P : Q₁ ≪ Q₁P := by
    rw [← hQ₁_cp]; exact (Measure.absolutelyContinuous_compProd_iff.mp (by rwa [hQ₁_cp, hP₁_cp])).2
  have hsupp_ae : ∀ᵐ p ∂(Q₁.fst.prod lam), qCond p.1 p.2 ≠ 0 → 0 < pCond p.1 p.2 := by
    have hpos : ∀ᵐ p ∂Q₁, 0 < pCond p.1 p.2 := hQ₁_ac_Q₁P.ae_le (ae_pos_lt_top_of_withDensity
      hpCond_meas hQ₁P_wd).1; rw [hQ₁_comp, ae_withDensity_iff hqCond_meas] at hpos; exact hpos
  let Lcond : Q → G → ℝ := fun m h ↦ Real.log ((qCond m h).toReal / (pCond m h).toReal)
  have hLcond_meas : Measurable fun p : Q × G ↦ Lcond p.1 p.2 :=
    (hqCond_meas.ennreal_toReal.div hpCond_meas.ennreal_toReal).log
  have hLcond_mom : Integrable (fun p : Q × G ↦ |Lcond p.1 p.2| ^ (1 + ε)) Q₁ := by
    have hLcond_eq_llr :=
      llr_eq_log_div_of_withDensity hqCond_meas hpCond_meas hQ₁_comp hQ₁P_wd hQ₁_ac_Q₁P
    have hQκ_ac : Q₁.fst ⊗ₘ κQ ≪ Q₁.fst ⊗ₘ κP := by rwa [hQ₁_cp]
    have hPκ_ac := (show Q₁.fst ≪ P₁.fst from hQP.map measurable_fst).compProd_left κP
    have hcp_rn := hQκ_ac.ae_le (hPκ_ac.ae_le (rnDeriv_compProd hQκ_ac P₁.fst))
    rw [hP₁_cp, hQ₁_cp] at hcp_rn; have hLcond_ae : (fun p : Q × G ↦ Lcond p.1 p.2) =ᵐ[Q₁]
        fun p ↦ llr Q₁ P₁ p - llr Q₁.fst P₁.fst p.1 := by
      filter_upwards [hLcond_eq_llr, hcp_rn, Measure.rnDeriv_pos hQP,
        hQP.ae_le (Measure.rnDeriv_lt_top Q₁ P₁)] with p hL hprod hpos htop
      rw [hprod] at hpos htop; obtain ⟨h1, h2⟩ := toReal_mul_pos hpos htop
      dsimp only [Lcond]; rw [hL, llr_def, llr_def, llr_def]; dsimp only
      rw [hprod, ENNReal.toReal_mul, Real.log_mul h1.ne' h2.ne']; ring
    refine ((hmom.add ((integrable_map_measure ((continuous_abs.measurable.comp
      (measurable_llr _ _)).pow_const _).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hmomM)).const_mul ((2 : ℝ) ^ (1 + ε))).mono'
      ((continuous_abs.measurable.comp hLcond_meas).pow_const _).aestronglyMeasurable ?_
    filter_upwards [hLcond_ae] with p hp; rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
      (abs_nonneg _) _), hp]; exact abs_sub_rpow_le (by linarith) _ _
  have hm_L : ∀ i, Measurable fun m : Q ↦ ∫⁻ h in L i, pCond m h ∂lam := fun i ↦ by
    rw [show (fun m : Q ↦ ∫⁻ h in L i, pCond m h ∂lam) = fun m ↦ κP m (L i) from funext fun m ↦
      (hκP_apply m (L i) (hKcL i).isClosed.measurableSet).symm]
    exact κP.measurable_coe (hKcL i).isClosed.measurableSet
  have hL_tend : ∀ m : Q, Tendsto (fun i ↦ ∫⁻ h in L i, pCond m h ∂lam) atTop (𝓝 1) := fun m ↦ by
    have h0 := tendsto_measure_iUnion_atTop (μ := κP m) hLmono; rw [hLcov, measure_univ] at h0
    exact h0.congr fun i ↦ hκP_apply m (L i) (hKcL i).isClosed.measurableSet
  let E : ℕ → Set Q := fun i ↦ {m : Q | (1 / 2 : ℝ≥0∞) ≤ ∫⁻ h in L i, pCond m h ∂lam}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦ measurableSet_le measurable_const (hm_L i)
  have hE_mono : Monotone E := fun _ _ hij _ hm ↦ hm.trans (lintegral_mono_set (hLmono hij))
  have hE_cov : ⋃ i, E i = univ := eq_univ_of_forall fun m ↦ mem_iUnion.mpr ((hL_tend m).eventually
    (Ici_mem_nhds (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))).exists
  let _ : ∀ i, DecidablePred (· ∈ E i) := fun _ ↦ Classical.decPred _
  let gA : ℕ → Q → ℝ := fun i m ↦
    if m ∈ E i then -Real.log (∫⁻ h in L i, pCond m h ∂lam).toReal else 0
  have hgA_meas : ∀ i, Measurable (gA i) := fun i ↦ Measurable.ite (hE_meas i) (hm_L i
    ).ennreal_toReal.log.neg measurable_const; have hgA_bounds : ∀ i m,
      0 ≤ gA i m ∧ gA i m ≤ Real.log 2 := fun i m ↦ by
    dsimp only [gA]; split_ifs with hm
    · have hle1 := (setLIntegral_le_lintegral (L i) (pCond m)).trans_eq (hpCond_one m)
      have hge : (1 / 2 : ℝ) ≤ (∫⁻ h in L i, pCond m h ∂lam).toReal := by
        simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hle1) hm
      have hle1_r : (∫⁻ h in L i, pCond m h ∂lam).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
      have hlog := Real.log_le_log (by norm_num) hge; rw [one_div, Real.log_inv] at hlog
      exact ⟨neg_nonneg.mpr (Real.log_nonpos (by linarith) hle1_r), by linarith⟩
    · exact ⟨le_rfl, Real.log_nonneg one_le_two⟩
  have hgA_tendsto : Tendsto (fun i ↦ ∫ m, gA i m ∂Q₁.fst) atTop (𝓝 0) := by
    have hgA_pt : ∀ᵐ m ∂Q₁.fst, Tendsto (fun i ↦ gA i m) atTop (𝓝 0) := .of_forall fun m ↦ by
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hE_cov ▸ mem_univ m)
      have hlim : Tendsto (fun i ↦ (∫⁻ h in L i, pCond m h ∂lam).toReal) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp (hL_tend m)
      have hlog0 : Tendsto (fun i ↦ -Real.log (∫⁻ h in L i, pCond m h ∂lam).toReal) atTop (𝓝 0) :=
        by simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim).neg
      exact hlog0.congr' ((eventually_ge_atTop i₀).mono fun i hi ↦ by simp [gA, hE_mono hi hi₀])
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ Real.log 2)
      (fun i ↦ (hgA_meas i).aestronglyMeasurable) (integrable_const (Real.log 2)) (fun i ↦
        .of_forall fun m ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgA_bounds i m).1]; exact (hgA_bounds i m).2) hgA_pt
  let S : ℕ → Set (Q × G) := fun i ↦ E i ×ˢ (J i * K i); have hS_meas : ∀ i, MeasurableSet (S i) :=
    fun i ↦ (hE_meas i).prod ((hJc i).mul (hKc i)).isClosed.measurableSet
  have hSc_tendsto : Tendsto (fun i ↦ (mixtureMeasure (shiftKernel Q₁) (π i)).real (S i)ᶜ)
      atTop (𝓝 0) := by
    have hπJ := tendsto_normalizedRestriction_J_one (fun i ↦ (hJc i).isClosed.measurableSet) h1K
      h1L hratio; have hEK_cov : ⋃ i, E i ×ˢ K i = univ := eq_univ_of_forall fun ⟨m, h⟩ ↦ by
      obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp (hE_cov ▸ mem_univ m)
      obtain ⟨i₂, hi₂⟩ := mem_iUnion.mp (hKcov ▸ mem_univ h)
      exact mem_iUnion.mpr ⟨max i₁ i₂, hE_mono (le_max_left _ _) hi₁, hKmono (le_max_right _ _) hi₂⟩
    have h0 := tendsto_measure_iUnion_atTop (μ := Q₁) (fun _ _ hij ↦ Set.prod_mono (hE_mono hij)
      (hKmono hij)); rw [hEK_cov, measure_univ] at h0
    have hQEK : Tendsto (fun i ↦ (Q₁ (E i ×ˢ K i)).toReal) atTop (𝓝 1) := by simpa
      [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h0
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hπJ.mul hQEK))
    have _ := hπ_prob i; have _ : IsMarkovKernel (shiftKernel Q₁) := isMarkovKernel_shiftKernel Q₁
    have hge : π i (J i) * Q₁ (E i ×ˢ K i) ≤ mixtureMeasure (shiftKernel Q₁) (π i) (S i) := by
      rw [mixtureMeasure_apply _ _ (hS_meas i), mul_comm, ← setLIntegral_const]
      exact (setLIntegral_mono' (hJc i).isClosed.measurableSet fun g hg ↦ by
        rw [shiftKernel, Kernel.coe_mk, Measure.map_apply (meas_prod_mul_left g) (hS_meas i)]
        exact measure_mono fun ⟨m, h⟩ ⟨hm, hh⟩ ↦ ⟨hm, Set.mul_mem_mul hg hh⟩).trans
        (setLIntegral_le_lintegral _ _)
    have hge_r : (π i (J i)).toReal * (Q₁ (E i ×ˢ K i)).toReal ≤
        (mixtureMeasure (shiftKernel Q₁) (π i)).real (S i) := by
      rw [measureReal_def, ← ENNReal.toReal_mul]; exact ENNReal.toReal_mono (measure_ne_top _ _) hge
    rw [probReal_compl_eq_one_sub (hS_meas i)]; linarith
  set pExp : ℝ := 1 + ε; set qExp : ℝ := pExp / ε
  have hpq : pExp.HolderConjugate qExp := holderConjugate_one_add hε
  set M_p : ℝ := ∫ p, |Lcond p.1 p.2| ^ pExp ∂Q₁; have hp1_le : 1 ≤ pExp := by linarith
  have hMp_nn : 0 ≤ M_p := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hp0 : 0 < pExp := by linarith
  have hmS : MeasurableSet {x : (Q × G) × G |
      qCond x.1.1 (x.2⁻¹ * x.1.2) ≠ 0 → 0 < pCond x.1.1 (x.2⁻¹ * x.1.2)} := by
    rw [show {x : (Q × G) × G | qCond x.1.1 (x.2⁻¹ * x.1.2) ≠ 0 →
        0 < pCond x.1.1 (x.2⁻¹ * x.1.2)} =
      {x | qCond x.1.1 (x.2⁻¹ * x.1.2) = 0} ∪ {x | 0 < pCond x.1.1 (x.2⁻¹ * x.1.2)} by
        ext x; simp [imp_iff_not_or]]
    exact ((meas_shift hqCond_meas) (measurableSet_singleton 0)).union
      (measurableSet_lt measurable_const (meas_shift hpCond_meas))
  let fLp : Q × G → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (|Lcond p.1 p.2| ^ pExp); have hm_Lp :
    Measurable fLp := ((continuous_abs.measurable.comp hLcond_meas).pow_const _).ennreal_ofReal
  have hcond_bound : ∀ i : ℕ, klDiv (mixtureMeasure (shiftKernel Q₁) (π i)) (mixtureMeasure
      (shiftKernel P₁) (π i)) ≤ klDiv Q₁.fst P₁.fst + ENNReal.ofReal ((∫ m, gA i m ∂Q₁.fst) +
        ((mixtureMeasure (shiftKernel Q₁) (π i)).real (S i)ᶜ) ^ (1 / qExp) * M_p ^ (1 / pExp)) ∧
      klDiv Q₁.fst P₁.fst ≤ klDiv (mixtureMeasure (shiftKernel Q₁) (π i))
        (mixtureMeasure (shiftKernel P₁) (π i)) := fun i ↦ by
    have _ := hπ_prob i; let pMixI : Q → G → ℝ≥0∞ := fun m h ↦ ∫⁻ g, pCond m (g⁻¹ * h) ∂π i
    let qMixI : Q → G → ℝ≥0∞ := fun m h ↦ ∫⁻ g, qCond m (g⁻¹ * h) ∂π i
    have hpMixI_meas : Measurable fun p : Q × G ↦ pMixI p.1 p.2 :=
      (meas_shift hpCond_meas).lintegral_prod_right'
    have hqMixI_meas : Measurable fun p : Q × G ↦ qMixI p.1 p.2 :=
      (meas_shift hqCond_meas).lintegral_prod_right'
    have hmix_one : ∀ {r : Q → G → ℝ≥0∞} (_ : Measurable fun p : Q × G ↦ r p.1 p.2)
        (_ : ∀ m, ∫⁻ h, r m h ∂lam = 1) (m : Q), ∫⁻ h, (∫⁻ g, r m (g⁻¹ * h) ∂π i) ∂lam = 1 :=
      fun {r} hr hr1 m ↦ by
        have hunc : Measurable (Function.uncurry fun h g : G ↦ r m (g⁻¹ * h)) :=
          hr.comp (measurable_const.prodMk (measurable_snd.inv.mul measurable_fst))
        rw [lintegral_lintegral_swap hunc.aemeasurable,
          lintegral_congr fun g ↦ lintegral_mul_left_eq_self (μ := lam) (r m) g⁻¹]; simp [hr1 m]
    obtain ⟨ηP, _, hηP_cp, _⟩ := exists_markov_densityKernel lam hpMixI_meas (hmix_one hpCond_meas
      hpCond_one); obtain ⟨ηQ, _, hηQ_cp, _⟩ := exists_markov_densityKernel lam hqMixI_meas
        (hmix_one hqCond_meas hqCond_one)
    have hQmix_cp := (mixtureMeasure_shiftKernel_eq_withDensity_fst lam hqCond_meas hQ₁_comp
      (π i)).trans (hηQ_cp Q₁.fst inferInstance).symm
    have hPmix_cp := (mixtureMeasure_shiftKernel_eq_withDensity_fst lam hpCond_meas hP₁_comp
      (π i)).trans (hηP_cp P₁.fst inferInstance).symm
    let Qmix : Measure (Q × G) := Q₁.fst ⊗ₘ ηQ; let QPmix : Measure (Q × G) := Q₁.fst ⊗ₘ ηP
    have hQmix_wd := hηQ_cp Q₁.fst inferInstance; have hQPmix_wd := hηP_cp Q₁.fst inferInstance
    have hQmix_ac_prod : Qmix ≪ Q₁.fst.prod lam := by
      rw [show Qmix = _ from hQmix_wd]; exact withDensity_absolutelyContinuous (Q₁.fst.prod lam) _
    have hshift_bad : ∀ᵐ p ∂(Q₁.fst.prod lam),
        ∀ᵐ g ∂π i, qCond p.1 (g⁻¹ * p.2) ≠ 0 → 0 < pCond p.1 (g⁻¹ * p.2) :=
      (Measure.ae_ae_comm hmS).mpr (.of_forall fun g ↦ (((MeasurePreserving.id Q₁.fst).prod
        (measurePreserving_mul_left lam g⁻¹)).quasiMeasurePreserving.ae hsupp_ae).mono fun _ h ↦ h)
    have hQ_ac_QP : Qmix ≪ QPmix := Measure.AbsolutelyContinuous.mk fun A hA hPA ↦ by
      rw [show QPmix = _ from hQPmix_wd, withDensity_apply _ hA,
        lintegral_eq_zero_iff hpMixI_meas] at hPA
      rw [show Qmix = _ from hQmix_wd, withDensity_apply _ hA, lintegral_eq_zero_iff hqMixI_meas]
      filter_upwards [hPA, ae_restrict_of_ae hshift_bad] with p hp hdom
      exact (lintegral_eq_zero_iff (meas_shift_g hqCond_meas p)).mpr (hdom.mp
        (((lintegral_eq_zero_iff (meas_shift_g hpCond_meas p)).mp hp).mono fun _ hg0 hgd ↦ by
          by_contra hqne; exact (hgd hqne).ne' hg0))
    have hbayes : ∀ {f : Q × G → ℝ≥0∞}, Measurable f → ∫⁻ p, (qMixI p.1 p.2)⁻¹ * ∫⁻ g, qCond p.1
        (g⁻¹ * p.2) * f (p.1, g⁻¹ * p.2) ∂π i ∂Qmix = ∫⁻ p, f p ∂Q₁ := fun hf ↦
      lintegral_posterior_eq lam hqCond_meas hqMixI_meas hQ₁_comp hQmix_wd (fun _ ↦ rfl) hf
    let A_post : Q × G → ℝ := fun p ↦ ((qMixI p.1 p.2)⁻¹ * ∫⁻ g, qCond p.1 (g⁻¹ * p.2) *
      ENNReal.ofReal |Lcond p.1 (g⁻¹ * p.2)| ∂π i).toReal
    have hApost_meas : Measurable A_post := (hqMixI_meas.inv.mul (meas_shift (hqCond_meas.mul
      (continuous_abs.measurable.comp hLcond_meas).ennreal_ofReal)
        ).lintegral_prod_right').ennreal_toReal; have hApost_nn : ∀ p, 0 ≤ A_post p := fun _ ↦
          ENNReal.toReal_nonneg
    let postMom : Q × G → ℝ≥0∞ := fun p ↦
      (qMixI p.1 p.2)⁻¹ * ∫⁻ g, qCond p.1 (g⁻¹ * p.2) * fLp (p.1, g⁻¹ * p.2) ∂π i
    have hpost_m : Measurable postMom :=
      hqMixI_meas.inv.mul (meas_shift (hqCond_meas.mul hm_Lp)).lintegral_prod_right'
    have hpost_mom_lt : ∀ᵐ p ∂Qmix, postMom p < ⊤ := ae_lt_top hpost_m <| by
      rw [hbayes hm_Lp, ← ofReal_integral_eq_lintegral_ofReal hLcond_mom
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]; exact ENNReal.ofReal_ne_top
    let R : Q × G → ℝ := fun p ↦ Real.log ((qMixI p.1 p.2).toReal / (pMixI p.1 p.2).toReal)
    have hR_eq_llr := llr_eq_log_div_of_withDensity hqMixI_meas hpMixI_meas hQmix_wd hQPmix_wd
      hQ_ac_QP; have hR_le_Apost_and_jensen : ∀ᵐ p ∂Qmix,
        R p ≤ A_post p ∧ ENNReal.ofReal (A_post p ^ pExp) ≤ postMom p := by
      filter_upwards [(ae_pos_lt_top_of_withDensity hqMixI_meas hQmix_wd).1,
        hQmix_ac_prod.ae_le (ae_pos_lt_top_of_withDensity hqMixI_meas hQmix_wd).2,
        hQ_ac_QP.ae_le (ae_pos_lt_top_of_withDensity hpMixI_meas hQPmix_wd).1,
        hQmix_ac_prod.ae_le (ae_pos_lt_top_of_withDensity hpMixI_meas hQPmix_wd).2,
        hQmix_ac_prod.ae_le hshift_bad, hpost_mom_lt] with p hq_pos hq_top hp_pos hp_top hdom hmom_p
      have hqg_m := meas_shift_g hqCond_meas p
      set post := bayesPosterior (π i) (fun g ↦ qCond p.1 (g⁻¹ * p.2))
      have _ : IsProbabilityMeasure post := isProbabilityMeasure_bayesPosterior hq_pos.ne' hq_top.ne
      have hp_pos_post : ∀ᵐ g ∂post, 0 < pCond p.1 (g⁻¹ * p.2) := (ae_pos_bayesPosterior hqg_m).mp
        (Filter.Eventually.mono ((bayesPosterior_absolutelyContinuous (π i) _).ae_le hdom)
          fun _ hgd h ↦ hgd h.ne')
      have hLg_m := meas_shift_g hLcond_meas p
      obtain ⟨hLg_rpow_int, hLg_int⟩ := integrable_of_lintegral_rpow_lt_top (μ := post) hLg_m
        hp1_le (by rw [lintegral_bayesPosterior (π i) hqg_m (meas_shift_g hm_Lp p)]; exact hmom_p)
      have habs_m : Measurable fun g : G ↦ ENNReal.ofReal |Lcond p.1 (g⁻¹ * p.2)| :=
        (continuous_abs.measurable.comp hLg_m).ennreal_ofReal
      have hApost_eq : A_post p = ∫ g, |Lcond p.1 (g⁻¹ * p.2)| ∂post := by
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
          (continuous_abs.measurable.comp hLg_m).aestronglyMeasurable,
          lintegral_bayesPosterior (π i) hqg_m habs_m]
      have hsec := second_term_bound (π i) hqg_m (meas_shift_g hpCond_meas p) hq_pos hq_top.ne
        hp_pos hp_top.ne hp_pos_post hLg_int
      have hjens := (convexOn_rpow hp1_le).map_integral_le (Continuous.continuousOn
        (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le)) isClosed_Ici
        (.of_forall fun _ ↦ abs_nonneg _) hLg_int.abs hLg_rpow_int
      refine ⟨hApost_eq ▸ hsec.trans (integral_mono hLg_int hLg_int.abs fun _ ↦ le_abs_self _), ?_⟩
      rw [hApost_eq]; exact (ENNReal.ofReal_le_ofReal hjens).trans_eq
        ((ofReal_integral_eq_lintegral_ofReal hLg_rpow_int (.of_forall fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) _)).trans
          (lintegral_bayesPosterior (π i) hqg_m (meas_shift_g hm_Lp p)))
    have hApost_rpow_lint : ∫⁻ p, ENNReal.ofReal (|A_post p| ^ pExp) ∂Qmix ≤ ENNReal.ofReal M_p :=
      by simp_rw [abs_of_nonneg (hApost_nn _)]; exact (lintegral_mono_ae
          (hR_le_Apost_and_jensen.mono fun _ h ↦ h.2)).trans_eq ((hbayes hm_Lp).trans
            (ofReal_integral_eq_lintegral_ofReal hLcond_mom (.of_forall fun _ ↦
              Real.rpow_nonneg (abs_nonneg _) _)).symm)
    obtain ⟨hApost_abs_int, hApost_int⟩ := integrable_of_lintegral_rpow_lt_top hApost_meas hp1_le
      (hApost_rpow_lint.trans_lt ENNReal.ofReal_lt_top)
    have hApost_rpow_le_Mp : ∫ p, A_post p ^ pExp ∂Qmix ≤ M_p := by
      rw [← ENNReal.ofReal_le_ofReal_iff hMp_nn, ofReal_integral_eq_lintegral_ofReal
        (hApost_abs_int.congr (.of_forall fun p ↦ by simp [abs_of_nonneg (hApost_nn p)]))
        (.of_forall fun p ↦ Real.rpow_nonneg (hApost_nn p) _)]
      simpa [abs_of_nonneg (hApost_nn _)] using hApost_rpow_lint
    have hllr_QP_int : Integrable (llr Qmix QPmix) Qmix := by
      have hpos : Integrable (fun p ↦ max (llr Qmix QPmix p) 0) Qmix := hApost_int.mono'
        ((measurable_llr _ _).max measurable_const).aestronglyMeasurable
        ((Filter.Eventually.and hR_eq_llr hR_le_Apost_and_jensen).mono fun p ⟨heq, hp⟩ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), ← heq]
          exact max_le hp.1 (hApost_nn p))
      exact (hpos.sub (integrable_negPart_llr hQ_ac_QP)).congr (.of_forall fun p ↦ by
        rcases le_total (llr Qmix QPmix p) 0 with h | h <;> simp [h])
    have hR_int : Integrable R Qmix := hllr_QP_int.congr hR_eq_llr.symm
    rw [hQmix_cp, hPmix_cp, klDiv_compProd_eq_add]; refine ⟨add_le_add le_rfl ?_, le_self_add⟩
    rw [klDiv_of_ac_of_integrable hQ_ac_QP hllr_QP_int]; simp only [probReal_univ,
      add_sub_cancel_right]; rw [integral_congr_ae hR_eq_llr.symm, ← integral_add_compl (hS_meas i)
        hR_int]; refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
    · rw [← integral_indicator (hS_meas i), show ∫ m, gA i m ∂Q₁.fst = ∫ p, gA i p.1 ∂Qmix by
        rw [← Measure.fst_compProd Q₁.fst ηQ, Measure.fst,
          integral_map measurable_fst.aemeasurable (hgA_meas i).aestronglyMeasurable]]
      refine integral_mono (hR_int.indicator (hS_meas i)) ((integrable_const (Real.log 2)).mono'
        ((hgA_meas i).comp measurable_fst).aestronglyMeasurable (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgA_bounds i p.1).1]; exact (hgA_bounds i p.1).2))
        fun p ↦ ?_; let _ : Decidable (p ∈ S i) := Classical.propDecidable _; by_cases hpS : p ∈ S i
      · rw [indicator_of_mem hpS,
          show gA i p.1 = -Real.log (∫⁻ h in L i, pCond p.1 h ∂lam).toReal by simp [gA, hpS.1]]
        have hC_pos_r := ENNReal.toReal_pos
          (ENNReal.inv_ne_zero.mpr (hCneTop i)) (ENNReal.inv_ne_top.mpr (hCpos i).ne')
        rw [show R p = Real.log ((∫⁻ g in (J i * K i) * L i, qCond p.1 (g⁻¹ * p.2) ∂lam.inv).toReal
            / (∫⁻ g in (J i * K i) * L i, pCond p.1 (g⁻¹ * p.2) ∂lam.inv).toReal) by
          dsimp only [R, qMixI, pMixI, π]; rw [lintegral_normalizedRestriction,
            lintegral_normalizedRestriction, ENNReal.toReal_mul, ENNReal.toReal_mul,
            mul_div_mul_left _ _ hC_pos_r.ne']]
        exact first_term_bound lam (hqCond_one p.1) (hpCond_one p.1) ((hJc i).mul (hKc i))
          (hKcL i) (hLsymm i) hpS.2 (lt_of_lt_of_le (by norm_num) hpS.1)
      · rw [indicator_of_notMem hpS]; exact (hgA_bounds i p.1).1
    · let _ : DecidablePred (· ∈ (S i)ᶜ) := Classical.decPred _
      have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
        (.of_forall fun p ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) p) (.of_forall hApost_nn)
        ((memLp_const 1).indicator (hS_meas i).compl.nullMeasurableSet)
        (memLp_of_integrable_abs_rpow hp0 hApost_meas.aestronglyMeasurable hApost_abs_int)
      rw [show (fun p : Q × G ↦ ((S i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p) ^ qExp) = (S i)ᶜ.indicator 1
          from funext fun p ↦ by
            by_cases hp : p ∈ (S i)ᶜ <;> simp [hp, Real.zero_rpow hpq.symm.pos.ne'],
        integral_indicator_one (hS_meas i).compl] at hhold
      have hmono : ∫ p in (S i)ᶜ, R p ∂Qmix ≤
          ∫ p, (S i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) p * A_post p ∂Qmix := by
        rw [← integral_indicator (hS_meas i).compl]; exact integral_mono_ae (hR_int.indicator
          (hS_meas i).compl) ((hApost_int.indicator (hS_meas i).compl).congr (.of_forall fun p ↦ by
            by_cases hp : p ∈ (S i)ᶜ <;> simp [hp])) (hR_le_Apost_and_jensen.mono fun p hp ↦ by
              by_cases hpc : p ∈ (S i)ᶜ <;> simp [hpc, hp.1])
      refine (hmono.trans hhold).trans ?_; gcongr
  refine ⟨hπ_prob, ?_⟩; have hr := (Real.continuous_rpow_const
    (one_div_pos.mpr hpq.symm.pos).le).tendsto 0 |>.comp hSc_tendsto
  rw [Real.zero_rpow (one_div_pos.mpr hpq.symm.pos).ne'] at hr
  have hRHS_lim : Tendsto (fun i ↦ klDiv Q₁.fst P₁.fst + ENNReal.ofReal ((∫ m, gA i m ∂Q₁.fst) +
      ((mixtureMeasure (shiftKernel Q₁) (π i)).real (S i)ᶜ) ^ (1 / qExp) * M_p ^ (1 / pExp)))
      atTop (𝓝 (klDiv Q₁.fst P₁.fst)) := by
    simpa [ENNReal.ofReal_zero] using tendsto_const_nhds.add ((ENNReal.continuous_ofReal.tendsto
      0).comp (by simpa using hgA_tendsto.add (by simpa using hr.mul_const (M_p ^ (1 / pExp)))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS_lim
    (fun i ↦ (hcond_bound i).2) (fun i ↦ (hcond_bound i).1)
end ProductSpaceConvergence
section MainTheorems
private lemma map_groupInvariantKernel_maxInv {G X ℳ : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ProperSMul G X] [MeasurableSpace ℳ] {κ : Kernel G X} (hκ : IsGroupInvariantKernel κ)
    {m : X → ℳ} (hm_meas : Measurable m) (hm_max : IsMaximalInvariant G m) (g : G) :
    (κ g).map m = (κ 1).map m := by
  rw [show κ g = (κ 1).map (g • ·) by simpa using (hκ g 1).symm,
    Measure.map_map hm_meas (continuous_const_smul g).measurable]; congr 1; funext x; exact hm_max.1
      g x
private lemma isFiniteMeasureOnCompacts_inv_haar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (lam : Measure G)
    [IsFiniteMeasureOnCompacts lam] : IsFiniteMeasureOnCompacts lam.inv := ⟨fun K hK ↦ by
  rw [Measure.inv_def, Measure.map_apply measurable_inv hK.isClosed.measurableSet]
  exact hK.inv.measure_lt_top⟩
variable {G X ℳ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [LocallyCompactSpace G] [PolishSpace G] [BorelSpace G] [TopologicalSpace X]
  [LocallyCompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
  [ProperSMul G X] [MeasurableSpace ℳ] [StandardBorelSpace ℳ] (hfree : IsFreeAction G X) {m : X → ℳ}
  (hm_meas : Measurable m) (hm_max : IsMaximalInvariant G m) {κ₀ κ₁ : Kernel G X}
  [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] (hκ₀ : IsGroupInvariantKernel κ₀)
  (hκ₁ : IsGroupInvariantKernel κ₁) {μ : Measure X} [SigmaFinite μ] {χ : G →* ℝ≥0}
  (hχ : Measurable χ) (hμ : IsRelativelyLeftInvariantMeasure G μ χ) (hdom₀ : κ₀ 1 ≪ μ)
  (hdom₁ : κ₁ 1 ≪ μ) (hQP : κ₁ 1 ≪ κ₀ 1) {ε : ℝ} (hε : 0 < ε)
  (hmomX : Integrable (fun x ↦ |llr (κ₁ 1) (κ₀ 1) x| ^ (1 + ε)) (κ₁ 1))
  (hmomM : Integrable (fun y ↦ |llr ((κ₁ 1).map m) ((κ₀ 1).map m) y| ^ (1 + ε)) ((κ₁ 1).map m))
include hfree hm_meas hm_max hκ₀ hκ₁ hχ hμ hdom₀ hdom₁ hQP hε hmomX hmomM in
private theorem main_theorem_of_prior_sequences (lam : Measure G) [lam.IsHaarMeasure]
    {J K L : ℕ → Set G} (hJc : ∀ i, IsCompact (J i)) (hJpos : ∀ i, 0 < lam.inv (J i))
    (hKmono : Monotone K) (hKc : ∀ i, IsCompact (K i)) (h1K : ∀ i, (1 : G) ∈ K i)
    (hKcov : ⋃ i, K i = univ) (hLmono : Monotone L) (hLc : ∀ i, IsCompact (L i))
    (hLsymm : ∀ i, (L i)⁻¹ = L i) (h1L : ∀ i, (1 : G) ∈ L i) (hLcov : ⋃ i, L i = univ)
    (hratio : Tendsto (fun i ↦ (lam.inv (J i)).toReal / (lam.inv (J i * K i * L i)).toReal)
      atTop (𝓝 1)) :
    let π : ℕ → Measure G := fun i ↦ normalizedRestriction lam.inv (J i * K i * L i)
    ((⨅ (π₀ : Measure G) (_ : IsProbabilityMeasure π₀) (π₁ : Measure G)
      (_ : IsProbabilityMeasure π₁), klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) =
        klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)) ∧ (∀ i, IsProbabilityMeasure (π i)) ∧
      Tendsto (fun i ↦ klDiv (mixtureMeasure κ₁ (π i)) (mixtureMeasure κ₀ (π i)))
        atTop (𝓝 (klDiv ((κ₁ 1).map m) ((κ₀ 1).map m))) := by
  let Q := MulAction.orbitRel.Quotient G X; let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩; have _ : PolishSpace Q := orbitQuotientPolishSpace (G := G)
  have _ : StandardBorelSpace Q := orbitQuotientStandardBorelSpace (G := G) (X := X)
  let e₀ : X ≃ᵐ G × Q := bondarEquiv hfree; let e : X ≃ᵐ Q × G := e₀.trans MeasurableEquiv.prodComm
  have he₀_smul : ∀ (g : G) (x : X), e₀ (g • x) = (g * (e₀ x).1, (e₀ x).2) := bondarEquiv_smul hfree
  have he₀_snd : ∀ x : X, (e₀ x).2 = Quotient.mk (MulAction.orbitRel G X) x := bondarEquiv_snd hfree
  have he_smul : ∀ (g : G) (x : X), e (g • x) = ((e x).1, g * (e x).2) := fun g x ↦ by
    change Prod.swap (e₀ (g • x)) = ((Prod.swap (e₀ x)).1, g * (Prod.swap (e₀ x)).2)
    rw [he₀_smul g x]; rfl
  let φ : Q → ℳ := fun q ↦ m (e₀.symm (1, q)); have hφ_meas : Measurable φ :=
    hm_meas.comp (e₀.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hsec : ∀ q : Q, Quotient.mk (MulAction.orbitRel G X) (e₀.symm (1, q)) = q := fun q ↦ by
    have h1 := he₀_snd (e₀.symm (1, q)); rw [e₀.apply_symm_apply] at h1; exact h1.symm
  have hφ_comp : ∀ x : X, φ (e x).1 = m x := fun x ↦ by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (a := e₀.symm (1, (e x).1))
      (b := x) (by rw [hsec]; change (e₀ x).2 = _; exact he₀_snd x))
    simpa only [φ] using ((hm_max.1 g x).symm.trans (congrArg m hg)).symm
  have hφ_emb : MeasurableEmbedding φ := hφ_meas.measurableEmbedding fun q₁ q₂ h ↦ by
    obtain ⟨g, hg⟩ := hm_max.2 _ _ h; have hmk := congrArg (Quotient.mk (MulAction.orbitRel G X)) hg
    rw [show Quotient.mk (MulAction.orbitRel G X) (g • e₀.symm (1, q₁)) = Quotient.mk
      (MulAction.orbitRel G X) (e₀.symm (1, q₁)) from Quotient.sound (MulAction.orbitRel_apply.mpr
        ⟨g, rfl⟩), hsec, hsec] at hmk; exact hmk
  let νX : Measure X := bourbakiLeftInvariantMeasure e₀ μ χ; have _ :=
    smulInvariantMeasure_bourbakiLeftInvariantMeasure e₀ he₀_smul μ hχ hμ
  let νGQ : Measure (G × Q) := νX.map e₀; have _ : SigmaFinite νGQ := e₀.sigmaFinite_map
  have _ : SMulInvariantMeasure G (G × Q) νGQ := ⟨fun g s hs ↦ by
    rw [Measure.map_apply e₀.measurable (hs.preimage (measurable_const_smul g)),
      Measure.map_apply e₀.measurable hs, show e₀ ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (e₀ ⁻¹' s) by
        ext x; simp only [mem_preimage, prodLeft_smul_def, ← he₀_smul g x]]
    exact SMulInvariantMeasure.measure_preimage_smul g (e₀.measurable hs)⟩
  obtain ⟨β, _, hνGQ_eq⟩ := exists_prod_factorization_of_smulInvariantMeasure lam νGQ
  have hνX_map_e : νX.map e = β.prod lam := by
    change (νX.map (MeasurableEquiv.prodComm ∘ e₀)) = β.prod lam; rw [← Measure.map_map
      MeasurableEquiv.prodComm.measurable e₀.measurable, show νX.map e₀ = νGQ from rfl, hνGQ_eq]
    exact Measure.prod_swap
  set P₁ : Measure (Q × G) := (κ₀ 1).map e; set Q₁ : Measure (Q × G) := (κ₁ 1).map e
  have hμ_ac_νX : μ ≪ νX := (bourbakiLeftInvariantMeasure_equiv e₀ μ hχ).2; have hQP₁ : Q₁ ≪ P₁ :=
    hQP.map e.measurable; have hfst_map : ∀ R : Measure X, (R.map e).fst.map φ = R.map m :=
    fun R ↦ by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable,
        Measure.map_map hφ_meas (measurable_fst.comp e.measurable)]; congr 1; funext x
      exact hφ_comp x
  have hkl_M : klDiv Q₁.fst P₁.fst = klDiv ((κ₁ 1).map m) ((κ₀ 1).map m) := by
    rw [← hfst_map (κ₁ 1), ← hfst_map (κ₀ 1)]; exact (klDiv_map_eq_of_rnDeriv_ae_eq
      (hQP₁.map measurable_fst) hφ_emb.measurable (hφ_emb.rnDeriv_map Q₁.fst P₁.fst).symm).symm
  have hmom_Q₁ : Integrable (fun p ↦ |llr Q₁ P₁ p| ^ (1 + ε)) Q₁ := by
    have hpull := integrable_abs_llr_rpow_of_measurableEmbedding e.symm.measurableEmbedding hQP₁
      (p := 1 + ε); simp only [Q₁, P₁, Measure.map_map e.symm.measurable e.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id] at hpull; exact hpull hmomX
  have hmom_QM : Integrable (fun q ↦ |llr Q₁.fst P₁.fst q| ^ (1 + ε)) Q₁.fst := by
    have hpull := integrable_abs_llr_rpow_of_measurableEmbedding hφ_emb (hQP₁.map measurable_fst)
      (p := 1 + ε); change Integrable (fun y ↦ |llr (Q₁.fst.map φ) (P₁.fst.map φ) y| ^ (1 + ε))
      (Q₁.fst.map φ) → _ at hpull; rw [hfst_map (κ₁ 1), hfst_map (κ₀ 1)] at hpull; exact hpull hmomM
  obtain ⟨hπ_prob, htend⟩ := klDiv_mixture_prod_tendsto lam β P₁ Q₁
    (hνX_map_e ▸ (hdom₀.trans hμ_ac_νX).map e.measurable)
    (hνX_map_e ▸ (hdom₁.trans hμ_ac_νX).map e.measurable) hQP₁ hε hmom_Q₁ hmom_QM hJc hJpos hKmono
    hKc h1K hKcov hLmono hLc hLsymm h1L hLcov hratio
  have hmap_mix : ∀ {κ : Kernel G X} [IsMarkovKernel κ] (_ : IsGroupInvariantKernel κ)
      (ν : Measure G), (mixtureMeasure κ ν).map e = mixtureMeasure (shiftKernel ((κ 1).map e)) ν :=
    fun {κ} _ hκ ν ↦ Measure.ext fun S hS ↦ by
      rw [mixtureMeasure_map _ _ e.measurable, mixtureMeasure_apply _ _ hS,
        mixtureMeasure_apply _ _ hS]; refine lintegral_congr fun g ↦ ?_
      rw [Kernel.map_apply _ e.measurable, show shiftKernel ((κ 1).map e) g S =
          ((κ 1).map e).map (fun p ↦ (p.1, g * p.2)) S from rfl,
        show κ g = (κ 1).map (g • ·) by simpa using (hκ g 1).symm,
        Measure.map_map e.measurable (continuous_const_smul g).measurable,
        Measure.map_map (meas_prod_mul_left g) e.measurable]; congr 2; funext x; exact he_smul g x
  have htendX : Tendsto (fun i ↦ klDiv (mixtureMeasure κ₁ (normalizedRestriction lam.inv
      (J i * K i * L i))) (mixtureMeasure κ₀ (normalizedRestriction lam.inv (J i * K i * L i))))
      atTop (𝓝 (klDiv ((κ₁ 1).map m) ((κ₀ 1).map m))) := by
    rw [← hkl_M]; refine htend.congr fun i ↦ ?_; have _ := hπ_prob i
    rw [← klDiv_map_measurableEquiv _ _ e, hmap_mix hκ₁, hmap_mix hκ₀]
  have hmap_inv : ∀ {κ : Kernel G X} [IsMarkovKernel κ] (_ : IsGroupInvariantKernel κ)
      (ν : Measure G) [IsProbabilityMeasure ν], (mixtureMeasure κ ν).map m = (κ 1).map m :=
    fun {κ} _ hκ ν _ ↦ Measure.ext fun s hs ↦ by
      rw [mixtureMeasure_map _ _ hm_meas, mixtureMeasure_apply _ _ hs]
      have hc : ∀ g, (κ.map m) g s = (κ 1).map m s := fun g ↦ by
        rw [Kernel.map_apply _ hm_meas, map_groupInvariantKernel_maxInv hκ hm_meas hm_max g]
      simp [hc]
  refine ⟨le_antisymm (ge_of_tendsto htendX (.of_forall fun i ↦ iInf₂_le_of_le _ (hπ_prob i)
    (iInf₂_le _ (hπ_prob i)))) (le_iInf₂ fun π₀ _ ↦ le_iInf₂ fun π₁ _ ↦ by
      rw [← hmap_inv hκ₁ π₁, ← hmap_inv hκ₀ π₀]; exact klDiv_map_le _ _ hm_meas), hπ_prob, htendX⟩
include hfree hm_meas hm_max hκ₀ hκ₁ hχ hμ hdom₀ hdom₁ hQP hε hmomX hmomM in
/-- **Main technical theorem (`theo:main_theorem`, Bondar Condition $A_1$ form)**: under
`HasBondarAmenabilitySeq G lam.inv`, the infimum mixture KL over priors on `G` equals
`klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)` via `normalizedRestriction lam.inv (J i * K i * L i)`. -/
theorem main_theorem_kl_inf_eq_of_bondarAmenable (lam : Measure G) [lam.IsHaarMeasure]
    (hB : HasBondarAmenabilitySeq G lam.inv) :
    ((⨅ (π₀ : Measure G) (_ : IsProbabilityMeasure π₀) (π₁ : Measure G)
      (_ : IsProbabilityMeasure π₁), klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) =
        klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)) ∧ ∃ J K L : ℕ → Set G,
      (∀ i, IsProbabilityMeasure (normalizedRestriction lam.inv (J i * K i * L i))) ∧
      Tendsto (fun i ↦ klDiv (mixtureMeasure κ₁ (normalizedRestriction lam.inv (J i * K i * L i)))
        (mixtureMeasure κ₀ (normalizedRestriction lam.inv (J i * K i * L i))))
        atTop (𝓝 (klDiv ((κ₁ 1).map m) ((κ₀ 1).map m))) := by
  have _ := isFiniteMeasureOnCompacts_inv_haar lam
  obtain ⟨J, K, L, _, hJc, _, _, _, hJpos, hKmono, hKc, _, hKnhds, hKcov, hLmono, hLc, hLsymm,
    hLnhds, hLcov, hratio⟩ := exists_prior_sequences_of_bondarAmenable hB
  obtain ⟨hinf, hprob, htend⟩ := main_theorem_of_prior_sequences hfree hm_meas hm_max hκ₀ hκ₁ hχ hμ
    hdom₀ hdom₁ hQP hε hmomX hmomM lam hJc hJpos hKmono hKc (fun i ↦ mem_of_mem_nhds (hKnhds i))
    hKcov hLmono hLc hLsymm (fun i ↦ mem_of_mem_nhds (hLnhds i)) hLcov hratio
  exact ⟨hinf, J, K, L, hprob, htend⟩
include hfree hm_meas hm_max hκ₀ hκ₁ hχ hμ hdom₀ hdom₁ hQP hε hmomX hmomM in
/-- **Main technical theorem (`theo:main_theorem`)**: for locally compact Polish `Amenable G`, the
infimum mixture KL divergence over probability priors on `G` equals
`klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)` via `normalizedRestriction lam.inv (J i * K i * L i)`. -/
theorem main_theorem_kl_inf_eq [Amenable G] :
    let lam : Measure G := Measure.haar
    ((⨅ (π₀ : Measure G) (_ : IsProbabilityMeasure π₀) (π₁ : Measure G)
      (_ : IsProbabilityMeasure π₁), klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) =
        klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)) ∧ ∃ J K L : ℕ → Set G,
      (∀ i, IsProbabilityMeasure (normalizedRestriction lam.inv (J i * K i * L i))) ∧
      Tendsto (fun i ↦ klDiv (mixtureMeasure κ₁ (normalizedRestriction lam.inv (J i * K i * L i)))
        (mixtureMeasure κ₀ (normalizedRestriction lam.inv (J i * K i * L i))))
        atTop (𝓝 (klDiv ((κ₁ 1).map m) ((κ₀ 1).map m))) := by
  let lam : Measure G := Measure.haar; have _ := isMulRightInvariant_inv_haar lam
  have _ : lam.inv.IsOpenPosMeasure := ⟨fun U hUo hUne ↦ by
    rw [Measure.inv_def, Measure.map_apply measurable_inv hUo.measurableSet]; exact (hUo.preimage
      continuous_inv).measure_ne_zero lam (by obtain ⟨x, hx⟩ := hUne; exact ⟨x⁻¹, by simpa using
        hx⟩)⟩; have _ := isFiniteMeasureOnCompacts_inv_haar lam
  obtain ⟨J, K, L, hJc, hJpos, hKmono, hKc, _, hKnhds, hKcov, hLmono, hLc, hLsymm, hLnhds, hLcov,
    hratio⟩ := exists_prior_sequences_of_amenable lam.inv; obtain ⟨hinf, hprob, htend⟩ :=
      main_theorem_of_prior_sequences hfree hm_meas hm_max hκ₀ hκ₁ hχ hμ hdom₀ hdom₁ hQP hε hmomX
        hmomM lam hJc hJpos hKmono hKc (fun i ↦ mem_of_mem_nhds (hKnhds i)) hKcov hLmono hLc hLsymm
        (fun i ↦ mem_of_mem_nhds (hLnhds i)) hLcov hratio
  exact ⟨hinf, J, K, L, hprob, htend⟩
include hfree hm_meas hm_max hκ₀ hκ₁ hχ hμ hdom₀ hdom₁ hQP hε hmomX hmomM in
/-- **Main corollary (`cor:main_corollary`)**: `T*(x) = (((κ₁ 1).map m).rnDeriv ((κ₀ 1).map m)
(m x)).toReal` is GROW (`IsGrowEStatistic κ₀ κ₁ T*`) with objective
`(klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)).toReal` and achieves the KL–GROW minimax duality identity. -/
theorem main_corollary_grow [Amenable G] :
    let Tstar : X → ℝ := fun x ↦ (((κ₁ 1).map m).rnDeriv ((κ₀ 1).map m) (m x)).toReal
    IsGrowEStatistic κ₀ κ₁ Tstar ∧
      growObjective κ₁ Tstar = (klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)).toReal ∧
      (⨆ (T : X → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀ T)
          (_ : ∀ g, HasLogGrowth (κ₁ g) T), ⨅ g, ((∫ x, Real.log (T x) ∂(κ₁ g) : ℝ) : EReal)) =
        ((klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)).toReal : EReal) :=
  ghk_theo1_simple_marginal κ₀ κ₁ m hm_meas ((κ₀ 1).map m) ((κ₁ 1).map m)
    (map_groupInvariantKernel_maxInv hκ₀ hm_meas hm_max) (map_groupInvariantKernel_maxInv hκ₁
      hm_meas hm_max) (klDiv_ne_top_of_integrable_abs_llr_rpow (hQP.map hm_meas) hε hmomM).2.1
    (main_theorem_kl_inf_eq hfree hm_meas hm_max hκ₀ hκ₁ hχ hμ hdom₀ hdom₁ hQP hε hmomX hmomM).1
include hfree hm_meas hm_max hκ₀ hκ₁ hχ hμ hdom₀ hdom₁ hQP hε hmomX hmomM in
/-- **Relative GROW optimality (`prop:relgrow_is_grow`, `cor:also_regrow`)**: `klDiv (κ₁ g) (κ₀ g)
= klDiv (κ₁ 1) (κ₀ 1) ≠ ⊤` for all `g : G`, and `T*` is both GROW and `IsRelGrowEStatistic`. -/
theorem also_regrow_of_moment [Amenable G] :
    let Tstar : X → ℝ := fun x ↦ (((κ₁ 1).map m).rnDeriv ((κ₀ 1).map m) (m x)).toReal
    (∀ g : G, klDiv (κ₁ g) (κ₀ g) = klDiv (κ₁ 1) (κ₀ 1) ∧ klDiv (κ₁ g) (κ₀ g) ≠ ⊤ ∧
        (klDiv (κ₁ g) (κ₀ g)).toReal ≤
          (∫ x, |llr (κ₁ 1) (κ₀ 1) x| ^ (1 + ε) ∂(κ₁ 1)) ^ (1 / (1 + ε))) ∧
      IsGrowEStatistic κ₀ κ₁ Tstar ∧ IsRelGrowEStatistic κ₀ κ₁ Tstar ∧
      growObjective κ₁ Tstar = (klDiv ((κ₁ 1).map m) ((κ₀ 1).map m)).toReal := by
  obtain ⟨hgrow, hobj, _⟩ := main_corollary_grow hfree hm_meas hm_max hκ₀ hκ₁ hχ hμ hdom₀ hdom₁
    hQP hε hmomX hmomM; obtain ⟨_, hfin1, hhold1⟩ := klDiv_ne_top_of_integrable_abs_llr_rpow hQP hε
      hmomX; have hkl_eq : ∀ g : G, klDiv (κ₁ g) (κ₀ g) = klDiv (κ₁ 1) (κ₀ 1) := fun g ↦ by
    rw [show κ₀ g = (κ₀ 1).map (MeasurableEquiv.smul g) by simpa using (hκ₀ g 1).symm,
      show κ₁ g = (κ₁ 1).map (MeasurableEquiv.smul g) by simpa using (hκ₁ g 1).symm,
      klDiv_map_measurableEquiv]
  exact ⟨fun g ↦ ⟨hkl_eq g, hkl_eq g ▸ hfin1, hkl_eq g ▸ hhold1⟩, hgrow,
    (isRelGrowEStatistic_iff_isGrowEStatistic hκ₀ hκ₁ _).mpr hgrow, hobj⟩
end MainTheorems
end Papers.arxiv_2208_07610
