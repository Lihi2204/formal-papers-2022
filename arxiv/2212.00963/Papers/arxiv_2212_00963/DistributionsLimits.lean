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

public import Papers.arxiv_2212_00963.Distributions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.MeasureTheory.Measure.FiniteMeasure.WithDensity
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Limit Laws for Generalized Beta Prime, Kummer, and GIG Distributions

This file establishes `L¹` density convergence and weak convergence (in `FiniteMeasure ℝ` and
`ProbabilityMeasure ℝ`) for all scaling and singular boundary limits linking `\mathrm{Be}'`,
`\mathrm{K}`, `\mathrm{GIG}`, and `\mathrm{Ga}` via dominated convergence and Scheffé's lemma
(`MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral`), under standard Lean axioms.

## Source correspondence

* Sasada & Uozumi (`arXiv:2212.00963`, `Yang-Baxter_submit_ver2.tex`): large-`q` limit
  (`subsec:notation`), scaling limits (`lem:scale2`), and singular parameter limits (`cor:ip`).
-/

public section

namespace Papers.arxiv_2212_00963

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Elementary exponential limit and log-concavity bound -/

/-- Exponential limit `(1 + ε * c) ^ (-a / ε + d) → exp (-a * c)` as `ε → 0⁺`. -/
theorem tendsto_rpow_one_add_mul_inv (c a d : ℝ) :
    Tendsto (fun ε : ℝ ↦ (1 + ε * c) ^ (-a / ε + d)) (𝓝[>] 0) (𝓝 (Real.exp (-a * c))) := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ 1 + ε * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
  have hderiv : HasDerivAt (fun ε : ℝ ↦ Real.log (1 + ε * c)) c 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log (show 1 + (0 : ℝ) * c ≠ 0 by simp)).comp 0 hlin
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log (1 + ε * c) / ε) (𝓝[>] 0) (𝓝 c) :=
    (hderiv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr'
      (Eventually.of_forall fun ε ↦ by simp [div_eq_inv_mul])
  have hcont : Tendsto (fun ε : ℝ ↦ 1 + ε * c) (𝓝[>] 0) (𝓝 1) := by
    simpa using hlin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlog0 : Tendsto (fun ε : ℝ ↦ Real.log (1 + ε * c)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hcont
  have hexp_arg : Tendsto (fun ε : ℝ ↦ Real.log (1 + ε * c) * (-a / ε + d)) (𝓝[>] 0)
      (𝓝 (-a * c)) :=
    (show Tendsto (fun ε : ℝ ↦ (-a) * (Real.log (1 + ε * c) / ε) + d * Real.log (1 + ε * c))
        (𝓝[>] 0) (𝓝 (-a * c)) from by
      simpa using (hlog.const_mul (-a)).add (hlog0.const_mul d)).congr'
      (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by field_simp [hε.ne'])
  refine (Real.continuous_exp.tendsto (-a * c) |>.comp hexp_arg).congr' ?_
  filter_upwards [hcont.eventually (eventually_gt_nhds zero_lt_one)] with ε hε
  dsimp only [Function.comp_def]; rw [Real.rpow_def_of_pos hε]

/-- Monotonicity via concavity of `log`: for `0 < ε ≤ ε₀` and `0 ≤ c, A`,
`(1 + ε * c) ^ (-A / ε) ≤ (1 + ε₀ * c) ^ (-A / ε₀)`. -/
theorem one_add_mul_rpow_le_of_le {ε ε₀ c A : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ ε₀) (hc : 0 ≤ c)
    (hA : 0 ≤ A) : (1 + ε * c) ^ (-A / ε) ≤ (1 + ε₀ * c) ^ (-A / ε₀) := by
  have hε₀pos : 0 < ε₀ := hε.trans_le hε₀
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show 0 < 1 + ε₀ * c by positivity) (sub_nonneg.mpr ((div_le_one hε₀pos).mpr hε₀))
    (div_nonneg hε.le hε₀pos.le) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hconc
  rw [show 1 - ε / ε₀ + ε / ε₀ * (1 + ε₀ * c) = 1 + ε * c by field_simp [hε₀pos.ne']; ring]
    at hconc
  have hdiv : Real.log (1 + ε₀ * c) / ε₀ ≤ Real.log (1 + ε * c) / ε :=
    (le_div_iff₀ hε).mpr <| by
      linarith [hconc, show Real.log (1 + ε₀ * c) / ε₀ * ε = ε / ε₀ * Real.log (1 + ε₀ * c) by ring]
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]
  exact Real.exp_le_exp.mpr <| by
    linarith [mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr hA),
      show -A * (Real.log (1 + ε * c) / ε) = Real.log (1 + ε * c) * (-A / ε) by ring,
      show -A * (Real.log (1 + ε₀ * c) / ε₀) = Real.log (1 + ε₀ * c) * (-A / ε₀) by ring]

/-! ### Private domination, Scheffé, and measure-convergence helpers -/

private lemma eventually_pos_nhdsGT : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin

private lemma eventually_Ioc_nhdsGT {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ ε₀ :=
  eventually_pos_nhdsGT.and (nhdsWithin_le_nhds (eventually_le_nhds hε₀))

private lemma one_add_mul_rpow_le_one_add_max {β c e : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hc : 0 ≤ c) : (1 + β * c) ^ e ≤ (1 + c) ^ max e 0 := by
  rcases le_or_gt e 0 with he | he
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) he).trans
      (Real.one_le_rpow (by linarith) (le_max_right e 0))
  · exact (Real.rpow_le_rpow (by positivity) (by nlinarith) he.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left e 0))

private lemma one_add_mul_rpow_le_min {β c a s : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hc : 0 ≤ c) : (1 + β * c) ^ (-a + s) ≤ (1 + c) ^ (-min a s + s) := by
  rw [show -min a s + s = max (-a + s) 0 by rw [max_def, min_def]; split_ifs <;> linarith]
  exact one_add_mul_rpow_le_one_add_max hβ0 hβ1 hc

private def scaleEps (A s : ℝ) : ℝ := min 1 (A / (4 * (|s| + 1)))

private lemma scaleEps_pos {A s : ℝ} (hA : 0 < A) : 0 < scaleEps A s :=
  lt_min zero_lt_one (div_pos hA (by positivity))

private lemma scaleEps_bound {ε A s c : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ scaleEps A s)
    (hc : 0 ≤ c) (hA : 0 ≤ A) : |s| < A / (2 * scaleEps A s) ∧ |s| < A / ε ∧
      (1 + ε * c) ^ (-A / ε + s / 2) ≤ (1 + scaleEps A s * c) ^ (-(A / (2 * scaleEps A s))) := by
  have h1 : scaleEps A s * (4 * (|s| + 1)) ≤ A :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hε₀pos : 0 < scaleEps A s := hε.trans_le hε₀
  have hs0 : |s| < A / (2 * scaleEps A s) :=
    (lt_div_iff₀ (by positivity)).mpr (by nlinarith [abs_nonneg s])
  have hs : |s| < A / ε := (lt_div_iff₀ hε).mpr (by nlinarith [abs_nonneg s])
  have hexp : -A / ε + s / 2 ≤ -(A / 2) / ε := by
    have hle' : s ≤ A / ε := (le_abs_self s).trans hs.le
    rw [show -A / ε = -(A / ε) by ring, show -(A / 2) / ε = -(A / ε) / 2 by ring]; linarith
  refine ⟨hs0, hs, (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hexp).trans ?_⟩
  rw [show -(A / (2 * scaleEps A s)) = -(A / 2) / scaleEps A s by ring]
  exact one_add_mul_rpow_le_of_le hε hε₀ hc (by linarith)

private lemma tendsto_one_add_mul_rpow_nhdsGT (c e : ℝ) :
    Tendsto (fun β : ℝ ↦ (1 + β * c) ^ e) (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto (fun β : ℝ ↦ 1 + β * c) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun β : ℝ ↦ 1 + β * c).tendsto 0).mono_left
      nhdsWithin_le_nhds
  simpa [Function.comp_def] using
    (Real.continuousAt_rpow_const 1 e (by left; norm_num)).tendsto.comp hc

private lemma setIntegral_Ioi_pos {K : ℝ → ℝ} (hKint : IntegrableOn K (Ioi 0))
    (hKpos : ∀ x, 0 < x → 0 < K x) : 0 < ∫ x in Ioi (0 : ℝ), K x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hKpos x hx).le) hKint]
  exact lt_of_lt_of_le (by simp)
    (measure_mono (fun x hx ↦ ⟨(hKpos x hx).ne', hx⟩ : Ioi 0 ⊆ Function.support K ∩ Ioi 0))

private lemma tendsto_l1_of_kernel_dom {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {p : ι → ℝ → ℝ} {p₀ : ℝ → ℝ} (K : ι → ℝ → ℝ) (K₀ B : ℝ → ℝ)
    (hp_int : ∀ i, Integrable (p i)) (hp_nn : ∀ i x, 0 ≤ p i x) (hp₀_int : Integrable p₀)
    (hp_eq : ∀ᶠ i in l, ∀ x ∈ Ioi (0 : ℝ), p i x = K i x / ∫ t in Ioi (0 : ℝ), K i t)
    (hp_zero : ∀ᶠ i in l, ∀ x < (0 : ℝ), p i x = 0)
    (hp₀_eq : ∀ x ∈ Ioi (0 : ℝ), p₀ x = K₀ x / ∫ t in Ioi (0 : ℝ), K₀ t)
    (hp₀_zero : ∀ x < (0 : ℝ), p₀ x = 0)
    (hK_meas : ∀ᶠ i in l, AEStronglyMeasurable (K i) (volume.restrict (Ioi 0)))
    (hK_bound : ∀ᶠ i in l, ∀ᵐ x ∂(volume.restrict (Ioi 0)), ‖K i x‖ ≤ B x)
    (hB_int : IntegrableOn B (Ioi 0))
    (hK_lim : ∀ x ∈ Ioi (0 : ℝ), Tendsto (fun i ↦ K i x) l (𝓝 (K₀ x)))
    (hZ₀_pos : 0 < ∫ t in Ioi (0 : ℝ), K₀ t) :
    Tendsto (fun i ↦ ∫ x, ‖p i x - p₀ x‖) l (𝓝 0) := by
  have hZ_lim := tendsto_integral_filter_of_dominated_convergence B hK_meas hK_bound hB_int
    ((ae_restrict_mem measurableSet_Ioi).mono hK_lim)
  have hp_lim : ∀ᵐ x ∂volume, Tendsto (fun i ↦ p i x) l (𝓝 (p₀ x)) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · exact (hp₀_zero x hx).symm ▸
        tendsto_const_nhds.congr' (hp_zero.mono fun _ hi ↦ (hi x hx).symm)
    · exact (hp₀_eq x hx).symm ▸
        ((hK_lim x hx).div hZ_lim hZ₀_pos.ne').congr' (hp_eq.mono fun _ hi ↦ (hi x hx).symm)
  have mass_one : ∀ {f G : ℝ → ℝ}, (∀ x ∈ Ioi (0 : ℝ), f x = G x / ∫ t in Ioi (0 : ℝ), G t) →
      (∀ x < (0 : ℝ), f x = 0) → 0 < ∫ t in Ioi (0 : ℝ), G t → ∫ x, f x = 1 := fun heq hz hpos ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : ℝ))
        (fun x hx ↦ hz x (not_le.mp hx)), integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi heq, integral_div, div_self hpos.ne']
  have hp_mass : ∀ᶠ i in l, ∫ x, p i x = 1 :=
    (hp_eq.and (hp_zero.and (hZ_lim.eventually (eventually_gt_nhds hZ₀_pos)))).mono
      fun _ ⟨heq, hz, hpos⟩ ↦ mass_one heq hz hpos
  exact tendsto_integral_norm_sub_of_tendsto_integral hp_int hp₀_int (fun i ↦ ae_of_all _ (hp_nn i))
    hp_lim ((mass_one hp₀_eq hp₀_zero hZ₀_pos) ▸
      tendsto_const_nhds.congr' (hp_mass.mono fun _ hi ↦ hi.symm))

private lemma tendsto_l1_kummerPDFReal_of_dom {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (lam : ℝ) (a b p q : ι → ℝ) {p₀ K₀ B : ℝ → ℝ}
    (hp₀_int : Integrable p₀) (hp₀_eq : ∀ x ∈ Ioi (0 : ℝ), p₀ x = K₀ x / ∫ t in Ioi (0 : ℝ), K₀ t)
    (hp₀_zero : ∀ x < (0 : ℝ), p₀ x = 0)
    (hvalid : ∀ᶠ i in l, 0 < a i ∧ 0 ≤ p i ∧ 0 ≤ q i ∧
      IntegrableOn (kummerKernel lam (a i) (b i) (p i) (q i)) (Ioi 0))
    (hB_int : IntegrableOn B (Ioi 0))
    (hbound : ∀ᶠ i in l, ∀ x ∈ Ioi (0 : ℝ), kummerKernel lam (a i) (b i) (p i) (q i) x ≤ B x)
    (hlim : ∀ x ∈ Ioi (0 : ℝ),
      Tendsto (fun i ↦ kummerKernel lam (a i) (b i) (p i) (q i) x) l (𝓝 (K₀ x)))
    (hZ₀_pos : 0 < ∫ t in Ioi (0 : ℝ), K₀ t) :
    Tendsto (fun i ↦ ∫ x, ‖kummerPDFReal lam (a i) (b i) (p i) (q i) x - p₀ x‖) l (𝓝 0) :=
  tendsto_l1_of_kernel_dom (fun i ↦ kummerKernel lam (a i) (b i) (p i) (q i)) K₀ B
    (fun i ↦ integrable_kummerPDFReal lam (a i) (b i) (p i) (q i))
    (fun i x ↦ kummerPDFReal_nonneg lam (a i) (b i) (p i) (q i) x) hp₀_int
    (hvalid.mono fun _ ⟨hai, hpi, hqi, hint⟩ _ hx ↦ kummerPDFReal_of_pos hai hpi hqi hint hx)
    (Eventually.of_forall fun _ _ hx ↦ kummerPDFReal_of_nonpos _ _ _ _ _ hx.le) hp₀_eq hp₀_zero
    (Eventually.of_forall fun i ↦
      (measurable_kummerKernel lam (a i) (b i) (p i) (q i)).aestronglyMeasurable)
    (by filter_upwards [hvalid, hbound] with i ⟨_, _, hqi, _⟩ hbd
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (kummerKernel_pos lam (a i) (b i) (p i) hqi hx).le]; exact hbd x hx)
    hB_int hlim hZ₀_pos

private lemma tendsto_l1_genBetaPrimePDFReal_of_dom {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (lam : ℝ) (a b p q : ι → ℝ) {p₀ K₀ B : ℝ → ℝ}
    (hp₀_int : Integrable p₀) (hp₀_eq : ∀ x ∈ Ioi (0 : ℝ), p₀ x = K₀ x / ∫ t in Ioi (0 : ℝ), K₀ t)
    (hp₀_zero : ∀ x < (0 : ℝ), p₀ x = 0)
    (hvalid : ∀ᶠ i in l, 0 ≤ p i ∧ 0 ≤ q i ∧
      IntegrableOn (genBetaPrimeKernel lam (a i) (b i) (p i) (q i)) (Ioi 0))
    (hB_int : IntegrableOn B (Ioi 0))
    (hbound : ∀ᶠ i in l, ∀ x ∈ Ioi (0 : ℝ), genBetaPrimeKernel lam (a i) (b i) (p i) (q i) x ≤ B x)
    (hlim : ∀ x ∈ Ioi (0 : ℝ),
      Tendsto (fun i ↦ genBetaPrimeKernel lam (a i) (b i) (p i) (q i) x) l (𝓝 (K₀ x)))
    (hZ₀_pos : 0 < ∫ t in Ioi (0 : ℝ), K₀ t) :
    Tendsto (fun i ↦ ∫ x, ‖genBetaPrimePDFReal lam (a i) (b i) (p i) (q i) x - p₀ x‖) l (𝓝 0) :=
  tendsto_l1_of_kernel_dom (fun i ↦ genBetaPrimeKernel lam (a i) (b i) (p i) (q i)) K₀ B
    (fun i ↦ integrable_genBetaPrimePDFReal lam (a i) (b i) (p i) (q i))
    (fun i x ↦ genBetaPrimePDFReal_nonneg lam (a i) (b i) (p i) (q i) x) hp₀_int
    (hvalid.mono fun _ ⟨hpi, hqi, hint⟩ _ hx ↦ genBetaPrimePDFReal_of_pos hpi hqi hint hx)
    (Eventually.of_forall fun _ _ hx ↦ genBetaPrimePDFReal_of_nonpos _ _ _ _ _ hx.le) hp₀_eq
    hp₀_zero (Eventually.of_forall fun i ↦
      (measurable_genBetaPrimeKernel lam (a i) (b i) (p i) (q i)).aestronglyMeasurable)
    (by filter_upwards [hvalid, hbound] with i ⟨hpi, hqi, _⟩ hbd
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (genBetaPrimeKernel_pos lam (a i) (b i) hpi hqi hx).le]
        exact hbd x hx)
    hB_int hlim hZ₀_pos

private lemma tendsto_finiteMeasure_kummer_of_l1 {ι : Type*} {l : Filter ι}
    (lam : ℝ) (a b p q : ι → ℝ) {ν : Measure ℝ} [IsFiniteMeasure ν] {f₀ : ℝ → ENNReal}
    {p₀ : ℝ → ℝ} (hp₀_int : Integrable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hν : ν = volume.withDensity f₀) (hf₀ : ∀ x, f₀ x = ENNReal.ofReal (p₀ x))
    (hl1 : Tendsto (fun i ↦ ∫ x, ‖kummerPDFReal lam (a i) (b i) (p i) (q i) x - p₀ x‖) l (𝓝 0)) :
    Tendsto (fun i ↦ (show FiniteMeasure ℝ from
        ⟨kummerMeasure lam (a i) (b i) (p i) (q i), inferInstance⟩))
      l (𝓝 (show FiniteMeasure ℝ from ⟨ν, inferInstance⟩)) :=
  FiniteMeasure.tendsto_of_tendsto_integral_norm_sub
    (fun i ↦ integrable_kummerPDFReal lam (a i) (b i) (p i) (q i)) hp₀_int
    (fun i ↦ ae_of_all _ (kummerPDFReal_nonneg lam (a i) (b i) (p i) (q i))) (ae_of_all _ hp₀_nn)
    (fun _ ↦ (kummerMeasure_eq_withDensity _ _ _ _ _).trans
      (congrArg _ (funext (kummerPDF_eq_ofReal _ _ _ _ _))))
    (hν.trans (congrArg _ (funext hf₀))) hl1

private lemma tendsto_finiteMeasure_genBetaPrime_of_l1 {ι : Type*} {l : Filter ι}
    (lam : ℝ) (a b p q : ι → ℝ) {ν : Measure ℝ} [IsFiniteMeasure ν] {f₀ : ℝ → ENNReal}
    {p₀ : ℝ → ℝ} (hp₀_int : Integrable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hν : ν = volume.withDensity f₀) (hf₀ : ∀ x, f₀ x = ENNReal.ofReal (p₀ x))
    (hl1 : Tendsto (fun i ↦ ∫ x, ‖genBetaPrimePDFReal lam (a i) (b i) (p i) (q i) x - p₀ x‖)
      l (𝓝 0)) :
    Tendsto (fun i ↦ (show FiniteMeasure ℝ from
        ⟨genBetaPrimeMeasure lam (a i) (b i) (p i) (q i), inferInstance⟩))
      l (𝓝 (show FiniteMeasure ℝ from ⟨ν, inferInstance⟩)) :=
  FiniteMeasure.tendsto_of_tendsto_integral_norm_sub
    (fun i ↦ integrable_genBetaPrimePDFReal lam (a i) (b i) (p i) (q i)) hp₀_int
    (fun i ↦ ae_of_all _ (genBetaPrimePDFReal_nonneg lam (a i) (b i) (p i) (q i)))
    (ae_of_all _ hp₀_nn)
    (fun _ ↦ (genBetaPrimeMeasure_eq_withDensity _ _ _ _ _).trans
      (congrArg _ (funext (genBetaPrimePDF_eq_ofReal _ _ _ _ _))))
    (hν.trans (congrArg _ (funext hf₀))) hl1

private lemma tendsto_probMeasure_of_tendsto_finiteMeasure {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {F : ι → FiniteMeasure ℝ} {F₀ : FiniteMeasure ℝ} (hF : Tendsto F l (𝓝 F₀))
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = (F i : Measure ℝ))
    (hν : (ν : Measure ℝ) = (F₀ : Measure ℝ)) : Tendsto μs l (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds,
    show ν.toFiniteMeasure = F₀ from FiniteMeasure.toMeasure_injective hν]
  exact hF.congr' (hμs.mono fun i hi ↦ FiniteMeasure.toMeasure_injective hi.symm)

/-! ### Large-`q` Kummer limit (`subsec:notation`) -/

/-- `L¹` convergence of `kummerPDFReal lam a b p q` to `gammaPDFReal (b + lam / 2) (a * p)`
as `q → ∞`. -/
theorem tendsto_l1_kummerPDFReal_atTop_gammaPDFReal (lam a b p : ℝ) (ha : 0 < a) (hp : 0 < p)
    (hb : -b < lam / 2) :
    Tendsto (fun q ↦ ∫ x, ‖kummerPDFReal lam a b p q x -
        gammaPDFReal (b + lam / 2) (a * p) x‖) atTop (𝓝 0) := by
  have hr : 0 < b + lam / 2 := by linarith
  have hs : 0 < a * p := mul_pos ha hp
  set K : ℝ → ℝ → ℝ := fun q x ↦ q ^ (b - lam / 2) * kummerKernel lam a b p q x
  set K₀ : ℝ → ℝ := fun x ↦ x ^ (b + lam / 2 - 1) * Real.exp (-(a * p * x))
  set b' : ℝ := min (-(b + lam / 2)) (-lam)
  have hK_alg : ∀ {q x : ℝ}, 0 < q → 0 < x → K q x = K₀ x * (1 + x / q) ^ (-b + lam / 2) := by
    intro q x hq hx; dsimp only [K, K₀]; rw [kummerKernel_of_pos lam a b p q hx]
    have hfac : 1 + q * x⁻¹ = (q * x⁻¹) * (1 + x / q) := by field_simp [hq.ne', hx.ne']; ring
    rw [hfac, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hq.le (inv_pos.mpr hx).le, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      show -(-b + lam / 2) = b - lam / 2 by ring, show -a * p * x = -(a * p * x) by ring,
      show q ^ (b - lam / 2) * (x ^ (lam - 1) * Real.exp (-(a * p * x)) *
        (q ^ (-b + lam / 2) * x ^ (b - lam / 2) * (1 + x / q) ^ (-b + lam / 2))) =
        (q ^ (b - lam / 2) * q ^ (-b + lam / 2)) * (x ^ (lam - 1) * x ^ (b - lam / 2)) *
        Real.exp (-(a * p * x)) * (1 + x / q) ^ (-b + lam / 2) by ring,
      ← Real.rpow_add hq, ← Real.rpow_add hx, show b - lam / 2 + (-b + lam / 2) = 0 by ring,
      Real.rpow_zero, one_mul, show lam - 1 + (b - lam / 2) = b + lam / 2 - 1 by ring]
  have hZ₀ : ∫ t in Ioi (0 : ℝ), K₀ t = (1 / (a * p)) ^ (b + lam / 2) * Real.Gamma (b + lam / 2) :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hr hs
  refine tendsto_l1_of_kernel_dom K K₀ (kummerTypeTwoKernel (b + lam / 2) b' (a * p))
    (integrable_kummerPDFReal lam a b p) (kummerPDFReal_nonneg lam a b p)
    (TauCeti.Probability.integrable_gammaPDFReal hr hs) ?_
    (Eventually.of_forall fun q _ hx ↦ kummerPDFReal_of_nonpos lam a b p q hx.le) ?_
    (fun _ hx ↦ by rw [ProbabilityTheory.gammaPDFReal, ite_eq_right hx.not_ge])
    (Eventually.of_forall fun q ↦
      ((measurable_kummerKernel lam a b p q).const_mul _).aestronglyMeasurable)
    ?_ (integrableOn_kummerTypeTwoKernel_Ioi b' hr hs) ?_
    (hZ₀ ▸ mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hs) _) (Real.Gamma_pos_of_pos hr))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq x hx
    have hint :=
      (integrableOn_kummerKernel_Ioi_iff lam a b ha hp.le hq.le).mpr (Or.inl ⟨hp, hq, hb⟩)
    rw [kummerPDFReal_of_pos ha hp.le hq.le hint hx]
    dsimp only [K]; rw [integral_const_mul, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hq _).ne']
  · intro x (hx : 0 < x)
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, hZ₀, one_div, Real.inv_rpow hs.le]
    dsimp only [K₀]; field_simp [(Real.Gamma_pos_of_pos hr).ne', (Real.rpow_pos_of_pos hs _).ne']
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hq0 _).le
        (kummerKernel_pos lam a b p hq0.le hx).le),
      show q ^ (b - lam / 2) * kummerKernel lam a b p q x = K q x from rfl, hK_alg hq0 hx,
      kummerTypeTwoKernel_of_pos (b + lam / 2) b' (a * p) hx]
    dsimp only [K₀]
    have hexp : (1 + x / q) ^ (-b + lam / 2) ≤ (1 + x) ^ (-(b + lam / 2) - b') := by
      rw [show -(b + lam / 2) - b' = max (-b + lam / 2) 0 by
        simp only [b']; rw [max_def, min_def]; split_ifs <;> linarith, show x / q = q⁻¹ * x by ring]
      exact one_add_mul_rpow_le_one_add_max (inv_nonneg.mpr hq0.le) (inv_le_one_of_one_le₀ hq)
        hx.le
    rw [show -(a * p) * x = -(a * p * x) by ring, mul_right_comm (x ^ _)]; gcongr
  · intro x (hx : 0 < x)
    have hdiv : Tendsto (fun q : ℝ ↦ 1 + x / q) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
    have hrpow : Tendsto (fun q : ℝ ↦ (1 + x / q) ^ (-b + lam / 2)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const 1 (-b + lam / 2) (by left; norm_num)).tendsto.comp hdiv
    exact ((hrpow.const_mul (K₀ x)).congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun q hq ↦
      (hK_alg hq hx).symm)).trans (by rw [mul_one])

/-- Weak convergence in `FiniteMeasure ℝ` of `kummerMeasure` to `gammaMeasure` (`q → ∞`). -/
theorem tendsto_finiteMeasure_kummerMeasure_atTop_gammaMeasure (lam a b p : ℝ) (ha : 0 < a)
    (hp : 0 < p) (hb : -b < lam / 2) :
    Tendsto (fun q ↦ (show FiniteMeasure ℝ from ⟨kummerMeasure lam a b p q, inferInstance⟩))
      atTop (𝓝 (show FiniteMeasure ℝ from ⟨gammaMeasure (b + lam / 2) (a * p),
        ⟨(isProbabilityMeasure_gammaMeasure (a := b + lam / 2) (r := a * p) (by linarith)
          (mul_pos ha hp)).measure_univ.symm ▸ ENNReal.one_lt_top⟩⟩)) := by
  let _ := isProbabilityMeasure_gammaMeasure (a := b + lam / 2) (r := a * p) (by linarith)
    (mul_pos ha hp)
  exact tendsto_finiteMeasure_kummer_of_l1 lam (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ p) (fun q ↦ q)
    (TauCeti.Probability.integrable_gammaPDFReal (by linarith) (mul_pos ha hp))
    (ProbabilityTheory.gammaPDFReal_nonneg (by linarith) (mul_pos ha hp))
    (TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal _ _) (fun _ ↦ rfl)
    (tendsto_l1_kummerPDFReal_atTop_gammaPDFReal lam a b p ha hp hb)

/-- Weak convergence in `ProbabilityMeasure ℝ` of `kummerMeasure lam a b p (u i)` (`u i → ∞`). -/
theorem tendsto_probMeasure_kummerMeasure_atTop_gammaMeasure {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l atTop) {lam a b p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hb : -b < lam / 2) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = kummerMeasure lam a b p (u i))
    (hν : (ν : Measure ℝ) = gammaMeasure (b + lam / 2) (a * p)) : Tendsto μs l (𝓝 ν) :=
  tendsto_probMeasure_of_tendsto_finiteMeasure
    ((tendsto_finiteMeasure_kummerMeasure_atTop_gammaMeasure lam a b p ha hp hb).comp hu) hμs hν

/-- `L¹` convergence of `kummerPDFReal lam a b p ε⁻¹` to `gammaPDFReal (b + lam / 2) (a * p)`. -/
theorem tendsto_l1_kummerPDFReal_inv_nhdsGT_gammaPDFReal (lam a b p : ℝ) (ha : 0 < a)
    (hp : 0 < p) (hb : -b < lam / 2) :
    Tendsto (fun ε ↦ ∫ x, ‖kummerPDFReal lam a b p ε⁻¹ x -
        gammaPDFReal (b + lam / 2) (a * p) x‖) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_l1_kummerPDFReal_atTop_gammaPDFReal lam a b p ha hp hb).comp tendsto_inv_nhdsGT_zero

/-- Weak convergence in `FiniteMeasure ℝ` of `kummerMeasure lam a b p ε⁻¹` (`ε → 0⁺`). -/
theorem tendsto_finiteMeasure_kummerMeasure_inv_nhdsGT_gammaMeasure (lam a b p : ℝ) (ha : 0 < a)
    (hp : 0 < p) (hb : -b < lam / 2) :
    Tendsto (fun ε ↦ (show FiniteMeasure ℝ from ⟨kummerMeasure lam a b p ε⁻¹, inferInstance⟩))
      (𝓝[>] 0) (𝓝 (show FiniteMeasure ℝ from ⟨gammaMeasure (b + lam / 2) (a * p),
        ⟨(isProbabilityMeasure_gammaMeasure (a := b + lam / 2) (r := a * p) (by linarith)
          (mul_pos ha hp)).measure_univ.symm ▸ ENNReal.one_lt_top⟩⟩)) :=
  (tendsto_finiteMeasure_kummerMeasure_atTop_gammaMeasure lam a b p ha hp hb).comp
    tendsto_inv_nhdsGT_zero

/-- Weak convergence in `ProbabilityMeasure ℝ` of `kummerMeasure lam a b p (u i)⁻¹` (`u i → 0⁺`). -/
theorem tendsto_probMeasure_kummerMeasure_inv_nhdsGT_gammaMeasure {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) {lam a b p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hb : -b < lam / 2) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = kummerMeasure lam a b p (u i)⁻¹)
    (hν : (ν : Measure ℝ) = gammaMeasure (b + lam / 2) (a * p)) : Tendsto μs l (𝓝 ν) :=
  tendsto_probMeasure_kummerMeasure_atTop_gammaMeasure (tendsto_inv_nhdsGT_zero.comp hu)
    ha hp hb hμs hν

/-! ### First scaling limit (`lem:scale2 (i)`) -/

/-- `L¹` convergence `Be'(lam, a / ε, b; ε * p, q) → K(lam, a, b; p, q)` as `ε → 0⁺`. -/
theorem tendsto_l1_genBetaPrimePDFReal_nhdsGT_kummerPDFReal (lam a b p q : ℝ) (ha : 0 < a)
    (hp : 0 < p) (hq : 0 < q) (hb : -b < lam / 2) :
    Tendsto (fun ε ↦ ∫ x, ‖genBetaPrimePDFReal lam (a / ε) b (ε * p) q x -
        kummerPDFReal lam a b p q x‖) (𝓝[>] 0) (𝓝 0) := by
  set ε₀ : ℝ := scaleEps a (-lam)
  have hε₀_pos : 0 < ε₀ := scaleEps_pos ha
  have hK₀_int : IntegrableOn (kummerKernel lam a b p q) (Ioi 0) :=
    (integrableOn_kummerKernel_Ioi_iff lam a b ha hp.le hq.le).mpr (Or.inl ⟨hp, hq, hb⟩)
  set B : ℝ → ℝ := genBetaPrimeKernel lam (a / (2 * ε₀) - lam / 2) b (ε₀ * p) q
  have hB_int : IntegrableOn B (Ioi 0) := by
    have h0 := (scaleEps_bound (s := -lam) hε₀_pos le_rfl le_rfl ha.le).1; rw [abs_neg] at h0
    rw [integrableOn_genBetaPrimeKernel_Ioi_iff _ _ _ (mul_pos hε₀_pos hp).le hq.le]
    exact Or.inl ⟨mul_pos hε₀_pos hp, hq, hb, by linarith [le_abs_self lam, abs_nonneg lam]⟩
  refine tendsto_l1_genBetaPrimePDFReal_of_dom lam (fun ε ↦ a / ε) (fun _ ↦ b) (fun ε ↦ ε * p)
    (fun _ ↦ q) (integrable_kummerPDFReal lam a b p q)
    (fun _ hx ↦ kummerPDFReal_of_pos ha hp.le hq.le hK₀_int hx)
    (fun _ hx ↦ kummerPDFReal_of_nonpos lam a b p q hx.le) ?_ hB_int ?_ ?_
    (setIntegral_Ioi_pos hK₀_int (fun x hx ↦ kummerKernel_pos lam a b p hq.le hx))
  · refine (eventually_Ioc_nhdsGT hε₀_pos).mono fun ε ⟨hε, hε_le⟩ ↦ ⟨(mul_pos hε hp).le, hq.le, ?_⟩
    have hbd := (scaleEps_bound (s := -lam) hε hε_le le_rfl ha.le).2.1; rw [abs_neg] at hbd
    rw [integrableOn_genBetaPrimeKernel_Ioi_iff _ _ _ (mul_pos hε hp).le hq.le]
    exact Or.inl ⟨mul_pos hε hp, hq, hb, by linarith [le_abs_self lam, abs_nonneg lam]⟩
  · refine (eventually_Ioc_nhdsGT hε₀_pos).mono fun ε ⟨hε, hε_le⟩ x (hx : 0 < x) ↦ ?_
    dsimp only [B]; rw [genBetaPrimeKernel_of_pos lam (a / ε) b (ε * p) q hx,
      genBetaPrimeKernel_of_pos lam (a / (2 * ε₀) - lam / 2) b (ε₀ * p) q hx]
    have hrpow := (scaleEps_bound (s := -lam) hε hε_le (mul_nonneg hp.le hx.le) ha.le).2.2
    rw [show -a / ε + -lam / 2 = -(a / ε) - lam / 2 by ring,
      show -(a / (2 * ε₀)) = -(a / (2 * ε₀) - lam / 2) - lam / 2 by ring,
      ← mul_assoc ε p x, ← mul_assoc ε₀ p x] at hrpow; gcongr
  · intro x (hx : 0 < x)
    have hmul := ((tendsto_rpow_one_add_mul_inv (p * x) a (-lam / 2)).const_mul
      (x ^ (lam - 1))).mul_const ((1 + q * x⁻¹) ^ (-b + lam / 2))
    refine (hmul.congr' (Eventually.of_forall fun ε ↦ ?_)).trans (by
      rw [kummerKernel_of_pos lam a b p q hx, show -a * (p * x) = -a * p * x by ring])
    rw [genBetaPrimeKernel_of_pos lam (a / ε) b (ε * p) q hx, mul_assoc ε p x,
      show -a / ε + -lam / 2 = -(a / ε) - lam / 2 by ring]

/-- Weak convergence in `FiniteMeasure ℝ` for `lem:scale2 (i)` (`Be' → K`). -/
theorem tendsto_finiteMeasure_genBetaPrimeMeasure_nhdsGT_kummerMeasure (lam a b p q : ℝ)
    (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (hb : -b < lam / 2) :
    Tendsto (fun ε ↦ (show FiniteMeasure ℝ from
        ⟨genBetaPrimeMeasure lam (a / ε) b (ε * p) q, inferInstance⟩))
      (𝓝[>] 0) (𝓝 (show FiniteMeasure ℝ from ⟨kummerMeasure lam a b p q, inferInstance⟩)) :=
  tendsto_finiteMeasure_genBetaPrime_of_l1 lam (fun ε ↦ a / ε) (fun _ ↦ b) (fun ε ↦ ε * p)
    (fun _ ↦ q) (integrable_kummerPDFReal lam a b p q) (kummerPDFReal_nonneg lam a b p q)
    (kummerMeasure_eq_withDensity _ _ _ _ _) (kummerPDF_eq_ofReal _ _ _ _ _)
    (tendsto_l1_genBetaPrimePDFReal_nhdsGT_kummerPDFReal lam a b p q ha hp hq hb)

/-- Weak convergence in `ProbabilityMeasure ℝ` for `lem:scale2 (i)` (`Be' → K`). -/
theorem tendsto_probMeasure_genBetaPrimeMeasure_nhdsGT_kummerMeasure {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) {lam a b p q : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hq : 0 < q) (hb : -b < lam / 2) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = genBetaPrimeMeasure lam (a / u i) b (u i * p) q)
    (hν : (ν : Measure ℝ) = kummerMeasure lam a b p q) : Tendsto μs l (𝓝 ν) :=
  tendsto_probMeasure_of_tendsto_finiteMeasure
    ((tendsto_finiteMeasure_genBetaPrimeMeasure_nhdsGT_kummerMeasure
      lam a b p q ha hp hq hb).comp hu) hμs hν

/-! ### Second scaling limit (`lem:scale2 (ii)`) -/

/-- `L¹` convergence `K(lam, a, b / ε; p, ε * q) → GIG(lam, a, b; p, q)` as `ε → 0⁺`. -/
theorem tendsto_l1_kummerPDFReal_nhdsGT_gig5PDFReal (lam a b p q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun ε ↦ ∫ x, ‖kummerPDFReal lam a (b / ε) p (ε * q) x -
        gig5PDFReal lam a b p q x‖) (𝓝[>] 0) (𝓝 0) := by
  set ε₀ : ℝ := scaleEps b lam
  have hε₀_pos : 0 < ε₀ := scaleEps_pos hb
  have hK₀_int : IntegrableOn (gig5Kernel lam a b p q) (Ioi 0) :=
    (integrableOn_gig5Kernel_Ioi_iff lam a b p q).mpr (Or.inl ⟨mul_pos ha hp, mul_pos hb hq⟩)
  set B : ℝ → ℝ := kummerKernel lam a (b / (2 * ε₀) + lam / 2) p (ε₀ * q)
  have hB_int : IntegrableOn B (Ioi 0) := by
    have h0 := (scaleEps_bound (s := lam) hε₀_pos le_rfl le_rfl hb.le).1
    rw [integrableOn_kummerKernel_Ioi_iff _ _ _ ha hp.le (mul_pos hε₀_pos hq).le]
    exact Or.inl ⟨hp, mul_pos hε₀_pos hq, by linarith [neg_le_abs lam, abs_nonneg lam]⟩
  refine tendsto_l1_kummerPDFReal_of_dom lam (fun _ ↦ a) (fun ε ↦ b / ε) (fun _ ↦ p)
    (fun ε ↦ ε * q) (integrable_gig5PDFReal lam a b p q)
    (fun _ hx ↦ gig5PDFReal_of_pos ha.le hb.le hp.le hq.le hK₀_int hx)
    (fun _ hx ↦ gig5PDFReal_of_nonpos lam a b p q hx.le) ?_ hB_int ?_ ?_
    (setIntegral_Ioi_pos hK₀_int (fun x hx ↦ gig5Kernel_pos lam a b p q hx))
  · refine (eventually_Ioc_nhdsGT hε₀_pos).mono fun ε ⟨hε, hε_le⟩ ↦
      ⟨ha, hp.le, (mul_pos hε hq).le, ?_⟩
    have hbd := (scaleEps_bound (s := lam) hε hε_le le_rfl hb.le).2.1
    rw [integrableOn_kummerKernel_Ioi_iff _ _ _ ha hp.le (mul_pos hε hq).le]
    exact Or.inl ⟨hp, mul_pos hε hq, by linarith [neg_le_abs lam, abs_nonneg lam]⟩
  · refine (eventually_Ioc_nhdsGT hε₀_pos).mono fun ε ⟨hε, hε_le⟩ x (hx : 0 < x) ↦ ?_
    dsimp only [B]; rw [kummerKernel_of_pos lam a (b / ε) p (ε * q) hx,
      kummerKernel_of_pos lam a (b / (2 * ε₀) + lam / 2) p (ε₀ * q) hx]
    have hrpow := (scaleEps_bound (s := lam) hε hε_le (mul_nonneg hq.le (inv_pos.mpr hx).le)
      hb.le).2.2
    rw [show -b / ε + lam / 2 = -(b / ε) + lam / 2 by ring,
      show -(b / (2 * ε₀)) = -(b / (2 * ε₀) + lam / 2) + lam / 2 by ring,
      ← mul_assoc ε q x⁻¹, ← mul_assoc ε₀ q x⁻¹] at hrpow
    exact mul_le_mul_of_nonneg_left hrpow (by positivity)
  · intro x (hx : 0 < x)
    have hmul := (tendsto_rpow_one_add_mul_inv (q * x⁻¹) b (lam / 2)).const_mul
      (x ^ (lam - 1) * Real.exp (-a * p * x))
    rw [show x ^ (lam - 1) * Real.exp (-a * p * x) * Real.exp (-b * (q * x⁻¹)) =
        gig5Kernel lam a b p q x by
      rw [gig5Kernel_of_pos lam a b p q hx, mul_assoc, ← Real.exp_add]; congr 2; ring] at hmul
    refine hmul.congr' (Eventually.of_forall fun ε ↦ ?_)
    dsimp only; rw [kummerKernel_of_pos lam a (b / ε) p (ε * q) hx, mul_assoc ε q x⁻¹,
      show -b / ε + lam / 2 = -(b / ε) + lam / 2 by ring]

/-- Weak convergence in `FiniteMeasure ℝ` for `lem:scale2 (ii)` (`K → GIG`). -/
theorem tendsto_finiteMeasure_kummerMeasure_nhdsGT_gig5Measure (lam a b p q : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun ε ↦ (show FiniteMeasure ℝ from
        ⟨kummerMeasure lam a (b / ε) p (ε * q), inferInstance⟩))
      (𝓝[>] 0) (𝓝 (show FiniteMeasure ℝ from ⟨gig5Measure lam a b p q, inferInstance⟩)) :=
  tendsto_finiteMeasure_kummer_of_l1 lam (fun _ ↦ a) (fun ε ↦ b / ε) (fun _ ↦ p) (fun ε ↦ ε * q)
    (integrable_gig5PDFReal lam a b p q) (gig5PDFReal_nonneg lam a b p q)
    (gig5Measure_eq_withDensity _ _ _ _ _) (gig5PDF_eq_ofReal _ _ _ _ _)
    (tendsto_l1_kummerPDFReal_nhdsGT_gig5PDFReal lam a b p q ha hb hp hq)

/-- Weak convergence in `ProbabilityMeasure ℝ` for `lem:scale2 (ii)` (`K → GIG`). -/
theorem tendsto_probMeasure_kummerMeasure_nhdsGT_gig5Measure {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) {lam a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = kummerMeasure lam a (b / u i) p (u i * q))
    (hν : (ν : Measure ℝ) = gig5Measure lam a b p q) : Tendsto μs l (𝓝 ν) :=
  tendsto_probMeasure_of_tendsto_finiteMeasure
    ((tendsto_finiteMeasure_kummerMeasure_nhdsGT_gig5Measure lam a b p q ha hb hp hq).comp hu)
    hμs hν

/-! ### Singular `\mathrm{Be}'` limit (`cor:ip(i)`) -/

/-- `L¹` convergence of `genBetaPrimePDFReal lam a b β q` to `genBetaPrimePDFReal lam a b 0 q`. -/
theorem tendsto_l1_genBetaPrimePDFReal_nhdsGT_zero_left (lam a b q : ℝ) (hlam : lam < 0)
    (ha : lam / 2 < a) (hb : -b < lam / 2) (hq : 0 < q) :
    Tendsto (fun β ↦ ∫ x, ‖genBetaPrimePDFReal lam a b β q x -
        genBetaPrimePDFReal lam a b 0 q x‖) (𝓝[>] 0) (𝓝 0) := by
  have hK₀_int : IntegrableOn (genBetaPrimeKernel lam a b 0 q) (Ioi 0) :=
    (integrableOn_genBetaPrimeKernel_Ioi_iff lam a b le_rfl hq.le).mpr
      (Or.inr (Or.inr ⟨rfl, hq, hb, hlam⟩))
  set B : ℝ → ℝ := genBetaPrimeKernel lam (min a (-lam / 2)) b 1 q
  have hB_int : IntegrableOn B (Ioi 0) := by
    rw [integrableOn_genBetaPrimeKernel_Ioi_iff _ _ _ zero_le_one hq.le]
    exact Or.inl ⟨zero_lt_one, hq, hb, lt_min ha (by linarith)⟩
  refine tendsto_l1_genBetaPrimePDFReal_of_dom lam (fun _ ↦ a) (fun _ ↦ b) (fun β ↦ β)
    (fun _ ↦ q) (integrable_genBetaPrimePDFReal lam a b 0 q)
    (fun _ hx ↦ genBetaPrimePDFReal_of_pos le_rfl hq.le hK₀_int hx)
    (fun _ hx ↦ genBetaPrimePDFReal_of_nonpos lam a b 0 q hx.le) ?_ hB_int ?_ ?_
    (setIntegral_Ioi_pos hK₀_int (fun x hx ↦ genBetaPrimeKernel_pos lam a b le_rfl hq.le hx))
  · exact eventually_pos_nhdsGT.mono fun β hβ ↦ ⟨hβ.le, hq.le,
      (integrableOn_genBetaPrimeKernel_Ioi_iff lam a b hβ.le hq.le).mpr (Or.inl ⟨hβ, hq, hb, ha⟩)⟩
  · refine (eventually_Ioc_nhdsGT zero_lt_one).mono fun β ⟨hβ, hβ1⟩ x (hx : 0 < x) ↦ ?_
    dsimp only [B]; rw [genBetaPrimeKernel_of_pos lam a b β q hx,
      genBetaPrimeKernel_of_pos lam (min a (-lam / 2)) b 1 q hx, one_mul]
    have hpow := one_add_mul_rpow_le_min (s := -lam / 2) (a := a) hβ.le hβ1 hx.le
    rw [show -a + -lam / 2 = -a - lam / 2 by ring,
      show -min a (-lam / 2) + -lam / 2 = -min a (-lam / 2) - lam / 2 by ring] at hpow; gcongr
  · intro x (hx : 0 < x)
    have hlim := ((tendsto_one_add_mul_rpow_nhdsGT x (-a - lam / 2)).const_mul
      (x ^ (lam - 1))).mul_const ((1 + q * x⁻¹) ^ (-b + lam / 2))
    refine (hlim.congr' (Eventually.of_forall fun β ↦ ?_)).trans (by
      rw [genBetaPrimeKernel_of_pos lam a b 0 q hx, zero_mul, add_zero, Real.one_rpow])
    exact (genBetaPrimeKernel_of_pos lam a b β q hx).symm

/-- Weak convergence in `FiniteMeasure ℝ` of `Be'(lam, a, b; β, q)` (`β → 0⁺`). -/
theorem tendsto_finiteMeasure_genBetaPrimeMeasure_nhdsGT_zero_left (lam a b q : ℝ)
    (hlam : lam < 0) (ha : lam / 2 < a) (hb : -b < lam / 2) (hq : 0 < q) :
    Tendsto (fun β ↦ (show FiniteMeasure ℝ from ⟨genBetaPrimeMeasure lam a b β q, inferInstance⟩))
      (𝓝[>] 0) (𝓝 (show FiniteMeasure ℝ from ⟨genBetaPrimeMeasure lam a b 0 q, inferInstance⟩)) :=
  tendsto_finiteMeasure_genBetaPrime_of_l1 lam (fun _ ↦ a) (fun _ ↦ b) (fun β ↦ β) (fun _ ↦ q)
    (integrable_genBetaPrimePDFReal lam a b 0 q) (genBetaPrimePDFReal_nonneg lam a b 0 q)
    (genBetaPrimeMeasure_eq_withDensity _ _ _ _ _) (genBetaPrimePDF_eq_ofReal _ _ _ _ _)
    (tendsto_l1_genBetaPrimePDFReal_nhdsGT_zero_left lam a b q hlam ha hb hq)

/-- Weak convergence in `ProbabilityMeasure ℝ` of `Be'(lam, a, b; u i, q)` (`u i → 0⁺`). -/
theorem tendsto_probMeasure_genBetaPrimeMeasure_nhdsGT_zero_left {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) {lam a b q : ℝ} (hlam : lam < 0) (ha : lam / 2 < a)
    (hb : -b < lam / 2) (hq : 0 < q) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = genBetaPrimeMeasure lam a b (u i) q)
    (hν : (ν : Measure ℝ) = genBetaPrimeMeasure lam a b 0 q) : Tendsto μs l (𝓝 ν) :=
  tendsto_probMeasure_of_tendsto_finiteMeasure
    ((tendsto_finiteMeasure_genBetaPrimeMeasure_nhdsGT_zero_left
      lam a b q hlam ha hb hq).comp hu) hμs hν

/-- Weak convergence in `ProbabilityMeasure ℝ` of `Be'(lam, a, b; u i, 1)` to `Be'`. -/
theorem tendsto_probMeasure_genBetaPrimeMeasure_nhdsGT_betaPrimeMeasure {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) {lam a b : ℝ} (hlam : lam < 0) (ha : lam / 2 < a)
    (hb : -b < lam / 2) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = genBetaPrimeMeasure lam a b (u i) 1)
    (hν : (ν : Measure ℝ) = TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (-lam)) :
    Tendsto μs l (𝓝 ν) :=
  tendsto_probMeasure_genBetaPrimeMeasure_nhdsGT_zero_left hu hlam ha hb zero_lt_one hμs
    (hν.trans (genBetaPrimeMeasure_zero_one lam a b).symm)

/-! ### Singular `\mathrm{K}` limit (`q → 0⁺`) -/

/-- `L¹` convergence of `kummerPDFReal lam a b p β` to `kummerPDFReal lam a b p 0`. -/
theorem tendsto_l1_kummerPDFReal_nhdsGT_zero_right (lam a b p : ℝ) (hlam : 0 < lam)
    (ha : 0 < a) (hp : 0 < p) (hb : -b < lam / 2) :
    Tendsto (fun β ↦ ∫ x, ‖kummerPDFReal lam a b p β x -
        kummerPDFReal lam a b p 0 x‖) (𝓝[>] 0) (𝓝 0) := by
  have hK₀_int : IntegrableOn (kummerKernel lam a b p 0) (Ioi 0) :=
    (integrableOn_kummerKernel_Ioi_iff lam a b ha hp.le le_rfl).mpr
      (Or.inr (Or.inl ⟨hp, rfl, hlam⟩))
  set B : ℝ → ℝ := kummerKernel lam a (min b (lam / 2)) p 1
  have hB_int : IntegrableOn B (Ioi 0) := by
    rw [integrableOn_kummerKernel_Ioi_iff _ _ _ ha hp.le zero_le_one]
    exact Or.inl ⟨hp, zero_lt_one, by
      linarith [lt_min (a := -(lam / 2)) (b := b) (c := lam / 2) (by linarith) (by linarith)]⟩
  refine tendsto_l1_kummerPDFReal_of_dom lam (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ p) (fun β ↦ β)
    (integrable_kummerPDFReal lam a b p 0)
    (fun _ hx ↦ kummerPDFReal_of_pos ha hp.le le_rfl hK₀_int hx)
    (fun _ hx ↦ kummerPDFReal_of_nonpos lam a b p 0 hx.le) ?_ hB_int ?_ ?_
    (setIntegral_Ioi_pos hK₀_int (fun x hx ↦ kummerKernel_pos lam a b p le_rfl hx))
  · exact eventually_pos_nhdsGT.mono fun β hβ ↦ ⟨ha, hp.le, hβ.le,
      (integrableOn_kummerKernel_Ioi_iff lam a b ha hp.le hβ.le).mpr (Or.inl ⟨hp, hβ, hb⟩)⟩
  · refine (eventually_Ioc_nhdsGT zero_lt_one).mono fun β ⟨hβ, hβ1⟩ x (hx : 0 < x) ↦ ?_
    dsimp only [B]; rw [kummerKernel_of_pos lam a b p β hx,
      kummerKernel_of_pos lam a (min b (lam / 2)) p 1 hx, one_mul]
    exact mul_le_mul_of_nonneg_left
      (one_add_mul_rpow_le_min (s := lam / 2) (a := b) hβ.le hβ1 (inv_pos.mpr hx).le)
      (by positivity)
  · intro x (hx : 0 < x)
    have hlim := (tendsto_one_add_mul_rpow_nhdsGT x⁻¹ (-b + lam / 2)).const_mul
      (x ^ (lam - 1) * Real.exp (-a * p * x))
    refine (hlim.congr' (Eventually.of_forall fun β ↦ ?_)).trans (by
      rw [kummerKernel_of_pos lam a b p 0 hx, zero_mul, add_zero, Real.one_rpow])
    exact (kummerKernel_of_pos lam a b p β hx).symm

/-- `L¹` convergence of `kummerPDFReal lam a b p β` to `gammaPDFReal lam (a * p)` (`β → 0⁺`). -/
theorem tendsto_l1_kummerPDFReal_nhdsGT_zero_right_gammaPDFReal (lam a b p : ℝ) (hlam : 0 < lam)
    (ha : 0 < a) (hp : 0 < p) (hb : -b < lam / 2) :
    Tendsto (fun β ↦ ∫ x, ‖kummerPDFReal lam a b p β x - gammaPDFReal lam (a * p) x‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hs : 0 < a * p := mul_pos ha hp
  have hK₀_int : IntegrableOn (kummerKernel lam a b p 0) (Ioi 0) :=
    (integrableOn_kummerKernel_Ioi_iff lam a b ha hp.le le_rfl).mpr
      (Or.inr (Or.inl ⟨hp, rfl, hlam⟩))
  have hZ₀ : ∫ t in Ioi (0 : ℝ), kummerKernel lam a b p 0 t =
      (1 / (a * p)) ^ lam * Real.Gamma lam := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [kummerKernel_of_pos lam a b p 0 hx, zero_mul, add_zero, Real.one_rpow, mul_one,
        show -a * p * x = -(a * p * x) by ring]]
    exact Real.integral_rpow_mul_exp_neg_mul_Ioi hlam hs
  refine (tendsto_l1_kummerPDFReal_nhdsGT_zero_right lam a b p hlam ha hp hb).congr fun β ↦
    integral_congr_ae <| (volume : Measure ℝ).ae_ne 0 |>.mono fun x hx0 ↦ ?_
  dsimp only; rcases lt_or_gt_of_ne hx0 with hx | hx
  · rw [kummerPDFReal_of_nonpos lam a b p 0 hx.le, ProbabilityTheory.gammaPDFReal,
      ite_eq_right hx.not_ge]
  · rw [kummerPDFReal_of_pos ha hp.le le_rfl hK₀_int hx, kummerKernel_of_pos lam a b p 0 hx,
      zero_mul, add_zero, Real.one_rpow, mul_one, hZ₀,
      TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, one_div, Real.inv_rpow hs.le]
    congr 2; rw [show -a * p * x = -(a * p * x) by ring]
    field_simp [(Real.Gamma_pos_of_pos hlam).ne', (Real.rpow_pos_of_pos hs _).ne']

/-- Weak convergence in `FiniteMeasure ℝ` of `K(lam, a, b; p, β)` to `K(lam, a, b; p, 0)`. -/
theorem tendsto_finiteMeasure_kummerMeasure_nhdsGT_zero_right (lam a b p : ℝ) (hlam : 0 < lam)
    (ha : 0 < a) (hp : 0 < p) (hb : -b < lam / 2) :
    Tendsto (fun β ↦ (show FiniteMeasure ℝ from ⟨kummerMeasure lam a b p β, inferInstance⟩))
      (𝓝[>] 0) (𝓝 (show FiniteMeasure ℝ from ⟨kummerMeasure lam a b p 0, inferInstance⟩)) :=
  tendsto_finiteMeasure_kummer_of_l1 lam (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ p) (fun β ↦ β)
    (integrable_kummerPDFReal lam a b p 0) (kummerPDFReal_nonneg lam a b p 0)
    (kummerMeasure_eq_withDensity _ _ _ _ _) (kummerPDF_eq_ofReal _ _ _ _ _)
    (tendsto_l1_kummerPDFReal_nhdsGT_zero_right lam a b p hlam ha hp hb)

/-- Weak convergence in `FiniteMeasure ℝ` of `K(lam, a, b; p, β)` to `Ga(lam, a * p)`. -/
theorem tendsto_finiteMeasure_kummerMeasure_nhdsGT_gammaMeasure (lam a b p : ℝ) (hlam : 0 < lam)
    (ha : 0 < a) (hp : 0 < p) (hb : -b < lam / 2) :
    Tendsto (fun β ↦ (show FiniteMeasure ℝ from ⟨kummerMeasure lam a b p β, inferInstance⟩))
      (𝓝[>] 0) (𝓝 (show FiniteMeasure ℝ from ⟨gammaMeasure lam (a * p),
        ⟨(isProbabilityMeasure_gammaMeasure (a := lam) (r := a * p) hlam
          (mul_pos ha hp)).measure_univ.symm ▸ ENNReal.one_lt_top⟩⟩)) := by
  convert tendsto_finiteMeasure_kummerMeasure_nhdsGT_zero_right lam a b p hlam ha hp hb
  apply FiniteMeasure.toMeasure_injective; exact (kummerMeasure_p_zero b hlam ha hp).symm

/-- Weak convergence in `ProbabilityMeasure ℝ` of `K(lam, a, b; p, u i)` to `K(lam, a, b; p, 0)`. -/
theorem tendsto_probMeasure_kummerMeasure_nhdsGT_zero_right {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) {lam a b p : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (hp : 0 < p) (hb : -b < lam / 2) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = kummerMeasure lam a b p (u i))
    (hν : (ν : Measure ℝ) = kummerMeasure lam a b p 0) : Tendsto μs l (𝓝 ν) :=
  tendsto_probMeasure_of_tendsto_finiteMeasure
    ((tendsto_finiteMeasure_kummerMeasure_nhdsGT_zero_right
      lam a b p hlam ha hp hb).comp hu) hμs hν

/-- Weak convergence in `ProbabilityMeasure ℝ` of `K(lam, a, b; p, u i)` to `Ga(lam, a * p)`. -/
theorem tendsto_probMeasure_kummerMeasure_nhdsGT_gammaMeasure {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) {lam a b p : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (hp : 0 < p) (hb : -b < lam / 2) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = kummerMeasure lam a b p (u i))
    (hν : (ν : Measure ℝ) = gammaMeasure lam (a * p)) : Tendsto μs l (𝓝 ν) :=
  tendsto_probMeasure_kummerMeasure_nhdsGT_zero_right hu hlam ha hp hb hμs
    (hν.trans (kummerMeasure_p_zero b hlam ha hp).symm)

/-! ### Singular `\mathrm{K}` limit (`p → 0⁺`) -/

/-- `L¹` convergence of `kummerPDFReal lam a b β q` to `kummerPDFReal lam a b 0 q`. -/
theorem tendsto_l1_kummerPDFReal_nhdsGT_zero_left (lam a b q : ℝ) (hlam : lam < 0)
    (ha : 0 < a) (hq : 0 < q) (hb : -b < lam / 2) :
    Tendsto (fun β ↦ ∫ x, ‖kummerPDFReal lam a b β q x -
        kummerPDFReal lam a b 0 q x‖) (𝓝[>] 0) (𝓝 0) := by
  have hK₀_int : IntegrableOn (kummerKernel lam a b 0 q) (Ioi 0) :=
    (integrableOn_kummerKernel_Ioi_iff lam a b ha le_rfl hq.le).mpr
      (Or.inr (Or.inr ⟨rfl, hq, hb, hlam⟩))
  refine tendsto_l1_kummerPDFReal_of_dom lam (fun _ ↦ a) (fun _ ↦ b) (fun β ↦ β) (fun _ ↦ q)
    (integrable_kummerPDFReal lam a b 0 q)
    (fun _ hx ↦ kummerPDFReal_of_pos ha le_rfl hq.le hK₀_int hx)
    (fun _ hx ↦ kummerPDFReal_of_nonpos lam a b 0 q hx.le) ?_ hK₀_int ?_ ?_
    (setIntegral_Ioi_pos hK₀_int (fun x hx ↦ kummerKernel_pos lam a b 0 hq.le hx))
  · exact eventually_pos_nhdsGT.mono fun β hβ ↦ ⟨ha, hβ.le, hq.le,
      (integrableOn_kummerKernel_Ioi_iff lam a b ha hβ.le hq.le).mpr (Or.inl ⟨hβ, hq, hb⟩)⟩
  · refine eventually_pos_nhdsGT.mono fun β hβ x (hx : 0 < x) ↦ ?_
    rw [kummerKernel_of_pos lam a b β q hx, kummerKernel_of_pos lam a b 0 q hx,
      mul_zero, zero_mul, Real.exp_zero, mul_one]
    have hexp : Real.exp (-a * β * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_pos ha hβ, hx])
    rw [show x ^ (lam - 1) * (1 + q * x⁻¹) ^ (-b + lam / 2) =
      x ^ (lam - 1) * 1 * (1 + q * x⁻¹) ^ (-b + lam / 2) by rw [mul_one]]; gcongr
  · intro x (hx : 0 < x)
    have hc : Continuous fun β : ℝ ↦ Real.exp (-a * β * x) := by fun_prop
    have hexp : Tendsto (fun β : ℝ ↦ Real.exp (-a * β * x)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (((hexp.const_mul (x ^ (lam - 1))).mul_const _).congr' (Eventually.of_forall fun β ↦
      (kummerKernel_of_pos lam a b β q hx).symm)).trans (by
      rw [kummerKernel_of_pos lam a b 0 q hx, mul_zero, zero_mul, Real.exp_zero])

/-- Weak convergence in `FiniteMeasure ℝ` of `K(lam, a, b; β, q)` to `K(lam, a, b; 0, q)`. -/
theorem tendsto_finiteMeasure_kummerMeasure_nhdsGT_zero_left (lam a b q : ℝ) (hlam : lam < 0)
    (ha : 0 < a) (hq : 0 < q) (hb : -b < lam / 2) :
    Tendsto (fun β ↦ (show FiniteMeasure ℝ from ⟨kummerMeasure lam a b β q, inferInstance⟩))
      (𝓝[>] 0) (𝓝 (show FiniteMeasure ℝ from ⟨kummerMeasure lam a b 0 q, inferInstance⟩)) :=
  tendsto_finiteMeasure_kummer_of_l1 lam (fun _ ↦ a) (fun _ ↦ b) (fun β ↦ β) (fun _ ↦ q)
    (integrable_kummerPDFReal lam a b 0 q) (kummerPDFReal_nonneg lam a b 0 q)
    (kummerMeasure_eq_withDensity _ _ _ _ _) (kummerPDF_eq_ofReal _ _ _ _ _)
    (tendsto_l1_kummerPDFReal_nhdsGT_zero_left lam a b q hlam ha hq hb)

/-- Weak convergence in `ProbabilityMeasure ℝ` of `K(lam, a, b; u i, q)` to `K(lam, a, b; 0, q)`. -/
theorem tendsto_probMeasure_kummerMeasure_nhdsGT_zero_left {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) {lam a b q : ℝ} (hlam : lam < 0) (ha : 0 < a)
    (hq : 0 < q) (hb : -b < lam / 2) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = kummerMeasure lam a b (u i) q)
    (hν : (ν : Measure ℝ) = kummerMeasure lam a b 0 q) : Tendsto μs l (𝓝 ν) :=
  tendsto_probMeasure_of_tendsto_finiteMeasure
    ((tendsto_finiteMeasure_kummerMeasure_nhdsGT_zero_left
      lam a b q hlam ha hq hb).comp hu) hμs hν

/-- Weak convergence in `ProbabilityMeasure ℝ` of `K(lam, a, b; u i, 1)` to `Be'`. -/
theorem tendsto_probMeasure_kummerMeasure_nhdsGT_betaPrimeMeasure {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) {lam a b : ℝ} (hlam : lam < 0) (ha : 0 < a)
    (hb : -b < lam / 2) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) = kummerMeasure lam a b (u i) 1)
    (hν : (ν : Measure ℝ) = TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (-lam)) :
    Tendsto μs l (𝓝 ν) :=
  tendsto_probMeasure_kummerMeasure_nhdsGT_zero_left hu hlam ha zero_lt_one hb hμs
    (hν.trans (kummerMeasure_zero_one ha).symm)

end

end Papers.arxiv_2212_00963
