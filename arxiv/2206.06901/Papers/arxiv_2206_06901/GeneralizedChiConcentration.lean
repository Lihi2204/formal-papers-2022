module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey McGregor, Andy T. S. Wan,
   "Improving sampling efficacy on high dimensional distributions with thin high density regions
   using Conservative Hamiltonian Monte Carlo", arXiv:2206.06901v2,
   https://arxiv.org/abs/2206.06901, DOI: https://doi.org/10.1093/pnasnexus/pgag178. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential Thinning of the $p$-Generalized $\chi$ and $p$-Generalized Gaussian Distributions

Formalization of `SI.pdf` Section D (Lemma 1) and the thin-annulus concentration property of the
$p$-generalized $\chi$ and $p$-generalized Gaussian distributions (`CHMC-main.tex`, Section 2,
lines 159–171):

1. **$p$-Generalized $\chi$ and $p$-Generalized Gaussian laws**:
   - `pGenChiPDFReal`, `pGenChiPDF`, `pGenChiMeasure` matching
     $\pi_{d,p}(\xi) = I_{(0,\infty)}(\xi) p^{1 - d/p} \Gamma(d/p)^{-1} \xi^{d-1} e^{-\xi^p/p}$,
     identified with `TauCeti.Probability.generalizedGammaMeasure ((d : ℝ) / p) p (p ^ (1 / p))`.
   - `pGenGaussian1DPDFReal`, `pGenGaussian1DMeasure`, `pGenGaussianMeasure` matching the i.i.d.
     product density $\pi(\boldsymbol{x}) \propto \exp(-p^{-1}\|\boldsymbol{x}\|_p^p)$.
   - Exact pushforward identity `map_lpNormVec_pGenGaussianMeasure`:
     `Measure.map (lpNormVec d p) (pGenGaussianMeasure d p) = pGenChiMeasure d p` (via
     `TauCeti.Probability.gammaMeasure_conv_gammaMeasure` and `generalizedGammaMeasure`).
2. **Exponential thinning (`SI.pdf`, Section D, Lemma 1)**:
   - Explicit mode `xiStar d p = (d - 1)^{1/p}`, annulus `chiAnnulus d p ε`, curvature constant
     `chiA p`, inflection factor `chiB p`, and explicit thresholds `chiEpsLower d p` and
     `chiEpsUpper d p`.
   - Non-emptiness threshold `exists_chiEpsLower_lt_chiEpsUpper` proving
     `0 < chiEpsLower d p < chiEpsUpper d p` for all $p \ge 2$ and sufficiently large $d$.
   - Main ratio bound `pGenChi_annulus_ratio_le` and its $d$-dimensional i.i.d. $p$-generalized
     Gaussian corollary `pGenGaussian_annulus_ratio_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_06901

/-! ### 1. $p$-Generalized $\chi$ and $p$-Generalized Gaussian Distributions -/

section Distributions

/-- Real probability density function of the $p$-generalized $\chi$ distribution with $d$ degrees
of freedom (`CHMC-main.tex`, line 160):
$\pi_{d,p}(\xi) = I_{(0,\infty)}(\xi) p^{1 - d/p} \Gamma(d/p)^{-1} \xi^{d-1} \exp(-\xi^p/p)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def pGenChiPDFReal (d : ℕ) (p ξ : ℝ) : ℝ :=
  if 0 < ξ then
    p ^ (1 - (d : ℝ) / p) / Real.Gamma ((d : ℝ) / p) * ξ ^ ((d : ℝ) - 1) *
      Real.exp (-(ξ ^ p / p))
  else 0

/-- `ℝ≥0∞`-valued density of the $p$-generalized $\chi$ distribution. -/
@[expose, nolint defsWithUnderscore] noncomputable def pGenChiPDF (d : ℕ) (p ξ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (pGenChiPDFReal d p ξ)

/-- Borel probability measure of the $p$-generalized $\chi$ distribution on `ℝ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def pGenChiMeasure (d : ℕ) (p : ℝ) : Measure ℝ :=
  volume.withDensity (pGenChiPDF d p)

/-- One-dimensional $p$-generalized Gaussian real density on `ℝ`:
$\frac{p^{1 - 1/p}}{2\Gamma(1/p)} \exp(-|x|^p / p)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def pGenGaussian1DPDFReal (p x : ℝ) : ℝ :=
  p ^ (1 - 1 / p) / (2 * Real.Gamma (1 / p)) * Real.exp (-(|x| ^ p / p))

/-- One-dimensional $p$-generalized Gaussian measure on `ℝ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def pGenGaussian1DMeasure (p : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (pGenGaussian1DPDFReal p x))

/-- $d$-dimensional i.i.d. $p$-generalized Gaussian product measure on `Fin d → ℝ`
(`CHMC-main.tex`, line 169). -/
@[expose, nolint defsWithUnderscore]
noncomputable def pGenGaussianMeasure (d : ℕ) (p : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ pGenGaussian1DMeasure p

/-- The $\ell_p$ norm $\|\boldsymbol{x}\|_p = \bigl(\sum_{i=0}^{d-1} |x_i|^p\bigr)^{1/p}$ on
`Fin d → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lpNormVec (d : ℕ) (p : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, |x i| ^ p) ^ (1 / p)

theorem pGenChiPDFReal_eq_generalizedGammaPDFReal {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (ξ : ℝ) :
    pGenChiPDFReal d p ξ =
      TauCeti.Probability.generalizedGammaPDFReal ((d : ℝ) / p) p (p ^ (1 / p)) ξ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / p := div_pos (by exact_mod_cast hd) hp
  have hs_pos : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos hp _
  by_cases hξ : 0 < ξ
  · rw [pGenChiPDFReal]
    simp only [hξ, ↓reduceIte]
    rw [TauCeti.Probability.generalizedGammaPDFReal_of_pos hd_pos hp.ne' hs_pos hξ, abs_of_pos hp]
    have hexp_ac : (d : ℝ) / p * p - 1 = (d : ℝ) - 1 := by field_simp [hp.ne']
    have hpow_s : (p ^ (1 / p)) ^ p = p := by
      rw [← Real.rpow_mul hp.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    have hpow_frac : (ξ / p ^ (1 / p)) ^ p = ξ ^ p / p := by
      rw [Real.div_rpow hξ.le hs_pos.le, hpow_s]
    have hpow_d1 : (ξ / p ^ (1 / p)) ^ ((d : ℝ) - 1) =
        ξ ^ ((d : ℝ) - 1) / (p ^ (1 / p)) ^ ((d : ℝ) - 1) :=
      Real.div_rpow hξ.le hs_pos.le _
    have hs_pow_d : p ^ (1 / p) * (p ^ (1 / p)) ^ ((d : ℝ) - 1) = p ^ ((d : ℝ) / p) := by
      rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      congr 1
      ring
    have hcoeff : p / (p ^ (1 / p) * Real.Gamma ((d : ℝ) / p)) *
        (1 / (p ^ (1 / p)) ^ ((d : ℝ) - 1)) =
        p ^ (1 - (d : ℝ) / p) / Real.Gamma ((d : ℝ) / p) := by
      have hG : Real.Gamma ((d : ℝ) / p) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
      have hps : (p ^ (1 / p)) ^ ((d : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
      have hp1 : p ^ (1 - (d : ℝ) / p) = p / p ^ ((d : ℝ) / p) := by
        rw [Real.rpow_sub hp, Real.rpow_one]
      rw [hp1, ← hs_pow_d]
      field_simp [hs_pos.ne', hG, hps]
    rw [hexp_ac, hpow_frac, hpow_d1]
    calc
      p ^ (1 - (d : ℝ) / p) / Real.Gamma ((d : ℝ) / p) * ξ ^ ((d : ℝ) - 1) *
          Real.exp (-(ξ ^ p / p))
          = (p / (p ^ (1 / p) * Real.Gamma ((d : ℝ) / p)) *
              (1 / (p ^ (1 / p)) ^ ((d : ℝ) - 1))) *
              ξ ^ ((d : ℝ) - 1) * Real.exp (-(ξ ^ p / p)) := by rw [hcoeff]
      _ = p / (p ^ (1 / p) * Real.Gamma ((d : ℝ) / p)) *
            (ξ ^ ((d : ℝ) - 1) / (p ^ (1 / p)) ^ ((d : ℝ) - 1)) *
            Real.exp (-(ξ ^ p / p)) := by ring
  · have hle : ξ ≤ 0 := not_lt.mp hξ
    rw [pGenChiPDFReal]
    simp only [hξ, ↓reduceIte]
    rw [TauCeti.Probability.generalizedGammaPDFReal_of_nonpos hle]

theorem pGenChiMeasure_eq_generalizedGammaMeasure {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    pGenChiMeasure d p =
      TauCeti.Probability.generalizedGammaMeasure ((d : ℝ) / p) p (p ^ (1 / p)) := by
  rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [pGenChiPDF, TauCeti.Probability.generalizedGammaPDF_eq_ofReal,
    pGenChiPDFReal_eq_generalizedGammaPDFReal hd hp]

theorem isProbabilityMeasure_pGenChiMeasure {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (pGenChiMeasure d p) := by
  rw [pGenChiMeasure_eq_generalizedGammaMeasure hd hp]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure
    (div_pos (by exact_mod_cast hd) hp) hp.ne' (Real.rpow_pos_of_pos hp _)

@[fun_prop]
lemma measurable_pGenGaussian1DPDFReal (p : ℝ) : Measurable (pGenGaussian1DPDFReal p) := by
  unfold pGenGaussian1DPDFReal
  fun_prop

lemma pGenGaussian1DMeasure_map_abs {p : ℝ} (_hp : 0 < p) :
    (pGenGaussian1DMeasure p).map abs = pGenChiMeasure 1 p := by
  have hm_abs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  ext s hs
  rw [Measure.map_apply hm_abs hs, pGenGaussian1DMeasure, pGenChiMeasure,
    withDensity_apply _ (hs.preimage hm_abs), withDensity_apply _ hs]
  have h1D : ∀ x ≠ (0 : ℝ),
      ENNReal.ofReal (pGenGaussian1DPDFReal p x) =
        ENNReal.ofReal ((1 / 2 : ℝ) * pGenChiPDFReal 1 p |x|) := fun x hx ↦ by
    have hxa : 0 < |x| := abs_pos.mpr hx
    simp only [pGenGaussian1DPDFReal, pGenChiPDFReal, hxa, ↓reduceIte, Nat.cast_one,
      sub_self, Real.rpow_zero, mul_one]
    congr 1; ring
  have hsplit : ∀ f : ℝ → ℝ≥0∞, ∫⁻ x in abs ⁻¹' s, f x ∂volume =
      (∫⁻ x in (abs ⁻¹' s) ∩ Ioi 0, f x ∂volume) +
        ∫⁻ x in (abs ⁻¹' s) ∩ Iio 0, f x ∂volume := fun f ↦ by
    have hdisj : Disjoint ((abs ⁻¹' s) ∩ Ioi 0) ((abs ⁻¹' s) ∩ Iio 0) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (Set.disjoint_left.mpr fun _ (h1 : 0 < _) (h2 : _ < 0) ↦ lt_asymm h1 h2)
    have hunion : ((abs ⁻¹' s) ∩ Ioi 0) ∪ ((abs ⁻¹' s) ∩ Iio 0) = (abs ⁻¹' s) \ {0} := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio, Set.mem_sdiff,
        mem_singleton_iff]
      exact ⟨by rintro (⟨hx, h⟩ | ⟨hx, h⟩); exacts [⟨hx, h.ne'⟩, ⟨hx, h.ne⟩],
        fun ⟨hx, hne⟩ ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inr ⟨hx, h⟩) (fun h ↦ Or.inl ⟨hx, h⟩)⟩
    have hpart : abs ⁻¹' s = ((abs ⁻¹' s) \ {0}) ∪ ((abs ⁻¹' s) ∩ {0}) := by
      ext x; by_cases hx : x = 0 <;> simp [hx]
    have hdisj0 : Disjoint ((abs ⁻¹' s) \ {0}) ((abs ⁻¹' s) ∩ {0}) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.2
    have hnull : (volume : Measure ℝ) ((abs ⁻¹' s) ∩ {0}) = 0 :=
      measure_mono_null Set.inter_subset_right Real.volume_singleton
    have hdiff : ∫⁻ x in abs ⁻¹' s, f x ∂volume = ∫⁻ x in (abs ⁻¹' s) \ {0}, f x ∂volume := by
      conv_lhs => rw [hpart]
      rw [lintegral_union ((hs.preimage hm_abs).inter (measurableSet_singleton 0)) hdisj0,
        Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure, add_zero]
    rw [hdiff, ← hunion, lintegral_union ((hs.preimage hm_abs).inter measurableSet_Iio) hdisj]
  rw [hsplit]
  have hpos_int : ∫⁻ x in (abs ⁻¹' s) ∩ Ioi 0, ENNReal.ofReal (pGenGaussian1DPDFReal p x) ∂volume =
      ENNReal.ofReal (1 / 2) * ∫⁻ x in s ∩ Ioi 0, pGenChiPDF 1 p x ∂volume := by
    have hset : (abs ⁻¹' s) ∩ Ioi 0 = s ∩ Ioi 0 := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioi]
      exact ⟨fun ⟨hx, hpos⟩ ↦ ⟨by simpa [abs_of_pos hpos] using hx, hpos⟩,
        fun ⟨hx, hpos⟩ ↦ ⟨by simpa [abs_of_pos hpos] using hx, hpos⟩⟩
    rw [hset, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun x hx ↦ ?_
    rw [h1D x hx.2.ne', abs_of_pos hx.2, pGenChiPDF, ENNReal.ofReal_mul (by norm_num)]
  have hneg_int : ∫⁻ x in (abs ⁻¹' s) ∩ Iio 0, ENNReal.ofReal (pGenGaussian1DPDFReal p x) ∂volume =
      ENNReal.ofReal (1 / 2) * ∫⁻ x in s ∩ Ioi 0, pGenChiPDF 1 p x ∂volume := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg _
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' ((abs ⁻¹' s) ∩ Iio 0) = s ∩ Ioi 0 := by
      ext x; simp only [mem_preimage, mem_inter_iff, mem_Iio, mem_Ioi, abs_neg, neg_lt_zero]
      exact ⟨fun ⟨hx, hpos⟩ ↦ ⟨by simpa [abs_of_pos hpos] using hx, hpos⟩,
        fun ⟨hx, hpos⟩ ↦ ⟨by simpa [abs_of_pos hpos] using hx, hpos⟩⟩
    have hchg := hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun x ↦ ENNReal.ofReal (pGenGaussian1DPDFReal p x)) ((abs ⁻¹' s) ∩ Iio 0)
    rw [hpre] at hchg
    rw [← hchg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun x hx ↦ ?_
    rw [h1D (-x) (neg_ne_zero.mpr hx.2.ne'), abs_neg, abs_of_pos hx.2, pGenChiPDF,
      ENNReal.ofReal_mul (by norm_num)]
  have hhalf : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [hpos_int, hneg_int, ← two_mul, ← mul_assoc, hhalf, one_mul]
  have hsplit_chi : s = (s ∩ Ioi 0) ∪ (s ∩ Iic 0) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iic]
    exact ⟨fun hx ↦ (lt_or_ge 0 x).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hzero_iic : ∫⁻ x in s ∩ Iic 0, pGenChiPDF 1 p x ∂volume = 0 :=
    setLIntegral_eq_zero (hs.inter measurableSet_Iic) fun x hx ↦ by
      simp [pGenChiPDF, pGenChiPDFReal, not_lt.mpr hx.2]
  conv_rhs => rw [hsplit_chi]
  rw [lintegral_union (hs.inter measurableSet_Iic)
    (Disjoint.mono inter_subset_right inter_subset_right (Set.Ioi_disjoint_Iic le_rfl)),
    hzero_iic, add_zero]

lemma isProbabilityMeasure_pGenGaussian1DMeasure {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (pGenGaussian1DMeasure p) := by
  constructor
  have h := congrArg (fun m : Measure ℝ ↦ m univ) (pGenGaussian1DMeasure_map_abs hp)
  rw [Measure.map_apply continuous_abs.measurable MeasurableSet.univ, preimage_univ] at h
  rw [h]
  exact (isProbabilityMeasure_pGenChiMeasure le_rfl hp).measure_univ

lemma pGenGaussian1DMeasure_map_rpow_div {p : ℝ} (hp : 0 < p) :
    (pGenGaussian1DMeasure p).map (fun x : ℝ ↦ |x| ^ p / p) = gammaMeasure (1 / p) 1 := by
  have hfun : (fun x : ℝ ↦ |x| ^ p / p) =
      (fun y : ℝ ↦ (y / p ^ (1 / p)) ^ p) ∘ abs := by
    ext x
    rw [Function.comp_apply, Real.div_rpow (abs_nonneg x) (Real.rpow_pos_of_pos hp _).le,
      ← Real.rpow_mul hp.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hm_pow : Measurable (fun y : ℝ ↦ (y / p ^ (1 / p)) ^ p) := by fun_prop
  rw [hfun, ← Measure.map_map hm_pow continuous_abs.measurable, pGenGaussian1DMeasure_map_abs hp,
    pGenChiMeasure_eq_generalizedGammaMeasure le_rfl hp, Nat.cast_one]
  exact TauCeti.Probability.generalizedGammaMeasure_map_rpow (one_div_pos.mpr hp) hp.ne'
    (Real.rpow_pos_of_pos hp _)

lemma map_sum_abs_rpow_div_pGenGaussianMeasure (d : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    (pGenGaussianMeasure d p).map (fun x : Fin d → ℝ ↦ (∑ i : Fin d, |x i| ^ p) / p) =
      gammaMeasure ((d : ℝ) / p) 1 := by
  have : IsProbabilityMeasure (pGenGaussian1DMeasure p) :=
    isProbabilityMeasure_pGenGaussian1DMeasure hp
  induction d with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · have h1 : (fun x : Fin 1 → ℝ ↦ (∑ i : Fin 1, |x i| ^ p) / p) =
          (fun t : ℝ ↦ |t| ^ p / p) ∘ (fun x : Fin 1 → ℝ ↦ x 0) := by
        ext x; simp
      have hm1 : Measurable (fun t : ℝ ↦ |t| ^ p / p) := by fun_prop
      rw [h1, ← Measure.map_map hm1 (measurable_pi_apply 0)]
      have hproj : (pGenGaussianMeasure 1 p).map (fun x : Fin 1 → ℝ ↦ x 0) =
          pGenGaussian1DMeasure p :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ pGenGaussian1DMeasure p) 0).map_eq
      rw [hproj, pGenGaussian1DMeasure_map_rpow_div hp]
      simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have ihn := ih hn1
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
      have hmp : MeasurePreserving e (pGenGaussianMeasure (n + 1) p)
          ((pGenGaussian1DMeasure p).prod (pGenGaussianMeasure n p)) :=
        MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ pGenGaussian1DMeasure p) 0
      have hm1 : Measurable (fun t : ℝ ↦ |t| ^ p / p) := by fun_prop
      have hmn : Measurable (fun y : Fin n → ℝ ↦ (∑ i : Fin n, |y i| ^ p) / p) := by fun_prop
      have hadd : Measurable (fun uv : ℝ × ℝ ↦ uv.1 + uv.2) := by fun_prop
      have : IsProbabilityMeasure (pGenGaussianMeasure n p) := by
        unfold pGenGaussianMeasure; infer_instance
      have hsum : (fun x : Fin (n + 1) → ℝ ↦ (∑ i : Fin (n + 1), |x i| ^ p) / p) =
          (fun uv : ℝ × ℝ ↦ uv.1 + uv.2) ∘
            (Prod.map (fun t : ℝ ↦ |t| ^ p / p)
              (fun y : Fin n → ℝ ↦ (∑ i : Fin n, |y i| ^ p) / p)) ∘ e := by
        ext x
        simp only [Function.comp_apply, Prod.map_apply, e, MeasurableEquiv.piFinSuccAbove_apply,
          Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, Fin.succAbove_zero,
          Fin.sum_univ_succ]
        ring
      rw [hsum, ← Measure.map_map hadd ((hm1.prodMap hmn).comp e.measurable),
        ← Measure.map_map (hm1.prodMap hmn) e.measurable, hmp.map_eq,
        ← Measure.map_prod_map (pGenGaussian1DMeasure p) (pGenGaussianMeasure n p) hm1 hmn,
        pGenGaussian1DMeasure_map_rpow_div hp, ihn]
      change (gammaMeasure (1 / p) 1 ∗ gammaMeasure ((n : ℝ) / p) 1) = _
      rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure (one_div_pos.mpr hp)
        (div_pos (by exact_mod_cast hn1) hp) zero_lt_one]
      congr 1
      push_cast
      ring

/-- Exact pushforward identity (`CHMC-main.tex`, line 170, citing Richter 2007 Theorem 6):
for $d \ge 1$ and $p > 0$, the $\ell_p$ norm $\|\boldsymbol{x}\|_p$ of a $d$-dimensional i.i.d.
$p$-generalized Gaussian random vector has the $p$-generalized $\chi$ distribution $\pi_{d,p}$. -/
theorem map_lpNormVec_pGenGaussianMeasure {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    (pGenGaussianMeasure d p).map (lpNormVec d p) = pGenChiMeasure d p := by
  have hfun : lpNormVec d p =
      (fun y : ℝ ↦ p ^ (1 / p) * y ^ p⁻¹) ∘
        (fun x : Fin d → ℝ ↦ (∑ i : Fin d, |x i| ^ p) / p) := by
    ext x
    rw [Function.comp_apply, lpNormVec, one_div]
    have hnonneg : 0 ≤ ∑ i : Fin d, |x i| ^ p := Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [Real.div_rpow hnonneg hp.le]
    field_simp [(Real.rpow_pos_of_pos hp _).ne']
  have hm_out : Measurable (fun y : ℝ ↦ p ^ (1 / p) * y ^ p⁻¹) := by fun_prop
  have hm_in : Measurable (fun x : Fin d → ℝ ↦ (∑ i : Fin d, |x i| ^ p) / p) := by fun_prop
  rw [hfun, ← Measure.map_map hm_out hm_in,
    map_sum_abs_rpow_div_pGenGaussianMeasure d hd hp,
    pGenChiMeasure_eq_generalizedGammaMeasure hd hp,
    TauCeti.Probability.generalizedGammaMeasure_of_valid
      (div_pos (by exact_mod_cast hd) hp) hp.ne' (Real.rpow_pos_of_pos hp _)]

end Distributions

/-! ### 2. Exponential Thinning of $p$-Generalized $\chi$ (`SI.pdf`, Section D, Lemma 1) -/

section ExponentialThinning

/-- Mode $\xi^* := (d - 1)^{1/p}$ of $\pi_{d,p}$ (`SI.pdf`, Section D, Lemma 1). -/
@[expose, nolint defsWithUnderscore] noncomputable def xiStar (d : ℕ) (p : ℝ) : ℝ :=
  ((d : ℝ) - 1) ^ (1 / p)

/-- Thin annulus interval $\mathcal{I}_{d,p}(\epsilon) := [\xi^* - \epsilon, \xi^* + \epsilon]$.
-/
@[expose, nolint defsWithUnderscore] noncomputable def chiAnnulus (d : ℕ) (p ε : ℝ) : Set ℝ :=
  Set.Icc (xiStar d p - ε) (xiStar d p + ε)

/-- Curvature constant $a(p)$ from `SI.pdf` Section D, Lemma 1: $a(2) = 1$ and
$a(p) = \bigl(\frac{(p - 1)(p - 2)}{2}\bigr)^{2/p} \frac{p}{p - 2}$ for $p > 2$. -/
@[expose, nolint defsWithUnderscore] noncomputable def chiA (p : ℝ) : ℝ :=
  if p = 2 then 1 else (((p - 1) * (p - 2)) / 2) ^ (2 / p) * (p / (p - 2))

/-- Auxiliary peak ratio $b(p) := \bigl(\frac{2}{(p - 1)(p - 2)}\bigr)^{1/p}$ from `SI.pdf`
Section D, Lemma 1. -/
@[expose, nolint defsWithUnderscore] noncomputable def chiB (p : ℝ) : ℝ :=
  (2 / ((p - 1) * (p - 2))) ^ (1 / p)

/-- Lower threshold $\epsilon_{d,p}^- = 2\sqrt{2/p}(d - 1)^{1/p - 1/2}$ from `SI.pdf`
Section D, p. 4. -/
@[expose, nolint defsWithUnderscore] noncomputable def chiEpsLower (d : ℕ) (p : ℝ) : ℝ :=
  2 * Real.sqrt (2 / p) * ((d : ℝ) - 1) ^ (1 / p - 1 / 2)

/-- Upper threshold $\epsilon_{d,p}^+$ from `SI.pdf` Section D, p. 4. -/
@[expose, nolint defsWithUnderscore] noncomputable def chiEpsUpper (d : ℕ) (p : ℝ) : ℝ :=
  if p = 2 then ((d : ℝ) - 1) ^ (1 / 2 : ℝ)
  else if p < 3 then ((d : ℝ) - 1) ^ (1 / p) * min 1 (2 * (chiB p - 1))
  else if p = 3 then ((d : ℝ) - 1) ^ (1 / 3 : ℝ)
  else ((d : ℝ) - 1) ^ (1 / p) * min 1 (2 * (1 - chiB p))

lemma xiStar_pos {d : ℕ} (hd : 2 ≤ d) (p : ℝ) : 0 < xiStar d p := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact Real.rpow_pos_of_pos hd1 _

lemma chiA_one_le {p : ℝ} (hp : 2 ≤ p) : 1 ≤ chiA p := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp [chiA]
  · rw [chiA]
    simp only [hp2.ne', ↓reduceIte]
    have hp1 : 0 < p - 1 := by linarith
    have hp2' : 0 < p - 2 := by linarith
    have hp0 : 0 < p := by linarith
    have hbase : 0 < ((p - 1) * (p - 2)) / 2 := by positivity
    have hpos : 0 < (((p - 1) * (p - 2)) / 2) ^ (2 / p) * (p / (p - 2)) := by positivity
    suffices h : 1 ≤ ((((p - 1) * (p - 2)) / 2) ^ (2 / p) * (p / (p - 2))) ^ p by
      by_contra hlt
      push Not at hlt
      have : ((((p - 1) * (p - 2)) / 2) ^ (2 / p) * (p / (p - 2))) ^ p < 1 :=
        Real.rpow_lt_one hpos.le hlt (by linarith)
      linarith
    rw [Real.mul_rpow (Real.rpow_nonneg hbase.le _) (by positivity), ← Real.rpow_mul hbase.le,
      div_mul_cancel₀ 2 hp0.ne', Real.rpow_two, Real.div_rpow hp0.le hp2'.le]
    have hpow_num : p ^ p = p ^ 2 * p ^ (p - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hp0, add_sub_cancel]
    have hpow_den : (p - 2) ^ p = (p - 2) ^ 2 * (p - 2) ^ (p - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hp2', add_sub_cancel]
    have hratio_ge : 1 ≤ p ^ (p - 2) / (p - 2) ^ (p - 2) := by
      rw [one_le_div (Real.rpow_pos_of_pos hp2' _)]
      exact Real.rpow_le_rpow hp2'.le (by linarith) hp2'.le
    have hquad_ge : 4 ≤ (p - 1) ^ 2 * p ^ 2 := by nlinarith
    have hpow_p :
        p ^ p / (p - 2) ^ p = (p ^ 2 / (p - 2) ^ 2) * (p ^ (p - 2) / (p - 2) ^ (p - 2)) := by
      rw [hpow_num, hpow_den, div_mul_div_comm]
    rw [hpow_p]
    have hsimp : (((p - 1) * (p - 2)) / 2) ^ 2 * (p ^ 2 / (p - 2) ^ 2) =
        ((p - 1) ^ 2 * p ^ 2) / 4 := by
      field_simp [hp2'.ne']; norm_num
    calc
      1 ≤ ((p - 1) ^ 2 * p ^ 2) / 4 * 1 := by linarith
      _ ≤ ((p - 1) ^ 2 * p ^ 2) / 4 * (p ^ (p - 2) / (p - 2) ^ (p - 2)) :=
            mul_le_mul_of_nonneg_left hratio_ge (by positivity)
      _ = (((p - 1) * (p - 2)) / 2) ^ 2 *
            (p ^ 2 / (p - 2) ^ 2 * (p ^ (p - 2) / (p - 2) ^ (p - 2))) := by
            rw [← hsimp]; ring

lemma chiB_gt_one {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3) : 1 < chiB p := by
  have hden : 0 < (p - 1) * (p - 2) := by nlinarith
  have hden2 : (p - 1) * (p - 2) < 2 := by nlinarith
  have hfrac : 1 < 2 / ((p - 1) * (p - 2)) := (one_lt_div hden).mpr hden2
  exact Real.one_lt_rpow hfrac (one_div_pos.mpr (by linarith))

lemma chiB_lt_one {p : ℝ} (hp3 : 3 < p) : chiB p < 1 := by
  have hden : 0 < (p - 1) * (p - 2) := by nlinarith
  have hden2 : 2 < (p - 1) * (p - 2) := by nlinarith
  have hfrac : 2 / ((p - 1) * (p - 2)) < 1 := (div_lt_one hden).mpr hden2
  exact Real.rpow_lt_one (by positivity) hfrac (one_div_pos.mpr (by linarith))

lemma chiEpsLower_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) : 0 < chiEpsLower d p := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsqrt : 0 < Real.sqrt (2 / p) := Real.sqrt_pos.mpr (by positivity)
  have hpow : 0 < ((d : ℝ) - 1) ^ (1 / p - 1 / 2) := Real.rpow_pos_of_pos hd1 _
  unfold chiEpsLower
  positivity

lemma chiEpsUpper_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) : 0 < chiEpsUpper d p := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold chiEpsUpper
  split_ifs with h2 h3 h3eq
  · exact Real.rpow_pos_of_pos hd1 _
  · have hb : 1 < chiB p := chiB_gt_one (lt_of_le_of_ne hp (Ne.symm h2)) h3
    have hmin : 0 < min 1 (2 * (chiB p - 1)) := lt_min zero_lt_one (by linarith)
    exact mul_pos (Real.rpow_pos_of_pos hd1 _) hmin
  · exact Real.rpow_pos_of_pos hd1 _
  · have hp3 : 3 < p := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h3eq)
    have hb : chiB p < 1 := chiB_lt_one hp3
    have hmin : 0 < min 1 (2 * (1 - chiB p)) := lt_min zero_lt_one (by linarith)
    exact mul_pos (Real.rpow_pos_of_pos hd1 _) hmin

lemma chiEpsUpper_le_xiStar {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    chiEpsUpper d p ≤ xiStar d p := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold chiEpsUpper xiStar
  split_ifs with h2 h3 h3eq
  · subst h2; norm_num
  · exact mul_le_of_le_one_right (Real.rpow_nonneg hd1.le _) (min_le_left _ _)
  · subst h3eq; norm_num
  · exact mul_le_of_le_one_right (Real.rpow_nonneg hd1.le _) (min_le_left _ _)

/-- Non-emptiness threshold for `SI.pdf` Lemma 1: for every $p \ge 2$, there exists $D \ge 2$ such
that for all $d \ge D$, the admissible annulus-width interval $(\epsilon_{d,p}^-, \epsilon_{d,p}^+)$
is nonempty (`0 < chiEpsLower d p < chiEpsUpper d p`). -/
theorem exists_chiEpsLower_lt_chiEpsUpper {p : ℝ} (hp : 2 ≤ p) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d : ℕ, D ≤ d → chiEpsLower d p < chiEpsUpper d p := by
  let c : ℝ :=
    if p = 2 then 1
    else if p < 3 then min 1 (2 * (chiB p - 1))
    else if p = 3 then 1
    else min 1 (2 * (1 - chiB p))
  have hc_pos : 0 < c := by
    dsimp [c]
    split_ifs with h2 h3 h3eq
    · norm_num
    · exact lt_min zero_lt_one (by linarith [chiB_gt_one (lt_of_le_of_ne hp (Ne.symm h2)) h3])
    · norm_num
    · exact lt_min zero_lt_one
        (by linarith [chiB_lt_one (lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h3eq))])
  let M : ℝ := 2 * Real.sqrt (2 / p) / c
  obtain ⟨N, hN⟩ := exists_nat_gt (M ^ 2 + 1)
  refine ⟨max 2 N, le_max_left _ _, fun d hd ↦ ?_⟩
  have hd2 : 2 ≤ d := (le_max_left 2 N).trans hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hdN : M ^ 2 < (d : ℝ) - 1 := by
    have hle : (N : ℝ) ≤ d := by exact_mod_cast (le_max_right 2 N).trans hd
    linarith
  have hsqrt_gt : M < Real.sqrt ((d : ℝ) - 1) := by
    have hM_nonneg : 0 ≤ M := by positivity
    rw [← Real.sqrt_sq hM_nonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg M) hdN
  have hrhs : 2 * Real.sqrt (2 / p) < c * ((d : ℝ) - 1) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow] at hsqrt_gt
    dsimp [M] at hsqrt_gt
    rwa [div_lt_iff₀' hc_pos] at hsqrt_gt
  have hup_eq : chiEpsUpper d p = ((d : ℝ) - 1) ^ (1 / p) * c := by
    unfold chiEpsUpper
    dsimp [c]
    split_ifs with h2 h3 h3eq <;> simp [*]
  rw [chiEpsLower, hup_eq]
  have hsplit : ((d : ℝ) - 1) ^ (1 / p - 1 / 2) =
      ((d : ℝ) - 1) ^ (1 / p) / ((d : ℝ) - 1) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_sub hd1]
  rw [hsplit]
  have hpos_half : 0 < ((d : ℝ) - 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hd1 _
  have hpos_p : 0 < ((d : ℝ) - 1) ^ (1 / p) := Real.rpow_pos_of_pos hd1 _
  calc
    2 * Real.sqrt (2 / p) * (((d : ℝ) - 1) ^ (1 / p) / ((d : ℝ) - 1) ^ (1 / 2 : ℝ))
        = (2 * Real.sqrt (2 / p)) / ((d : ℝ) - 1) ^ (1 / 2 : ℝ) * ((d : ℝ) - 1) ^ (1 / p) := by
          ring
    _ < c * ((d : ℝ) - 1) ^ (1 / p) := by
          gcongr
          exact (div_lt_iff₀ hpos_half).mpr hrhs
    _ = ((d : ℝ) - 1) ^ (1 / p) * c := by ring

private noncomputable def chiAlpha (d : ℕ) (p : ℝ) : ℝ :=
  if p = 2 then 1 else chiA p * ((d : ℝ) - 1) ^ (1 - 2 / p)

private noncomputable def chiBeta (d : ℕ) (p ε : ℝ) : ℝ :=
  if p = 2 then 2
  else if p = 3 then 3 * ((d : ℝ) - 1) ^ (1 / 3 : ℝ) + ε
  else p * ((d : ℝ) - 1) ^ (1 - 2 / p)

private lemma chiAlpha_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) : 0 < chiAlpha d p := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold chiAlpha
  split_ifs with h2
  · norm_num
  · have := chiA_one_le hp
    positivity

private lemma chiBeta_pos {d : ℕ} (hd : 2 ≤ d) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    0 < chiBeta d p ε := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold chiBeta
  split_ifs with h2 h3
  · norm_num
  · positivity
  · positivity

private noncomputable def chiLogDensity (d : ℕ) (p ξ : ℝ) : ℝ :=
  ((d : ℝ) - 1) * Real.log ξ - ξ ^ p / p

private lemma pGenChiPDFReal_eq_const_mul_exp_chiLogDensity {d : ℕ} (p : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    pGenChiPDFReal d p ξ =
      (p ^ (1 - (d : ℝ) / p) / Real.Gamma ((d : ℝ) / p)) * Real.exp (chiLogDensity d p ξ) := by
  rw [pGenChiPDFReal]
  simp only [hξ, ↓reduceIte]
  rw [chiLogDensity, Real.exp_sub, Real.exp_neg, ← div_eq_mul_inv, mul_comm ((d : ℝ) - 1),
    Real.exp_mul, Real.exp_log hξ]
  ring

private lemma hasDerivAt_chiLogDensity (d : ℕ) {p ξ : ℝ} (hp : p ≠ 0) (hξ : 0 < ξ) :
    HasDerivAt (chiLogDensity d p) (((d : ℝ) - 1) / ξ - ξ ^ (p - 1)) ξ := by
  unfold chiLogDensity
  have hlog := (Real.hasDerivAt_log hξ.ne').const_mul ((d : ℝ) - 1)
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ p / p) (p * ξ ^ (p - 1) / p) ξ :=
    (Real.hasDerivAt_rpow_const (Or.inl hξ.ne') (p := p)).div_const p
  convert hlog.sub hrpow using 1
  field_simp [hp]

private lemma hasDerivAt_chiLogDensityDeriv (d : ℕ) {p ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun t ↦ ((d : ℝ) - 1) / t - t ^ (p - 1))
      (-(((d : ℝ) - 1) / ξ ^ 2 + (p - 1) * ξ ^ (p - 2))) ξ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ((d : ℝ) - 1) / t) (-(((d : ℝ) - 1) / ξ ^ 2)) ξ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hξ.ne').const_mul ((d : ℝ) - 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1) * ξ ^ (p - 2)) ξ := by
    simpa [show p - 1 - 1 = p - 2 by ring] using
      Real.hasDerivAt_rpow_const (Or.inl hξ.ne') (p := p - 1)
  convert h1.sub h2 using 1
  ring

private lemma chiLogDensity_second_deriv_upper {d : ℕ} (hd : 2 ≤ d) {p ξ : ℝ} (hp : 2 ≤ p)
    (hξ : 0 < ξ) :
    chiAlpha d p ≤ ((d : ℝ) - 1) / ξ ^ 2 + (p - 1) * ξ ^ (p - 2) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp only [chiAlpha, ↓reduceIte, sub_self, Real.rpow_zero, mul_one]
    have hnonneg : 0 ≤ ((d : ℝ) - 1) / ξ ^ 2 := by positivity
    linarith
  · rw [chiAlpha, chiA]
    simp only [hp2.ne', ↓reduceIte]
    have hp0 : p ≠ 0 := by linarith
    have hp_pos : 0 < p := by linarith
    have hp2_pos : 0 < p - 2 := by linarith
    let w₁ : ℝ := (p - 2) / p
    let w₂ : ℝ := 2 / p
    let x₁ : ℝ := (p / (p - 2)) * ((d : ℝ) - 1) / ξ ^ 2
    let x₂ : ℝ := (p / 2) * (p - 1) * ξ ^ (p - 2)
    have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) hp_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg zero_le_two hp_pos.le
    have hwsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hp0]; ring
    have hx₁ : 0 ≤ x₁ := by dsimp [x₁]; positivity
    have hx₂ : 0 ≤ x₂ := mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (Real.rpow_nonneg hξ.le _)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hx₁ hx₂ hwsum
    have harith : w₁ * x₁ + w₂ * x₂ = ((d : ℝ) - 1) / ξ ^ 2 + (p - 1) * ξ ^ (p - 2) := by
      dsimp [w₁, w₂, x₁, x₂]
      field_simp [hp0, hp2_pos.ne']
    have hgeom : x₁ ^ w₁ * x₂ ^ w₂ =
        (((p - 1) * (p - 2) / 2) ^ (2 / p) * (p / (p - 2))) * ((d : ℝ) - 1) ^ (1 - 2 / p) := by
      have hx₁_eq : x₁ = (p / (p - 2) * ((d : ℝ) - 1)) * ξ ^ (-2 : ℝ) := by
        dsimp [x₁]; rw [Real.rpow_neg hξ.le, Real.rpow_two]; ring
      have hx₂_eq : x₂ = (p * (p - 1) / 2) * ξ ^ (p - 2) := by dsimp [x₂]; ring
      have hc₂ : 0 ≤ p * (p - 1) / 2 := by nlinarith
      rw [hx₁_eq, hx₂_eq,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hξ.le _),
        Real.mul_rpow hc₂ (Real.rpow_nonneg hξ.le _),
        ← Real.rpow_mul hξ.le, ← Real.rpow_mul hξ.le]
      have hξ_cancel : ξ ^ ((-2 : ℝ) * w₁) * ξ ^ ((p - 2) * w₂) = 1 := by
        rw [← Real.rpow_add hξ]
        have hexp : (-2 : ℝ) * w₁ + (p - 2) * w₂ = 0 := by
          dsimp [w₁, w₂]; field_simp [hp0]; ring
        rw [hexp, Real.rpow_zero]
      have hw₁_eq : w₁ = 1 - 2 / p := by dsimp [w₁]; field_simp [hp0]
      calc
        ((p / (p - 2) * ((d : ℝ) - 1)) ^ w₁ * ξ ^ ((-2 : ℝ) * w₁)) *
            ((p * (p - 1) / 2) ^ w₂ * ξ ^ ((p - 2) * w₂))
            = (p / (p - 2) * ((d : ℝ) - 1)) ^ w₁ * (p * (p - 1) / 2) ^ w₂ *
                (ξ ^ ((-2 : ℝ) * w₁) * ξ ^ ((p - 2) * w₂)) := by ring
        _ = (p / (p - 2) * ((d : ℝ) - 1)) ^ w₁ * (p * (p - 1) / 2) ^ w₂ := by
              rw [hξ_cancel, mul_one]
        _ = (p / (p - 2)) ^ w₁ * ((d : ℝ) - 1) ^ w₁ * (p * (p - 1) / 2) ^ w₂ := by
              rw [Real.mul_rpow (by positivity) hd1.le]
        _ = ((p / (p - 2)) ^ w₁ * (p / (p - 2)) ^ w₂) *
              (((p - 1) * (p - 2) / 2) ^ w₂) * ((d : ℝ) - 1) ^ (1 - 2 / p) := by
              have hsplit2 : p * (p - 1) / 2 = (p / (p - 2)) * ((p - 1) * (p - 2) / 2) := by
                field_simp [hp2_pos.ne']
              have hc₃ : 0 ≤ (p - 1) * (p - 2) / 2 := by nlinarith
              rw [hsplit2, Real.mul_rpow (by positivity) hc₃, hw₁_eq]
              ring
        _ = ((p / (p - 2)) ^ (w₁ + w₂) * ((p - 1) * (p - 2) / 2) ^ w₂) *
              ((d : ℝ) - 1) ^ (1 - 2 / p) := by
              rw [← Real.rpow_add (div_pos hp_pos hp2_pos)]
        _ = (((p - 1) * (p - 2) / 2) ^ (2 / p) * (p / (p - 2))) *
              ((d : ℝ) - 1) ^ (1 - 2 / p) := by
              rw [hwsum, Real.rpow_one]; dsimp [w₂]; ring
    rw [harith, hgeom] at hamgm
    exact hamgm

private lemma chiLogDensity_second_deriv_lower_case_two {d : ℕ} (hd : 2 ≤ d)
    {ξ : ℝ} (hξ : xiStar d 2 ≤ ξ) :
    ((d : ℝ) - 1) / ξ ^ 2 + (2 - 1 : ℝ) * ξ ^ ((2 : ℝ) - 2) ≤ chiBeta d 2 1 := by
  have hxi : 0 < xiStar d 2 := xiStar_pos hd 2
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsq : xiStar d 2 ^ 2 = (d : ℝ) - 1 := by
    rw [xiStar, ← Real.rpow_two, ← Real.rpow_mul hd1.le]
    norm_num
  have h1 : ((d : ℝ) - 1) / ξ ^ 2 ≤ ((d : ℝ) - 1) / (xiStar d 2) ^ 2 := by gcongr
  rw [hsq, div_self hd1.ne'] at h1
  simp only [chiBeta, ↓reduceIte, sub_self, Real.rpow_zero, mul_one]
  linarith

private lemma chiLogDensity_second_deriv_lower_case_three {d : ℕ} (hd : 2 ≤ d) {ε ξ : ℝ}
    (_hε : 0 < ε) (hξ1 : xiStar d 3 ≤ ξ) (hξ2 : ξ ≤ xiStar d 3 + ε / 2) :
    ((d : ℝ) - 1) / ξ ^ 2 + (3 - 1 : ℝ) * ξ ^ ((3 : ℝ) - 2) ≤ chiBeta d 3 ε := by
  have hxi : 0 < xiStar d 3 := xiStar_pos hd 3
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsq : (xiStar d 3) ^ 2 = ((d : ℝ) - 1) ^ (2 / 3 : ℝ) := by
    rw [xiStar, ← Real.rpow_two, ← Real.rpow_mul hd1.le]
    norm_num
  have h1 : ((d : ℝ) - 1) / ξ ^ 2 ≤ ((d : ℝ) - 1) / (xiStar d 3) ^ 2 := by gcongr
  have hdiv : ((d : ℝ) - 1) / (xiStar d 3) ^ 2 = ((d : ℝ) - 1) ^ (1 / 3 : ℝ) := by
    rw [hsq]
    conv_lhs => lhs; rw [← Real.rpow_one ((d : ℝ) - 1)]
    rw [← Real.rpow_sub hd1]
    norm_num
  have h32 : ξ ^ ((3 : ℝ) - 2) = ξ := by
    have : (3 : ℝ) - 2 = 1 := by norm_num
    rw [this, Real.rpow_one]
  rw [h32]
  have hbeta : chiBeta d 3 ε = 3 * ((d : ℝ) - 1) ^ (1 / 3 : ℝ) + ε := by
    rw [chiBeta]; norm_num
  rw [hbeta]
  have h2ξ : (3 - 1 : ℝ) * ξ ≤ 2 * ((d : ℝ) - 1) ^ (1 / 3 : ℝ) + ε := by
    have : xiStar d 3 = ((d : ℝ) - 1) ^ (1 / 3 : ℝ) := rfl
    linarith
  linarith

private lemma hasDerivAt_chiSecondDerivNeg {d : ℕ} {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ ((d : ℝ) - 1) / x ^ 2 + (p - 1) * x ^ (p - 2))
      (-2 * ((d : ℝ) - 1) / t ^ 3 + (p - 1) * (p - 2) * t ^ (p - 3)) t := by
  have hd1_t : HasDerivAt (fun x : ℝ ↦ ((d : ℝ) - 1) / x ^ 2) (-2 * ((d : ℝ) - 1) / t ^ 3) t := by
    have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-((2 : ℕ) * t ^ (2 - 1)) / (t ^ 2) ^ 2) t :=
      (hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')
    convert hinv.const_mul ((d : ℝ) - 1) using 1
    · ext x; simp [div_eq_mul_inv]
    · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [ht.ne']
  have hd2_t : HasDerivAt (fun x : ℝ ↦ (p - 1) * x ^ (p - 2))
      ((p - 1) * (p - 2) * t ^ (p - 3)) t := by
    have hr := (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := p - 2)).const_mul (p - 1)
    convert hr using 1
    ring_nf
  exact hd1_t.add hd2_t

private lemma chiSecondDerivNeg_xiStar {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ≠ 0) :
    ((d : ℝ) - 1) / (xiStar d p) ^ 2 + (p - 1) * (xiStar d p) ^ (p - 2) =
      p * ((d : ℝ) - 1) ^ (1 - 2 / p) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : ((d : ℝ) - 1) / (xiStar d p) ^ 2 = ((d : ℝ) - 1) ^ (1 - 2 / p) := by
    dsimp [xiStar]
    rw [← Real.rpow_two, ← Real.rpow_mul hd1.le]
    conv_lhs => lhs; rw [← Real.rpow_one ((d : ℝ) - 1)]
    rw [← Real.rpow_sub hd1]
    congr 1; ring
  have h2 : (xiStar d p) ^ (p - 2) = ((d : ℝ) - 1) ^ (1 - 2 / p) := by
    dsimp [xiStar]
    rw [← Real.rpow_mul hd1.le]
    congr 1; field_simp [hp]
  rw [h1, h2]
  ring

private lemma chiLogDensity_second_deriv_lower_case_mid {d : ℕ} (hd : 2 ≤ d) {p ξ : ℝ}
    (hp2 : 2 < p) (hp3 : p < 3) (hξ1 : xiStar d p ≤ ξ) (hξ2 : ξ ≤ chiB p * xiStar d p) :
    ((d : ℝ) - 1) / ξ ^ 2 + (p - 1) * ξ ^ (p - 2) ≤ p * ((d : ℝ) - 1) ^ (1 - 2 / p) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hxi : 0 < xiStar d p := xiStar_pos hd p
  let g : ℝ → ℝ := fun t ↦ ((d : ℝ) - 1) / t ^ 2 + (p - 1) * t ^ (p - 2)
  have hg_anti : AntitoneOn g (Set.Icc (xiStar d p) (chiB p * xiStar d p)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · refine ContinuousOn.add (continuousOn_const.div (by fun_prop) fun t ht ↦ ?_)
        (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
          Or.inl (hxi.trans_le ht.1).ne'))
      exact pow_ne_zero 2 (hxi.trans_le ht.1).ne'
    · refine DifferentiableOn.add (DifferentiableOn.div (differentiableOn_const _) (by fun_prop)
        fun t ht ↦ ?_) fun t ht ↦ ?_
      · rw [interior_Icc] at ht; exact pow_ne_zero 2 (hxi.trans ht.1).ne'
      · rw [interior_Icc] at ht
        exact ((Real.differentiableAt_rpow_const_of_ne _ (hxi.trans ht.1).ne').const_mul
          (p - 1)).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := hxi.trans ht.1
      dsimp only [g]
      rw [(hasDerivAt_chiSecondDerivNeg ht_pos).deriv]
      have hden : 0 < (p - 1) * (p - 2) := by nlinarith
      have hbp : (chiB p * xiStar d p) ^ p = 2 * ((d : ℝ) - 1) / ((p - 1) * (p - 2)) := by
        rw [Real.mul_rpow (by unfold chiB; positivity) hxi.le, chiB, xiStar,
          ← Real.rpow_mul (div_nonneg zero_le_two hden.le), ← Real.rpow_mul hd1.le]
        simp only [one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
        ring
      have hmul : (p - 1) * (p - 2) * t ^ p ≤ 2 * ((d : ℝ) - 1) :=
        (le_div_iff₀' hden).mp (hbp ▸ Real.rpow_le_rpow ht_pos.le ht.2.le (by linarith))
      have hfact : -2 * ((d : ℝ) - 1) / t ^ 3 + (p - 1) * (p - 2) * t ^ (p - 3) =
          t ^ (-3 : ℝ) * ((p - 1) * (p - 2) * t ^ p - 2 * ((d : ℝ) - 1)) := by
        rw [show p - 3 = (-3 : ℝ) + p by ring, Real.rpow_add ht_pos,
          show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
        field_simp [ht_pos.ne']
        ring
      rw [hfact]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht_pos.le _) (by linarith)
  exact (hg_anti ⟨le_rfl, by nlinarith [chiB_gt_one hp2 hp3]⟩ ⟨hξ1, hξ2⟩ hξ1).trans_eq
    (chiSecondDerivNeg_xiStar hd (by linarith))

private lemma chiLogDensity_second_deriv_lower_case_gt3 {d : ℕ} (hd : 2 ≤ d) {p ξ : ℝ}
    (hp3 : 3 < p) (hξ1 : chiB p * xiStar d p ≤ ξ) (hξ2 : ξ ≤ xiStar d p) :
    ((d : ℝ) - 1) / ξ ^ 2 + (p - 1) * ξ ^ (p - 2) ≤ p * ((d : ℝ) - 1) ^ (1 - 2 / p) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hxi : 0 < xiStar d p := xiStar_pos hd p
  have hden : 0 < (p - 1) * (p - 2) := by nlinarith
  have hBpos : 0 < chiB p := Real.rpow_pos_of_pos (div_pos zero_lt_two hden) _
  let g : ℝ → ℝ := fun t ↦ ((d : ℝ) - 1) / t ^ 2 + (p - 1) * t ^ (p - 2)
  have hg_mono : MonotoneOn g (Set.Icc (chiB p * xiStar d p) (xiStar d p)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · refine ContinuousOn.add (continuousOn_const.div (by fun_prop) fun t ht ↦ ?_)
        (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
          Or.inl (lt_of_lt_of_le (mul_pos hBpos hxi) ht.1).ne'))
      exact pow_ne_zero 2 (lt_of_lt_of_le (mul_pos hBpos hxi) ht.1).ne'
    · refine DifferentiableOn.add (DifferentiableOn.div (differentiableOn_const _) (by fun_prop)
        fun t ht ↦ ?_) fun t ht ↦ ?_
      · rw [interior_Icc] at ht; exact pow_ne_zero 2 ((mul_pos hBpos hxi).trans ht.1).ne'
      · rw [interior_Icc] at ht
        exact ((Real.differentiableAt_rpow_const_of_ne _
          ((mul_pos hBpos hxi).trans ht.1).ne').const_mul (p - 1)).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := (mul_pos hBpos hxi).trans ht.1
      dsimp only [g]
      rw [(hasDerivAt_chiSecondDerivNeg ht_pos).deriv]
      have hbp : (chiB p * xiStar d p) ^ p = 2 * ((d : ℝ) - 1) / ((p - 1) * (p - 2)) := by
        rw [Real.mul_rpow hBpos.le hxi.le, chiB, xiStar,
          ← Real.rpow_mul (div_nonneg zero_le_two hden.le), ← Real.rpow_mul hd1.le]
        simp only [one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
        ring
      have hmul : 2 * ((d : ℝ) - 1) ≤ (p - 1) * (p - 2) * t ^ p :=
        (div_le_iff₀' hden).mp
          (hbp ▸ Real.rpow_le_rpow (mul_pos hBpos hxi).le ht.1.le (by linarith))
      have hfact : -2 * ((d : ℝ) - 1) / t ^ 3 + (p - 1) * (p - 2) * t ^ (p - 3) =
          t ^ (-3 : ℝ) * ((p - 1) * (p - 2) * t ^ p - 2 * ((d : ℝ) - 1)) := by
        rw [show p - 3 = (-3 : ℝ) + p by ring, Real.rpow_add ht_pos,
          show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
        field_simp [ht_pos.ne']
        ring
      rw [hfact]
      exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) (by linarith)
  exact (hg_mono ⟨hξ1, hξ2⟩ ⟨by nlinarith [chiB_lt_one hp3], le_rfl⟩ hξ2).trans_eq
    (chiSecondDerivNeg_xiStar hd (by linarith))

private lemma chiLogDensity_sub_xiStar_eq {d : ℕ} (hd : 2 ≤ d) {p ξ : ℝ} (hp : 2 ≤ p)
    (hξ : 0 < ξ) :
    chiLogDensity d p ξ - chiLogDensity d p (xiStar d p) =
      ∫ t in xiStar d p..ξ,
        (ξ - t) * (-(((d : ℝ) - 1) / t ^ 2 + (p - 1) * t ^ (p - 2))) := by
  let x₀ := xiStar d p
  have hx₀ : 0 < x₀ := xiStar_pos hd p
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hp0 : p ≠ 0 := by linarith
  have hF'0 : ((d : ℝ) - 1) / x₀ - x₀ ^ (p - 1) = 0 := by
    dsimp [x₀, xiStar]
    have h1 : (((d : ℝ) - 1) ^ (1 / p)) ^ (p - 1) = ((d : ℝ) - 1) ^ (1 - 1 / p) := by
      rw [← Real.rpow_mul hd1.le]; congr 1; field_simp [hp0]
    have h2 : ((d : ℝ) - 1) / ((d : ℝ) - 1) ^ (1 / p) = ((d : ℝ) - 1) ^ (1 - 1 / p) := by
      conv_lhs => lhs; rw [← Real.rpow_one ((d : ℝ) - 1)]
      rw [← Real.rpow_sub hd1]
    rw [h1, h2, sub_self]
  let g : ℝ → ℝ := fun t ↦
    chiLogDensity d p t + (ξ - t) * (((d : ℝ) - 1) / t - t ^ (p - 1))
  have hg_deriv : ∀ t ∈ Set.uIcc x₀ ξ,
      HasDerivAt g ((ξ - t) * (-(((d : ℝ) - 1) / t ^ 2 + (p - 1) * t ^ (p - 2)))) t := by
    intro t ht
    have ht_pos : 0 < t := by
      rcases le_or_gt x₀ ξ with hle | hlt
      · rw [Set.uIcc_of_le hle] at ht; exact hx₀.trans_le ht.1
      · rw [Set.uIcc_of_ge hlt.le] at ht; exact hξ.trans_le ht.1
    have hd_prod :=
      ((hasDerivAt_id t).const_sub ξ).mul (hasDerivAt_chiLogDensityDeriv d (p := p) ht_pos)
    have hd_sum := (hasDerivAt_chiLogDensity d hp0 ht_pos).add hd_prod
    exact hd_sum.congr_deriv (by dsimp only [id_eq]; ring)
  have hg_cont : IntervalIntegrable
      (fun t ↦ (ξ - t) * (-(((d : ℝ) - 1) / t ^ 2 + (p - 1) * t ^ (p - 2)))) volume x₀ ξ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul (continuousOn_const.sub continuousOn_id) (ContinuousOn.neg ?_)
    refine ContinuousOn.add (continuousOn_const.div (by fun_prop) fun t ht ↦ ?_)
      (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_))
    · rcases le_or_gt x₀ ξ with hle | hlt
      · rw [Set.uIcc_of_le hle] at ht; exact pow_ne_zero 2 (hx₀.trans_le ht.1).ne'
      · rw [Set.uIcc_of_ge hlt.le] at ht; exact pow_ne_zero 2 (hξ.trans_le ht.1).ne'
    · rcases le_or_gt x₀ ξ with hle | hlt
      · rw [Set.uIcc_of_le hle] at ht; exact (hx₀.trans_le ht.1).ne'
      · rw [Set.uIcc_of_ge hlt.le] at ht; exact (hξ.trans_le ht.1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_cont
  have hg_diff : g ξ - g x₀ = chiLogDensity d p ξ - chiLogDensity d p x₀ := by
    dsimp [g]; rw [sub_self, zero_mul, add_zero, hF'0, mul_zero, add_zero]
  rw [← hg_diff, ← hftc]

private lemma intervalIntegral_quad_weight (c a b : ℝ) :
    ∫ t in a..b, (b - t) * (-c) = -(c / 2) * (b - a) ^ 2 := by
  have hdq : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ (c / 2) * (b - s) ^ 2) ((b - t) * (-c)) t := by
    intro t _
    have hsub : HasDerivAt (fun s ↦ b - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub b
    convert (hsub.pow 2).const_mul (c / 2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdq
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

private lemma chiLogDensity_second_deriv_integrableOn {d : ℕ} {p a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t ↦ (b - t) * (-(((d : ℝ) - 1) / t ^ 2 + (p - 1) * t ^ (p - 2)))) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.mul (continuousOn_const.sub continuousOn_id) (ContinuousOn.neg ?_)
  rw [Set.uIcc_of_le hab]
  exact ContinuousOn.add
    (continuousOn_const.div (by fun_prop) fun t ht ↦ pow_ne_zero 2 (ha.trans_le ht.1).ne')
    (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
      Or.inl (ha.trans_le ht.1).ne'))

private lemma chiLogDensity_sub_xiStar_upper {d : ℕ} (hd : 2 ≤ d) {p ξ : ℝ} (hp : 2 ≤ p)
    (hξ : 0 < ξ) :
    chiLogDensity d p ξ - chiLogDensity d p (xiStar d p) ≤
      -(chiAlpha d p / 2) * (ξ - xiStar d p) ^ 2 := by
  rw [chiLogDensity_sub_xiStar_eq hd hp hξ,
    ← intervalIntegral_quad_weight (chiAlpha d p) (xiStar d p) ξ]
  have hx₀ : 0 < xiStar d p := xiStar_pos hd p
  rcases le_or_gt (xiStar d p) ξ with hle | hlt
  · refine intervalIntegral.integral_mono_on hle
      (chiLogDensity_second_deriv_integrableOn hx₀ hle)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
    have hupp := chiLogDensity_second_deriv_upper hd hp (hx₀.trans_le ht.1)
    have h1 : 0 ≤ ξ - t := sub_nonneg.mpr ht.2
    nlinarith
  · rw [intervalIntegral.integral_symm ξ (xiStar d p),
      intervalIntegral.integral_symm ξ (xiStar d p), neg_le_neg_iff]
    have hg : IntervalIntegrable
        (fun t ↦ (ξ - t) * (-(((d : ℝ) - 1) / t ^ 2 + (p - 1) * t ^ (p - 2))))
        volume ξ (xiStar d p) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.mul (continuousOn_const.sub continuousOn_id) (ContinuousOn.neg ?_)
      rw [Set.uIcc_of_le hlt.le]
      exact ContinuousOn.add
        (continuousOn_const.div (by fun_prop) fun t ht ↦ pow_ne_zero 2 (hξ.trans_le ht.1).ne')
        (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
          Or.inl (hξ.trans_le ht.1).ne'))
    refine intervalIntegral.integral_mono_on hlt.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) hg fun t ht ↦ ?_
    have hupp := chiLogDensity_second_deriv_upper hd hp (hξ.trans_le ht.1)
    have h1 : ξ - t ≤ 0 := sub_nonpos.mpr ht.1
    nlinarith

private lemma chiLogDensity_sub_xiStar_lower_right {d : ℕ} (hd : 2 ≤ d) {p ε ξ : ℝ}
    (hp : 2 ≤ p)
    (hI : ∀ t ∈ Set.Icc (xiStar d p) ξ,
      ((d : ℝ) - 1) / t ^ 2 + (p - 1) * t ^ (p - 2) ≤ chiBeta d p ε)
    (hξ : xiStar d p ≤ ξ) :
    -(chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2 ≤
      chiLogDensity d p ξ - chiLogDensity d p (xiStar d p) := by
  have hx₀ : 0 < xiStar d p := xiStar_pos hd p
  rw [chiLogDensity_sub_xiStar_eq hd hp (hx₀.trans_le hξ),
    ← intervalIntegral_quad_weight (chiBeta d p ε) (xiStar d p) ξ]
  refine intervalIntegral.integral_mono_on hξ (Continuous.intervalIntegrable (by fun_prop) _ _)
    (chiLogDensity_second_deriv_integrableOn hx₀ hξ) fun t ht ↦ ?_
  have hlow := hI t ht
  have h1 : 0 ≤ ξ - t := sub_nonneg.mpr ht.2
  nlinarith

private lemma chiLogDensity_sub_xiStar_lower_left {d : ℕ} (hd : 2 ≤ d) {p ε ξ : ℝ}
    (hp : 2 ≤ p) (hξ_pos : 0 < ξ)
    (hI : ∀ t ∈ Set.Icc ξ (xiStar d p),
      ((d : ℝ) - 1) / t ^ 2 + (p - 1) * t ^ (p - 2) ≤ chiBeta d p ε)
    (hξ : ξ ≤ xiStar d p) :
    -(chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2 ≤
      chiLogDensity d p ξ - chiLogDensity d p (xiStar d p) := by
  rw [chiLogDensity_sub_xiStar_eq hd hp hξ_pos,
    ← intervalIntegral_quad_weight (chiBeta d p ε) (xiStar d p) ξ,
    intervalIntegral.integral_symm ξ (xiStar d p),
    intervalIntegral.integral_symm ξ (xiStar d p), neg_le_neg_iff]
  have hg : IntervalIntegrable
      (fun t ↦ (ξ - t) * (-(((d : ℝ) - 1) / t ^ 2 + (p - 1) * t ^ (p - 2))))
      volume ξ (xiStar d p) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul (continuousOn_const.sub continuousOn_id) (ContinuousOn.neg ?_)
    rw [Set.uIcc_of_le hξ]
    exact ContinuousOn.add
      (continuousOn_const.div (by fun_prop) fun t ht ↦ pow_ne_zero 2 (hξ_pos.trans_le ht.1).ne')
      (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (hξ_pos.trans_le ht.1).ne'))
  refine intervalIntegral.integral_mono_on hξ hg (Continuous.intervalIntegrable (by fun_prop) _ _)
    fun t ht ↦ ?_
  have hlow := hI t ht
  have h1 : ξ - t ≤ 0 := sub_nonpos.mpr ht.1
  nlinarith

private lemma integrableOn_and_integral_tail_gauss_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(α / 2) * y ^ 2)) (Set.Ioi ε) ∧
      ∫ y in Set.Ioi ε, Real.exp (-(α / 2) * y ^ 2) ≤
        (1 / (ε * α)) * Real.exp (-(α / 2) * ε ^ 2) := by
  let g : ℝ → ℝ := fun y ↦ -(1 / α) * Real.exp (-(α / 2) * y ^ 2)
  have hg_deriv : ∀ y ∈ Set.Ici ε, HasDerivAt g (y * Real.exp (-(α / 2) * y ^ 2)) y := by
    intro y _
    have hp : HasDerivAt (fun t : ℝ ↦ -(α / 2) * t ^ 2) (-α * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul (-(α / 2)) using 1; ring
    convert hp.exp.const_mul (-(1 / α)) using 1
    field_simp [hα.ne']
  have hg_tendsto : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun y : ℝ ↦ -(α / 2) * y ^ 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_pow_atTop two_ne_zero)
    simpa [g] using (Real.tendsto_exp_atBot.comp hpow).const_mul (-(1 / α))
  have hg_nonneg : ∀ y ∈ Set.Ioi ε, 0 ≤ y * Real.exp (-(α / 2) * y ^ 2) := fun y hy ↦
    mul_nonneg (hε.trans hy).le (Real.exp_pos _).le
  have hint_y := integrableOn_Ioi_deriv_of_nonneg' hg_deriv hg_nonneg hg_tendsto
  have hval_y : ∫ y in Set.Ioi ε, y * Real.exp (-(α / 2) * y ^ 2) =
      (1 / α) * Real.exp (-(α / 2) * ε ^ 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv hg_nonneg hg_tendsto]
    dsimp [g]; ring
  have hint_exp : IntegrableOn (fun y : ℝ ↦ Real.exp (-(α / 2) * y ^ 2)) (Set.Ioi ε) := by
    refine Integrable.mono' (hint_y.const_mul (1 / ε))
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : 1 ≤ y / ε := (one_le_div hε).mpr (le_of_lt hy)
    calc
      Real.exp (-(α / 2) * y ^ 2) = 1 * Real.exp (-(α / 2) * y ^ 2) := (one_mul _).symm
      _ ≤ (y / ε) * Real.exp (-(α / 2) * y ^ 2) := by gcongr
      _ = (1 / ε) * (y * Real.exp (-(α / 2) * y ^ 2)) := by ring
  refine ⟨hint_exp, ?_⟩
  have hmono : ∫ y in Set.Ioi ε, Real.exp (-(α / 2) * y ^ 2) ≤
      ∫ y in Set.Ioi ε, (1 / ε) * (y * Real.exp (-(α / 2) * y ^ 2)) := by
    refine setIntegral_mono_on hint_exp (hint_y.const_mul (1 / ε)) measurableSet_Ioi fun y hy ↦ ?_
    have h1 : 1 ≤ y / ε := (one_le_div hε).mpr (le_of_lt hy)
    calc
      Real.exp (-(α / 2) * y ^ 2) = 1 * Real.exp (-(α / 2) * y ^ 2) := (one_mul _).symm
      _ ≤ (y / ε) * Real.exp (-(α / 2) * y ^ 2) := by gcongr
      _ = (1 / ε) * (y * Real.exp (-(α / 2) * y ^ 2)) := by ring
  rw [integral_const_mul, hval_y] at hmono
  convert hmono using 1
  ring

private lemma integral_center_quad_eq {β : ℝ} (hβ : 0 < β) :
    ∫ y in (0 : ℝ)..Real.sqrt (2 / β), (1 - (β / 2) * y ^ 2) =
      (2 / 3 : ℝ) * Real.sqrt (2 / β) := by
  let a := Real.sqrt (2 / β)
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun t : ℝ ↦ t - (β / 6) * t ^ 3) (1 - (β / 2) * y ^ 2) y := by
    intro y _
    refine ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).const_mul (β / 6))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have ha_sq : a ^ 2 = 2 / β := Real.sq_sqrt (by positivity)
  have ha3 : a ^ 3 = a * a ^ 2 := by ring
  rw [ha3, ha_sq]
  field_simp [hβ.ne']
  ring

/-- Exponential thinning of the $p$-generalized $\chi$ distribution (`SI.pdf`, Section D, Lemma 1):
for $d, p \ge 2$ and $\epsilon_{d,p}^- < \epsilon < \epsilon_{d,p}^+$, the probability mass outside
$\mathcal{I}_{d,p}(\epsilon) = [\xi^* - \epsilon, \xi^* + \epsilon]$ is exponentially smaller than
the probability mass inside $\mathcal{I}_{d,p}(\epsilon)$:
$$\frac{\mathbb{P}(\xi \notin \mathcal{I}_{d,p}(\epsilon))}{\mathbb{P}(\xi \in
  \mathcal{I}_{d,p}(\epsilon))} \le
\frac{3\sqrt{p+1}}{\epsilon\sqrt{2 a(p)}\,(d-1)^{\frac{1}{2}-\frac{1}{p}}}
\exp\left(-\frac{a(p)(d-1)^{1-\frac{2}{p}}}{2}\epsilon^2\right),$$
and the denominator $\mathbb{P}(\xi \in \mathcal{I}_{d,p}(\epsilon))$ is strictly positive. -/
theorem pGenChi_annulus_ratio_le {d : ℕ} (hd : 2 ≤ d) {p ε : ℝ} (hp : 2 ≤ p)
    (hε_lo : chiEpsLower d p < ε) (hε_hi : ε < chiEpsUpper d p) :
    0 < (pGenChiMeasure d p).real (chiAnnulus d p ε) ∧
      (pGenChiMeasure d p).real (chiAnnulus d p ε)ᶜ /
          (pGenChiMeasure d p).real (chiAnnulus d p ε) ≤
        3 * Real.sqrt (p + 1) /
          (ε * Real.sqrt (2 * chiA p) * ((d : ℝ) - 1) ^ ((1 / 2 : ℝ) - 1 / p)) *
          Real.exp (-(chiA p * ((d : ℝ) - 1) ^ (1 - 2 / p) / 2) * ε ^ 2) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd_ge1 : 1 ≤ d := by omega
  have hp_pos : 0 < p := by linarith
  have hε_pos : 0 < ε := (chiEpsLower_pos hd hp_pos).trans hε_lo
  have hxi_pos : 0 < xiStar d p := xiStar_pos hd p
  have hε_lt_xi : ε < xiStar d p := hε_hi.trans_le (chiEpsUpper_le_xiStar hd hp)
  have hα_pos : 0 < chiAlpha d p := chiAlpha_pos hd hp
  have hβ_pos : 0 < chiBeta d p ε := chiBeta_pos hd hp hε_pos
  have : IsProbabilityMeasure (pGenChiMeasure d p) :=
    isProbabilityMeasure_pGenChiMeasure hd_ge1 hp_pos
  let C : ℝ := p ^ (1 - (d : ℝ) / p) / Real.Gamma ((d : ℝ) / p)
  have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos hp_pos _)
    (Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hd_ge1) hp_pos))
  let fstar : ℝ := pGenChiPDFReal d p (xiStar d p)
  have hfstar_pos : 0 < fstar := by
    dsimp [fstar]
    rw [pGenChiPDFReal_eq_const_mul_exp_chiLogDensity p hxi_pos]
    exact mul_pos hC_pos (Real.exp_pos _)
  have hf_bound_upper : ∀ ξ : ℝ, 0 < ξ →
      pGenChiPDFReal d p ξ ≤ fstar * Real.exp (-(chiAlpha d p / 2) * (ξ - xiStar d p) ^ 2) := by
    intro ξ hξ
    rw [pGenChiPDFReal_eq_const_mul_exp_chiLogDensity p hξ]
    dsimp [fstar]
    rw [pGenChiPDFReal_eq_const_mul_exp_chiLogDensity p hxi_pos, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pos.le
    linarith [chiLogDensity_sub_xiStar_upper hd hp hξ]
  have hf_nonneg : ∀ ξ, 0 ≤ pGenChiPDFReal d p ξ := fun ξ ↦ by
    by_cases hξ : 0 < ξ
    · rw [pGenChiPDFReal_eq_const_mul_exp_chiLogDensity p hξ]
      exact mul_nonneg hC_pos.le (Real.exp_pos _).le
    · simp [pGenChiPDFReal, hξ]
  have hf_meas : Measurable (pGenChiPDFReal d p) := by
    unfold pGenChiPDFReal
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hf_int : Integrable (pGenChiPDFReal d p) volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hl' : ∫⁻ ξ, ‖pGenChiPDFReal d p ξ‖ₑ ∂volume = ∫⁻ ξ, pGenChiPDF d p ξ ∂volume := by
      refine lintegral_congr fun ξ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg ξ), pGenChiPDF]
    rw [hl']
    have hmeas : pGenChiMeasure d p univ = 1 := measure_univ
    rw [pGenChiMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmeas
    rw [hmeas]
    exact ENNReal.one_lt_top
  have hreal_eq : ∀ S : Set ℝ, MeasurableSet S →
      (pGenChiMeasure d p).real S = ∫ ξ in S, pGenChiPDFReal d p ξ ∂volume := by
    intro S hS
    rw [Measure.real_def, pGenChiMeasure, withDensity_apply _ hS]
    simp only [pGenChiPDF]
    rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
      hf_int.aestronglyMeasurable.restrict]
  have hmeas_chi : MeasurableSet (chiAnnulus d p ε) := by
    unfold chiAnnulus; exact measurableSet_Icc
  have hcomp_eq : (chiAnnulus d p ε)ᶜ =
      Set.Iic 0 ∪ Set.Ioo 0 (xiStar d p - ε) ∪ Set.Ioi (xiStar d p + ε) := by
    ext ξ
    simp only [chiAnnulus, mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iic,
      mem_Ioo, mem_Ioi]
    constructor
    · rintro (h | h)
      · rcases le_or_gt ξ 0 with h0 | h0
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr ⟨h0, h⟩)
      · exact Or.inr h
    · rintro ((h0 | ⟨_, h⟩) | h)
      · exact Or.inl (by linarith)
      · exact Or.inl h
      · exact Or.inr h
  have htail_bound :
      (pGenChiMeasure d p).real (chiAnnulus d p ε)ᶜ ≤
        (2 * fstar / (ε * chiAlpha d p)) * Real.exp (-(chiAlpha d p / 2) * ε ^ 2) := by
    rw [hreal_eq _ hmeas_chi.compl, hcomp_eq]
    have hdisj1 : Disjoint (Set.Iic 0) (Set.Ioo 0 (xiStar d p - ε)) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      simp only [mem_Iic, mem_Ioo] at hx1 hx2; linarith
    have hdisj2 : Disjoint (Set.Iic 0 ∪ Set.Ioo 0 (xiStar d p - ε)) (Set.Ioi (xiStar d p + ε)) := by
      rw [Set.disjoint_left]; rintro x (hx1 | hx1) hx2
      · simp only [mem_Iic, mem_Ioi] at hx1 hx2; linarith
      · simp only [mem_Ioo, mem_Ioi] at hx1 hx2; linarith
    rw [setIntegral_union hdisj2 measurableSet_Ioi (hf_int.integrableOn) (hf_int.integrableOn),
      setIntegral_union hdisj1 measurableSet_Ioo (hf_int.integrableOn) (hf_int.integrableOn)]
    have hiic_zero : ∫ ξ in Set.Iic 0, pGenChiPDFReal d p ξ ∂volume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ by simp [pGenChiPDFReal, not_lt.mpr hξ]
    rw [hiic_zero, zero_add]
    obtain ⟨hG_int, htail⟩ := integrableOn_and_integral_tail_gauss_le hα_pos hε_pos
    have h_right : ∫ ξ in Set.Ioi (xiStar d p + ε), pGenChiPDFReal d p ξ ∂volume ≤
        fstar * ∫ y in Set.Ioi ε, Real.exp (-(chiAlpha d p / 2) * y ^ 2) := by
      have hchg : ∫ y in Set.Ioi ε, Real.exp (-(chiAlpha d p / 2) * y ^ 2) =
          ∫ ξ in Set.Ioi (xiStar d p + ε),
            Real.exp (-(chiAlpha d p / 2) * (ξ - xiStar d p) ^ 2) := by
        have ht := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
          ((Set.Ioi ε).indicator fun y : ℝ ↦ Real.exp (-(chiAlpha d p / 2) * y ^ 2))
          (-xiStar d p)
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, ← ht]
        congr 1; ext ξ
        simp only [Set.indicator_apply, mem_Ioi]
        split_ifs with h1 h2
        · ring_nf
        · exfalso; apply h2; linarith
        · exfalso; apply h1; linarith
        · rfl
      rw [hchg, ← integral_const_mul]
      refine setIntegral_mono_on hf_int.integrableOn ?_ measurableSet_Ioi fun ξ hξ ↦ ?_
      · have hcomp_int :
            IntegrableOn (fun ξ ↦ Real.exp (-(chiAlpha d p / 2) * (ξ - xiStar d p) ^ 2))
              (Set.Ioi (xiStar d p + ε)) := by
          have hpre : (fun ξ ↦ ξ - xiStar d p) ⁻¹' Set.Ioi ε = Set.Ioi (xiStar d p + ε) := by
            ext ξ; exact ⟨fun h ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp (mem_preimage.mp h)]),
              fun h ↦ mem_preimage.mpr (mem_Ioi.mpr (by linarith [mem_Ioi.mp h]))⟩
          rw [← hpre]
          exact ((MeasureTheory.measurePreserving_sub_right volume
            (xiStar d p)).integrableOn_comp_preimage
            (measurableEmbedding_subRight (xiStar d p))).mpr hG_int
        exact hcomp_int.const_mul fstar
      · rw [mem_Ioi] at hξ
        exact hf_bound_upper ξ (by linarith)
    have h_left : ∫ ξ in Set.Ioo 0 (xiStar d p - ε), pGenChiPDFReal d p ξ ∂volume ≤
        fstar * ∫ y in Set.Ioi ε, Real.exp (-(chiAlpha d p / 2) * y ^ 2) := by
      have hsub_int : IntegrableOn
          (fun ξ ↦ fstar * Real.exp (-(chiAlpha d p / 2) * (ξ - xiStar d p) ^ 2))
          (Set.Ioo 0 (xiStar d p - ε)) :=
        (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
      have h1 : ∫ ξ in Set.Ioo 0 (xiStar d p - ε), pGenChiPDFReal d p ξ ∂volume ≤
          ∫ ξ in Set.Ioo 0 (xiStar d p - ε),
            fstar * Real.exp (-(chiAlpha d p / 2) * (ξ - xiStar d p) ^ 2) ∂volume :=
        setIntegral_mono_on hf_int.integrableOn hsub_int measurableSet_Ioo
          fun ξ hξ ↦ hf_bound_upper ξ hξ.1
      have h2 : ∫ ξ in Set.Ioo 0 (xiStar d p - ε),
            fstar * Real.exp (-(chiAlpha d p / 2) * (ξ - xiStar d p) ^ 2) ∂volume ≤
          fstar * ∫ y in Set.Ioi ε, Real.exp (-(chiAlpha d p / 2) * y ^ 2) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by linarith)]
        have hsub_iv := intervalIntegral.integral_comp_sub_left
          (fun y : ℝ ↦ fstar * Real.exp (-(chiAlpha d p / 2) * y ^ 2)) (xiStar d p)
          (a := 0) (b := xiStar d p - ε)
        have hcongr : ∫ x in (0 : ℝ)..xiStar d p - ε,
            fstar * Real.exp (-(chiAlpha d p / 2) * (x - xiStar d p) ^ 2) =
            ∫ x in (0 : ℝ)..xiStar d p - ε,
            fstar * Real.exp (-(chiAlpha d p / 2) * (xiStar d p - x) ^ 2) :=
          intervalIntegral.integral_congr fun x _ ↦ by ring_nf
        rw [hcongr, hsub_iv]
        simp only [sub_zero, sub_sub_cancel]
        rw [intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_const_mul]
        refine setIntegral_mono_set (hG_int.const_mul fstar)
          (Filter.Eventually.of_forall fun y ↦ mul_nonneg hfstar_pos.le (Real.exp_pos _).le)
          (Eventually.of_forall fun y hy ↦ hy.1)
      exact h1.trans h2
    calc
      (∫ ξ in Set.Ioo 0 (xiStar d p - ε), pGenChiPDFReal d p ξ ∂volume) +
          (∫ ξ in Set.Ioi (xiStar d p + ε), pGenChiPDFReal d p ξ ∂volume)
          ≤ (fstar * ∫ y in Set.Ioi ε, Real.exp (-(chiAlpha d p / 2) * y ^ 2)) +
              (fstar * ∫ y in Set.Ioi ε, Real.exp (-(chiAlpha d p / 2) * y ^ 2)) :=
            add_le_add h_left h_right
      _ = 2 * fstar * (∫ y in Set.Ioi ε, Real.exp (-(chiAlpha d p / 2) * y ^ 2)) := by ring
      _ ≤ 2 * fstar * ((1 / (ε * chiAlpha d p)) * Real.exp (-(chiAlpha d p / 2) * ε ^ 2)) := by
            gcongr
      _ = (2 * fstar / (ε * chiAlpha d p)) * Real.exp (-(chiAlpha d p / 2) * ε ^ 2) := by ring
  let L : ℝ := Real.sqrt (2 / chiBeta d p ε)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hL_le_half : L ≤ ε / 2 := by
    have hbeta_ge : chiBeta d p ε ≥ p * ((d : ℝ) - 1) ^ (1 - 2 / p) := by
      unfold chiBeta
      split_ifs with h2 h3
      · subst h2; norm_num
      · subst h3; rw [show (1 - 2 / (3 : ℝ)) = 1 / 3 by norm_num]; linarith
      · exact le_rfl
    have h1 : 2 / chiBeta d p ε ≤ (2 / p) * ((d : ℝ) - 1) ^ (2 / p - 1) := by
      have : 2 / (p * ((d : ℝ) - 1) ^ (1 - 2 / p)) = (2 / p) * ((d : ℝ) - 1) ^ (2 / p - 1) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hd1.le]; ring_nf
      rw [← this]
      exact div_le_div_of_nonneg_left zero_le_two (by positivity) hbeta_ge
    have h2 : L ≤ Real.sqrt ((2 / p) * ((d : ℝ) - 1) ^ (2 / p - 1)) := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt ((2 / p) * ((d : ℝ) - 1) ^ (2 / p - 1)) = chiEpsLower d p / 2 := by
      rw [chiEpsLower, Real.sqrt_mul (by positivity)]
      conv_lhs =>
        rhs
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd1.le,
          show (2 / p - 1) * (1 / 2 : ℝ) = 1 / p - 1 / 2 by ring]
      ring
    linarith
  have hquad_exp_le : ∀ ξ : ℝ, 0 < ξ →
      -(chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2 ≤
        chiLogDensity d p ξ - chiLogDensity d p (xiStar d p) →
      fstar * (1 - (chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2) ≤ pGenChiPDFReal d p ξ := by
    intro ξ hξ_pos hlog
    rw [pGenChiPDFReal_eq_const_mul_exp_chiLogDensity p hξ_pos]
    dsimp [fstar]
    rw [pGenChiPDFReal_eq_const_mul_exp_chiLogDensity p hxi_pos]
    simp only [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
    calc
      Real.exp (chiLogDensity d p (xiStar d p)) * (1 - (chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2)
          ≤ Real.exp (chiLogDensity d p (xiStar d p)) *
              Real.exp (-(chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have := Real.add_one_le_exp (-(chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2)
            linarith
      _ = Real.exp (chiLogDensity d p (xiStar d p) +
            (-(chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (chiLogDensity d p ξ) := Real.exp_le_exp.mpr (by linarith)
  have hcenter_bound :
      (2 / 3 : ℝ) * fstar * L ≤ (pGenChiMeasure d p).real (chiAnnulus d p ε) := by
    rw [hreal_eq _ hmeas_chi]
    rcases le_or_gt p 3 with hp3 | hp3
    · have hIcc : Set.Icc (xiStar d p) (xiStar d p + L) ⊆ chiAnnulus d p ε := fun x hx ↦ by
        constructor <;> linarith [hx.1, hx.2, hL_le_half, hε_pos]
      have hlow_dens : ∀ ξ ∈ Set.Icc (xiStar d p) (xiStar d p + L),
          fstar * (1 - (chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2) ≤ pGenChiPDFReal d p ξ := by
        intro ξ hξ
        refine hquad_exp_le ξ (hxi_pos.trans_le hξ.1)
          (chiLogDensity_sub_xiStar_lower_right hd hp (fun t ht ↦ ?_) hξ.1)
        rcases eq_or_lt_of_le hp with rfl | hp2
        · exact (chiLogDensity_second_deriv_lower_case_two hd ht.1).trans_eq
            (by simp [chiBeta])
        · rcases lt_or_eq_of_le hp3 with hp3' | rfl
          · rw [chiBeta]
            simp only [hp2.ne', hp3'.ne, ↓reduceIte]
            have hup_mid : chiEpsUpper d p ≤ ((d : ℝ) - 1) ^ (1 / p) * (2 * (chiB p - 1)) := by
              rw [chiEpsUpper]
              simp only [hp2.ne', hp3', ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hd1.le _)
            have ht2 : t ≤ chiB p * xiStar d p := by
              have hxi_def : xiStar d p = ((d : ℝ) - 1) ^ (1 / p) := rfl
              rw [← hxi_def] at hup_mid
              linarith [ht.2, hξ.2, hL_le_half, hε_hi, hup_mid]
            exact chiLogDensity_second_deriv_lower_case_mid hd hp2 hp3' ht.1 ht2
          · exact chiLogDensity_second_deriv_lower_case_three hd hε_pos ht.1
              (ht.2.trans (hξ.2.trans (by linarith [hL_le_half])))
      have hset_mono := setIntegral_mono_set hf_int.integrableOn
        (Filter.Eventually.of_forall hf_nonneg) (Eventually.of_forall hIcc)
      have hmono := setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
        hf_int.integrableOn measurableSet_Icc hlow_dens
      have heval : ∫ ξ in Set.Icc (xiStar d p) (xiStar d p + L),
          fstar * (1 - (chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2) ∂volume =
          (2 / 3 : ℝ) * fstar * L := by
        rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_const_mul]
        have htr := intervalIntegral.integral_comp_sub_right
          (fun y : ℝ ↦ 1 - (chiBeta d p ε / 2) * y ^ 2) (xiStar d p)
          (a := xiStar d p) (b := xiStar d p + L)
        simp only [sub_self, add_sub_cancel_left] at htr
        rw [htr, integral_center_quad_eq hβ_pos]
        ring
      exact heval.symm.le.trans (hmono.trans hset_mono)
    · have hIcc : Set.Icc (xiStar d p - L) (xiStar d p) ⊆ chiAnnulus d p ε := fun x hx ↦ by
        constructor <;> linarith [hx.1, hx.2, hL_le_half, hε_pos]
      have hlow_dens : ∀ ξ ∈ Set.Icc (xiStar d p - L) (xiStar d p),
          fstar * (1 - (chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2) ≤ pGenChiPDFReal d p ξ := by
        intro ξ hξ
        have hξ_pos : 0 < ξ := by linarith [hξ.1, hL_le_half, hε_lt_xi]
        have hup_gt3 : chiEpsUpper d p ≤ ((d : ℝ) - 1) ^ (1 / p) * (2 * (1 - chiB p)) := by
          rw [chiEpsUpper]
          simp only [show p ≠ 2 by linarith, not_lt.mpr hp3.le, hp3.ne', ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hd1.le _)
        refine hquad_exp_le ξ hξ_pos
          (chiLogDensity_sub_xiStar_lower_left hd hp hξ_pos (fun t ht ↦ ?_) hξ.2)
        rw [chiBeta]
        simp only [show p ≠ 2 by linarith, hp3.ne', ↓reduceIte]
        have ht1 : chiB p * xiStar d p ≤ t := by
          have hxi_def : xiStar d p = ((d : ℝ) - 1) ^ (1 / p) := rfl
          rw [← hxi_def] at hup_gt3
          linarith [ht.1, hξ.1, hL_le_half, hε_hi, hup_gt3]
        exact chiLogDensity_second_deriv_lower_case_gt3 hd hp3 ht1 ht.2
      have hset_mono := setIntegral_mono_set hf_int.integrableOn
        (Filter.Eventually.of_forall hf_nonneg) (Eventually.of_forall hIcc)
      have hmono := setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
        hf_int.integrableOn measurableSet_Icc hlow_dens
      have heval : ∫ ξ in Set.Icc (xiStar d p - L) (xiStar d p),
          fstar * (1 - (chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2) ∂volume =
          (2 / 3 : ℝ) * fstar * L := by
        rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_const_mul]
        have htr := intervalIntegral.integral_comp_sub_left
          (fun y : ℝ ↦ 1 - (chiBeta d p ε / 2) * y ^ 2) (xiStar d p)
          (a := xiStar d p - L) (b := xiStar d p)
        have hcongr :
            ∫ ξ in xiStar d p - L..xiStar d p, 1 - (chiBeta d p ε / 2) * (ξ - xiStar d p) ^ 2 =
            ∫ ξ in xiStar d p - L..xiStar d p, 1 - (chiBeta d p ε / 2) * (xiStar d p - ξ) ^ 2 :=
          intervalIntegral.integral_congr fun ξ _ ↦ by ring_nf
        rw [hcongr, htr]
        simp only [sub_self, sub_sub_cancel]
        rw [integral_center_quad_eq hβ_pos]
        ring
      exact heval.symm.le.trans (hmono.trans hset_mono)
  have hden_pos : 0 < (pGenChiMeasure d p).real (chiAnnulus d p ε) :=
    lt_of_lt_of_le (by positivity) hcenter_bound
  refine ⟨hden_pos, ?_⟩
  have hratio_15 :
      (pGenChiMeasure d p).real (chiAnnulus d p ε)ᶜ / (pGenChiMeasure d p).real (chiAnnulus d p ε) ≤
        (3 / (ε * Real.sqrt 2) * (Real.sqrt (chiBeta d p ε) / chiAlpha d p)) *
          Real.exp (-(chiAlpha d p / 2) * ε ^ 2) := by
    have hdiv_le : (pGenChiMeasure d p).real (chiAnnulus d p ε)ᶜ /
          (pGenChiMeasure d p).real (chiAnnulus d p ε) ≤
          ((2 * fstar / (ε * chiAlpha d p)) * Real.exp (-(chiAlpha d p / 2) * ε ^ 2)) /
            ((2 / 3 : ℝ) * fstar * L) :=
      div_le_div₀ (by positivity) htail_bound (by positivity) hcenter_bound
    refine hdiv_le.trans_eq ?_
    have hL_eq : L = Real.sqrt 2 / Real.sqrt (chiBeta d p ε) := by
      dsimp [L]; rw [Real.sqrt_div zero_le_two]
    rw [hL_eq]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsβ : Real.sqrt (chiBeta d p ε) ≠ 0 := (Real.sqrt_pos.mpr hβ_pos).ne'
    field_simp [hfstar_pos.ne', hε_pos.ne', hα_pos.ne', hs2, hsβ]
  refine hratio_15.trans ?_
  have hexp_eq :
      -(chiAlpha d p / 2) * ε ^ 2 = -(chiA p * ((d : ℝ) - 1) ^ (1 - 2 / p) / 2) * ε ^ 2 := by
    unfold chiAlpha chiA
    split_ifs with h2
    · subst h2; simp
    · rfl
  rw [hexp_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hA1 : 1 ≤ chiA p := chiA_one_le hp
  have hA_sqrt : Real.sqrt (chiA p) ≤ chiA p := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ chiA p)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp only [chiAlpha, chiBeta, chiA, ↓reduceIte, mul_one]
    rw [show ((1 / 2 : ℝ) - 1 / 2) = 0 by ring, Real.rpow_zero, mul_one]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [show 3 / (ε * Real.sqrt 2) * (Real.sqrt 2 / 1) = 3 / ε by field_simp [hε_pos.ne', hsqrt2]]
    have hle : 3 ≤ 3 * Real.sqrt (2 + 1) / Real.sqrt 2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      have : Real.sqrt 2 ≤ Real.sqrt (2 + 1) := Real.sqrt_le_sqrt (by norm_num)
      linarith
    calc
      3 / ε ≤ (3 * Real.sqrt (2 + 1) / Real.sqrt 2) / ε := by gcongr
      _ = 3 * Real.sqrt (2 + 1) / (ε * Real.sqrt 2) := by ring
  · rcases eq_or_ne p 3 with rfl | hp3
    · have hA3 : chiA 3 = 3 := by
        rw [chiA]; simp only [show (3 : ℝ) ≠ 2 by norm_num, ↓reduceIte]; norm_num
      have hα3 : chiAlpha d 3 = 3 * ((d : ℝ) - 1) ^ (1 / 3 : ℝ) := by
        rw [chiAlpha]; simp only [show (3 : ℝ) ≠ 2 by norm_num, ↓reduceIte, hA3]; norm_num
      have hβ3 : Real.sqrt (chiBeta d 3 ε) ≤ 2 * ((d : ℝ) - 1) ^ (1 / 6 : ℝ) := by
        rw [chiBeta]; simp only [show (3 : ℝ) ≠ 2 by norm_num, ↓reduceIte]
        have hup3 : ε ≤ ((d : ℝ) - 1) ^ (1 / 3 : ℝ) := by
          have : chiEpsUpper d 3 = ((d : ℝ) - 1) ^ (1 / 3 : ℝ) := by
            rw [chiEpsUpper]; norm_num
          linarith
        have hsqrt := Real.sqrt_le_sqrt (by linarith :
          3 * ((d : ℝ) - 1) ^ (1 / 3 : ℝ) + ε ≤ 4 * ((d : ℝ) - 1) ^ (1 / 3 : ℝ))
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [Real.sqrt_mul (by norm_num), h4] at hsqrt
        conv_rhs at hsqrt =>
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd1.le,
            show (1 / 3 : ℝ) * (1 / 2) = 1 / 6 by norm_num]
        exact hsqrt
      rw [hα3, hA3, show ((1 / 2 : ℝ) - 1 / 3) = 1 / 6 by norm_num]
      have hd16 : ((d : ℝ) - 1) ^ (1 / 3 : ℝ) =
          ((d : ℝ) - 1) ^ (1 / 6 : ℝ) * ((d : ℝ) - 1) ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hd1]; congr 1; norm_num
      have hd16_pos : 0 < ((d : ℝ) - 1) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hd1 _
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hs6 : Real.sqrt (2 * 3) = Real.sqrt 2 * Real.sqrt 3 := Real.sqrt_mul zero_le_two 3
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      calc
        3 / (ε * Real.sqrt 2) * (Real.sqrt (chiBeta d 3 ε) / (3 * ((d : ℝ) - 1) ^ (1 / 3 : ℝ)))
            ≤ 3 / (ε * Real.sqrt 2) * ((2 * ((d : ℝ) - 1) ^ (1 / 6 : ℝ)) /
                (3 * ((d : ℝ) - 1) ^ (1 / 3 : ℝ))) := by gcongr
        _ = 2 / (ε * Real.sqrt 2 * ((d : ℝ) - 1) ^ (1 / 6 : ℝ)) := by
              rw [hd16]; field_simp [hε_pos.ne', hs2, hd16_pos.ne']
        _ ≤ 3 * Real.sqrt (3 + 1) / (ε * Real.sqrt (2 * 3) * ((d : ℝ) - 1) ^ (1 / 6 : ℝ)) := by
              rw [hs6, show (3 + 1 : ℝ) = 4 by norm_num, h4]
              have hnum : 2 ≤ 6 / Real.sqrt 3 := by
                rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
                have : Real.sqrt 3 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
                linarith
              calc
                2 / (ε * Real.sqrt 2 * ((d : ℝ) - 1) ^ (1 / 6 : ℝ))
                    ≤ (6 / Real.sqrt 3) / (ε * Real.sqrt 2 * ((d : ℝ) - 1) ^ (1 / 6 : ℝ)) := by
                      gcongr
                _ = 3 * 2 / (ε * (Real.sqrt 2 * Real.sqrt 3) * ((d : ℝ) - 1) ^ (1 / 6 : ℝ)) := by
                      field_simp [hε_pos.ne', hs2, hd16_pos.ne']; ring
    · have hα_eq : chiAlpha d p = chiA p * ((d : ℝ) - 1) ^ (1 - 2 / p) := by
        rw [chiAlpha]; simp only [hp2.ne', ↓reduceIte]
      have hβ_eq : chiBeta d p ε = p * ((d : ℝ) - 1) ^ (1 - 2 / p) := by
        rw [chiBeta]; simp only [hp2.ne', hp3, ↓reduceIte]
      rw [hα_eq, hβ_eq, Real.sqrt_mul hp_pos.le,
        Real.sqrt_eq_rpow (((d : ℝ) - 1) ^ (1 - 2 / p)), ← Real.rpow_mul hd1.le,
        show (1 - 2 / p) * (1 / 2 : ℝ) = 1 / 2 - 1 / p by ring]
      conv_lhs =>
        rw [show (1 - 2 / p) = (1 / 2 - 1 / p) + (1 / 2 - 1 / p) by ring, Real.rpow_add hd1]
      have hd_pos_pow : 0 < ((d : ℝ) - 1) ^ (1 / 2 - 1 / p) := Real.rpow_pos_of_pos hd1 _
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hLHS_simp :
          3 / (ε * Real.sqrt 2) *
              (Real.sqrt p * ((d : ℝ) - 1) ^ (1 / 2 - 1 / p) /
                (chiA p * (((d : ℝ) - 1) ^ (1 / 2 - 1 / p) * ((d : ℝ) - 1) ^ (1 / 2 - 1 / p)))) =
            3 * Real.sqrt p /
              (ε * Real.sqrt 2 * chiA p * ((d : ℝ) - 1) ^ (1 / 2 - 1 / p)) := by
        field_simp [hε_pos.ne', hs2, hd_pos_pow.ne', (by linarith : chiA p ≠ 0)]
      rw [hLHS_simp, Real.sqrt_mul zero_le_two]
      have hp_le : Real.sqrt p ≤ Real.sqrt (p + 1) := Real.sqrt_le_sqrt (by linarith)
      calc
        3 * Real.sqrt p / (ε * Real.sqrt 2 * chiA p * ((d : ℝ) - 1) ^ (1 / 2 - 1 / p))
            ≤ 3 * Real.sqrt (p + 1) /
                (ε * Real.sqrt 2 * chiA p * ((d : ℝ) - 1) ^ (1 / 2 - 1 / p)) := by
              gcongr
        _ ≤ 3 * Real.sqrt (p + 1) /
              (ε * Real.sqrt 2 * Real.sqrt (chiA p) * ((d : ℝ) - 1) ^ (1 / 2 - 1 / p)) := by
              gcongr
        _ = 3 * Real.sqrt (p + 1) /
              (ε * (Real.sqrt 2 * Real.sqrt (chiA p)) * ((d : ℝ) - 1) ^ (1 / 2 - 1 / p)) := by
              ring

/-- Thin-annulus concentration for the $d$-dimensional i.i.d. $p$-generalized Gaussian
distribution (`CHMC-main.tex`, line 171, citing `SI.pdf` Lemma 1): for $d, p \ge 2$ and
$\epsilon_{d,p}^- < \epsilon < \epsilon_{d,p}^+$, the mass of `pGenGaussianMeasure d p` outside the
$\ell_p$-norm annulus $\{\boldsymbol{x} : \|\boldsymbol{x}\|_p \in \mathcal{I}_{d,p}(\epsilon)\}$
is exponentially suppressed relative to the mass inside the annulus. -/
theorem pGenGaussian_annulus_ratio_le {d : ℕ} (hd : 2 ≤ d) {p ε : ℝ} (hp : 2 ≤ p)
    (hε_lo : chiEpsLower d p < ε) (hε_hi : ε < chiEpsUpper d p) :
    0 < (pGenGaussianMeasure d p).real {x : Fin d → ℝ | lpNormVec d p x ∈ chiAnnulus d p ε} ∧
      (pGenGaussianMeasure d p).real {x : Fin d → ℝ | lpNormVec d p x ∉ chiAnnulus d p ε} /
          (pGenGaussianMeasure d p).real {x : Fin d → ℝ | lpNormVec d p x ∈ chiAnnulus d p ε} ≤
        3 * Real.sqrt (p + 1) /
          (ε * Real.sqrt (2 * chiA p) * ((d : ℝ) - 1) ^ ((1 / 2 : ℝ) - 1 / p)) *
          Real.exp (-(chiA p * ((d : ℝ) - 1) ^ (1 - 2 / p) / 2) * ε ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  have hp0 : 0 < p := by linarith
  have hmap := map_lpNormVec_pGenGaussianMeasure hd1 hp0
  have hmeas_lp : Measurable (lpNormVec d p) := by unfold lpNormVec; fun_prop
  have hmeas_chi : MeasurableSet (chiAnnulus d p ε) := by
    unfold chiAnnulus; exact measurableSet_Icc
  have hin : (pGenGaussianMeasure d p).real {x : Fin d → ℝ | lpNormVec d p x ∈ chiAnnulus d p ε} =
      (pGenChiMeasure d p).real (chiAnnulus d p ε) := by
    rw [Measure.real_def, Measure.real_def, ← hmap, Measure.map_apply hmeas_lp hmeas_chi]
    rfl
  have hout : (pGenGaussianMeasure d p).real {x : Fin d → ℝ | lpNormVec d p x ∉ chiAnnulus d p ε} =
      (pGenChiMeasure d p).real (chiAnnulus d p ε)ᶜ := by
    rw [Measure.real_def, Measure.real_def, ← hmap, Measure.map_apply hmeas_lp hmeas_chi.compl]
    rfl
  rw [hin, hout]
  exact pGenChi_annulus_ratio_le hd hp hε_lo hε_hi

end ExponentialThinning

end Papers.arxiv_2206_06901
