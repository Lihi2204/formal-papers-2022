module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.LandauPollakSlepian

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial

/-!
# Applications: Paracommutators, Paraproducts, and Fourier Multipliers

Formalizes Sections 6–8 of `arXiv:2202.10791v2` (`main.tex:764-880`): Fourier STFT formula
(`stftFun_eq_fourierZnL2_integral`), paracommutators (`paracommutatorKernel`,
`sec6_paracommutator_eq`, `eq21`), paraproducts (`gTilde`, `paraproduct`,
`sec7_paraproduct_eq_integral_stft`, `sec7_locOp_apply_conv`, `sec7_locOp_paraproduct`,
`sec7_paraproduct_sum`, `sec7_paraproduct_l1_le`), and Fourier multipliers (`fourierMultOp`,
`fourierMultSymbol`, `sec8_locOp_fourierMultiplier`).

## Source correspondence

* `main.tex` (`arXiv:2202.10791v2`), Sections 6–8 (`764-880`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-! ### 1. Measure-Preserving Helpers and Fourier Representation of the STFT -/

private lemma measurePreserving_sub_const_torus {n : ℕ} (w : Torus n) :
    MeasurePreserving (fun ξ : Torus n ↦ ξ - w) volume volume := by
  refine ⟨measurable_sub_const w, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_sub_const w) hs, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hs.preimage (measurable_sub_const w)),
    ← lintegral_sub_right_eq_self (fun x : Torus n ↦ s.indicator 1 x) w]
  exact lintegral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Set.indicator]; rfl)

private lemma measurePreserving_sub_snd_torus {n : ℕ} :
    MeasurePreserving (fun p : Torus n × Torus n ↦ p.2 - p.1) (volume.prod volume) volume := by
  let sub : Torus n × Torus n → Torus n := fun p ↦ p.2 - p.1
  have hm : Measurable sub := measurable_snd.sub measurable_fst
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  let f : Torus n × Torus n → ℝ≥0∞ := (sub ⁻¹' s).indicator (fun _ ↦ 1)
  rw [Measure.map_apply hm hs, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hs.preimage hm)]
  change ∫⁻ z, f z ∂(volume.prod volume) = _
  rw [lintegral_prod f (measurable_const.indicator (hs.preimage hm)).aemeasurable]
  have hrow (w : Torus n) : (∫⁻ ξ : Torus n, f (w, ξ)) = ∫⁻ u : Torus n, s.indicator 1 u := by
    rw [← lintegral_sub_right_eq_self (fun u : Torus n ↦ s.indicator 1 u) w]
    exact lintegral_congr_ae (Eventually.of_forall fun _ ↦ by simp [f, sub, Set.indicator]; rfl)
  simp_rw [hrow, lintegral_const, measure_univ, mul_one]

private lemma enorm_mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) := by
  rcases le_total a b with h | h
  · exact (mul_le_mul_of_nonneg_right h zero_le).trans (by rw [← sq, ← ENNReal.rpow_two]; simp)
  · exact (mul_le_mul_of_nonneg_left h zero_le).trans (by rw [← sq, ← ENNReal.rpow_two]; simp)

private lemma lintegral_enorm_sq_L2Torus_lt_top {n : ℕ} (f : L2Torus n) :
    ∫⁻ ξ : Torus n, ‖(f : Torus n → ℂ) ξ‖ₑ ^ (2 : ℝ) < ⊤ := by
  have he := (Lp.memLp f).eLpNorm_lt_top
  rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat, one_div,
    ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at he

private lemma lintegral_mul_L2Torus_sub_le {n : ℕ} (f g : L2Torus n) (w : Torus n) :
    ∫⁻ ξ : Torus n, ‖(f : Torus n → ℂ) ξ‖ₑ * ‖(g : Torus n → ℂ) (ξ - w)‖ₑ ≤
      (∫⁻ ξ : Torus n, ‖(f : Torus n → ℂ) ξ‖ₑ ^ (2 : ℝ)) +
        ∫⁻ ξ : Torus n, ‖(g : Torus n → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
  refine (lintegral_mono fun _ ↦ enorm_mul_le_sq_add_sq _ _).trans_eq ?_
  rw [lintegral_add_left' ((Lp.aestronglyMeasurable f).eNorm.pow_const 2),
    lintegral_sub_right_eq_self (fun u : Torus n ↦ ‖(g : Torus n → ℂ) u‖ₑ ^ (2 : ℝ)) w]

/-- Fourier-side integral formula for the discrete STFT (`main.tex:734-739, 776-780`). -/
theorem stftFun_eq_fourierZnL2_integral {n : ℕ} (g f : ell2 n) (m : Lat n) (w : Torus n) :
    stftFun (⇑g) (⇑f) (m, w) =
      UnitAddTorus.mFourier (-m) w *
        ∫ ξ : Torus n, (fourierZnL2 n f : Torus n → ℂ) ξ *
          conj ((fourierZnL2 n g : Torus n → ℂ) (ξ - w)) * UnitAddTorus.mFourier m ξ := by
  rw [stftFun_ell2_eq_inner, ← inner_fourierZnL2, fourierZnL2_mod_trans, L2.inner_def,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  have hmod := (measurePreserving_sub_const_torus w).quasiMeasurePreserving.ae
    (torusModL2_ae (-m) (fourierZnL2 n g))
  filter_upwards [torusTransL2_ae w (torusModL2 (-m) (fourierZnL2 n g)), hmod] with ξ htr hm
  rw [RCLike.inner_apply, htr, hm, map_mul, conj_mFourier, neg_neg,
    show ξ - w = ξ + (-w) from sub_eq_add_neg ξ w, UnitAddTorus.mFourier_apply_add,
    mFourier_neg_torus]; ring

/-! ### 2. Section 6: Paracommutators (`main.tex:766-790`, `eq21`) -/

/-- Paracommutator Fourier kernel $A(\xi, \eta) = \int_{\mathbb{T}^n} \beta(w)\,
\overline{\hat{g}_1(\xi - w)}\, \hat{g}_2(\eta - w)\, dw$ (`main.tex:789`). -/
def paracommutatorKernel {n : ℕ} (g₁ g₂ : ell2 n) (β : Torus n → ℂ) (ξ η : Torus n) : ℂ :=
  ∫ w : Torus n, β w * conj ((fourierZnL2 n g₁ : Torus n → ℂ) (ξ - w)) *
    (fourierZnL2 n g₂ : Torus n → ℂ) (η - w)

private lemma mFourier_sub_torus {n : ℕ} (m : Lat n) (ξ η : Torus n) :
    UnitAddTorus.mFourier m ξ * UnitAddTorus.mFourier (-m) η =
      UnitAddTorus.mFourier (-m) (η - ξ) := by
  rw [show η - ξ = η + (-ξ) from sub_eq_add_neg η ξ, UnitAddTorus.mFourier_apply_add,
    mFourier_neg_torus, neg_neg, mul_comm]

private lemma mFourier_neg_mul_self {n : ℕ} (m : Lat n) (w : Torus n) :
    UnitAddTorus.mFourier (-m) w * UnitAddTorus.mFourier m w = 1 := by
  rw [← UnitAddTorus.mFourier_add, neg_add_cancel]; simp [UnitAddTorus.mFourier]

/-- **Section 6 Paracommutator Identity** (`eq21`, `main.tex:768-790`): for $\varsigma(m, w) =
\alpha(m)\beta(w)$ with $\alpha \in \ell^1(\mathbb{Z}^n)$ and bounded measurable $\beta$,
$\langle \mathfrak{L}^{g_1, g_2}_\varsigma f, h \rangle$ is the paracommutator pairing with kernel
`paracommutatorKernel g₁ g₂ β` and symbol $\hat{\alpha}(\eta - \xi)$. -/
theorem sec6_paracommutator_eq {n : ℕ} (α : ellP n 1) (β : Torus n → ℂ)
    (hβ_meas : AEStronglyMeasurable β volume) {C : ℝ} (hβ_bound : ∀ᵐ w : Torus n, ‖β w‖ ≤ C)
    (ς : PhaseLp n ∞) (hς : (ς : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n] fun z ↦ α z.1 * β z.2)
    (g₁ g₂ f h : ell2 n) :
    ⟪h, locOpLInf ς g₁ g₂ f⟫_ℂ =
      ∫ ξ : Torus n, ∫ η : Torus n,
        paracommutatorKernel g₁ g₂ β ξ η * fourierZn (⇑α) (η - ξ) *
          (fourierZnL2 n f : Torus n → ℂ) ξ * conj ((fourierZnL2 n h : Torus n → ℂ) η) := by
  let fH := fourierZnL2 n f; let hH := fourierZnL2 n h
  let g1H := fourierZnL2 n g₁; let g2H := fourierZnL2 n g₂
  let C₀ := max C 0
  have hβ_nn : ∀ᵐ w : Torus n, ‖β w‖ ≤ C₀ := hβ_bound.mono fun _ hw ↦ hw.trans (le_max_left _ _)
  let μ3 : Measure (Torus n × (Torus n × Torus n)) := volume.prod (volume.prod volume)
  let H : Torus n × (Torus n × Torus n) → ℂ := fun ⟨w, ξ, η⟩ ↦
    β w * (fH : Torus n → ℂ) ξ * conj ((g1H : Torus n → ℂ) (ξ - w)) *
      (g2H : Torus n → ℂ) (η - w) * conj ((hH : Torus n → ℂ) η)
  have hmp_ξw : MeasurePreserving (fun z : Torus n × (Torus n × Torus n) ↦ z.2.1 - z.1)
      μ3 volume := measurePreserving_sub_snd_torus.comp
    ((MeasurePreserving.id (volume : Measure (Torus n))).prod MeasureTheory.measurePreserving_fst)
  have hmp_ηw : MeasurePreserving (fun z : Torus n × (Torus n × Torus n) ↦ z.2.2 - z.1)
      μ3 volume := measurePreserving_sub_snd_torus.comp
    ((MeasurePreserving.id (volume : Measure (Torus n))).prod MeasureTheory.measurePreserving_snd)
  have hH_meas : AEStronglyMeasurable H μ3 :=
    ((((hβ_meas.comp_measurePreserving MeasureTheory.measurePreserving_fst).mul
      ((Lp.aestronglyMeasurable fH).comp_measurePreserving
        (MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd))).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable g1H).comp_measurePreserving hmp_ξw))).mul
      ((Lp.aestronglyMeasurable g2H).comp_measurePreserving hmp_ηw)).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable hH).comp_measurePreserving
          (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd)))
  let M1 := (∫⁻ ξ, ‖(fH : Torus n → ℂ) ξ‖ₑ ^ (2 : ℝ)) + ∫⁻ ξ, ‖(g1H : Torus n → ℂ) ξ‖ₑ ^ (2 : ℝ)
  let M2 := (∫⁻ η, ‖(hH : Torus n → ℂ) η‖ₑ ^ (2 : ℝ)) + ∫⁻ η, ‖(g2H : Torus n → ℂ) η‖ₑ ^ (2 : ℝ)
  have hH_enorm : (∫⁻ z, ‖H z‖ₑ ∂μ3) ≤ ENNReal.ofReal C₀ * (M1 * M2) := by
    rw [lintegral_prod _ hH_meas.eNorm]
    refine (lintegral_mono_ae (hβ_nn.mono fun w hw ↦ ?_)).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    have hm (u v : L2Torus n) : AEMeasurable (fun ξ : Torus n ↦
        ‖(u : Torus n → ℂ) ξ‖ₑ * ‖(v : Torus n → ℂ) (ξ - w)‖ₑ) volume :=
      (Lp.aestronglyMeasurable u).eNorm.mul
        ((Lp.aestronglyMeasurable v).comp_measurePreserving
          (measurePreserving_sub_const_torus w)).eNorm
    calc ∫⁻ p : Torus n × Torus n, ‖H (w, p)‖ₑ
        ≤ ∫⁻ p : Torus n × Torus n, ENNReal.ofReal C₀ *
            ((‖(fH : Torus n → ℂ) p.1‖ₑ * ‖(g1H : Torus n → ℂ) (p.1 - w)‖ₑ) *
              (‖(hH : Torus n → ℂ) p.2‖ₑ * ‖(g2H : Torus n → ℂ) (p.2 - w)‖ₑ)) :=
          lintegral_mono fun ⟨ξ, η⟩ ↦ by
            simp only [H, eNorm_mul, RCLike.eNorm_conj]
            rw [show ‖β w‖ₑ * ‖(fH : Torus n → ℂ) ξ‖ₑ * ‖(g1H : Torus n → ℂ) (ξ - w)‖ₑ *
                ‖(g2H : Torus n → ℂ) (η - w)‖ₑ * ‖(hH : Torus n → ℂ) η‖ₑ =
              ‖β w‖ₑ * ((‖(fH : Torus n → ℂ) ξ‖ₑ * ‖(g1H : Torus n → ℂ) (ξ - w)‖ₑ) *
                (‖(hH : Torus n → ℂ) η‖ₑ * ‖(g2H : Torus n → ℂ) (η - w)‖ₑ)) from by ring]
            exact mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hw) le_rfl
      _ = ENNReal.ofReal C₀ *
            ((∫⁻ ξ, ‖(fH : Torus n → ℂ) ξ‖ₑ * ‖(g1H : Torus n → ℂ) (ξ - w)‖ₑ) *
              (∫⁻ η, ‖(hH : Torus n → ℂ) η‖ₑ * ‖(g2H : Torus n → ℂ) (η - w)‖ₑ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod,
            lintegral_prod_mul (hm fH g1H) (hm hH g2H)]
      _ ≤ ENNReal.ofReal C₀ * (M1 * M2) := mul_le_mul' le_rfl (mul_le_mul'
          (lintegral_mul_L2Torus_sub_le fH g1H w) (lintegral_mul_L2Torus_sub_le hH g2H w))
  have hH_int : Integrable H μ3 := by
    rw [← memLp_one_iff_integrable, MemLp, eLpNorm_one_eq_lintegral_eNorm hH_meas]
    exact hH_enorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
      (ENNReal.add_lt_top.mpr ⟨lintegral_enorm_sq_L2Torus_lt_top fH,
        lintegral_enorm_sq_L2Torus_lt_top g1H⟩)
      (ENNReal.add_lt_top.mpr ⟨lintegral_enorm_sq_L2Torus_lt_top hH,
        lintegral_enorm_sq_L2Torus_lt_top g2H⟩)))
  have hα_sum : Summable fun m : Lat n ↦ ‖α m‖ := by simpa using (lp.memℓp α).summable one_pos
  let G : Lat n → Torus n × (Torus n × Torus n) → ℂ := fun m z ↦
    (α m * UnitAddTorus.mFourier (-m) (z.2.2 - z.2.1)) * H z
  have hG_meas (m : Lat n) : AEStronglyMeasurable (G m) μ3 :=
    ((Continuous.const_mul (by fun_prop) _).comp
      (continuous_snd.snd.sub continuous_snd.fst)).aestronglyMeasurable.mul hH_meas
  have hG_sum : ∑' m : Lat n, ∫⁻ z, ‖G m z‖ₑ ∂μ3 ≠ ⊤ := by
    have hterm (m : Lat n) : (∫⁻ z, ‖G m z‖ₑ ∂μ3) = ‖α m‖ₑ * ∫⁻ z, ‖H z‖ₑ ∂μ3 := by
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      exact lintegral_congr fun z ↦ by simp [G, ← ofReal_norm, UnitAddTorus.norm_mFourier_apply]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    refine (ENNReal.mul_lt_top ?_ hH_int.2).ne
    rw [show (∑' m : Lat n, ‖α m‖ₑ) = ENNReal.ofReal (∑' m : Lat n, ‖α m‖) from by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hα_sum]
      exact tsum_congr fun m ↦ (ofReal_norm _).symm]
    exact ENNReal.ofReal_lt_top
  have hlhs : ⟪h, locOpLInf ς g₁ g₂ f⟫_ℂ = ∑' m : Lat n, ∫ z, G m z ∂μ3 := by
    rw [locOpLInf_inner]; refine tsum_congr fun m ↦ ?_
    have houter : (∫ w : Torus n, (ς : Lat n × Torus n → ℂ) (m, w) *
          stftFun (⇑g₁) (⇑f) (m, w) * conj (stftFun (⇑g₂) (⇑h) (m, w))) =
        ∫ w : Torus n, ∫ p : Torus n × Torus n, G m (w, p) := by
      refine integral_congr_ae ((ae_slice_phaseMeas hς m).mono fun w hw ↦ ?_); dsimp only
      rw [hw, stftFun_eq_fourierZnL2_integral g₁ f m w, stftFun_eq_fourierZnL2_integral g₂ h m w,
        map_mul, conj_mFourier, neg_neg, ← integral_conj]
      let u1 : Torus n → ℂ := fun ξ ↦
        (fH : Torus n → ℂ) ξ * conj ((g1H : Torus n → ℂ) (ξ - w)) * UnitAddTorus.mFourier m ξ
      let u2 : Torus n → ℂ := fun η ↦
        conj ((hH : Torus n → ℂ) η) * (g2H : Torus n → ℂ) (η - w) * UnitAddTorus.mFourier (-m) η
      have hconj : (∫ η : Torus n, conj ((hH : Torus n → ℂ) η *
            conj ((g2H : Torus n → ℂ) (η - w)) * UnitAddTorus.mFourier m η)) = ∫ η, u2 η :=
        integral_congr_ae (Eventually.of_forall fun η ↦ by
          dsimp only [u2]; rw [map_mul, map_mul, starRingEnd_self_apply, conj_mFourier])
      rw [hconj, show (α m * β w) * (UnitAddTorus.mFourier (-m) w * ∫ ξ, u1 ξ) *
            (UnitAddTorus.mFourier m w * ∫ η, u2 η) =
          (α m * β w) * (UnitAddTorus.mFourier (-m) w * UnitAddTorus.mFourier m w) *
            ((∫ ξ, u1 ξ) * (∫ η, u2 η)) from by ring,
        mFourier_neg_mul_self, mul_one, ← integral_prod_mul u1 u2, ← Measure.volume_eq_prod,
        ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ⟨ξ, η⟩ ↦ by
        dsimp only [G, H, u1, u2]; rw [← mFourier_sub_torus m ξ η]; ring)
    have hGm_int : Integrable (G m) μ3 := hH_int.bdd_mul
      ((Continuous.const_mul (by fun_prop) _).comp
        (continuous_snd.snd.sub continuous_snd.fst)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one])
    rw [houter]; exact (integral_prod (G m) hGm_int).symm
  have hF_int : Integrable (fun z : Torus n × (Torus n × Torus n) ↦
      fourierZn (⇑α) (z.2.2 - z.2.1) * H z) μ3 :=
    hH_int.bdd_mul ((continuous_fourierZn hα_sum).comp
      (continuous_snd.snd.sub continuous_snd.fst)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ norm_fourierZn_le hα_sum _)
  have hsum_eq : (fun z : Torus n × (Torus n × Torus n) ↦ ∑' m : Lat n, G m z) =
      fun z ↦ fourierZn (⇑α) (z.2.2 - z.2.1) * H z := funext fun z ↦ by
    simp only [G, fourierZn_apply, ← tsum_mul_right]; exact tsum_congr fun m ↦ by ring
  rw [hlhs, ← integral_tsum hG_meas hG_sum, hsum_eq, integral_prod _ hF_int,
    integral_integral_swap hF_int, integral_prod _ hF_int.integral_prod_right]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦
    integral_congr_ae (Eventually.of_forall fun η ↦ ?_))
  have hin : (∫ w : Torus n, fourierZn (⇑α) (η - ξ) * H (w, ξ, η)) =
      (∫ w : Torus n, β w * conj ((g1H : Torus n → ℂ) (ξ - w)) * (g2H : Torus n → ℂ) (η - w)) *
        (fourierZn (⇑α) (η - ξ) * (fH : Torus n → ℂ) ξ * conj ((hH : Torus n → ℂ) η)) := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp only [H]; ring)
  simpa only [paracommutatorKernel, fH, hH, g1H, g2H, mul_assoc] using hin

/-! ### 3. Section 7: A Paraproduct Connection (`main.tex:792-845`) -/

/-- Reflected conjugate window $\tilde{g}(k) = \overline{g(-k)}$ (`main.tex:796`). -/
def gTilde {n : ℕ} (g : ell2 n) (k : Lat n) : ℂ := conj (g (-k))

@[simp]
theorem gTilde_apply {n : ℕ} (g : ell2 n) (k : Lat n) :
    gTilde g k = conj (g (-k)) := by rw [gTilde]

private lemma modFun_gTilde_eq {n : ℕ} (g : ell2 n) (w : Torus n) (u : Lat n) :
    modFun w (gTilde g) u = conj (modFun w (⇑g) (-u)) := by
  rw [modFun_apply, gTilde_apply, modFun_apply, map_mul, conj_mFourier, neg_neg]

private lemma discreteConv_comm {n : ℕ} (a b : Lat n → ℂ) (m : Lat n) :
    discreteConv a b m = discreteConv b a m := by
  rw [discreteConv_def, discreteConv_def, ← (Equiv.subLeft m).tsum_eq fun u ↦ b u * a (m - u)]
  exact tsum_congr fun k ↦ by simp [mul_comm]

private lemma stftFun_eq_discreteConv_gTilde {n : ℕ} (g f : ell2 n) (m : Lat n) (w : Torus n) :
    stftFun (⇑g) (⇑f) (m, w) =
      UnitAddTorus.mFourier (-m) w * discreteConv (modFun w (gTilde g)) (⇑f) m := by
  rw [stftFun_eq_discreteConv, discreteConv_comm,
    show (fun u ↦ conj (modFun w (⇑g) (-u))) = modFun w (gTilde g) from
      funext fun u ↦ (modFun_gTilde_eq g w u).symm]

/-- Paraproduct $p_{g_1, g_2}(f, h)$ (`main.tex:822`). -/
def paraproduct {n : ℕ} (g₁ g₂ f h : ell2 n) (k : Lat n) : ℂ :=
  ∫ w : Torus n, discreteConv (modFun w (gTilde g₁)) (⇑f) k *
    conj (discreteConv (fun u ↦ conj (modFun w (⇑g₂) (-u))) (⇑h) k)

/-- Pointwise identity $p_{g_1, g_2}(f, h)(m) = \int_{\mathbb{T}^n} V_{g_1} f(m, w)\,
\overline{V_{g_2} h(m, w)}\, dw$ (`main.tex:818-822`). -/
theorem sec7_paraproduct_eq_integral_stft {n : ℕ} (g₁ g₂ f h : ell2 n) (m : Lat n) :
    paraproduct g₁ g₂ f h m =
      ∫ w : Torus n, stftFun (⇑g₁) (⇑f) (m, w) * conj (stftFun (⇑g₂) (⇑h) (m, w)) := by
  rw [paraproduct]; refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_); dsimp only
  have h2 : stftFun (⇑g₂) (⇑h) (m, w) = UnitAddTorus.mFourier (-m) w *
      discreteConv (fun u ↦ conj (modFun w (⇑g₂) (-u))) (⇑h) m := by
    rw [stftFun_eq_discreteConv, discreteConv_comm]
  rw [stftFun_eq_discreteConv_gTilde, h2, map_mul, conj_mFourier, neg_neg, mul_mul_mul_comm,
    mFourier_neg_mul_self, one_mul]

/-- Pointwise convolution form of $\mathfrak{L}^{g_1, g_2}_\varsigma f(k)$ (`main.tex:812`). -/
theorem sec7_locOp_apply_conv {n : ℕ} (α : ellP n ∞) (ς : PhaseLp n ∞)
    (hς : (ς : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n] fun z ↦ α z.1)
    (g₁ g₂ f : ell2 n) (k : Lat n) :
    locOpLInf ς g₁ g₂ f k = ∫ w : Torus n,
      discreteConv (fun m ↦ α m * discreteConv (modFun w (gTilde g₁)) (⇑f) m)
        (modFun w (⇑g₂)) k := by
  let F : Lat n × Torus n → ℂ := fun z ↦
    α z.1 * stftFun (⇑g₁) (⇑f) z * modFun z.2 (transFun z.1 (⇑g₂)) k
  have hst2 (z : Lat n × Torus n) :
      modFun z.2 (transFun z.1 (⇑g₂)) k = conj (stftFun (⇑g₂) (⇑(ell2Single k)) z) := by
    rw [stftFun_ell2_eq_inner, inner_conj_symm, lp.inner_eq_tsum, tsum_eq_single k]
    · simp [RCLike.inner_apply, modOp_apply, transOp_apply]
    · intro j hj; simp [RCLike.inner_apply, hj]
  have hF_int : Integrable F (phaseMeas n) := by
    have hbase := (stftFun_memLp2 g₁ f).integrable_mul
      ((stftFun_memLp2 g₂ (ell2Single k)).of_le_mul (c := 1)
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (stftFun_memLp2 g₂ (ell2Single k)).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ by simp))
    simpa only [F, hst2, mul_assoc, Pi.mul_apply, Function.comp_apply] using hbase.bdd_mul
      ((measurable_of_countable (⇑α)).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ lp.norm_apply_le_norm (by simp) α z.1)
  have hprod_int : Integrable F (Measure.count.prod volume) := phaseMeas_def (n := n) ▸ hF_int
  have hlhs : locOpLInf ς g₁ g₂ f k = ∑' m : Lat n, ∫ w : Torus n, F (m, w) := by
    rw [locOpLInf_apply]
    exact tsum_congr fun m ↦ integral_congr_ae ((ae_slice_phaseMeas hς m).mono fun w hw ↦ by
      dsimp only [F]; rw [hw])
  have hslice_int := (integrable_prod_iff' hprod_int.aestronglyMeasurable).mp hprod_int |>.1
  rw [hlhs, ← integral_phaseMeas hF_int, phaseMeas_def, integral_prod_symm F hprod_int]
  refine integral_congr_ae (hslice_int.mono fun w hw ↦ ?_); dsimp only
  rw [integral_countable hw, discreteConv_def]; refine tsum_congr fun m ↦ ?_
  rw [MeasureTheory.count_real_singleton m, one_smul]
  have h2 : modFun w (transFun m (⇑g₂)) k =
      UnitAddTorus.mFourier m w * modFun w (⇑g₂) (k - m) := by
    rw [modFun_apply, transFun_apply, modFun_apply]
    conv_lhs => rw [show k = m + (k - m) from by abel, add_sub_cancel_left,
      UnitAddTorus.mFourier_add]
    rw [mul_assoc]
  dsimp only [F]; rw [stftFun_eq_discreteConv_gTilde, h2]
  rw [show α m * (UnitAddTorus.mFourier (-m) w * discreteConv (modFun w (gTilde g₁)) (⇑f) m) *
        (UnitAddTorus.mFourier m w * modFun w (⇑g₂) (k - m)) =
      (UnitAddTorus.mFourier (-m) w * UnitAddTorus.mFourier m w) *
        (α m * discreteConv (modFun w (gTilde g₁)) (⇑f) m * modFun w (⇑g₂) (k - m)) from by ring,
    mFourier_neg_mul_self, one_mul]

/-- **Section 7 Paraproduct Operator Identity** (`main.tex:815-819`). -/
theorem sec7_locOp_paraproduct {n : ℕ} (α : ellP n ∞) (ς : PhaseLp n ∞)
    (hς : (ς : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n] fun z ↦ α z.1)
    (g₁ g₂ f h : ell2 n) :
    ⟪h, locOpLInf ς g₁ g₂ f⟫_ℂ = ∑' k : Lat n, α k * paraproduct g₁ g₂ f h k := by
  rw [locOpLInf_inner]; refine tsum_congr fun k ↦ ?_
  rw [sec7_paraproduct_eq_integral_stft, ← integral_const_mul]
  exact integral_congr_ae ((ae_slice_phaseMeas hς k).mono fun w hw ↦ by
    dsimp only; rw [hw, mul_assoc])

/-- **Section 7 Paraproduct Sum Formula** (`main.tex:825-834`). -/
theorem sec7_paraproduct_sum {n : ℕ} (g₁ g₂ f h : ell2 n) :
    ∑' k : Lat n, paraproduct g₁ g₂ f h k =
      ∫ ξ : Torus n,
        (∫ w : Torus n, conj ((fourierZnL2 n g₁ : Torus n → ℂ) (ξ - w)) *
          (fourierZnL2 n g₂ : Torus n → ℂ) (ξ - w)) *
          (fourierZnL2 n f : Torus n → ℂ) ξ * conj ((fourierZnL2 n h : Torus n → ℂ) ξ) := by
  have hlhs : (∑' k : Lat n, paraproduct g₁ g₂ f h k) = ⟪h, f⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
    simp_rw [sec7_paraproduct_eq_integral_stft]; exact prop2_1_orthogonality_integral f h g₁ g₂
  have hinner_w (ξ : Torus n) :
      (∫ w : Torus n, conj ((fourierZnL2 n g₁ : Torus n → ℂ) (ξ - w)) *
        (fourierZnL2 n g₂ : Torus n → ℂ) (ξ - w)) = ⟪g₁, g₂⟫_ℂ := by
    rw [integral_sub_left_eq_self (fun u : Torus n ↦
      conj ((fourierZnL2 n g₁ : Torus n → ℂ) u) * (fourierZnL2 n g₂ : Torus n → ℂ) u) volume ξ,
      integral_conj_fourierZnL2_mul]
  simp_rw [hinner_w, mul_assoc, integral_const_mul]
  have hfh : (∫ ξ : Torus n, (fourierZnL2 n f : Torus n → ℂ) ξ *
        conj ((fourierZnL2 n h : Torus n → ℂ) ξ)) = ⟪h, f⟫_ℂ := by
    rw [← integral_conj_fourierZnL2_mul h f]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hlhs, hfh, mul_comm]

/-- **Section 7 $\ell^1$-Estimate on Paraproducts** (`main.tex:838-844`). -/
theorem sec7_paraproduct_l1_le {n : ℕ} (g₁ g₂ f h : ell2 n) :
    Summable (fun k : Lat n ↦ ‖paraproduct g₁ g₂ f h k‖) ∧
      ∑' k : Lat n, ‖paraproduct g₁ g₂ f h k‖ ≤ ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ := by
  classical
  have hfin (s : Finset (Lat n)) :
      ∑ k ∈ s, ‖paraproduct g₁ g₂ f h k‖ ≤ ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ := by
    let αFun : Lat n → ℂ := fun k ↦ if k ∈ s ∧ paraproduct g₁ g₂ f h k ≠ 0 then
      conj (paraproduct g₁ g₂ f h k) / (‖paraproduct g₁ g₂ f h k‖ : ℂ) else 0
    have hα_bdd (k : Lat n) : ‖αFun k‖ ≤ 1 := by
      dsimp only [αFun]; split_ifs with hk
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hk.2)]
      · norm_num
    let α : ellP n ∞ := ⟨αFun, memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; exact hα_bdd k⟩⟩
    have hφ_meas : AEStronglyMeasurable (fun z : Lat n × Torus n ↦ αFun z.1) (phaseMeas n) :=
      ((measurable_of_countable αFun).comp measurable_fst).aestronglyMeasurable
    let ς : PhaseLp n ∞ :=
      (memLp_top_of_bound hφ_meas 1 (Eventually.of_forall fun z ↦ hα_bdd z.1)).toLp _
    have hς_norm : ‖ς‖ ≤ 1 := by
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _), eLpNorm_exponent_top hφ_meas]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_eNorm_bound
        (Eventually.of_forall fun z ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hα_bdd z.1)))).trans_eq
        (ENNReal.toReal_ofReal zero_le_one)
    have hterm (k : Lat n) : α k * paraproduct g₁ g₂ f h k =
        if k ∈ s then (‖paraproduct g₁ g₂ f h k‖ : ℂ) else 0 := by
      change αFun k * paraproduct g₁ g₂ f h k = _
      by_cases hks : k ∈ s
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hks)]
        by_cases hk0 : paraproduct g₁ g₂ f h k = 0
        · simp [αFun, hks, hk0]
        · dsimp only [αFun]
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hks, hk0⟩), div_mul_eq_mul_div,
            mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
            sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk0))]
      · simp [αFun, hks]
    have hsum_eq : ⟪h, locOpLInf ς g₁ g₂ f⟫_ℂ = ∑ k ∈ s, (‖paraproduct g₁ g₂ f h k‖ : ℂ) := by
      rw [sec7_locOp_paraproduct α ς (MemLp.coeFn_toLp _) g₁ g₂ f h]; simp_rw [hterm]
      exact (tsum_eq_sum fun k hk ↦ by simp [hk]).trans
        (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
    rw [show ∑ k ∈ s, ‖paraproduct g₁ g₂ f h k‖ = ‖⟪h, locOpLInf ς g₁ g₂ f⟫_ℂ‖ from by
      rw [hsum_eq, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((locOpLInf_norm_le_ell2 ς g₁ g₂).trans (show _ ≤ 1 * ‖g₁‖ * ‖g₂‖ by gcongr))
        (norm_nonneg f))) (norm_nonneg h)).trans_eq (by ring))
  exact ⟨summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin⟩

/-! ### 4. Section 8: Fourier Multipliers (`main.tex:847-880`) -/

private def torusMulFun {n : ℕ} (μ : Torus n → ℂ) (hμ_meas : AEStronglyMeasurable μ volume)
    {C : ℝ} (hμ_bound : ∀ᵐ ξ : Torus n, ‖μ ξ‖ ≤ C) (f : L2Torus n) : L2Torus n :=
  ((Lp.memLp f).of_le_mul (c := C) (hμ_meas.mul (Lp.aestronglyMeasurable f))
    (hμ_bound.mono fun ξ hξ ↦ by
      change ‖μ ξ * (f : Torus n → ℂ) ξ‖ ≤ _
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _))).toLp
    (fun ξ ↦ μ ξ * (f : Torus n → ℂ) ξ)

private lemma torusMulFun_ae {n : ℕ} (μ : Torus n → ℂ) (hμ_meas : AEStronglyMeasurable μ volume)
    {C : ℝ} (hμ_bound : ∀ᵐ ξ : Torus n, ‖μ ξ‖ ≤ C) (f : L2Torus n) :
    (torusMulFun μ hμ_meas hμ_bound f : Torus n → ℂ) =ᵐ[volume]
      fun ξ ↦ μ ξ * (f : Torus n → ℂ) ξ := MemLp.coeFn_toLp _

private def torusMulL2 {n : ℕ} (μ : Torus n → ℂ) (hμ_meas : AEStronglyMeasurable μ volume)
    {C : ℝ} (hC : 0 ≤ C) (hμ_bound : ∀ᵐ ξ : Torus n, ‖μ ξ‖ ≤ C) : L2Torus n →L[ℂ] L2Torus n :=
  LinearMap.mkContinuous
    { toFun := torusMulFun μ hμ_meas hμ_bound
      map_add' := fun f g ↦ by
        ext1; filter_upwards [torusMulFun_ae μ hμ_meas hμ_bound (f + g),
          torusMulFun_ae μ hμ_meas hμ_bound f, torusMulFun_ae μ hμ_meas hμ_bound g,
          Lp.coeFn_add (torusMulFun μ hμ_meas hμ_bound f) (torusMulFun μ hμ_meas hμ_bound g),
          Lp.coeFn_add f g] with ξ hfg hf hg hsum hfg'
        rw [hfg, hsum, Pi.add_apply, hf, hg, hfg', Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext1; filter_upwards [torusMulFun_ae μ hμ_meas hμ_bound (c • f),
          torusMulFun_ae μ hμ_meas hμ_bound f,
          Lp.coeFn_smul c (torusMulFun μ hμ_meas hμ_bound f), Lp.coeFn_smul c f]
          with ξ hcf hf hsm hcf'
        rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hf, hcf', Pi.smul_apply,
          smul_eq_mul]; ring }
    C fun f ↦ by
      change ‖torusMulFun μ hμ_meas hμ_bound f‖ ≤ C * ‖f‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (torusMulFun_ae μ hμ_meas hμ_bound f)]
      have hle : eLpNorm (fun ξ ↦ μ ξ * (f : Torus n → ℂ) ξ) 2 volume ≤
          ENNReal.ofReal C * eLpNorm (⇑f) 2 volume := by
        calc eLpNorm (fun ξ ↦ μ ξ * (f : Torus n → ℂ) ξ) 2 volume
            ≤ eLpNorm (fun ξ ↦ (C : ℝ) • (f : Torus n → ℂ) ξ) 2 volume :=
              eLpNorm_mono_ae (hμ_meas.mul (Lp.aestronglyMeasurable f)) (hμ_bound.mono fun ξ hξ ↦ by
                change ‖μ ξ * (f : Torus n → ℂ) ξ‖ ≤ _; rw [norm_mul, norm_smul,
                  Real.norm_of_nonneg hC]; exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _))
          _ = ENNReal.ofReal C * eLpNorm (⇑f) 2 volume := by
              rw [show (fun ξ ↦ (C : ℝ) • (f : Torus n → ℂ) ξ) = (C : ℝ) • (⇑f) from rfl,
                eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.memLp f).eLpNorm_lt_top.ne) hle).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

/-- Fourier multiplier $T_\mu : \ell^2(\mathbb{Z}^n) \to \ell^2(\mathbb{Z}^n)$ (`main.tex:876-878`).
-/
def fourierMultOp {n : ℕ} (μ : Torus n → ℂ) (hμ_meas : AEStronglyMeasurable μ volume)
    {C : ℝ} (hC : 0 ≤ C) (hμ_bound : ∀ᵐ ξ : Torus n, ‖μ ξ‖ ≤ C) : ell2 n →L[ℂ] ell2 n :=
  (fourierTnL2 n).toLinearIsometry.toContinuousLinearMap ∘L
    torusMulL2 μ hμ_meas hC hμ_bound ∘L (fourierZnL2 n).toLinearIsometry.toContinuousLinearMap

theorem fourierZnL2_fourierMultOp_ae {n : ℕ} (μ : Torus n → ℂ)
    (hμ_meas : AEStronglyMeasurable μ volume) {C : ℝ} (hC : 0 ≤ C)
    (hμ_bound : ∀ᵐ ξ : Torus n, ‖μ ξ‖ ≤ C) (f : ell2 n) :
    (fourierZnL2 n (fourierMultOp μ hμ_meas hC hμ_bound f) : Torus n → ℂ) =ᵐ[volume]
      fun ξ ↦ μ ξ * (fourierZnL2 n f : Torus n → ℂ) ξ := by
  have heq : fourierZnL2 n (fourierMultOp μ hμ_meas hC hμ_bound f) =
      torusMulL2 μ hμ_meas hC hμ_bound (fourierZnL2 n f) := by
    rw [fourierMultOp]
    change fourierZnL2 n (fourierTnL2 n (torusMulL2 μ hμ_meas hC hμ_bound (fourierZnL2 n f))) = _
    rw [fourierZnL2_fourierTnL2]
  rw [heq]; exact torusMulFun_ae μ hμ_meas hμ_bound (fourierZnL2 n f)

theorem inner_fourierMultOp {n : ℕ} (μ : Torus n → ℂ) (hμ_meas : AEStronglyMeasurable μ volume)
    {C : ℝ} (hC : 0 ≤ C) (hμ_bound : ∀ᵐ ξ : Torus n, ‖μ ξ‖ ≤ C) (f h : ell2 n) :
    ⟪h, fourierMultOp μ hμ_meas hC hμ_bound f⟫_ℂ = ∫ ξ : Torus n,
      μ ξ * (fourierZnL2 n f : Torus n → ℂ) ξ * conj ((fourierZnL2 n h : Torus n → ℂ) ξ) := by
  rw [← inner_fourierZnL2, L2.inner_def]
  exact integral_congr_ae ((fourierZnL2_fourierMultOp_ae μ hμ_meas hC hμ_bound f).mono
    fun _ hξ ↦ by dsimp only; rw [RCLike.inner_apply, hξ])

theorem norm_fourierMultOp_le {n : ℕ} (μ : Torus n → ℂ) (hμ_meas : AEStronglyMeasurable μ volume)
    {C : ℝ} (hC : 0 ≤ C) (hμ_bound : ∀ᵐ ξ : Torus n, ‖μ ξ‖ ≤ C) :
    ‖fourierMultOp μ hμ_meas hC hμ_bound‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  change ‖fourierTnL2 n (torusMulL2 μ hμ_meas hC hμ_bound (fourierZnL2 n f))‖ ≤ C * ‖f‖
  rw [norm_fourierTnL2]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_fourierZnL2, torusMulL2]
  exact mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg _)

/-- Fourier multiplier symbol $\mu(\xi) = \int_{\mathbb{T}^n} \beta(w)\,
\overline{\hat{g}_1(\xi - w)}\, \hat{g}_2(\xi - w)\, dw$ (`main.tex:878`). -/
def fourierMultSymbol {n : ℕ} (g₁ g₂ : ell2 n) (β : Torus n → ℂ) (ξ : Torus n) : ℂ :=
  ∫ w : Torus n, β w * conj ((fourierZnL2 n g₁ : Torus n → ℂ) (ξ - w)) *
    (fourierZnL2 n g₂ : Torus n → ℂ) (ξ - w)

theorem fourierMultSymbol_aestronglyMeasurable {n : ℕ} (g₁ g₂ : ell2 n) (β : Torus n → ℂ)
    (hβ_meas : AEStronglyMeasurable β volume) {C : ℝ} (_hC : 0 ≤ C)
    (_hβ_bound : ∀ᵐ w : Torus n, ‖β w‖ ≤ C) :
    AEStronglyMeasurable (fourierMultSymbol g₁ g₂ β) volume := by
  let g1H := fourierZnL2 n g₁; let g2H := fourierZnL2 n g₂
  have hmp_sub := measurePreserving_sub_snd_torus.comp
    (Measure.measurePreserving_swap (μ := (volume : Measure (Torus n))) (ν := volume))
  have hmeas : AEStronglyMeasurable (fun p : Torus n × Torus n ↦
      β p.2 * conj ((g1H : Torus n → ℂ) (p.1 - p.2)) * (g2H : Torus n → ℂ) (p.1 - p.2))
      (volume.prod volume) :=
    ((hβ_meas.comp_measurePreserving MeasureTheory.measurePreserving_snd).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable g1H).comp_measurePreserving hmp_sub))).mul
      ((Lp.aestronglyMeasurable g2H).comp_measurePreserving hmp_sub)
  exact hmeas.integral_prod_right'

private lemma integrable_fourierMultSymbol_slice {n : ℕ} (g₁ g₂ : ell2 n) (β : Torus n → ℂ)
    (hβ_meas : AEStronglyMeasurable β volume) {C : ℝ} (hβ_bound : ∀ᵐ w : Torus n, ‖β w‖ ≤ C)
    (ξ : Torus n) :
    Integrable (fun w : Torus n ↦ β w * conj ((fourierZnL2 n g₁ : Torus n → ℂ) (ξ - w)) *
      (fourierZnL2 n g₂ : Torus n → ℂ) (ξ - w)) volume := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Torus n)) ξ
  have hu1 := (Lp.memLp (fourierZnL2 n g₁)).comp_measurePreserving hmp
  have hu2 := (Lp.memLp (fourierZnL2 n g₂)).comp_measurePreserving hmp
  have hbase := (hu1.of_le_mul (c := 1)
    (Complex.continuous_conj.comp_aestronglyMeasurable hu1.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp)).integrable_mul hu2
  simpa only [mul_assoc, Pi.mul_apply, Function.comp_apply] using hbase.bdd_mul hβ_meas hβ_bound

theorem norm_fourierMultSymbol_le {n : ℕ} (g₁ g₂ : ell2 n) (β : Torus n → ℂ)
    (hβ_meas : AEStronglyMeasurable β volume) {C : ℝ} (hC : 0 ≤ C)
    (hβ_bound : ∀ᵐ w : Torus n, ‖β w‖ ≤ C) (ξ : Torus n) :
    ‖fourierMultSymbol g₁ g₂ β ξ‖ ≤ C * ‖g₁‖ * ‖g₂‖ := by
  let g1H := fourierZnL2 n g₁; let g2H := fourierZnL2 n g₂
  let absL2 (u : L2Torus n) : L2Torus n :=
    ((Lp.memLp u).of_le_mul (c := 1)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u).norm)
      (Eventually.of_forall fun _ ↦ by simp)).toLp (fun w ↦ (‖(u : Torus n → ℂ) w‖ : ℂ))
  have habs_ae (u : L2Torus n) :
      (absL2 u : Torus n → ℂ) =ᵐ[volume] fun w ↦ (‖(u : Torus n → ℂ) w‖ : ℂ) :=
    MemLp.coeFn_toLp _
  have habs_norm (u : L2Torus n) : ‖absL2 u‖ ≤ ‖u‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (habs_ae u)]
    exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne
      (eLpNorm_mono_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u).norm) (Eventually.of_forall fun _ ↦ by simp))
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Torus n)) ξ
  have hint_prod := ((Lp.memLp g1H).comp_measurePreserving hmp).norm.integrable_mul
    ((Lp.memLp g2H).comp_measurePreserving hmp).norm
  have hcs_real : (∫ w : Torus n,
        ‖(g1H : Torus n → ℂ) (ξ - w)‖ * ‖(g2H : Torus n → ℂ) (ξ - w)‖) ≤ ‖g₁‖ * ‖g₂‖ := by
    rw [integral_sub_left_eq_self (fun u : Torus n ↦
      ‖(g1H : Torus n → ℂ) u‖ * ‖(g2H : Torus n → ℂ) u‖) volume ξ]
    have hinner : ⟪absL2 g1H, absL2 g2H⟫_ℂ =
        ((∫ w : Torus n, ‖(g1H : Torus n → ℂ) w‖ * ‖(g2H : Torus n → ℂ) w‖ : ℝ) : ℂ) := by
      rw [L2.inner_def]
      trans ∫ w : Torus n, ((‖(g1H : Torus n → ℂ) w‖ * ‖(g2H : Torus n → ℂ) w‖ : ℝ) : ℂ)
      · refine integral_congr_ae ?_
        filter_upwards [habs_ae g1H, habs_ae g2H] with w hw1 hw2
        rw [RCLike.inner_apply, hw1, hw2, Complex.conj_ofReal]; push_cast; ring
      · exact integral_ofReal
    rw [show ∫ w : Torus n, ‖(g1H : Torus n → ℂ) w‖ * ‖(g2H : Torus n → ℂ) w‖ =
      (⟪absL2 g1H, absL2 g2H⟫_ℂ).re from by rw [hinner, Complex.ofReal_re]]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul (habs_norm _) (habs_norm _) (norm_nonneg _) (norm_nonneg _)).trans_eq
        (by rw [norm_fourierZnL2, norm_fourierZnL2])))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (integrable_fourierMultSymbol_slice g₁ g₂ β hβ_meas hβ_bound ξ).norm
    (hint_prod.const_mul C) (hβ_bound.mono fun w hw ↦ ?_)).trans ?_)
  · dsimp only; rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs_real hC

private lemma fourierZnL2_ell2Single_ae {n : ℕ} (k : Lat n) :
    (fourierZnL2 n (ell2Single k) : Torus n → ℂ) =ᵐ[volume]
      fun w ↦ UnitAddTorus.mFourier (-k) w := by
  have hsum : Summable fun j : Lat n ↦ ‖ell2Single k j‖ :=
    summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by simp [Finset.mem_singleton.not.mp hj]
  filter_upwards [fourierZnL2_eq_toLp_of_summable (ell2Single k) hsum] with w hw
  rw [hw, fourierZn_apply, tsum_eq_single k fun j hj ↦ by simp [hj]]; simp

private lemma stftFun_ell2Single_right {n : ℕ} (g : ell2 n) (k m : Lat n) (w : Torus n) :
    stftFun (⇑g) (⇑(ell2Single k)) (m, w) = conj (g (k - m)) * UnitAddTorus.mFourier (-k) w := by
  rw [stftFun_apply, tsum_eq_single k fun j hj ↦ by simp [hj]]; simp

private lemma eq_zero_of_add_single_bound {n : ℕ} (D : ell2 n → ℂ)
    (hadd : ∀ x y, D (x + y) = D x + D y)
    (hsingle : ∀ (c : ℂ) (k : Lat n), D (c • ell2Single k) = 0)
    (M : ℝ) (hM : 0 ≤ M) (hbdd : ∀ x, ‖D x‖ ≤ M * ‖x‖) (x : ell2 n) : D x = 0 := by
  have hzero : D 0 = 0 := by
    have h0 := hadd 0 0; rw [zero_add] at h0; exact left_eq_add.mp h0
  have hsum_zero (s : Finset (Lat n)) : D (∑ k ∈ s, x k • ell2Single k) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | @insert a s ha ih => rw [Finset.sum_insert ha, hadd, hsingle, ih, zero_add]
  have hsub (u v : ell2 n) : D (u - v) = D u - D v := by
    have h0 := hadd (u - v) v; rw [sub_add_cancel] at h0; exact eq_sub_of_add_eq h0.symm
  have hfin_apply (t : Finset (Lat n)) (j : Lat n) :
      (∑ k ∈ t, x k • ell2Single k) j = if j ∈ t then x j else 0 := by
    classical
    induction t using Finset.induction_on generalizing j with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ell2Single_apply, ih]; by_cases hja : j = a <;> simp [hja, ha]
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  have hxs : Summable fun k : Lat n ↦ ‖x k‖ ^ 2 := by
    simpa using (lp.memℓp x).summable (by norm_num)
  let δ : ℝ := ε / (M + 1); have hδ : 0 < δ := div_pos hε (by linarith)
  have htail : Tendsto (fun s : Finset (Lat n) ↦
      (∑' k : Lat n, ‖x k‖ ^ 2) - ∑ k ∈ s, ‖x k‖ ^ 2) atTop (𝓝 0) := by
    rw [← sub_self (∑' k : Lat n, ‖x k‖ ^ 2)]; exact tendsto_const_nhds.sub hxs.hasSum
  obtain ⟨s, hs⟩ := (htail.eventually (gt_mem_nhds (sq_pos_of_pos hδ))).exists
  let x_s : ell2 n := ∑ k ∈ s, x k • ell2Single k
  have hdiff_lt : ‖x - x_s‖ < δ := by
    refine (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp ?_
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity),
      Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num), Real.rpow_one]
    have hsub_norm : (fun k : Lat n ↦ ‖(x - x_s) k‖ ^ (2 : ℝ)) =
        fun k ↦ ‖x k‖ ^ 2 - (if k ∈ s then ‖x k‖ ^ 2 else 0) := funext fun k ↦ by
      dsimp only [x_s]; rw [lp.coeFn_sub, Pi.sub_apply, hfin_apply s k]
      by_cases hk : k ∈ s <;> simp [hk]
    have hsum_s : (∑' k : Lat n, if k ∈ s then ‖x k‖ ^ 2 else 0) = ∑ k ∈ s, ‖x k‖ ^ 2 :=
      (tsum_eq_sum (s := s) fun k hk ↦ by simp [hk]).trans
        (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
    rwa [hsub_norm, hxs.tsum_sub (summable_of_ne_finset_zero (s := s) fun k hk ↦ by simp [hk]),
      hsum_s]
  rw [show D x = D (x - x_s) from by rw [hsub, hsum_zero s, sub_zero]]
  exact (hbdd _).trans ((mul_le_mul (by linarith) hdiff_lt.le (norm_nonneg _)
    (by linarith)).trans_eq (mul_div_cancel₀ ε (by linarith)))

/-- **Section 8 Fourier Multiplier Identity** (`main.tex:849-878`): when $\varsigma(m, w) =
\beta(w)$ depends only on $w \in \mathbb{T}^n$, $\mathfrak{L}^{g_1, g_2}_\varsigma$ equals the
Fourier multiplier `fourierMultOp` with symbol `fourierMultSymbol g₁ g₂ β`. -/
theorem sec8_locOp_fourierMultiplier {n : ℕ} (g₁ g₂ : ell2 n) (β : Torus n → ℂ)
    (hβ_meas : AEStronglyMeasurable β volume) {C : ℝ} (hC : 0 ≤ C)
    (hβ_bound : ∀ᵐ w : Torus n, ‖β w‖ ≤ C) (ς : PhaseLp n ∞)
    (hς : (ς : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n] fun z ↦ β z.2) :
    locOpLInf ς g₁ g₂ =
      fourierMultOp (fourierMultSymbol g₁ g₂ β)
        (fourierMultSymbol_aestronglyMeasurable g₁ g₂ β hβ_meas hC hβ_bound)
        (mul_nonneg (mul_nonneg hC (norm_nonneg g₁)) (norm_nonneg g₂))
        (Eventually.of_forall (norm_fourierMultSymbol_le g₁ g₂ β hβ_meas hC hβ_bound)) := by
  have hς_norm : ‖ς‖ ≤ C := by
    have hqmp : QuasiMeasurePreserving Prod.snd (phaseMeas n) volume := by
      rw [phaseMeas_def]; exact Measure.quasiMeasurePreserving_snd
    rw [Lp.norm_def, eLpNorm_congr_ae hς]
    change (eLpNorm (β ∘ Prod.snd) ∞ (phaseMeas n)).toReal ≤ C
    rw [eLpNorm_exponent_top (hβ_meas.comp_quasiMeasurePreserving hqmp)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_eNorm_bound
      ((hqmp.ae hβ_bound).mono fun z hz ↦ by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hz))).trans_eq
      (ENNReal.toReal_ofReal hC)
  let FM := fourierMultOp (fourierMultSymbol g₁ g₂ β)
    (fourierMultSymbol_aestronglyMeasurable g₁ g₂ β hβ_meas hC hβ_bound)
    (mul_nonneg (mul_nonneg hC (norm_nonneg g₁)) (norm_nonneg g₂))
    (Eventually.of_forall (norm_fourierMultSymbol_le g₁ g₂ β hβ_meas hC hβ_bound))
  let B : ell2 n → ell2 n → ℂ := fun f h ↦ ⟪h, locOpLInf ς g₁ g₂ f⟫_ℂ - ⟪h, FM f⟫_ℂ
  let g1H := fourierZnL2 n g₁; let g2H := fourierZnL2 n g₂
  have hB_single (c d : Lat n) : B (ell2Single c) (ell2Single d) = 0 := by
    have hL : ⟪ell2Single d, locOpLInf ς g₁ g₂ (ell2Single c)⟫_ℂ =
        (∫ w : Torus n, β w * UnitAddTorus.mFourier (d - c) w) *
          ∫ u : Torus n, conj ((g1H : Torus n → ℂ) u) * (g2H : Torus n → ℂ) u *
            UnitAddTorus.mFourier (d - c) u := by
      rw [locOpLInf_inner]
      have hterm (m : Lat n) :
          (∫ w : Torus n, (ς : Lat n × Torus n → ℂ) (m, w) *
            stftFun (⇑g₁) (⇑(ell2Single c)) (m, w) *
            conj (stftFun (⇑g₂) (⇑(ell2Single d)) (m, w))) =
          (conj (g₁ (c - m)) * g₂ (d - m)) *
            ∫ w : Torus n, β w * UnitAddTorus.mFourier (d - c) w := by
        rw [← integral_const_mul]
        refine integral_congr_ae ((ae_slice_phaseMeas hς m).mono fun w hw ↦ ?_); dsimp only
        rw [hw, stftFun_ell2Single_right, stftFun_ell2Single_right, map_mul,
          starRingEnd_self_apply, conj_mFourier, neg_neg, show d - c = -c + d by abel,
          UnitAddTorus.mFourier_add]; ring
      simp_rw [hterm, tsum_mul_right]; rw [mul_comm]; congr 1
      have htr : fourierZnL2 n (transOp (c - d) g₂) = torusModL2 (d - c) g2H := by
        apply (fourierTnL2 n).injective
        rw [fourierTnL2_fourierZnL2, fourierTnL2_torusModL2, fourierTnL2_fourierZnL2, neg_sub]
      calc ∑' m : Lat n, conj (g₁ (c - m)) * g₂ (d - m)
          = ∑' u : Lat n, conj (g₁ u) * g₂ (d - (c - u)) := by
            rw [← (Equiv.subLeft c).tsum_eq fun u ↦ conj (g₁ u) * g₂ (d - (c - u))]
            exact tsum_congr fun m ↦ by simp [Equiv.subLeft_apply]
        _ = ⟪g₁, transOp (c - d) g₂⟫_ℂ := by
            rw [lp.inner_eq_tsum]; refine tsum_congr fun u ↦ ?_
            rw [RCLike.inner_apply, transOp_apply, show u - (c - d) = d - (c - u) by abel,
              mul_comm]
        _ = ⟪g1H, torusModL2 (d - c) g2H⟫_ℂ := by rw [← inner_fourierZnL2, htr]
        _ = _ := by
            rw [L2.inner_def]
            refine integral_congr_ae ((torusModL2_ae (d - c) g2H).mono fun u hu ↦ ?_)
            dsimp only; rw [RCLike.inner_apply, hu]; ring
    have hR : ⟪ell2Single d, FM (ell2Single c)⟫_ℂ =
        (∫ w : Torus n, β w * UnitAddTorus.mFourier (d - c) w) *
          ∫ u : Torus n, conj ((g1H : Torus n → ℂ) u) * (g2H : Torus n → ℂ) u *
            UnitAddTorus.mFourier (d - c) u := by
      rw [inner_fourierMultOp]
      have hsub_mp := measurePreserving_sub_snd_torus.comp
        (Measure.measurePreserving_swap (μ := (volume : Measure (Torus n))) (ν := volume))
      let K : Torus n × Torus n → ℂ := fun p ↦
        β p.2 * conj ((g1H : Torus n → ℂ) (p.1 - p.2)) * (g2H : Torus n → ℂ) (p.1 - p.2) *
          UnitAddTorus.mFourier (d - c) p.1
      have hK_meas : AEStronglyMeasurable K (volume.prod volume) :=
        (((hβ_meas.comp_measurePreserving MeasureTheory.measurePreserving_snd).mul
          (Complex.continuous_conj.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable g1H).comp_measurePreserving hsub_mp))).mul
          ((Lp.aestronglyMeasurable g2H).comp_measurePreserving hsub_mp)).mul
          ((UnitAddTorus.mFourier (d - c)).continuous.aestronglyMeasurable.comp_measurePreserving
            MeasureTheory.measurePreserving_fst)
      have hK_int : Integrable K (volume.prod volume) := by
        have hdom := (hsub_mp.integrable_comp_of_integrable
          ((Lp.memLp g1H).norm.integrable_mul (Lp.memLp g2H).norm)).const_mul C
        refine hdom.mono' hK_meas
          ((MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae hβ_bound).mono
            fun ⟨ξ, w⟩ hw ↦ ?_)
        dsimp only [K]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj,
          UnitAddTorus.norm_mFourier_apply, mul_one, mul_assoc]
        exact mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hint1 : (∫ ξ : Torus n, fourierMultSymbol g₁ g₂ β ξ *
            (fourierZnL2 n (ell2Single c) : Torus n → ℂ) ξ *
            conj ((fourierZnL2 n (ell2Single d) : Torus n → ℂ) ξ)) =
          ∫ ξ : Torus n, ∫ w : Torus n, K (ξ, w) := by
        refine integral_congr_ae ?_
        filter_upwards [fourierZnL2_ell2Single_ae c, fourierZnL2_ell2Single_ae d] with ξ hc hd
        rw [hc, hd, conj_mFourier, neg_neg, fourierMultSymbol, ← integral_mul_const,
          ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        dsimp only [K]; rw [show d - c = -c + d by abel, UnitAddTorus.mFourier_add]; ring
      rw [hint1, integral_integral_swap hK_int, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_); dsimp only
      rw [← integral_const_mul, ← integral_sub_right_eq_self (fun u : Torus n ↦
        (β w * UnitAddTorus.mFourier (d - c) w) * (conj ((g1H : Torus n → ℂ) u) *
          (g2H : Torus n → ℂ) u * UnitAddTorus.mFourier (d - c) u)) w]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hm : UnitAddTorus.mFourier (d - c) ξ =
          UnitAddTorus.mFourier (d - c) (ξ - w) * UnitAddTorus.mFourier (d - c) w := by
        rw [← UnitAddTorus.mFourier_apply_add, sub_add_cancel]
      dsimp only [K]; rw [hm]; ring
    dsimp only [B]; rw [hL, hR, sub_self]
  have hB_bound (f h : ell2 n) : ‖B f h‖ ≤ (2 * C * ‖g₁‖ * ‖g₂‖) * ‖f‖ * ‖h‖ := by
    have hle (T : ell2 n →L[ℂ] ell2 n) (hT : ‖T‖ ≤ C * ‖g₁‖ * ‖g₂‖) :
        ‖⟪h, T f⟫_ℂ‖ ≤ C * ‖g₁‖ * ‖g₂‖ * ‖f‖ * ‖h‖ :=
      (norm_inner_le_norm h (T f)).trans ((mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm T f).trans
          (mul_le_mul_of_nonneg_right hT (norm_nonneg f))) (norm_nonneg h)).trans_eq (by ring))
    calc ‖B f h‖ ≤ ‖⟪h, locOpLInf ς g₁ g₂ f⟫_ℂ‖ + ‖⟪h, FM f⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hle _ ((locOpLInf_norm_le_ell2 ς g₁ g₂).trans (by gcongr)))
          (hle _ (norm_fourierMultOp_le _ _ _ _))
      _ = (2 * C * ‖g₁‖ * ‖g₂‖) * ‖f‖ * ‖h‖ := by ring
  have hB1 (c h) : B (ell2Single c) h = 0 := eq_zero_of_add_single_bound (B (ell2Single c))
    (fun h₁ h₂ ↦ by dsimp only [B]; simp only [inner_add_left]; ring) (fun c₀ d ↦ by
      dsimp only [B]; simp only [inner_smul_left]
      have h0 := hB_single c d; dsimp only [B] at h0; rw [← mul_sub, h0, mul_zero])
    (2 * C * ‖g₁‖ * ‖g₂‖) (by positivity)
    (fun h' ↦ (hB_bound _ h').trans_eq (by simp [norm_ell2Single_eq_one])) h
  have hB2 (f h) : B f h = 0 := eq_zero_of_add_single_bound (fun f' ↦ B f' h)
    (fun f₁ f₂ ↦ by dsimp only [B]; simp only [map_add, inner_add_right]; ring) (fun c₀ c ↦ by
      dsimp only [B]; simp only [map_smul, inner_smul_right]
      have h0 := hB1 c h; dsimp only [B] at h0; rw [← mul_sub, h0, mul_zero])
    (2 * C * ‖g₁‖ * ‖g₂‖ * ‖h‖) (by positivity) (fun f' ↦ (hB_bound f' h).trans_eq (by ring)) f
  exact ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ sub_eq_zero.mp (hB2 f h)

end Papers.arxiv_2202_10791

end
