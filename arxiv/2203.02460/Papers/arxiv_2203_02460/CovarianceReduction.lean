module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.CovarianceKernel

import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Covariance Reduction (`\eqref{est1}`–`\eqref{est3}` and Collapse to $\Theta^{n,\mathrm{coll}}$)

Establishes `\eqref{est2}`, `\eqref{est3}`, and `\eqref{est1}` (`thetaProcessGrid → thetaHat →
thetaCollapse`) and derives uniform $L^4(P)$ and $L^2(P)$ bounds on `thetaCollapse` and
`thetaProcessGrid`. Definitions and deterministic bounds on `psiCollapse` live in
`CovarianceKernel`.

## Source correspondence & errata
* `main.tex` (`arXiv:2203.02460v1`), Section 4.3 (`L643–678`):
  `\eqref{est1}`–`\eqref{est3}` (`tendsto_sup_est2`, `tendsto_sup_est3`,
  `tendsto_sup_thetaProcessGrid_sub_thetaHat`).
* Erratum (`main.tex:650–651`, `661–662`): `+ ∫_{η_n(s)}^s ... + ∫_0^{η_n(s)} ...` should
  carry `-` signs for $X^n_{\eta_n(s)} - X^n_s$; `thetaHat` and `thetaCollapse` formalize the
  repaired identity.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Tail/grid helpers and moment lemmas -/

private lemma sq_add_le_two_sq_add_cr (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma ite_sq_le_cr (c : Prop) [Decidable c] (a : ℝ) :
    (if c then a else 0) ^ 2 ≤ a ^ 2 := by split_ifs <;> simp [sq_nonneg]

private lemma rpow_two_mul_cr {x : ℝ} (hx : 0 ≤ x) (α : ℝ) : (x ^ α) ^ 2 = x ^ (2 * α) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm α 2]

private lemma rpow_cancel_cr {x : ℝ} (hx : 0 < x) (r : ℝ) : x ^ r * x ^ (-r) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

private def thetaTailTrunc (n : ℕ) (α s u : ℝ) : ℝ :=
  if etaGrid n s ≤ u ∧ u < s then (s - etaGrid n u) ^ α else 0

private lemma measurable_thetaTailTrunc (n : ℕ) (α s : ℝ) : Measurable (thetaTailTrunc n α s) :=
  ((measurable_const.sub (measurable_etaGrid n)).pow_const α).ite
    (measurableSet_Ici.inter measurableSet_Iio) measurable_const

private lemma thetaPsi1Trunc_sub_tail_sub_psi2Trunc {n : ℕ} (hn : 0 < n) (α : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (u : ℝ) :
    thetaPsi1Trunc n α s u - (thetaTailTrunc n α s u + thetaPsi2Trunc n α s u) =
      psiCollapseTrunc n α s u := by
  by_cases hus : u < s
  · by_cases hue : u < etaGrid n s
    · simp [thetaTailTrunc, hus, hue, hue.not_ge, psi1_sub_psi2_eq_psiCollapse hue]
    · simp [thetaTailTrunc, hus, hue, not_lt.mp hue, psi1_sub_eq_psiCollapse (not_lt.mp hue)]
  · have hue : ¬u < etaGrid n s := fun h ↦ hus (h.trans_le (etaGrid_le hn hs))
    simp [thetaTailTrunc, hus, hue]

/-! ### 2. Uniform $L^2$ reductions (`\eqref{est2}`, `\eqref{est3}`, `\eqref{est1}`, collapse) -/

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma holderTriple_442_cr : ENNReal.HolderTriple 4 4 2 :=
  .of_toReal (by norm_num [Real.holderTriple_iff])

private lemma sq_integral_mul_sq_le_cr {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    ∫ ω, f ω ^ 2 * g ω ^ 2 ∂P ≤ Real.sqrt (∫ ω, f ω ^ 4 ∂P) * Real.sqrt (∫ ω, g ω ^ 4 ∂P) := by
  have sq4 (h : Ω → ℝ) (hh : MemLp h 4 P) : MemLp (fun ω ↦ h ω ^ 2) 2 P := by
    simpa only [sq] using hh.fun_mul (hpqr := holderTriple_442_cr) hh
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (sq4 f hf) (sq4 g hg)
  simp_rw [show ∀ (h : Ω → ℝ) ω, (h ω ^ 2) ^ 2 = h ω ^ 4 by intros; ring] at hcs
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ by positivity),
    ← Real.sqrt_mul (integral_nonneg fun _ ↦ by positivity)]
  exact Real.sqrt_le_sqrt hcs

private lemma integral_sq_add_le_cr {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P) :
    ∫ ω, (a ω + b ω) ^ 2 ∂P ≤ 2 * ∫ ω, a ω ^ 2 ∂P + 2 * ∫ ω, b ω ^ 2 ∂P :=
  (integral_mono (ha.add hb).integrable_sq ((ha.integrable_sq.const_mul 2).add
    (hb.integrable_sq.const_mul 2)) fun _ ↦ sq_add_le_two_sq_add_cr _ _).trans_eq
    ((integral_add (ha.integrable_sq.const_mul 2) (hb.integrable_sq.const_mul 2)).trans
      (by rw [integral_const_mul, integral_const_mul]))

private lemma integral_sq_four_le_cr {a b c d : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (hc : MemLp c 2 P) (hd : MemLp d 2 P) : ∫ ω, (a ω - b ω - c ω + d ω) ^ 2 ∂P ≤
      4 * ∫ ω, a ω ^ 2 ∂P + 4 * ∫ ω, b ω ^ 2 ∂P + 4 * ∫ ω, c ω ^ 2 ∂P + 4 * ∫ ω, d ω ^ 2 ∂P := by
  have h12 := integral_sq_add_le_cr ha hb.neg; have h34 := integral_sq_add_le_cr hc.neg hd
  have hall := integral_sq_add_le_cr (ha.add hb.neg) (hc.neg.add hd)
  simp only [Pi.neg_apply, Pi.add_apply, neg_sq] at h12 h34 hall
  rw [show (fun ω ↦ (a ω - b ω - c ω + d ω) ^ 2) =
    fun ω ↦ (a ω + -b ω + (-c ω + d ω)) ^ 2 by ext ω; ring]; linarith

private lemma integral_sq_lip_sub_le_cr {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, (σ (f ω) - σ (g ω)) ^ 2 ∂P ≤ (L : ℝ) ^ 2 * ∫ ω, |f ω - g ω| ^ (2 : ℝ) ∂P := by
  have hpt (ω) : (σ (f ω) - σ (g ω)) ^ 2 ≤ (L : ℝ) ^ 2 * |f ω - g ω| ^ 2 := by
    simpa only [Real.dist_eq, sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (hσ.dist_le_mul (f ω) (g ω)) 2
  have hr : Integrable (fun ω ↦ (L : ℝ) ^ 2 * |f ω - g ω| ^ 2) P :=
    ((hf.sub hg).integrable_sq.congr (.of_forall fun _ ↦ by simp [sq_abs])).const_mul _
  have h_int : Integrable (fun ω ↦ (σ (f ω) - σ (g ω)) ^ 2) P :=
    hr.mono' ((((hσ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).sub
      (hσ.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)).pow 2).congr
        (.of_forall fun _ ↦ by simp))
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
    (integral_mono h_int hr hpt).trans_eq (integral_const_mul _ _)

private lemma integral_lip_sub_pow_four_le_cr {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P)
    (hσf : MemLp (fun ω ↦ σ (f ω)) 4 P) (hσg : MemLp (fun ω ↦ σ (g ω)) 4 P) :
    ∫ ω, (σ (f ω) - σ (g ω)) ^ 4 ∂P ≤ (L : ℝ) ^ 4 * ∫ ω, |f ω - g ω| ^ (4 : ℝ) ∂P := by
  have sq4 {h : Ω → ℝ} (hh : MemLp h 4 P) : Integrable (fun ω ↦ h ω ^ 4) P :=
    (hh.fun_mul (hpqr := holderTriple_442_cr) hh).integrable_sq.congr
      (.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  refine (integral_mono (sq4 (hσf.sub hσg)) (((sq4 (hf.sub hg)).congr (.of_forall fun ω ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; dsimp only [Pi.sub_apply]
    rw [show |f ω - g ω| ^ 4 = (|f ω - g ω| ^ 2) ^ 2 by ring, sq_abs]; ring)).const_mul _)
    fun ω ↦ ?_).trans_eq (integral_const_mul _ _)
  have h4 := pow_le_pow_left₀ (abs_nonneg _)
    (by simpa only [Real.dist_eq] using hσ.dist_le_mul (f ω) (g ω)) 4
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul, mul_pow] at h4
  rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma isStronglyPredictable_indicator_Ioc_cr {ℱ : Filtration ℝ≥0 mΩ} {a b : ℝ≥0}
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ a] ξ) :
    IsStronglyPredictable ℱ (fun s ω ↦ if a < s ∧ s ≤ b then ξ ω else 0) := by
  rw [show (fun s ω ↦ if a < s ∧ s ≤ b then ξ ω else 0) =
      TauCeti.Finance.simpleHolding (fun j ↦ if j = 0 then a else b) 1 (fun _ ↦ ξ) by
    ext s ω; simp [TauCeti.Finance.simpleHolding_def, Set.indicator, Set.mem_Ioc]]
  exact TauCeti.Finance.isStronglyPredictable_simpleHolding fun j hj ↦ by
    obtain rfl := Nat.lt_one_iff.mp hj; simpa using hξ

private lemma isStronglyPredictable_const_one_cr {ℱ : Filtration ℝ≥0 mΩ} :
    IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
  StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
    fun _ ↦ continuous_const

private lemma itoIntegral_mul_sub_cr {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ} {A B : ℝ≥0 → Ω → ℝ}
    (hA : BrownianIntegrable ℱ P (fun u ω ↦ f (u : ℝ) * A u ω))
    (hB : BrownianIntegrable ℱ P (fun u ω ↦ f (u : ℝ) * B u ω)) :
    BrownianIntegrable ℱ P (fun u ω ↦ f (u : ℝ) * (A u ω - B u ω)) ∧
      ∀ s : ℝ≥0, hW.itoIntegral (fun u ω ↦ f (u : ℝ) * (A u ω - B u ω)) s =ᵐ[P] fun ω ↦
        hW.itoIntegral (fun u ω ↦ f (u : ℝ) * A u ω) s ω -
          hW.itoIntegral (fun u ω ↦ f (u : ℝ) * B u ω) s ω := by
  have hsub : (fun (u : ℝ≥0) ω ↦ f (u : ℝ) * (A u ω - B u ω)) =
      (fun (u : ℝ≥0) ω ↦ f (u : ℝ) * A u ω) - fun (u : ℝ≥0) ω ↦ f (u : ℝ) * B u ω := by
    ext u ω; simp [mul_sub]
  refine ⟨?_, fun s ↦ hsub ▸ (hW.itoIntegral_sub_indist hc hA hB).ae_eq_eval s⟩
  rw [hsub]
  exact (hA.add (hB.const_mul (-1))).congr (hA.isStronglyPredictable.sub hB.isStronglyPredictable)
    fun _ ↦ .of_forall fun p ↦ by dsimp only [Function.uncurry, Pi.sub_apply]; ring

private lemma integral_sq_sigma_sub_le_cr {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {n : ℕ} {α : ℝ} {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0}
    {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n)
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) {C_sub : ℝ}
    (hsub : ∀ t ≤ T, ∫ ω, |X_n t ω - X t ω| ^ (2 : ℝ) ∂P ≤
      C_sub * (n : ℝ) ^ (-(2 * (α + 1 / 2)))) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, (σ (X_n t ω) - σ (X t ω)) ^ 2 ∂P ≤ (L : ℝ) ^ 2 * C_sub * (n : ℝ) ^ (-(2 * α + 1)) :=
  (integral_sq_lip_sub_le_cr hσ (hX_n.memLp_two t ht) (hX.memLp_two t ht)).trans
    ((mul_le_mul_of_nonneg_left ((hsub t ht).trans_eq
      (by rw [show -(2 * (α + 1 / 2)) = -(2 * α + 1) by ring])) (sq_nonneg _)).trans_eq (by ring))

private lemma itoIntegral_stop_zero_ae_cr {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) {t₀ s : ℝ≥0} (hts : t₀ ≤ s)
    (hzero : ∀ u : ℝ≥0, t₀ < u → ∀ ω, H u ω = 0) :
    hW.itoIntegral H s =ᵐ[P] hW.itoIntegral H t₀ := by
  have hind := (hW.itoIntegral_indicator_Iic_indist hc hH t₀).ae_eq_eval s
  rwa [show (fun u ω ↦ if u ≤ t₀ then H u ω else 0) = H from by
    ext u ω; split_ifs with hu <;> [rfl; exact (hzero u (lt_of_not_ge hu) ω).symm],
    min_eq_right hts] at hind

private lemma eLpNorm_const_one_le_cr [IsProbabilityMeasure P] {p : ℝ≥0∞} (hp : p ≠ 0) :
    (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) p P).toReal ≤ 1 := by
  rw [eLpNorm_const 1 hp (IsProbabilityMeasure.ne_zero P), measure_univ]; simp

private lemma integral_sq_le_of_eLpNorm_two_le_cr [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) {B : ℝ} (hB : 0 ≤ B) (hle : (eLpNorm Z 2 P).toReal ≤ B) :
    ∫ ω, Z ω ^ 2 ∂P ≤ B ^ 2 := by
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs] using
    integral_rpow_abs_le_of_eLpNorm_le (k := 1) (by simpa using hZ) (p := 2) zero_lt_two
      (by norm_num) hB (by simpa using hle)

private lemma sqrt_integral_pow_four_le_sq_cr [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : MemLp Z 4 P) {B : ℝ} (hB : 0 ≤ B) (hle : (eLpNorm Z 4 P).toReal ≤ B) :
    Real.sqrt (∫ ω, Z ω ^ 4 ∂P) ≤ B ^ 2 := by
  have hi := integral_rpow_abs_le_of_eLpNorm_le (by simpa using hZ : MemLp Z (2 * 2 : ℕ) P)
    (p := 4) (by norm_num) (by norm_num) hB (by simpa using hle)
  have hr4 (x : ℝ) : x ^ (4 : ℝ) = (x ^ 2) ^ 2 := by norm_cast; ring
  rw [show (fun ω ↦ |Z ω| ^ (4 : ℝ)) = fun ω ↦ Z ω ^ 4 by ext ω; rw [hr4, sq_abs]; ring, hr4]
    at hi
  exact (Real.sqrt_le_sqrt hi).trans_eq (Real.sqrt_sq (sq_nonneg _))

private lemma brownianIntegrable_const_one_cr {ℱ : Filtration ℝ≥0 mΩ} [IsProbabilityMeasure P]
    {s : ℝ≥0} {f : ℝ → ℝ} (hf : Measurable f) (hf_zero : ∀ u : ℝ, (s : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (s : ℝ)) :
    BrownianIntegrable ℱ P (fun u (_ : Ω) ↦ f (u : ℝ)) := by
  simpa only [mul_one] using brownianIntegrable_kernel_mul_const hf hf_zero
    (isStronglyPredictable_const_one_cr (ℱ := ℱ)) (k := 2) (by norm_num) (fun _ _ ↦ memLp_const 1)
    (M := 1) (fun _ _ ↦ eLpNorm_const_one_le_cr (by norm_num)) hf_int

private lemma brownianIntegrable_etaLeft_sigma_cr {ℱ : Filtration ℝ≥0 mΩ} [IsProbabilityMeasure P]
    {t T : ℝ≥0} (ht : t ≤ T) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ u : ℝ, (t : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (t : ℝ)) (n : ℕ) {L : ℝ≥0}
    {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) {Z : ℝ≥0 → Ω → ℝ} (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_lp : ∀ u ≤ T, MemLp (Z u) 2 P) {M_Z : ℝ}
    (hZ_le : ∀ u ≤ T, (eLpNorm (Z u) 2 P).toReal ≤ M_Z) :
    BrownianIntegrable ℱ P (fun u ω ↦ f (u : ℝ) * σ (Z (etaLeft n u) ω)) :=
  have hZ_eta := isStronglyPredictable_etaLeft_comp hZ_pred.stronglyAdapted n
  have hbd u (hu : u ∈ Ioc 0 t) := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hZ_eta
    (hZ_lp _ ((etaLeft_le n u).trans (hu.2.trans ht)))
  brownianIntegrable_kernel_mul_const hf hf_zero
    (isStronglyPredictable_comp_of_continuous hσ.continuous hZ_eta) (k := 1) le_rfl
    (fun u hu ↦ (hbd u hu).1) (fun u hu ↦ (hbd u hu).2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hZ_le _ ((etaLeft_le n u).trans (hu.2.trans ht)))
        L.coe_nonneg))) hf_int

private lemma integral_sq_itoIntegral_kernel_mul_const_le_cr {ℱ : Filtration ℝ≥0 mΩ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {t : ℝ≥0} {f : ℝ → ℝ} (hf : Measurable f)
    {G : ℝ≥0 → Ω → ℝ} (hbi : BrownianIntegrable ℱ P (fun s ω ↦ f (s : ℝ) * G s ω)) {M : ℝ}
    (hG_le : ∀ s ∈ Ioc 0 t, ∫ ω, G s ω ^ 2 ∂P ≤ M)
    (hf_int : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 (t : ℝ)) :
    ∫ ω, hW.itoIntegral (fun s ω ↦ f (s : ℝ) * G s ω) t ω ^ 2 ∂P ≤
      (∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2) * M := by
  have htm : timeMeasure t = nnvolume.restrict (Ioc 0 t) := by
    rw [timeMeasure_def, ← nnvolume_def]
  have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (f (p.1 : ℝ) * G p.1 p.2) ^ 2)
      ((timeMeasure t).prod P) := by
    have hm := hbi.memLp t; rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def, ← htm] at hm
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  rw [hW.integral_sq_itoIntegral hc hbi t, integral_prod _ hint_sq, htm,
    ← intervalIntegral.integral_mul_const, ← setIntegral_Ioc_nnvolume_eq_interval t
      (f := fun s ↦ f s ^ 2 * M) ((hf.pow_const 2).mul_const M)]
  refine integral_mono_ae (by have hl := hint_sq.integral_prod_left; rwa [htm] at hl)
    ((integrableOn_Ioc_nnvolume_iff t ((hf.pow_const 2).mul_const M)).mpr
      (hf_int.mul_const M)) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  simp_rw [mul_pow, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hG_le s hs) (sq_nonneg _)

private lemma itoIntegral_det_two_mul_cr {ℱ : Filtration ℝ≥0 mΩ} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {s : ℝ≥0} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_zero : ∀ u : ℝ, (s : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (s : ℝ)) :
    MemLp (hW.itoIntegral (fun u _ ↦ f (u : ℝ)) s) (2 * k : ℕ) P ∧
    (eLpNorm (hW.itoIntegral (fun u _ ↦ f (u : ℝ)) s) (2 * k : ℕ) P).toReal ≤
      Real.sqrt (k * (2 * k - 1)) * Real.sqrt (∫ u in (0 : ℝ)..(s : ℝ), f u ^ 2) := by
  have h1_le : ∀ u ∈ Ioc 0 s, (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (2 * k : ℕ) P).toReal ≤ 1 :=
    fun _ _ ↦ eLpNorm_const_one_le_cr (by exact_mod_cast (by omega : 2 * k ≠ 0))
  rw [show (fun (u : ℝ≥0) (_ : Ω) ↦ f (u : ℝ)) = fun (u : ℝ≥0) (_ : Ω) ↦ f (u : ℝ) * (1 : ℝ) by
    ext u _; ring]
  refine ⟨memLp_kernel_itoIntegral_two_mul_of_le (t := s) hW hc hk hf_meas hf_zero
    isStronglyPredictable_const_one_cr (fun _ _ ↦ memLp_const 1) measurable_const h1_le
    (by simpa using hf_int), ?_⟩
  simpa only [mul_one] using eLpNorm_kernel_itoIntegral_two_mul_le_const (t := s) hW hc hk hf_meas
    hf_zero isStronglyPredictable_const_one_cr (fun _ _ ↦ memLp_const 1) zero_le_one h1_le hf_int

private lemma sqrt_integral_itoIntegral_const_four_le_cr {ℱ : Filtration ℝ≥0 mΩ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {s : ℝ≥0} {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_zero : ∀ u : ℝ, (s : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (s : ℝ)) :
    MemLp (hW.itoIntegral (fun u _ ↦ f (u : ℝ)) s) 4 P ∧
    Real.sqrt (∫ ω, hW.itoIntegral (fun u _ ↦ f (u : ℝ)) s ω ^ 4 ∂P) ≤
      6 * ∫ u in (0 : ℝ)..(s : ℝ), f u ^ 2 := by
  obtain ⟨hmem, he⟩ :=
    itoIntegral_det_two_mul_cr hW hc (k := 2) (by norm_num) hf_meas hf_zero hf_int
  have hmem4 : MemLp (hW.itoIntegral (fun u _ ↦ f (u : ℝ)) s) 4 P := by
    rwa [show ((2 * 2 : ℕ) : ℝ≥0∞) = 4 by norm_num] at hmem
  rw [show ((2 * 2 : ℕ) : ℝ≥0∞) = 4 by norm_num,
    show ((2 : ℕ) : ℝ) * (2 * ((2 : ℕ) : ℝ) - 1) = 6 by norm_num] at he
  refine ⟨hmem4, (sqrt_integral_pow_four_le_sq_cr hmem4 (by positivity) he).trans_eq ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (intervalIntegral.integral_nonneg s.coe_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma memLp_sigma_mul_itoIntegral_cr {ℱ : Filtration ℝ≥0 mΩ} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X) {k : ℕ} (hk : 1 ≤ k)
    (hX_lp : ∀ t ≤ T, MemLp (X t) (2 * (2 * k) : ℕ) P)
    {M_X : ℝ} (hX_le : ∀ t ≤ T, (eLpNorm (X t) (2 * (2 * k) : ℕ) P).toReal ≤ M_X)
    {n : ℕ} (_hn : 0 < n) {α : ℝ} {s : ℝ≥0} (hs : s ≤ T) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_zero : ∀ u : ℝ, (s : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (s : ℝ))
    {C_f : ℝ} (hC_f : 0 ≤ C_f)
    (hf_sq_le : ∫ u in (0 : ℝ)..(s : ℝ), f u ^ 2 ≤ C_f * (n : ℝ) ^ (-(2 * α + 1))) :
    MemLp (fun ω ↦ σ (X s ω) * hW.itoIntegral (fun u _ ↦ f (u : ℝ)) s ω) (2 * k : ℕ) P ∧
    (eLpNorm (fun ω ↦ σ (X s ω) * hW.itoIntegral (fun u _ ↦ f (u : ℝ)) s ω)
        (2 * k : ℕ) P).toReal ≤ (|σ 0| + (L : ℝ) * M_X) *
      (Real.sqrt (((2 * k : ℕ) : ℝ) * (2 * ((2 * k : ℕ) : ℝ) - 1)) * Real.sqrt C_f) *
        (n : ℝ) ^ (-(α + 1 / 2)) := by
  have hσ_pair := memLp_sigma_comp_and_le hσ (k := 2 * k) (by omega) hX_pred (hX_lp s hs)
  have hito := itoIntegral_det_two_mul_cr hW hc (k := 2 * k) (by omega) hf_meas hf_zero hf_int
  have hpqr : ENNReal.HolderTriple ((2 * (2 * k) : ℕ) : ℝ≥0∞)
      ((2 * (2 * k) : ℕ) : ℝ≥0∞) (2 * k : ℕ) := .of_toReal (by
    rw [Real.holderTriple_iff]; simp only [ENNReal.toReal_natCast]
    exact ⟨by push_cast; field_simp; ring,
      Nat.cast_pos.mpr (by omega), Nat.cast_pos.mpr (by omega)⟩)
  have hmul_eLp := eLpNorm_le_eLpNorm_mul_eLpNorm (· * ·) 1 continuous_mul
    hσ_pair.1.aestronglyMeasurable hito.1.aestronglyMeasurable
    (.of_forall fun _ ↦ by rw [nnNorm_mul, one_mul]) (hpqr := hpqr)
  rw [ENNReal.coe_one, one_mul] at hmul_eLp
  have hσ_le := hσ_pair.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX_le s hs)
    L.coe_nonneg))
  refine ⟨hσ_pair.1.fun_mul (hpqr := hpqr) hito.1, ((ENNReal.toReal_mono
    (ENNReal.mul_ne_top hσ_pair.1.eLpNorm_ne_top hito.1.eLpNorm_ne_top) hmul_eLp).trans_eq
    ENNReal.toReal_mul |>.trans (mul_le_mul hσ_le
      (hito.2.trans ((mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hf_sq_le).trans_eq (by
        rw [Real.sqrt_mul hC_f, Real.sqrt_eq_rpow ((n : ℝ) ^ (-(2 * α + 1))),
          ← Real.rpow_mul (Nat.cast_nonneg n), show -(2 * α + 1) * (1 / 2 : ℝ) = -(α + 1 / 2)
            by ring])) (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm))
      ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hσ_le))).trans_eq (mul_assoc _ _ _).symm⟩

end PrivateHelpers

private lemma measurable_etaGrid_comp_cr {n : ℕ} (hn : 0 < n) (φ : ℝ≥0 → ℝ) :
    Measurable (fun u : ℝ ↦ φ ⟨etaGrid n u, etaGrid_nonneg n u⟩) := by
  have hm : Measurable fun u : ℝ ↦ ⌊(n : ℝ) * u⌋₊ := Monotone.measurable fun _ _ h ↦
    Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))
  rw [show (fun u : ℝ ↦ φ ⟨etaGrid n u, etaGrid_nonneg n u⟩) =
    (fun k : ℕ ↦ φ ⟨(k : ℝ) / n, by positivity⟩) ∘ fun u : ℝ ↦ ⌊(n : ℝ) * u⌋₊ from
      funext fun u ↦ by dsimp; congr 1; exact NNReal.eq (etaGrid_of_pos hn u)]
  exact (measurable_of_countable _).comp hm

private lemma intervalIntegral_nonneg_mul_le_cr {a b M : ℝ} (hab : a ≤ b) {k g : ℝ → ℝ}
    (hk : Measurable k) (hg : Measurable g) (hk_int : IntervalIntegrable k volume a b)
    (hk_nn : ∀ u ∈ Ioo a b, 0 ≤ k u) (hg_nn : ∀ u, 0 ≤ g u) (hg_bd : ∀ u ∈ Ioo a b, g u ≤ M) :
    ∫ u in a..b, k u * g u ≤ (∫ u in a..b, k u) * M := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (hk_int.mul_const M)).mono'
      (hk.fun_mul hg).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
        (Real.norm_of_nonneg (mul_nonneg (hk_nn u hu) (hg_nn u))).trans_le
          (mul_le_mul_of_nonneg_left (hg_bd u hu) (hk_nn u hu))))
  simpa only [intervalIntegral.integral_mul_const] using intervalIntegral_mono_Ioo hab hint
    (hk_int.mul_const M) ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
      mul_le_mul_of_nonneg_left (hg_bd u hu) (hk_nn u hu))

private lemma tendsto_rpow_neg_natCast_atTop_cr {r : ℝ} (hr : 0 < r) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (-r)) atTop (𝓝 0) := by
  simpa using ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul K

private lemma thetaTailTrunc_zero_cr {n : ℕ} {α s u : ℝ} (hu : s ≤ u) :
    thetaTailTrunc n α s u = 0 := by simp [thetaTailTrunc, hu.not_gt]

private lemma thetaPsi2Trunc_zero_cr {n : ℕ} {α s u : ℝ} (hu : etaGrid n s ≤ u) :
    thetaPsi2Trunc n α s u = 0 := by simp [hu.not_gt]

private lemma intervalIntegrable_thetaTailTrunc_sq_cr {n : ℕ} (hn : 0 < n) {α s : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hs : 0 ≤ s) :
    IntervalIntegrable (fun u ↦ thetaTailTrunc n α s u ^ 2) volume 0 s :=
  (intervalIntegrable_congr_Ioo_of_le (etaGrid_nonneg n s) (intervalIntegrable_const (c := (0 : ℝ)))
    fun _ hu ↦ by simp [thetaTailTrunc, hu.2.not_ge]).trans (intervalIntegrable_congr_Ioo_of_le
    (etaGrid_le hn hs) (intervalIntegrable_euler_tail_sq hn hα_lo (etaGrid_nonneg n s)
      (etaGrid_le hn hs)) fun u hu ↦ by rw [thetaTailTrunc, ite_eq_left ⟨hu.1.le, hu.2⟩,
        rpow_two_mul_cr (sub_nonneg.mpr ((etaGrid_le hn ((etaGrid_nonneg n s).trans
          hu.1.le)).trans hu.2.le))])

private lemma integral_thetaTailTrunc_sq_le_cr {n : ℕ} (hn : 0 < n) {α s : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) (hs : 0 ≤ s) :
    ∫ u in (0 : ℝ)..s, thetaTailTrunc n α s u ^ 2 =
      ∫ u in (etaGrid n s)..s, (s - etaGrid n u) ^ (2 * α) ∧
    ∫ u in (0 : ℝ)..s, thetaTailTrunc n α s u ^ 2 ≤
      (1 / (2 * α + 1) + 1) * (n : ℝ) ^ (-(2 * α + 1)) := by
  have heta_nn := etaGrid_nonneg n s; have heta_le := etaGrid_le hn hs
  have hall := intervalIntegrable_thetaTailTrunc_sq_cr hn hα_lo hs
  have hmem : etaGrid n s ∈ Set.uIcc 0 s := Set.mem_uIcc.mpr (Or.inl ⟨heta_nn, heta_le⟩)
  have heq : ∫ u in (0 : ℝ)..s, thetaTailTrunc n α s u ^ 2 =
      ∫ u in (etaGrid n s)..s, (s - etaGrid n u) ^ (2 * α) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hall.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hmem))
        (hall.mono_set (uIcc_subset_uIcc hmem Set.right_mem_uIcc)),
      (intervalIntegral_congr_Ioo_of_le heta_nn fun _ hu ↦ by
        simp [thetaTailTrunc, hu.2.not_ge]).trans intervalIntegral.integral_zero, zero_add]
    exact intervalIntegral_congr_Ioo_of_le heta_le fun u hu ↦ by
      rw [thetaTailTrunc, ite_eq_left ⟨hu.1.le, hu.2⟩, rpow_two_mul_cr
        (sub_nonneg.mpr ((etaGrid_le hn (heta_nn.trans hu.1.le)).trans hu.2.le))]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have h2α1 : 0 < 2 * α + 1 := by linarith
  have hif : (if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (s - etaGrid n s) else 0) ≤
      (n : ℝ) ^ (-(2 * α + 1)) := by
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (self_sub_etaGrid_le_inv hn s)
        (Real.rpow_nonneg hn_pos.le _)).trans_eq
        (by rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; ring_nf)
    · exact Real.rpow_nonneg hn_pos.le _
  refine ⟨heq, heq ▸ ((euler_kernel_tail_sq_le hn hα_lo hα_hi heta_nn heta_le).trans
    (add_le_add (div_le_div_of_nonneg_right (rpow_sub_etaGrid_le hn h2α1.le hs) h2α1.le)
      hif)).trans_eq (by ring)⟩

private lemma intervalIntegrable_thetaPsi2Trunc_sq_cr {n : ℕ} (hn : 0 < n) (α : ℝ) {s : ℝ}
    (hs : 0 ≤ s) : IntervalIntegrable (fun u ↦ thetaPsi2Trunc n α s u ^ 2) volume 0 s :=
  (intervalIntegrable_congr_Ioo_of_le (etaGrid_nonneg n s) (intervalIntegrable_psi2_sq hn α hs)
    fun _ hu ↦ by simp [hu.2]).trans (intervalIntegrable_congr_Ioo_of_le (etaGrid_le hn hs)
      (intervalIntegrable_const (c := (0 : ℝ))) fun _ hu ↦ by simp [hu.1.not_gt])

private def thetaTailPsi2 (n : ℕ) (α s u : ℝ) : ℝ :=
  thetaTailTrunc n α s u + thetaPsi2Trunc n α s u

private lemma measurable_thetaTailPsi2 (n : ℕ) (α s : ℝ) : Measurable (thetaTailPsi2 n α s) :=
  (measurable_thetaTailTrunc n α s).add (measurable_thetaPsi2Trunc n α s)

private lemma intervalIntegrable_thetaTailPsi2_sq_cr {n : ℕ} (hn : 0 < n) {α s : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hs : 0 ≤ s) :
    IntervalIntegrable (fun u ↦ thetaTailPsi2 n α s u ^ 2) volume 0 s :=
  ((intervalIntegrable_thetaTailTrunc_sq_cr hn hα_lo hs).const_mul 2 |>.add
    ((intervalIntegrable_thetaPsi2Trunc_sq_cr hn α hs).const_mul 2)).mono_fun'
    ((measurable_thetaTailPsi2 n α s).pow_const 2).aestronglyMeasurable (.of_forall fun _ ↦ by
      dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_add_le_two_sq_add_cr _ _)

private def thetaPiece (p : ℝ → Prop) [DecidablePred p] (n : ℕ) (α s u : ℝ) : ℝ :=
  if p u then thetaTailPsi2 n α s u else 0

private lemma thetaPiece_props_cr {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {u | p u}) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {s : ℝ} (hs : 0 ≤ s) :
    Measurable (thetaPiece p n α s) ∧ (∀ u, s ≤ u → thetaPiece p n α s u = 0) ∧
      IntervalIntegrable (fun u ↦ thetaPiece p n α s u ^ 2) volume 0 s :=
  ⟨(measurable_thetaTailPsi2 n α s).ite hp measurable_const, fun _ hu ↦ by
    dsimp only [thetaPiece]; split_ifs
    exacts [by rw [thetaTailPsi2, thetaTailTrunc_zero_cr hu,
      thetaPsi2Trunc_zero_cr (α := α) ((etaGrid_le hn hs).trans hu), add_zero], rfl],
   (intervalIntegrable_thetaTailPsi2_sq_cr hn hα_lo hs).mono_fun'
     (((measurable_thetaTailPsi2 n α s).ite hp measurable_const).pow_const
       2).aestronglyMeasurable (.of_forall fun _ ↦ by
         dsimp only [thetaPiece]; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ite_sq_le_cr _ _)⟩

private lemma integral_thetaPiece_sq_le_cr {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {u | p u}) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (hα_hi : α < 1 / 2) {s C_ψ2 : ℝ} (hs : 0 ≤ s)
    (hψ2 : (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..(etaGrid n s), psi2 n α u s ^ 2 ≤ C_ψ2) :
    ∫ u in (0 : ℝ)..s, thetaPiece p n α s u ^ 2 ≤
      2 * (1 / (2 * α + 1) + 1 + C_ψ2) * (n : ℝ) ^ (-(2 * α + 1)) := by
  have hft := intervalIntegrable_thetaTailTrunc_sq_cr hn hα_lo hs
  have hf2 := intervalIntegrable_thetaPsi2Trunc_sq_cr hn α hs
  have htp := intervalIntegrable_thetaTailPsi2_sq_cr hn hα_lo hs
  have hmem : etaGrid n s ∈ Set.uIcc 0 s :=
    Set.mem_uIcc.mpr (Or.inl ⟨etaGrid_nonneg n s, etaGrid_le hn hs⟩)
  refine (intervalIntegral_mono_Ioo hs (thetaPiece_props_cr hp hn hα_lo hs).2.2 htp
    (.of_forall fun _ ↦ ite_sq_le_cr _ _)).trans (((intervalIntegral_mono_Ioo hs htp
      ((hft.const_mul 2).add (hf2.const_mul 2))
      (.of_forall fun _ ↦ sq_add_le_two_sq_add_cr _ _)).trans_eq (by
    rw [intervalIntegral.integral_add (hft.const_mul 2) (hf2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hf2.mono_set (uIcc_subset_uIcc
        Set.left_mem_uIcc hmem)) (hf2.mono_set (uIcc_subset_uIcc hmem Set.right_mem_uIcc)),
      intervalIntegral_congr_Ioo_of_le (etaGrid_nonneg n s) (g := fun u ↦ psi2 n α u s ^ 2)
        (fun _ hu ↦ by simp [hu.2]),
      (intervalIntegral_congr_Ioo_of_le (etaGrid_le hn hs) (g := fun _ ↦ (0 : ℝ))
        (fun _ hu ↦ by simp [hu.1.not_gt])).trans intervalIntegral.integral_zero,
      add_zero])).trans ((add_le_add (mul_le_mul_of_nonneg_left
        (integral_thetaTailTrunc_sq_le_cr hn hα_lo hα_hi hs).2 zero_le_two)
        (mul_le_mul_of_nonneg_left (le_mul_rpow_neg_of_rpow_mul_le hn hψ2)
          zero_le_two)).trans_eq (by ring)))

private lemma tendsto_sup_kernel_sigma_cr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (hα_hi : α < 1 / 2) {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (a b : ℕ → ℝ → ℝ) (k : ℕ → ℝ → ℝ → ℝ) (C_k : ℝ)
    (ha_nn : ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 ≤ s → 0 ≤ a n s)
    (hab : ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 ≤ s → a n s ≤ b n s)
    (hb_le : ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 ≤ s → b n s ≤ s)
    (hk_meas : ∀ n : ℕ, ∀ s : ℝ, Measurable (k n s))
    (hk_int : ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 ≤ s → IntervalIntegrable (k n s) volume (a n s) (b n s))
    (hk_nn : ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 ≤ s → ∀ u ∈ Icc (a n s) (b n s), 0 ≤ k n s u)
    (hk_bd : ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 ≤ s →
      (n : ℝ) ^ (2 * α + 1) * ∫ u in (a n s)..(b n s), k n s u ≤ C_k) :
    Tendsto (fun n : ℕ ↦ ⨆ s : Set.Iic T, (n : ℝ) ^ (2 * α + 1) *
        ∫ u in (a n (s.1 : ℝ))..(b n (s.1 : ℝ)), k n (s.1 : ℝ) u *
          ∫ ω, (σ (X_n n ⟨etaGrid n u, etaGrid_nonneg n u⟩ ω) -
            σ (X ⟨etaGrid n u, etaGrid_nonneg n u⟩ ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨C_sub, _, hsub⟩ :=
    eulerVolterraSolution_sub_moment_le hW hc hα_lo hα_hi X₀ hσ (p := 2) le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_neg_natCast_atTop_cr (r := 2 * α + 1) (by linarith) ((L : ℝ) ^ 2 * C_sub * C_k))
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ Real.iSup_nonneg fun s ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (intervalIntegral.integral_nonneg
        (hab n hn _ s.1.coe_nonneg) fun u hu ↦ mul_nonneg (hk_nn n hn _ s.1.coe_nonneg u hu)
          (integral_nonneg fun _ ↦ sq_nonneg _)))
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ciSup_le fun s ↦ ?_)
  have hmono := intervalIntegral_nonneg_mul_le_cr (hab n hn _ s.1.coe_nonneg)
    (hk_meas n (s.1 : ℝ))
    (measurable_etaGrid_comp_cr hn fun t ↦ ∫ ω, (σ (X_n n t ω) - σ (X t ω)) ^ 2 ∂P)
    (hk_int n hn _ s.1.coe_nonneg) (fun u hu ↦ hk_nn n hn _ s.1.coe_nonneg u
      (Ioo_subset_Icc_self hu)) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun u hu ↦ integral_sq_sigma_sub_le_cr hW hσ (hX_n hn) hX
      (fun t ht ↦ hsub hn (hX_n hn) hX t ht) (((etaGrid_le hn ((ha_nn n hn _
        s.1.coe_nonneg).trans hu.1.le)).trans (hu.2.le.trans (hb_le n hn _
          s.1.coe_nonneg))).trans (NNReal.coe_le_coe.mpr s.2)))
  exact ((mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (Nat.cast_pos.mpr hn).le
    (2 * α + 1))).trans_eq (mul_assoc _ _ _).symm).trans ((mul_le_mul_of_nonneg_right
      (hk_bd n hn _ s.1.coe_nonneg) (by positivity)).trans_eq (by ring))

/-- Uniform $L^2$ error bound `\eqref{est2}` (`main.tex:671`) on $[\eta_n(s), s]$. -/
theorem tendsto_sup_est2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    Tendsto (fun n : ℕ ↦ ⨆ s : Set.Iic T, (n : ℝ) ^ (2 * α + 1) *
        ∫ u in (etaGrid n (s.1 : ℝ))..(s.1 : ℝ), ((s.1 : ℝ) - etaGrid n u) ^ (2 * α) *
          ∫ ω, (σ (X_n n ⟨etaGrid n u, etaGrid_nonneg n u⟩ ω) -
            σ (X ⟨etaGrid n u, etaGrid_nonneg n u⟩ ω)) ^ 2 ∂P)
      atTop (𝓝 0) :=
  tendsto_sup_kernel_sigma_cr hW hc hα_lo hα_hi hσ hX_n hX (fun n s ↦ etaGrid n s) (fun _ s ↦ s)
    (fun n s u ↦ (s - etaGrid n u) ^ (2 * α)) (1 / (2 * α + 1) + 1)
    (fun _ _ _ _ ↦ etaGrid_nonneg _ _) (fun _ hn _ hs ↦ etaGrid_le hn hs) (fun _ _ _ _ ↦ le_rfl)
    (fun _ _ ↦ (measurable_const.sub (measurable_etaGrid _)).pow_const _)
    (fun _ hn _ hs ↦
      intervalIntegrable_euler_tail_sq hn hα_lo (etaGrid_nonneg _ _) (etaGrid_le hn hs))
    (fun n hn s _ _ hu ↦ Real.rpow_nonneg
      (sub_nonneg.mpr ((etaGrid_le hn ((etaGrid_nonneg n s).trans hu.1)).trans hu.2)) _)
    (fun n hn s hs ↦ by
      have ht := integral_thetaTailTrunc_sq_le_cr hn hα_lo hα_hi hs
      rw [← ht.1]; exact (mul_le_mul_of_nonneg_left ht.2
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq (by
          rw [← mul_assoc, mul_comm ((n : ℝ) ^ (2 * α + 1)), mul_assoc,
            rpow_cancel_cr (Nat.cast_pos.mpr hn), mul_one]))

/-- Uniform $L^2$ error bound `\eqref{est3}` (`main.tex:675`) on $[0, \eta_n(s)]$. -/
theorem tendsto_sup_est3 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    Tendsto (fun n : ℕ ↦ ⨆ s : Set.Iic T, (n : ℝ) ^ (2 * α + 1) *
        ∫ u in (0 : ℝ)..(etaGrid n (s.1 : ℝ)), psi2 n α u (s.1 : ℝ) ^ 2 *
          ∫ ω, (σ (X_n n ⟨etaGrid n u, etaGrid_nonneg n u⟩ ω) -
            σ (X ⟨etaGrid n u, etaGrid_nonneg n u⟩ ω)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C_ψ2, _, h_psi2⟩ := lema1_psi2 hα_hi
  exact tendsto_sup_kernel_sigma_cr hW hc hα_lo hα_hi hσ hX_n hX
    (fun _ _ ↦ 0) (fun n s ↦ etaGrid n s) (fun n s u ↦ psi2 n α u s ^ 2) C_ψ2
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ etaGrid_nonneg _ _) (fun _ hn _ hs ↦ etaGrid_le hn hs)
    (fun n s ↦ (measurable_psi2 n α s).pow_const 2)
    (fun _ hn _ hs ↦ intervalIntegrable_psi2_sq hn α hs) (fun _ _ _ _ _ _ ↦ sq_nonneg _) h_psi2

private lemma thetaProcessGrid_sub_thetaHat_sq_le_cr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (hα_hi : α < 1 / 2) {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∃ K > 0, ∀ {n : ℕ}, 0 < n → ∀ s : Set.Iic T,
      (n : ℝ) ^ (2 * α + 1) * ∫ ω, (thetaProcessGrid hW n α σ (X_n n) X s.1 ω -
          thetaHat hW n α σ X s.1 ω) ^ 2 ∂P ≤ K * (n : ℝ) ^ (-(2 * α + 1)) := by
  obtain ⟨C_sub, hC_sub, hsub⟩ :=
    eulerVolterraSolution_sub_moment_le hW hc hα_lo hα_hi X₀ hσ (p := 2) le_rfl
  obtain ⟨C_ψ2, hC_ψ2, h_psi2⟩ := lema1_psi2 hα_hi
  have h2α1 : 0 < 2 * α + 1 := by linarith
  let K : ℝ := 2 * (L : ℝ) ^ 2 * C_sub * (1 / (2 * α + 1) + 1 + C_ψ2) + 1
  refine ⟨K, by dsimp only [K]; positivity, fun {n} hn s ↦ ?_⟩
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨M_E, hM_E⟩ := (hX_n hn).eLpNorm_two_bdd; obtain ⟨M_X, hM_X⟩ := hX.eLpNorm_two_bdd
  let s_η : ℝ≥0 := ⟨etaGrid n (s.1 : ℝ), etaGrid_nonneg n (s.1 : ℝ)⟩
  have hsη_le : s_η ≤ s.1 := NNReal.coe_le_coe.mp (etaGrid_le hn s.1.coe_nonneg)
  let f_t := thetaTailTrunc n α (s.1 : ℝ); let f_2 := thetaPsi2Trunc n α (s.1 : ℝ)
  have hft_int := intervalIntegrable_thetaTailTrunc_sq_cr hn hα_lo s.1.coe_nonneg
  have hf2_int := intervalIntegrable_thetaPsi2Trunc_sq_cr hn α s.1.coe_nonneg
  let mkE f hf h0 hi := brownianIntegrable_etaLeft_sigma_cr (ℱ := ℱ) (P := P) s.2 (f := f)
    hf h0 hi n hσ (hX_n hn).stronglyPredictable (hX_n hn).memLp_two hM_E
  let mkX f hf h0 hi := brownianIntegrable_etaLeft_sigma_cr (ℱ := ℱ) (P := P) s.2 (f := f)
    hf h0 hi n hσ hX.stronglyPredictable hX.memLp_two hM_X
  have hf2_z : ∀ u : ℝ, (s.1 : ℝ) ≤ u → f_2 u = 0 :=
    fun _ hu ↦ thetaPsi2Trunc_zero_cr ((etaGrid_le hn s.1.coe_nonneg).trans hu)
  have hbi_tE := mkE f_t (measurable_thetaTailTrunc n α (s.1 : ℝ))
    (fun _ ↦ thetaTailTrunc_zero_cr) hft_int
  have hbi_tX := mkX f_t (measurable_thetaTailTrunc n α (s.1 : ℝ))
    (fun _ ↦ thetaTailTrunc_zero_cr) hft_int
  have hbi_2E := mkE f_2 (measurable_thetaPsi2Trunc n α (s.1 : ℝ)) hf2_z hf2_int
  have hbi_2X := mkX f_2 (measurable_thetaPsi2Trunc n α (s.1 : ℝ)) hf2_z hf2_int
  have hk_sub := itoIntegral_kernel_sub_ae_eq hW hc hsη_le
    (fun u hu ↦ by simp [eulerVolterraKernel_def, hu.not_gt])
    (brownianIntegrable_euler_of_memLp hn hα_lo hσ (hX_n hn).stronglyPredictable (k := 1) le_rfl
      (hX_n hn).memLp_two hM_E (hsη_le.trans s.2))
    (brownianIntegrable_euler_of_memLp hn hα_lo hσ (hX_n hn).stronglyPredictable (k := 1) le_rfl
      (hX_n hn).memLp_two hM_E s.2)
  rw [show (fun (u : ℝ≥0) ω' ↦ (eulerVolterraKernel n α (s.1 : ℝ) (u : ℝ) -
        eulerVolterraKernel n α (s_η : ℝ) (u : ℝ)) * σ (X_n n (etaLeft n u) ω')) =
      (fun (u : ℝ≥0) ω' ↦ f_t (u : ℝ) * σ (X_n n (etaLeft n u) ω')) +
      (fun (u : ℝ≥0) ω' ↦ f_2 (u : ℝ) * σ (X_n n (etaLeft n u) ω')) by
    ext u ω'; dsimp only [Pi.add_apply, f_t, f_2]; rw [← add_mul, eulerVolterraKernel_def,
      eulerVolterraKernel_def, thetaTailTrunc, thetaPsi2Trunc_def, psi2_def,
      show (s_η : ℝ) = etaGrid n (s.1 : ℝ) from rfl]
    by_cases hus : (u : ℝ) < s.1
    · by_cases hue : (u : ℝ) < etaGrid n (s.1 : ℝ) <;> simp [hus, hue, le_of_not_gt, not_le_of_gt]
    · have hue : ¬(u : ℝ) < etaGrid n (s.1 : ℝ) :=
        fun h ↦ hus (h.trans_le (etaGrid_le hn s.1.coe_nonneg))
      simp [hus, hue]] at hk_sub
  let G_diff : ℝ≥0 → Ω → ℝ := fun u ω' ↦ σ (X_n n (etaLeft n u) ω') - σ (X (etaLeft n u) ω')
  obtain ⟨hbi_tdiff, hst⟩ := itoIntegral_mul_sub_cr hW hc hbi_tE hbi_tX
  obtain ⟨hbi_2diff, hs2_η⟩ := itoIntegral_mul_sub_cr hW hc hbi_2E hbi_2X
  have hdiff_ae : (fun ω ↦ (thetaProcessGrid hW n α σ (X_n n) X s.1 ω -
        thetaHat hW n α σ X s.1 ω) ^ 2) =ᵐ[P] fun ω ↦
      (hW.itoIntegral (fun u ω' ↦ f_t (u : ℝ) * G_diff u ω') s.1 ω +
        hW.itoIntegral (fun u ω' ↦ f_2 (u : ℝ) * G_diff u ω') s_η ω) ^ 2 := by
    filter_upwards [(hX_n hn).eq_ae s_η (hsη_le.trans s.2), (hX_n hn).eq_ae s.1 s.2, hk_sub,
      (hW.itoIntegral_add_indist hc hbi_tE hbi_2E).ae_eq_eval s.1,
      itoIntegral_stop_zero_ae_cr hW hc hbi_2E hsη_le (fun u hu _ ↦ by
        dsimp only [f_2]
        rw [thetaPsi2Trunc_zero_cr (α := α) (NNReal.coe_le_coe.mpr hu.le), zero_mul]),
      hst s.1, hs2_η s_η] with ω heη he hs_k ha hs2 hst' hs2_η'
    dsimp only [Pi.add_apply] at ha; rw [thetaProcessGrid_def, thetaHat_def]
    refine (congrArg (· ^ 2) (?_ : _ = -(hW.itoIntegral (fun u ω' ↦ f_t (u : ℝ) * G_diff u ω')
      s.1 ω + hW.itoIntegral (fun u ω' ↦ f_2 (u : ℝ) * G_diff u ω') s_η ω))).trans (neg_sq _)
    dsimp only [f_t, f_2, G_diff, thetaTailTrunc] at hs_k ha hs2 hst' hs2_η' ⊢
    linarith [heη, he, hs_k, ha, hs2, hst', hs2_η']
  have hG_bd u (hu : u ≤ s.1) : ∫ ω, G_diff u ω ^ 2 ∂P ≤
      (L : ℝ) ^ 2 * C_sub * (n : ℝ) ^ (-(2 * α + 1)) :=
    integral_sq_sigma_sub_le_cr hW hσ (hX_n hn) hX (fun t ht ↦ hsub hn (hX_n hn) hX t ht)
      ((etaLeft_le n u).trans (hu.trans s.2))
  have hI_t_bd := (integral_sq_itoIntegral_kernel_mul_const_le_cr hW hc
    (measurable_thetaTailTrunc n α (s.1 : ℝ)) hbi_tdiff (fun u hu ↦ hG_bd u hu.2) hft_int).trans
    (mul_le_mul_of_nonneg_right (integral_thetaTailTrunc_sq_le_cr hn hα_lo hα_hi
      s.1.coe_nonneg).2 (by positivity))
  have hI_2_bd := (integral_sq_itoIntegral_kernel_mul_const_le_cr hW hc
    (measurable_thetaPsi2Trunc n α (s.1 : ℝ)) hbi_2diff (fun u hu ↦ hG_bd u (hu.2.trans hsη_le))
    (hf2_int.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨s_η.coe_nonneg, hsη_le⟩))))).trans
    (mul_le_mul_of_nonneg_right ((intervalIntegral_congr_Ioo_of_le s_η.coe_nonneg
        (g := fun u ↦ psi2 n α u (s.1 : ℝ) ^ 2) fun _ hu ↦ by
          simp [thetaPsi2Trunc_apply, show _ < etaGrid n (s.1 : ℝ) from hu.2]).trans_le
      (le_mul_rpow_neg_of_rpow_mul_le hn (h_psi2 n hn (s.1 : ℝ) s.1.coe_nonneg)))
      (by positivity))
  rw [integral_congr_ae hdiff_ae]
  have hsum_bd := (integral_sq_add_le_cr (hW.memLp_itoIntegral hc hbi_tdiff s.1)
    (hW.memLp_itoIntegral hc hbi_2diff s_η)).trans (add_le_add
      (mul_le_mul_of_nonneg_left hI_t_bd zero_le_two)
      (mul_le_mul_of_nonneg_left hI_2_bd zero_le_two))
  calc (n : ℝ) ^ (2 * α + 1) * _
      ≤ (n : ℝ) ^ (2 * α + 1) * _ :=
        mul_le_mul_of_nonneg_left hsum_bd (Real.rpow_nonneg hn_r.le (2 * α + 1))
    _ = 2 * (L : ℝ) ^ 2 * C_sub * (1 / (2 * α + 1) + 1 + C_ψ2) *
          ((n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1))) * (n : ℝ) ^ (-(2 * α + 1)) := by
        ring
    _ ≤ K * (n : ℝ) ^ (-(2 * α + 1)) := by
        rw [rpow_cancel_cr hn_r, mul_one]
        exact mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith)
          (Real.rpow_nonneg hn_r.le _)

/-- Uniform $L^2$ error bound `\eqref{est1}` (`main.tex:666`): replacing $X^n_{\eta_n(u)}$ by
$X_{\eta_n(u)}$ in $\Theta^n_s$ yields $\widehat{\Theta}^n_s$. -/
theorem tendsto_sup_thetaProcessGrid_sub_thetaHat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    Tendsto (fun n : ℕ ↦ ⨆ s : Set.Iic T, (n : ℝ) ^ (2 * α + 1) *
        ∫ ω, (thetaProcessGrid hW n α σ (X_n n) X s.1 ω -
          thetaHat hW n α σ X s.1 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := thetaProcessGrid_sub_thetaHat_sq_le_cr hW hc hα_lo hα_hi hσ hX_n hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_neg_natCast_atTop_cr (r := 2 * α + 1) (by linarith) K)
    (Eventually.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ciSup_le fun s ↦ hK hn s)

private lemma integral_thetaHeadTrunc_sq_le_cr {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) {T δ : ℝ} (hδ : 0 < δ)
    (h2n : 2 * (n : ℝ)⁻¹ < δ) {s t₀ : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (ht₀ : t₀ = max 0 (s - δ)) :
    ∫ u in (0 : ℝ)..s, thetaPiece (· ≤ t₀) n α s u ^ 2 ≤
      T * (α ^ 2 * (2 : ℝ) ^ (2 - 2 * α) * δ ^ (2 * α - 2) * (n : ℝ) ^ (-(2 : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hhead := (thetaPiece_props_cr (p := (· ≤ t₀)) measurableSet_Iic hn hα_lo hs).2.2
  rcases le_or_gt s δ with hsd | hds
  · have hT := hs.trans hsT
    rw [(intervalIntegral_congr_Ioo_of_le hs fun u hu ↦ by
      rw [thetaPiece, ite_eq_right (not_le.mpr ((ht₀.trans (max_eq_left (sub_nonpos.mpr hsd)))
        ▸ hu.1)), zero_pow two_ne_zero]).trans intervalIntegral.integral_zero]; positivity
  · have ht₀_eq : t₀ = s - δ := ht₀.trans (max_eq_right (sub_nonneg.mpr hds.le))
    have ht₀_nn : 0 ≤ t₀ := ht₀ ▸ le_max_left _ _
    have ht₀_le : t₀ ≤ s := ht₀ ▸ max_le hs (by linarith)
    have hmem : t₀ ∈ Set.uIcc 0 s := Set.mem_uIcc.mpr (Or.inl ⟨ht₀_nn, ht₀_le⟩)
    let B : ℝ := α ^ 2 * (2 : ℝ) ^ (2 - 2 * α) * δ ^ (2 * α - 2) * (n : ℝ) ^ (-(2 : ℝ))
    have hmono := (intervalIntegral_mono_Ioo ht₀_nn (hhead.mono_set
      (uIcc_subset_uIcc Set.left_mem_uIcc hmem)) (intervalIntegrable_const (c := B))
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        have h_eta := sub_lt_iff_lt_add.mpr (lt_etaGrid_add_inv hn s)
        have hu_lt : u < etaGrid n s := by linarith [hu.2, ht₀_eq, h2n]
        have ha_ge : δ / 2 ≤ etaGrid n s - etaGrid n u := by
          linarith [hu.2, ht₀_eq, h2n, etaGrid_le hn hu.1.le]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_rpow_sub_rpow_gap_le (α := α)
          (d := (n : ℝ)⁻¹) (by linarith : α ≤ 1) hδ ha_ge
          (ha_ge.trans (sub_le_sub_right (etaGrid_le hn hs) _))
          (by rw [sub_sub_sub_cancel_right, abs_of_nonneg (self_sub_etaGrid_nonneg hn hs)]
              exact self_sub_etaGrid_le_inv hn s)) 2
        rw [thetaPiece, ite_eq_left hu.2.le, thetaTailPsi2, thetaTailTrunc,
          ite_eq_right (fun h ↦ hu_lt.not_ge h.1), zero_add, thetaPsi2Trunc_apply,
          ite_eq_left hu_lt, psi2_def]
        rwa [sq_abs, mul_pow, mul_pow, mul_pow, sq_abs, rpow_two_mul_cr zero_le_two,
          rpow_two_mul_cr hδ.le, ← Real.rpow_neg_one (n : ℝ), rpow_two_mul_cr hn_pos.le,
          show 2 * (1 - α) = 2 - 2 * α by ring, show 2 * (α - 1) = 2 * α - 2 by ring,
          show 2 * (-1 : ℝ) = -(2 : ℝ) by norm_num] at hsq)).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hhead.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hmem))
        (hhead.mono_set (uIcc_subset_uIcc hmem Set.right_mem_uIcc)),
      (intervalIntegral_congr_Ioo_of_le ht₀_le fun u hu ↦ by
        rw [thetaPiece, ite_eq_right (not_le.mpr hu.1), zero_pow two_ne_zero]).trans
        intervalIntegral.integral_zero, add_zero]
    exact hmono.trans (mul_le_mul_of_nonneg_right (ht₀_le.trans hsT)
      (by dsimp only [B]; positivity))

section CollapseHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
  (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
  {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
  {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
include hc hα_lo hσ hX

private lemma thetaHat_sub_thetaCollapse_ae_eq_cr {n : ℕ} (hn : 0 < n)
    {s t₀ : ℝ≥0} (hs : s ≤ T) (ht₀ : t₀ ≤ s) :
    let g_head := thetaPiece (· ≤ (t₀ : ℝ)) n α (s : ℝ)
    let g_rest := thetaPiece ((t₀ : ℝ) < ·) n α (s : ℝ)
    let G_diff : ℝ≥0 → Ω → ℝ := fun u ω ↦
      if t₀ < u ∧ u ≤ s then σ (X (etaLeft n u) ω) - σ (X t₀ ω) else 0
    let H_h : ℝ≥0 → Ω → ℝ := fun u ω ↦ g_head (u : ℝ) * σ (X (etaLeft n u) ω)
    let H_d : ℝ≥0 → Ω → ℝ := fun u ω ↦ g_rest (u : ℝ) * G_diff u ω
    ((∀ᵐ ω ∂P, thetaHat hW n α σ X s ω - thetaCollapse hW n α σ X s ω =
      σ (X s ω) * hW.itoIntegral (fun u _ ↦ g_head (u : ℝ)) s ω -
        hW.itoIntegral H_h s ω - hW.itoIntegral H_d s ω +
        (σ (X s ω) - σ (X t₀ ω)) * hW.itoIntegral (fun u _ ↦ g_rest (u : ℝ)) s ω) ∧
      BrownianIntegrable ℱ P H_h ∧ BrownianIntegrable ℱ P H_d) := by
  intro g_head g_rest G_diff H_h H_d
  obtain ⟨M_X, hX_le⟩ := hX.eLpNorm_two_bdd
  have hsη_le : (⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ : ℝ≥0) ≤ s :=
    NNReal.coe_le_coe.mp (etaGrid_le hn s.coe_nonneg)
  have hσ_t₀ := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hX.stronglyPredictable
    (hX.memLp_two t₀ (ht₀.trans hs))
  have hσ_t₀_le : (eLpNorm (fun ω ↦ σ (X t₀ ω)) (2 * 1 : ℕ) P).toReal ≤ |σ 0| + (L : ℝ) * M_X :=
    hσ_t₀.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by simpa using hX_le t₀ (ht₀.trans hs)) L.coe_nonneg))
  have hσ_Xt₀_sm : StronglyMeasurable[ℱ t₀] (fun ω ↦ σ (X t₀ ω)) :=
    hσ.continuous.comp_stronglyMeasurable (hX.stronglyPredictable.stronglyAdapted t₀)
  let G_t₀ : ℝ≥0 → Ω → ℝ := fun u ω ↦ if t₀ < u ∧ u ≤ s then σ (X t₀ ω) else 0
  obtain ⟨hgh_m, hgh_z, hgh_i⟩ :=
    thetaPiece_props_cr (p := (· ≤ (t₀ : ℝ))) measurableSet_Iic hn hα_lo s.coe_nonneg
  obtain ⟨hgr_m, hgr_z, hgr_i⟩ :=
    thetaPiece_props_cr (p := ((t₀ : ℝ) < ·)) measurableSet_Ioi hn hα_lo s.coe_nonneg
  let g := thetaTailPsi2 n α (s : ℝ)
  have hg_z : ∀ u, (s : ℝ) ≤ u → g u = 0 := fun _ hu ↦ by
    dsimp only [g, thetaTailPsi2]; rw [thetaTailTrunc_zero_cr hu,
      thetaPsi2Trunc_zero_cr (α := α) ((etaGrid_le hn s.coe_nonneg).trans hu), add_zero]
  let F (f : ℝ → ℝ) : ℝ≥0 → Ω → ℝ := fun u _ ↦ f (u : ℝ)
  let H (f : ℝ → ℝ) : ℝ≥0 → Ω → ℝ := fun u ω ↦ f (u : ℝ) * σ (X (etaLeft n u) ω)
  let H_0 : ℝ≥0 → Ω → ℝ := fun u ω ↦ g_rest (u : ℝ) * G_t₀ u ω
  let mkF (f : ℝ → ℝ) := brownianIntegrable_const_one_cr (ℱ := ℱ) (P := P) (s := s) (f := f)
  let mkH (f : ℝ → ℝ) hf h0 hi := brownianIntegrable_etaLeft_sigma_cr (ℱ := ℱ) (P := P) hs
    (f := f) hf h0 hi n hσ hX.stronglyPredictable hX.memLp_two hX_le
  have hbi_Fg := mkF g (measurable_thetaTailPsi2 n α (s : ℝ)) hg_z
    (intervalIntegrable_thetaTailPsi2_sq_cr hn hα_lo s.coe_nonneg)
  have hbi_Fh := mkF g_head hgh_m hgh_z hgh_i; have hbi_Fr := mkF g_rest hgr_m hgr_z hgr_i
  have hbi_H2 := mkH (thetaPsi2Trunc n α (s : ℝ)) (measurable_thetaPsi2Trunc n α (s : ℝ))
    (fun _ hu ↦ thetaPsi2Trunc_zero_cr ((etaGrid_le hn s.coe_nonneg).trans hu))
    (intervalIntegrable_thetaPsi2Trunc_sq_cr hn α s.coe_nonneg)
  have hbi_Hh : BrownianIntegrable ℱ P H_h := mkH g_head hgh_m hgh_z hgh_i
  have hbi_Hr : BrownianIntegrable ℱ P (H g_rest) := mkH g_rest hgr_m hgr_z hgr_i
  have hbi_H0 : BrownianIntegrable ℱ P H_0 := brownianIntegrable_kernel_mul_const hgr_m hgr_z
    (isStronglyPredictable_indicator_Ioc_cr hσ_Xt₀_sm) (k := 1) le_rfl
    (fun _ _ ↦ by dsimp only [G_t₀]; split_ifs <;> [exact hσ_t₀.1; exact .zero])
    (fun _ _ ↦ by dsimp only [G_t₀]; split_ifs
                  · exact hσ_t₀_le
                  · simpa using ENNReal.toReal_nonneg.trans hσ_t₀_le) hgr_i
  have hHd_add : H_d + H_0 = H g_rest := by
    ext u ω; dsimp only [Pi.add_apply, H_d, H_0, H, G_diff, G_t₀, g_rest, thetaPiece]
    by_cases hut : (t₀ : ℝ) < u
    · by_cases hus : u ≤ s
      · simp [hut, NNReal.coe_lt_coe.mp hut, hus]; ring
      · simp [hut, show thetaTailPsi2 n α (s : ℝ) (u : ℝ) = g (u : ℝ) from rfl,
          hg_z _ (NNReal.coe_lt_coe.mpr (lt_of_not_ge hus)).le]
    · simp [hut, show ¬(t₀ < u) from fun h ↦ hut (NNReal.coe_lt_coe.mpr h)]
  have hbi_Hd : BrownianIntegrable ℱ P H_d := (hbi_Hr.add (hbi_H0.const_mul (-1))).congr
    ((eq_sub_of_add_eq hHd_add).symm ▸
      hbi_Hr.isStronglyPredictable.sub hbi_H0.isStronglyPredictable)
    (fun _ ↦ .of_forall fun p ↦ by
      have hpt := congrFun (congrFun hHd_add p.1) p.2
      dsimp only [Function.uncurry, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpt ⊢; linarith)
  have hF_add := (hW.itoIntegral_add_indist hc hbi_Fh hbi_Fr).ae_eq_eval s
  rw [← show F g = F g_head + F g_rest from by
    ext u _; dsimp only [Pi.add_apply, F, g, g_head, g_rest, thetaPiece]
    by_cases h : (u : ℝ) ≤ (t₀ : ℝ) <;> [simp [h, h.not_gt]; simp [h, lt_of_not_ge h]]] at hF_add
  have hH0_ae : hW.itoIntegral H_0 s =ᵐ[P]
      fun ω ↦ σ (X t₀ ω) * hW.itoIntegral (F g_rest) s ω := by
    have hstop := (hW.itoIntegral_indicator_Iic_indist hc hbi_Fg t₀).ae_eq_eval s
    rw [show (fun u ω ↦ if u ≤ t₀ then g (u : ℝ) else 0) = F g_head from by
      ext u _; dsimp only [F, g, g_head, thetaPiece]; simp [NNReal.coe_le_coe],
      min_eq_right ht₀] at hstop
    have hloc := (hW.localItoIntegral_mul_indicator_Ioc_indist hc hbi_Fg.locallyBrownianIntegrable
      ht₀ hσ_Xt₀_sm).ae_eq_eval s
    rw [← show H_0 = fun u ω ↦ if t₀ < u ∧ u ≤ s then σ (X t₀ ω) * F g u ω else 0 from by
      ext u ω; dsimp only [H_0, G_t₀, F, g, g_rest, thetaPiece]
      by_cases hlt : t₀ < u <;> by_cases hus : u ≤ s <;>
        simp [NNReal.coe_lt_coe, hlt, hus, mul_comm], min_self s, min_eq_right ht₀] at hloc
    filter_upwards [(hW.localItoIntegral_eq_itoIntegral_indist hc hbi_H0).ae_eq_eval s,
      (hW.localItoIntegral_eq_itoIntegral_indist hc hbi_Fg).ae_eq_eval s,
      (hW.localItoIntegral_eq_itoIntegral_indist hc hbi_Fg).ae_eq_eval t₀,
      hloc, hstop, hF_add] with ω e1 e2 e3 em hst ha
    dsimp only [Pi.add_apply, F] at ha hst ⊢; rw [← e1, em, e2, e3, ha, hst]; ring
  have hF_sub := (hW.itoIntegral_sub_indist hc
    (mkF (thetaPsi1Trunc n α (s : ℝ)) (measurable_thetaPsi1Trunc n α (s : ℝ))
      (fun _ hu ↦ by simp [hu.not_gt]) (intervalIntegrable_thetaPsi1Trunc_sq hn hα_lo
        s.coe_nonneg))
    (mkF (psiCollapseTrunc n α (s : ℝ)) (measurable_psiCollapseTrunc n α (s : ℝ))
      (fun _ hu ↦ by simp [hu.not_gt]) (intervalIntegrable_psiCollapseTrunc_sq hn hα_lo
        s.coe_nonneg))).ae_eq_eval s
  rw [show F (thetaPsi1Trunc n α (s : ℝ)) - F (psiCollapseTrunc n α (s : ℝ)) = F g by
    ext u _; dsimp only [Pi.sub_apply, F, g, thetaTailPsi2]
    linarith [thetaPsi1Trunc_sub_tail_sub_psi2Trunc hn α s.coe_nonneg (u : ℝ)]] at hF_sub
  have hHg0 := (hW.itoIntegral_add_indist hc
    (mkH (thetaTailTrunc n α (s : ℝ)) (measurable_thetaTailTrunc n α (s : ℝ))
      (fun _ ↦ thetaTailTrunc_zero_cr) (intervalIntegrable_thetaTailTrunc_sq_cr hn hα_lo
        s.coe_nonneg)) hbi_H2).ae_eq_eval s
  rw [show H (thetaTailTrunc n α (s : ℝ)) + H (thetaPsi2Trunc n α (s : ℝ)) = H g by
    ext u ω; dsimp only [Pi.add_apply, H, g, thetaTailPsi2]; ring] at hHg0
  have hH_add1 := (hW.itoIntegral_add_indist hc hbi_Hh hbi_Hr).ae_eq_eval s
  have hH_add2 := (hW.itoIntegral_add_indist hc hbi_Hd hbi_H0).ae_eq_eval s
  rw [← show H g = H_h + H g_rest from by
    ext u ω; dsimp only [Pi.add_apply, H, H_h, g, g_head, g_rest, thetaPiece]
    by_cases h : (u : ℝ) ≤ (t₀ : ℝ) <;> [simp [h, h.not_gt]; simp [h, lt_of_not_ge h]]] at hH_add1
  rw [hHd_add] at hH_add2
  refine ⟨?_, hbi_Hh, hbi_Hd⟩
  filter_upwards [hF_sub, hF_add, hHg0, itoIntegral_stop_zero_ae_cr hW hc hbi_H2 hsη_le
      (fun u hu _ ↦ by rw [thetaPsi2Trunc_zero_cr (NNReal.coe_le_coe.mpr hu.le), zero_mul]),
    hH_add1, hH_add2, hH0_ae] with ω hfs hfa hhg hs2 hh1 hh2 hh0
  dsimp only [Pi.add_apply, Pi.sub_apply, F, H, thetaTailTrunc] at hfs hfa hhg hh1 hh2 hh0
  rw [thetaHat_def, thetaCollapse_def]
  linarith [congrArg (σ (X s ω) * ·) (by linarith [hfs, hfa] :
    hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω -
      hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω =
    hW.itoIntegral (fun u _ ↦ g_head (u : ℝ)) s ω +
      hW.itoIntegral (fun u _ ↦ g_rest (u : ℝ)) s ω), hhg, hs2, hh1, hh2, hh0]

private lemma thetaHat_sub_thetaCollapse_sq_le_cr (hα_hi : α < 1 / 2) :
    ∃ K_head K_tail : ℝ, 0 ≤ K_head ∧ 0 ≤ K_tail ∧
      ∀ {n : ℕ}, 0 < n → ∀ {δ : ℝ}, 0 < δ → 2 * (n : ℝ)⁻¹ < δ → ∀ s : Set.Iic T,
        (n : ℝ) ^ (2 * α + 1) *
          ∫ ω, (thetaHat hW n α σ X s.1 ω - thetaCollapse hW n α σ X s.1 ω) ^ 2 ∂P ≤
        K_head * δ ^ (2 * α - 2) * (n : ℝ) ^ (2 * α - 1) + K_tail * δ ^ (2 * α + 1) := by
  obtain ⟨hX_lp4_raw, M_X4, _, hX_le4_raw⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 2
  have hX_lp4 : ∀ t ≤ T, MemLp (X t) 4 P := fun t ht ↦ by simpa using hX_lp4_raw t ht
  obtain ⟨C_inc2, hC_inc2_pos, h_inc2⟩ :=
    volterraSolution_increment_moment_le hW hc hα_lo hα_hi hσ hX (p := 2) le_rfl
  obtain ⟨C_inc4, hC_inc4_pos, h_inc4⟩ :=
    volterraSolution_increment_moment_le hW hc hα_lo hα_hi hσ hX (p := 4) (by norm_num)
  obtain ⟨C_ψ2, _, h_psi2⟩ := lema1_psi2 hα_hi
  have h2α1 : 0 < 2 * α + 1 := by linarith
  let M_σX4 : ℝ := |σ 0| + (L : ℝ) * M_X4; let C_g : ℝ := 2 * (1 / (2 * α + 1) + 1 + C_ψ2)
  let K_head : ℝ := 4 * (M_σX4 ^ 2 * 6 + M_σX4 ^ 2) * ((T : ℝ) * α ^ 2 * (2 : ℝ) ^ (2 - 2 * α))
  let K_tail : ℝ := 4 * ((L : ℝ) ^ 2 * C_inc2 * C_g + (L : ℝ) ^ 2 * Real.sqrt C_inc4 * 6 * C_g)
  have hM_σX4_nn : 0 ≤ M_σX4 := by dsimp only [M_σX4]; positivity
  refine ⟨K_head, K_tail, by dsimp only [K_head]; positivity,
    by dsimp only [K_tail, C_g]; positivity, fun {n} hn {δ} hδ_pos h2n_δ s ↦ ?_⟩
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t₀ : ℝ≥0 := s.1 - ⟨δ, hδ_pos.le⟩
  have ht₀_le : t₀ ≤ s.1 := tsub_le_self; have ht₀_T : t₀ ≤ T := ht₀_le.trans s.2
  have ht₀_real : (t₀ : ℝ) = max 0 ((s.1 : ℝ) - δ) :=
    (NNReal.coe_sub_def).trans (max_comm _ _)
  let g_head := thetaPiece (· ≤ (t₀ : ℝ)) n α (s.1 : ℝ)
  let g_rest := thetaPiece ((t₀ : ℝ) < ·) n α (s.1 : ℝ)
  let B_head : ℝ := α ^ 2 * (2 : ℝ) ^ (2 - 2 * α) * δ ^ (2 * α - 2) * (n : ℝ) ^ (-(2 : ℝ))
  let B_rest : ℝ := C_g * (n : ℝ) ^ (-(2 * α + 1))
  obtain ⟨hgh_m, hgh_z, hgh_i⟩ :=
    thetaPiece_props_cr (p := (· ≤ (t₀ : ℝ))) measurableSet_Iic hn hα_lo s.1.coe_nonneg
  obtain ⟨hgr_m, hgr_z, hgr_i⟩ :=
    thetaPiece_props_cr (p := ((t₀ : ℝ) < ·)) measurableSet_Ioi hn hα_lo s.1.coe_nonneg
  have hg_head_sq_le := integral_thetaHeadTrunc_sq_le_cr hn hα_lo hα_hi hδ_pos h2n_δ
    s.1.coe_nonneg (NNReal.coe_le_coe.mpr s.2) ht₀_real
  have hg_rest_sq_le : ∫ u in (0 : ℝ)..(s.1 : ℝ), g_rest u ^ 2 ≤ B_rest :=
    integral_thetaPiece_sq_le_cr measurableSet_Ioi hn hα_lo hα_hi s.1.coe_nonneg
      (h_psi2 n hn (s.1 : ℝ) s.1.coe_nonneg)
  have hσ_X_lp4 : ∀ u ≤ T, MemLp (fun ω ↦ σ (X u ω)) 4 P ∧
      (eLpNorm (fun ω ↦ σ (X u ω)) 4 P).toReal ≤ M_σX4 := fun u hu ↦
    let he := memLp_sigma_comp_and_le hσ (k := 2) (by norm_num) hX.stronglyPredictable
      (hX_lp4_raw u hu)
    ⟨by simpa using he.1, (by simpa using he.2 : (eLpNorm _ 4 P).toReal ≤ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa using hX_le4_raw u hu)
        L.coe_nonneg))⟩
  let G_diff : ℝ≥0 → Ω → ℝ := fun u ω ↦
    if t₀ < u ∧ u ≤ s.1 then σ (X (etaLeft n u) ω) - σ (X t₀ ω) else 0
  have hG_diff_sq_bd : ∀ u ∈ Ioc 0 s.1,
      ∫ ω, G_diff u ω ^ 2 ∂P ≤ (L : ℝ) ^ 2 * C_inc2 * δ ^ (2 * α + 1) := fun u hu ↦ by
    dsimp only [G_diff]; split_ifs with hus
    · have heta_t₀ : |(etaLeft n u : ℝ) - (t₀ : ℝ)| ≤ δ := by
        have := (abs_le.mp (self_sub_etaLeft_le_inv hn u)).2
        rw [abs_le]; constructor <;> linarith [show (t₀ : ℝ) ≤ u from hus.1.le,
          show (u : ℝ) ≤ s.1 from hus.2, show (etaLeft n u : ℝ) ≤ u from etaLeft_le n u,
          ht₀_real ▸ le_max_right (0 : ℝ) ((s.1 : ℝ) - δ)]
      have heta_T : etaLeft n u ≤ T := (etaLeft_le n u).trans (hu.2.trans s.2)
      refine (integral_sq_lip_sub_le_cr hσ (hX.memLp_two _ heta_T)
        (hX.memLp_two t₀ ht₀_T)).trans ((mul_le_mul_of_nonneg_left
          ((h_inc2 t₀ ht₀_T _ heta_T).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (abs_nonneg _) heta_t₀ (by linarith)) hC_inc2_pos.le).trans_eq
            (by rw [show (2 : ℝ) * (α + 1 / 2) = 2 * α + 1 by ring])))
          (sq_nonneg _)).trans_eq (by ring))
    · simp only [zero_pow two_ne_zero, integral_zero]; positivity
  obtain ⟨hae, hbi_Hh, hbi_Hd⟩ :=
    thetaHat_sub_thetaCollapse_ae_eq_cr hW hc hα_lo hσ hX hn s.2 ht₀_le
  have hFh_4 := sqrt_integral_itoIntegral_const_four_le_cr hW hc hgh_m hgh_z hgh_i
  have hFr_4 := sqrt_integral_itoIntegral_const_four_le_cr hW hc hgr_m hgr_z hgr_i
  have hsum_bd := integral_sq_four_le_cr
    ((hσ_X_lp4 s.1 s.2).1.fun_mul (hpqr := holderTriple_442_cr) hFh_4.1)
    (hW.memLp_itoIntegral hc hbi_Hh s.1) (hW.memLp_itoIntegral hc hbi_Hd s.1)
    (((hσ_X_lp4 s.1 s.2).1.sub (hσ_X_lp4 t₀ ht₀_T).1).fun_mul (hpqr := holderTriple_442_cr)
      hFr_4.1)
  have hT₁_bd := (integral_congr_ae (.of_forall fun ω ↦ mul_pow (σ (X s.1 ω))
    (hW.itoIntegral (fun u _ ↦ g_head (u : ℝ)) s.1 ω) 2)).trans_le
    ((sq_integral_mul_sq_le_cr (hσ_X_lp4 s.1 s.2).1 hFh_4.1).trans ((mul_le_mul
      (sqrt_integral_pow_four_le_sq_cr (hσ_X_lp4 s.1 s.2).1 hM_σX4_nn (hσ_X_lp4 s.1 s.2).2)
      (hFh_4.2.trans (mul_le_mul_of_nonneg_left hg_head_sq_le (by norm_num)))
      (Real.sqrt_nonneg _) (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm))
  have hT₂_bd := ((integral_sq_itoIntegral_kernel_mul_const_le_cr hW hc hgh_m hbi_Hh (fun u hu ↦
      let he := hσ_X_lp4 (etaLeft n u) ((etaLeft_le n u).trans (hu.2.trans s.2))
      integral_sq_le_of_eLpNorm_two_le_cr (he.1.mono_exponent (by norm_num)) hM_σX4_nn
        ((ENNReal.toReal_mono he.1.eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4))).trans he.2))
    hgh_i).trans (mul_le_mul_of_nonneg_right hg_head_sq_le (sq_nonneg _))).trans_eq (mul_comm _ _)
  have hT₃_bd := (integral_sq_itoIntegral_kernel_mul_const_le_cr hW hc hgr_m hbi_Hd hG_diff_sq_bd
    hgr_i).trans (mul_le_mul_of_nonneg_right hg_rest_sq_le (by positivity))
  have hdt_abs : |(s.1 : ℝ) - (t₀ : ℝ)| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀_le))]
    linarith [ht₀_real ▸ le_max_right (0 : ℝ) ((s.1 : ℝ) - δ)]
  have hsqrt_lip : Real.sqrt (∫ ω, (σ (X s.1 ω) - σ (X t₀ ω)) ^ 4 ∂P) ≤
      (L : ℝ) ^ 2 * Real.sqrt C_inc4 * δ ^ (2 * α + 1) :=
    (Real.sqrt_le_sqrt ((integral_lip_sub_pow_four_le_cr hσ (hX_lp4 s.1 s.2)
        (hX_lp4 t₀ ht₀_T) (hσ_X_lp4 s.1 s.2).1 (hσ_X_lp4 t₀ ht₀_T).1).trans
        (mul_le_mul_of_nonneg_left ((h_inc4 t₀ ht₀_T s.1 s.2).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hdt_abs (by linarith)) hC_inc4_pos.le))
          (pow_nonneg L.coe_nonneg 4)))).trans_eq (by
      rw [Real.sqrt_mul (pow_nonneg L.coe_nonneg 4), Real.sqrt_mul hC_inc4_pos.le,
        show (L : ℝ) ^ 4 = ((L : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
        Real.sqrt_eq_rpow (δ ^ (4 * (α + 1 / 2))), ← Real.rpow_mul hδ_pos.le,
        show 4 * (α + 1 / 2) * (1 / 2 : ℝ) = 2 * α + 1 by ring, mul_assoc])
  have hT₄_bd := (integral_congr_ae (.of_forall fun ω ↦ mul_pow (σ (X s.1 ω) - σ (X t₀ ω))
    (hW.itoIntegral (fun u _ ↦ g_rest (u : ℝ)) s.1 ω) 2)).trans_le
    ((sq_integral_mul_sq_le_cr ((hσ_X_lp4 s.1 s.2).1.sub (hσ_X_lp4 t₀ ht₀_T).1)
      hFr_4.1).trans (mul_le_mul hsqrt_lip (hFr_4.2.trans
        (mul_le_mul_of_nonneg_left hg_rest_sq_le (by norm_num))) (Real.sqrt_nonneg _)
        (by positivity)))
  rw [integral_congr_ae (hae.mono fun ω h ↦ congrArg (· ^ 2) h)]
  have h4 := hsum_bd.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hT₁_bd (by norm_num))
    (mul_le_mul_of_nonneg_left hT₂_bd (by norm_num)))
    (mul_le_mul_of_nonneg_left hT₃_bd (by norm_num)))
    (mul_le_mul_of_nonneg_left hT₄_bd (by norm_num)))
  calc (n : ℝ) ^ (2 * α + 1) * _
      ≤ (n : ℝ) ^ (2 * α + 1) * _ := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hn_r.le _)
    _ = K_head * δ ^ (2 * α - 2) * ((n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 : ℝ))) +
          K_tail * δ ^ (2 * α + 1) * ((n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1))) := by
        dsimp only [K_head, K_tail, B_head, B_rest]; ring
    _ = K_head * δ ^ (2 * α - 2) * (n : ℝ) ^ (2 * α - 1) + K_tail * δ ^ (2 * α + 1) := by
        rw [show (n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (2 * α - 1) by
          rw [← Real.rpow_add hn_r]; congr 1; ring, rpow_cancel_cr hn_r, mul_one]

end CollapseHelpers

/-- Uniform $L^2$ reduction from $\widehat{\Theta}^n_s$ to the single collapsed integral
$\Theta^{n,\mathrm{coll}}_s$. -/
theorem tendsto_sup_thetaHat_sub_thetaCollapse {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    Tendsto (fun n : ℕ ↦ ⨆ s : Set.Iic T, (n : ℝ) ^ (2 * α + 1) *
        ∫ ω, (thetaHat hW n α σ X s.1 ω - thetaCollapse hW n α σ X s.1 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  obtain ⟨K_head, K_tail, _, hK_tail_nn, hbd⟩ :=
    thetaHat_sub_thetaCollapse_sq_le_cr hW hc hα_lo hσ hX hα_hi
  have h2α1 : 0 < 2 * α + 1 := by linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_small⟩ : ∃ δ : ℝ, 0 < δ ∧ K_tail * δ ^ (2 * α + 1) ≤ ε / 3 := by
    rcases eq_or_lt_of_le hK_tail_nn with hKt0 | hKt_pos
    · exact ⟨1, zero_lt_one, by rw [← hKt0, zero_mul]; positivity⟩
    · refine ⟨(ε / (3 * K_tail)) ^ (1 / (2 * α + 1)), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α1.ne', Real.rpow_one]
      exact (show K_tail * (ε / (3 * K_tail)) = ε / 3 by field_simp [hKt_pos.ne']).le
  have hhead : Tendsto (fun n : ℕ ↦ K_head * δ ^ (2 * α - 2) * (n : ℝ) ^ (2 * α - 1))
      atTop (𝓝 0) := by
    simpa only [show -(1 - 2 * α) = 2 * α - 1 by ring] using
      tendsto_rpow_neg_natCast_atTop_cr (r := 1 - 2 * α) (by linarith) (K_head * δ ^ (2 * α - 2))
  have h2n : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((h2n.eventually (gt_mem_nhds hδ_pos)).and
    (hhead.eventually (ge_mem_nhds (by positivity : 0 < ε / 3))))
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  obtain ⟨h2n_δ, hhead_small⟩ := hN₀ n ((le_max_left N₀ 1).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (integral_nonneg fun _ ↦ sq_nonneg _))]
  exact (ciSup_le fun s ↦ (hbd (lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans hn))
    hδ_pos h2n_δ s).trans (add_le_add hhead_small hδ_small)).trans_lt (by linarith)

section MomentBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
  (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
  (hα_hi : α < 1 / 2) {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
  {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
include hc hα_lo hα_hi hσ hX

private lemma norm_thetaCollapse_two_mul_le_cr {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ s ≤ T,
      MemLp (thetaCollapse hW n α σ X s) (2 * k : ℕ) P ∧
        (eLpNorm (thetaCollapse hW n α σ X s) (2 * k : ℕ) P).toReal ≤
          C * (n : ℝ) ^ (-(α + 1 / 2)) := by
  obtain ⟨hX_lp, M_X, _, hX_le⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX (2 * k)
  obtain ⟨C_ψ, hC_ψ_pos, h_ψ⟩ := integral_psiCollapse_sq_le hα_lo hα_hi
  refine ⟨(|σ 0| + (L : ℝ) * M_X) *
    (Real.sqrt (((2 * k : ℕ) : ℝ) * (2 * ((2 * k : ℕ) : ℝ) - 1)) * Real.sqrt C_ψ) + 1,
    by positivity, fun {n} hn s hs ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := memLp_sigma_mul_itoIntegral_cr hW hc hσ hX.stronglyPredictable hk hX_lp
    hX_le hn hs (measurable_psiCollapseTrunc n α (s : ℝ))
    (fun _ hu ↦ by rw [psiCollapseTrunc_apply, ite_eq_right hu.not_gt])
    (intervalIntegrable_psiCollapseTrunc_sq hn hα_lo s.coe_nonneg) hC_ψ_pos.le (by
      rw [intervalIntegral_congr_Ioo_of_le s.coe_nonneg
        fun _ hu ↦ by rw [psiCollapseTrunc_apply, ite_eq_left hu.2]]
      exact le_mul_rpow_neg_of_rpow_mul_le hn (h_ψ n hn (s : ℝ) s.coe_nonneg))
  rw [funext (thetaCollapse_def hW n α σ X s)]
  exact ⟨hmem, hle.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _))⟩

private lemma norm_thetaProcessGrid_two_le_cr {X_n : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n)) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ s ≤ T,
      MemLp (thetaProcessGrid hW n α σ (X_n n) X s) 2 P ∧
        (eLpNorm (thetaProcessGrid hW n α σ (X_n n) X s) 2 P).toReal ≤
          C * (n : ℝ) ^ (-(α + 1 / 2)) := by
  obtain ⟨hX_lp4, M_X4, _, hX_le4⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 2
  obtain ⟨C_ψ1, hC_ψ1_pos, h_psi1⟩ := lema2_psi1 hα_lo hα_hi
  obtain ⟨C_g, _, h_grid⟩ :=
    eLpNorm_sub_grid_two_mul_le_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (k := 1) le_rfl
  refine ⟨(|σ 0| + (L : ℝ) * M_X4) * (Real.sqrt 6 * Real.sqrt C_ψ1) + C_g, by positivity,
    fun {n} hn s hs ↦ ?_⟩
  obtain ⟨hprod_lp, hprod_le⟩ := memLp_sigma_mul_itoIntegral_cr hW hc hσ
    hX.stronglyPredictable (k := 1) le_rfl (fun t ht ↦ by simpa using hX_lp4 t ht)
    (fun t ht ↦ by simpa using hX_le4 t ht) hn hs (measurable_thetaPsi1Trunc n α (s : ℝ))
    (fun _ hu ↦ by rw [thetaPsi1Trunc_apply, ite_eq_right hu.not_gt])
    (intervalIntegrable_thetaPsi1Trunc_sq hn hα_lo s.coe_nonneg) hC_ψ1_pos.le (by
      rw [intervalIntegral_congr_Ioo_of_le s.coe_nonneg
        fun _ hu ↦ by rw [thetaPsi1Trunc_apply, ite_eq_left hu.2]]
      exact le_mul_rpow_neg_of_rpow_mul_le hn (h_psi1 n hn (s : ℝ) s.coe_nonneg))
  rw [show ((2 * 1 : ℕ) : ℝ≥0∞) = 2 by norm_num] at hprod_lp hprod_le
  let s_η : ℝ≥0 := ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩
  have hdiff_lp := ((hX_n hn).memLp_two s_η
    ((etaGrid_le hn s.coe_nonneg).trans (NNReal.coe_le_coe.mpr hs))).sub ((hX_n hn).memLp_two s hs)
  have hdiff_le : (eLpNorm (fun ω ↦ X_n n s_η ω - X_n n s ω) 2 P).toReal ≤
      C_g * (n : ℝ) ^ (-(α + 1 / 2)) := by
    rw [show (fun ω ↦ X_n n s_η ω - X_n n s ω) = -(fun ω ↦ X_n n s ω - X_n n s_η ω) by
      ext ω; simp [Pi.neg_apply], eLpNorm_neg]
    simpa using (h_grid hn (hX_n hn) s hs).1
  rw [show thetaProcessGrid hW n α σ (X_n n) X s =
      (fun ω ↦ σ (X s ω) * hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω) +
        (fun ω ↦ X_n n s_η ω - X_n n s ω) from funext (thetaProcessGrid_def _ _ _ _ _ _ _)]
  exact ⟨hprod_lp.add hdiff_lp, (eLpNorm_add_toReal_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hprod_lp hdiff_lp).trans ((add_le_add (hprod_le.trans_eq (by
      rw [show ((2 * 1 : ℕ) : ℝ) * (2 * ((2 * 1 : ℕ) : ℝ) - 1) = 6 by norm_num]))
    hdiff_le).trans_eq (by ring))⟩

private lemma memLp_thetaHat_two_cr {n : ℕ} (hn : 0 < n) {s : ℝ≥0} (hs : s ≤ T) :
    MemLp (thetaHat hW n α σ X s) 2 P := by
  obtain ⟨hX_lp4, _⟩ := memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 2
  obtain ⟨M_X, hM_X⟩ := hX.eLpNorm_two_bdd
  let s_η : ℝ≥0 := ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩
  have hsη : (s_η : ℝ) ≤ s := etaGrid_le hn s.coe_nonneg
  let mk_bi (t : ℝ≥0) (ht : t ≤ T) {f} hm hz hi := brownianIntegrable_etaLeft_sigma_cr (ℱ := ℱ)
    (P := P) ht (f := f) hm hz hi n hσ hX.stronglyPredictable hX.memLp_two hM_X
  have hσ_lp : MemLp (fun ω ↦ σ (X s ω)) 4 P := by
    simpa using (memLp_sigma_comp_and_le hσ (k := 2) (by norm_num) hX.stronglyPredictable
      (hX_lp4 s hs)).1
  have hf_lp := (sqrt_integral_itoIntegral_const_four_le_cr hW hc
    (measurable_thetaPsi1Trunc n α (s : ℝ)) (fun _ hu ↦ by simp [hu.not_gt])
    (intervalIntegrable_thetaPsi1Trunc_sq hn hα_lo s.coe_nonneg)).1
  rw [funext (thetaHat_def hW n α σ X s)]
  exact ((hσ_lp.fun_mul (hpqr := holderTriple_442_cr) hf_lp).sub (hW.memLp_itoIntegral hc
    (mk_bi s hs (measurable_thetaTailTrunc n α (s : ℝ)) (fun _ ↦ thetaTailTrunc_zero_cr)
      (intervalIntegrable_thetaTailTrunc_sq_cr hn hα_lo s.coe_nonneg)) s)).sub
    (hW.memLp_itoIntegral hc (mk_bi s_η (hsη.trans (NNReal.coe_le_coe.mpr hs))
      (measurable_thetaPsi2Trunc n α (s : ℝ)) (fun _ ↦ thetaPsi2Trunc_zero_cr)
      ((intervalIntegrable_thetaPsi2Trunc_sq_cr hn α s.coe_nonneg).mono_set (uIcc_subset_uIcc
        Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨s_η.coe_nonneg, hsη⟩))))) s_η)

end MomentBounds

/-- Combined uniform $L^2$ reduction from `thetaProcessGrid` to the single collapsed integral
`thetaCollapse`. -/
theorem tendsto_sup_thetaProcessGrid_sub_thetaCollapse {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    Tendsto (fun n : ℕ ↦ ⨆ s : Set.Iic T, (n : ℝ) ^ (2 * α + 1) *
        ∫ ω, (thetaProcessGrid hW n α σ (X_n n) X s.1 ω -
          thetaCollapse hW n α σ X s.1 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  obtain ⟨_, _, h_grid_lp⟩ := norm_thetaProcessGrid_two_le_cr hW hc hα_lo hα_hi hσ hX hX_n
  obtain ⟨_, _, h_coll_lp⟩ :=
    norm_thetaCollapse_two_mul_le_cr hW hc hα_lo hα_hi hσ hX (k := 1) le_rfl
  obtain ⟨_, _, hbdd1⟩ := thetaProcessGrid_sub_thetaHat_sq_le_cr hW hc hα_lo hα_hi hσ hX_n hX
  obtain ⟨_, _, _, _, hbdd2⟩ := thetaHat_sub_thetaCollapse_sq_le_cr hW hc hα_lo hσ hX hα_hi
  have hsum := ((tendsto_sup_thetaProcessGrid_sub_thetaHat hW hc hα_lo hα_hi hσ hX_n hX).const_mul
    2).add ((tendsto_sup_thetaHat_sub_thetaCollapse hW hc hα_lo hα_hi hσ hX).const_mul 2)
  rw [mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (integral_nonneg fun _ ↦ sq_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h2n : 2 * (n : ℝ)⁻¹ < 3 := by
    linarith [inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n)]
  refine ciSup_le fun s ↦ ?_
  have hhat_lp := memLp_thetaHat_two_cr hW hc hα_lo hα_hi hσ hX hn s.2
  have hsq := integral_sq_add_le_cr ((h_grid_lp hn s.1 s.2).1.sub hhat_lp)
    (hhat_lp.sub (by simpa using (h_coll_lp hn s.1 s.2).1))
  simp only [Pi.sub_apply, sub_add_sub_cancel] at hsq
  have hm := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (Nat.cast_nonneg n) (2 * α + 1))
  linarith [mul_le_mul_of_nonneg_left (le_ciSup ⟨_, Set.forall_mem_range.mpr fun t ↦ hbdd1 hn t⟩
    s) zero_le_two, mul_le_mul_of_nonneg_left (le_ciSup ⟨_, Set.forall_mem_range.mpr fun t ↦
      hbdd2 hn (by norm_num) h2n t⟩ s) zero_le_two]

/-! ### 3. Uniform $L^4(P)$ and $L^2(P)$ moment bounds -/

private lemma memLp_scale_rpow_le_cr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ≥0∞} {n : ℕ} (hn : 0 < n) {α M : ℝ} (hmem : MemLp f p P)
    (hle : (eLpNorm f p P).toReal ≤ M * (n : ℝ) ^ (-(α + 1 / 2))) :
    MemLp (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * f ω) p P ∧
      (eLpNorm (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * f ω) p P).toReal ≤ M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨hmem.const_mul _, ?_⟩
  rw [show (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * f ω) = (n : ℝ) ^ (α + 1 / 2) • f from rfl,
    eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hn_pos.le _)).trans_eq
    (by rw [mul_comm M, ← mul_assoc, rpow_cancel_cr hn_pos, one_mul])

/-- Uniform $L^4(P)$ boundedness of the normalized collapsed covariance process
$n^{\alpha + 1/2} \Theta^{n,\mathrm{coll}}_s$ for $n \ge 1$ and $s \in [0, T]$. -/
theorem unif_L4_thetaCollapse {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ s ≤ T,
      MemLp (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * thetaCollapse hW n α σ X s ω) 4 P ∧
        (eLpNorm (fun ω ↦
          (n : ℝ) ^ (α + 1 / 2) * thetaCollapse hW n α σ X s ω) 4 P).toReal ≤ M := by
  obtain ⟨M, hM_pos, hbd⟩ :=
    norm_thetaCollapse_two_mul_le_cr hW hc hα_lo hα_hi hσ hX (k := 2) (by norm_num)
  exact ⟨M, hM_pos, fun {n} hn s hs ↦
    memLp_scale_rpow_le_cr hn (by simpa using (hbd hn s hs).1) (by simpa using (hbd hn s hs).2)⟩

/-- Uniform $L^2(P)$ boundedness of the normalized grid covariance process
$n^{\alpha + 1/2} \Theta^n_s$ for $n \ge 1$ and $s \in [0, T]$. -/
theorem unif_L2_thetaProcessGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ s ≤ T,
      MemLp (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * thetaProcessGrid hW n α σ (X_n n) X s ω) 2 P ∧
        (eLpNorm (fun ω ↦
          (n : ℝ) ^ (α + 1 / 2) * thetaProcessGrid hW n α σ (X_n n) X s ω) 2 P).toReal ≤ M := by
  obtain ⟨M, hM_pos, hbd⟩ := norm_thetaProcessGrid_two_le_cr hW hc hα_lo hα_hi hσ hX hX_n
  exact ⟨M, hM_pos, fun {n} hn s hs ↦ memLp_scale_rpow_le_cr hn (hbd hn s hs).1 (hbd hn s hs).2⟩

end

end

end Papers.arxiv_2203_02460

