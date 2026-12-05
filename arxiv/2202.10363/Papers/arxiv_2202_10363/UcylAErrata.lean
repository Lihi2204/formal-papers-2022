module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.ContinuumUCACases
public import Papers.arxiv_2202_10363.DiskCharacteristic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Section 3.1 Errata Counterexamples (`arXiv:2202.10363v1`, `Content/CF.tex`)

This module formalizes concrete counterexamples and disproofs for the compiled statement errata in
Section 3.1 (`Content/CF.tex`) of Reza Aghazadeh Ayoubi and Umberto Spagnolini, *Performance of
dense wireless networks in 5G and beyond using stochastic geometry* (`arXiv:2202.10363v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.erratum_tildeG_square_discrepancy`: disproof of the `\tilde{G}^2` vs
  `G_c^2 G_v^2` substitution in `Content/CF.tex:11, 25` (`eq:Sum_interf_UcylA`, `eq:Campbell`).
- `Papers.arxiv_2202_10363.erratum_cf27_negative_omega_substitution`: disproof of the unsigned
  `t = ω / (r² + h²)^b` substitution in `Content/CF.tex:27` for `ω < 0`.
- `Papers.arxiv_2202_10363.psiUcylACellPaperPrefactor`,
  `Papers.arxiv_2202_10363.erratum_cfUcylA_prefactor_disproof`: disproof of the doubled
  prefactor `-2π λ R_max²` in `eq:CFUcylA` (`Content/CF.tex:44`).
- `Papers.arxiv_2202_10363.pgUcylACellAbsOmega`,
  `Papers.arxiv_2202_10363.psiUcylACellAbsOmega`,
  `Papers.arxiv_2202_10363.erratum_pgUcylA_abs_omega_not_hermitian`: disproof showing `|ω|` in
  `eq:PgUcylA` (`Content/CF.tex:48`) breaks modulus symmetry `|Ψ(-1)| = |Ψ(1)|`.
- `Papers.arxiv_2202_10363.pgUcylAContinuumAbsOmega`,
  `Papers.arxiv_2202_10363.psiUcylAContinuumAbsOmega`,
  `Papers.arxiv_2202_10363.erratum_cfUcylA_abs_omega_not_charFun`: disproof showing `|ω|` in
  `eq:PGUcylAAssymptotic` (`Content/CF.tex:61`) breaks Hermitian symmetry `Ψ(-1) = conj(Ψ(1))`.
- `Papers.arxiv_2202_10363.tendsto_re_scaled_regularizedLowerGamma_zero_right`: small-frequency
  limit `Re(-(π/C_α)|ω|^α β²^α |g|^(2α)(1 - i sign(ω) tan(πα/2)) P(-α, ...)) → -π(h² + r²)`.
- `Papers.arxiv_2202_10363.pgUcylACellPaperBisector`,
  `Papers.arxiv_2202_10363.psiUcylACellPaperBisector`,
  `Papers.arxiv_2202_10363.erratum_pgUcylA_bisector_disproof`: disproof of evaluating
  `eq:PgUcylA` (`Content/CF.tex:48`) at bisectors `ρbar` instead of ring endpoints `ρ`.
- `Papers.arxiv_2202_10363.pgUcylACellPaperShiftedGain`,
  `Papers.arxiv_2202_10363.psiUcylACellPaperShiftedGain`,
  `Papers.arxiv_2202_10363.erratum_pgUcylA_shifted_gain_disproof`: disproof of evaluating the
  second-term gain `\tilde{G}^2(\bar{ρ}_{m+1}, Φ_k)` at `m + 1` in `eq:PgUcylA` (`CF.tex:48, 53`).

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/CF.tex`, `subsec:UcylA`: `CF.tex:11, 25, 27`, `eq:CFUcylA`, `eq:PgUcylA`,
  `eq:PGUcylAAssymptotic`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_10363

/-- Erratum (`Content/CF.tex:11` vs `eq:Sum_interf_UcylA`): defining `\tilde{G} = G_c² G_v²` and
substituting `\tilde{G}²` gives `(G_c G_v)⁴` rather than `(G_c G_v)²`, disagreeing whenever
`G_c² G_v² ∉ {0, 1}`. -/
theorem erratum_tildeG_square_discrepancy :
    let Gc : ℝ := 1 / 2
    let Gv : ℝ := 1
    let tildeG : ℝ := Gc ^ 2 * Gv ^ 2
    tildeG ^ 2 ≠ Gc ^ 2 * Gv ^ 2 := by
  norm_num

/-- The paper's `eq:CFUcylA` (`CF.tex:44`) with the erroneous prefactor `exp(-2π λ R_max²)`. -/
def psiUcylACellPaperPrefactor {K M : ℕ} (lam α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp (-((2 * Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
      Complex.exp
        (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          pgUcylACell α b h βSq ρ Gcell ω)

theorem psiUcylACellPaperPrefactor_def {K M : ℕ} (lam α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) :
    psiUcylACellPaperPrefactor lam α b h βSq ρ Gcell ω =
      if ω = 0 then 1 else
        Complex.exp (-((2 * Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              pgUcylACell α b h βSq ρ Gcell ω) := by
  rfl

/-- Erratum (`CF.tex:44`, `eq:CFUcylA`): replacing `-π λ R_max²` with `-2π λ R_max²` causes
`Ψ_paper(ω) → exp(-π λ R_max²) < 1` as `ω → 0⁺`, so `Ψ_paper` disagrees with the true
characteristic function `charFun (P.map I)` for positive small frequencies. -/
theorem erratum_cfUcylA_prefactor_disproof {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {lam b h βSq : ℝ} (hlam : 0 < lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq)
    {ρ : Fin (M + 1) → ℝ} (hρ0 : ρ 0 = 0) (hρ : StrictMono ρ)
    {Gcell : Fin K → Fin M → ℝ} (hG_ne : ∀ k m, Gcell k m ≠ 0) :
    let Λ := planarMarkedIntensity lam (Measure.dirac βSq)
    let _ : SigmaFinite Λ := sigmaFinite_planarMarkedIntensity lam (Measure.dirac βSq)
    let P := Λ.poissonLaw
    let I := losInterference id b h (cellGridGain ρ Gcell) (ENNReal.ofReal (ρ (Fin.last M)))
    Tendsto (psiUcylACellPaperPrefactor lam b⁻¹ b h βSq ρ Gcell) (𝓝[>] 0)
        (𝓝 (Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)))) ∧
      Real.exp (-Real.pi * lam * (ρ (Fin.last M)) ^ 2) < 1 ∧
      ∃ ω > 0, psiUcylACellPaperPrefactor lam b⁻¹ b h βSq ρ Gcell ω ≠
        MeasureTheory.charFun (P.map I) ω := by
  let Λ := planarMarkedIntensity lam (Measure.dirac βSq)
  let _ : SigmaFinite Λ := sigmaFinite_planarMarkedIntensity lam (Measure.dirac βSq)
  let P := Λ.poissonLaw
  let I := losInterference id b h (cellGridGain ρ Gcell) (ENNReal.ofReal (ρ (Fin.last M)))
  have hP : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let _ := hP.isProbabilityMeasure
  have hI_meas : Measurable I :=
    measurable_losInterference hP.measurable b h (measurable_cellGridGain ρ Gcell) _
  have h_cf_lim : Tendsto (fun ω : ℝ ↦ MeasureTheory.charFun (P.map I) ω) (𝓝[>] 0) (𝓝 1) := by
    have h0 : MeasureTheory.charFun (P.map I) 0 = 1 := by
      rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply hI_meas MeasurableSet.univ,
        Set.preimage_univ, measure_univ, ENNReal.toReal_one]
      simp
    have hcont : Continuous (MeasureTheory.charFun (P.map I)) := MeasureTheory.continuous_charFun
    simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h_fac : ∀ ω : ℝ, ω ≠ 0 →
      psiUcylACellPaperPrefactor lam b⁻¹ b h βSq ρ Gcell ω =
        Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
          MeasureTheory.charFun (P.map I) ω := by
    intro ω hω
    rw [charFun_losInterference_cellGrid_eq_psiUcylACell hK hlam.le hb hh hβ hρ0 hρ hG_ne hP ω,
      psiUcylACellPaperPrefactor_def, psiUcylACell_def]
    simp_rw [ite_eq_right hω]
    rw [← mul_assoc]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h_paper_lim :
      Tendsto (psiUcylACellPaperPrefactor lam b⁻¹ b h βSq ρ Gcell) (𝓝[>] 0)
        (𝓝 (Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)))) := by
    have ht := h_cf_lim.const_mul
      (Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)))
    rw [mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    exact (h_fac ω hω.ne').symm
  have hR_pos : 0 < ρ (Fin.last M) := by
    rw [← hρ0]
    exact hρ (Fin.mk_lt_mk.mpr hM)
  have h_exp_lt : Real.exp (-Real.pi * lam * (ρ (Fin.last M)) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by
      have hp : 0 < Real.pi * lam * (ρ (Fin.last M)) ^ 2 := by positivity
      linarith)
  have h_ne_lim :
      Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) ≠ 1 := by
    intro heq
    have hnorm := congrArg Complex.re heq
    rw [show -((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ) =
        ((-Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_ofReal_re, Complex.one_re] at hnorm
    linarith [h_exp_lt]
  refine ⟨h_paper_lim, h_exp_lt, ?_⟩
  have h_diff_lim : Tendsto
      (fun ω ↦ psiUcylACellPaperPrefactor lam b⁻¹ b h βSq ρ Gcell ω -
        MeasureTheory.charFun (P.map I) ω)
      (𝓝[>] 0)
      (𝓝 (Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) - 1)) :=
    h_paper_lim.sub h_cf_lim
  have h_diff_ne : Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) - 1 ≠ 0 :=
    sub_ne_zero.mpr h_ne_lim
  obtain ⟨ω, hω_ne, hω_pos⟩ :=
    ((h_diff_lim.eventually (isOpen_ne.mem_nhds h_diff_ne)).and self_mem_nhdsWithin).exists
  exact ⟨ω, hω_pos, sub_ne_zero.mp hω_ne⟩

/-- The paper's `eq:PgUcylA` (`CF.tex:48`) with `|ω|` in place of `ω` inside `P(-α, -j |ω| ξ)`. -/
def pgUcylACellAbsOmega {K M : ℕ} (α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) : ℂ :=
  pgUcylACell α b h βSq ρ Gcell |ω|

theorem pgUcylACellAbsOmega_def {K M : ℕ} (α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) :
    pgUcylACellAbsOmega α b h βSq ρ Gcell ω = pgUcylACell α b h βSq ρ Gcell |ω| := by
  rfl

/-- The paper's `eq:CFUcylA` (`CF.tex:44, 48`) using `pgUcylACellAbsOmega`. -/
def psiUcylACellAbsOmega {K M : ℕ} (lam α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
      Complex.exp
        (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          pgUcylACellAbsOmega α b h βSq ρ Gcell ω)

theorem psiUcylACellAbsOmega_def {K M : ℕ} (lam α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) :
    psiUcylACellAbsOmega lam α b h βSq ρ Gcell ω =
      if ω = 0 then 1 else
        Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              pgUcylACellAbsOmega α b h βSq ρ Gcell ω) := by
  rfl

/-- The paper's `eq:PGUcylAAssymptotic` (`CF.tex:61`) with `|ω|` in place of `ω` inside
`exp(j |ω| ξ)`. -/
def pgUcylAContinuumAbsOmega (α b h βSq Rmax : ℝ) (G : ℂ → ℝ) (ω : ℝ) : ℂ :=
  ((2 * b : ℝ) : ℂ) / ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) *
    ∫ r in (0 : ℝ)..Rmax,
      (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((|ω| : ℝ) : ℂ) *
            ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))

theorem pgUcylAContinuumAbsOmega_def (α b h βSq Rmax : ℝ) (G : ℂ → ℝ) (ω : ℝ) :
    pgUcylAContinuumAbsOmega α b h βSq Rmax G ω =
      ((2 * b : ℝ) : ℂ) / ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) *
        ∫ r in (0 : ℝ)..Rmax,
          (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * ((|ω| : ℝ) : ℂ) *
                ((βSq * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) := by
  rfl

/-- The paper's `eq:CFUcylA` (`CF.tex:44, 61`) using `pgUcylAContinuumAbsOmega`. -/
def psiUcylAContinuumAbsOmega (lam α b h βSq Rmax : ℝ) (G : ℂ → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp (-((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ)) *
      Complex.exp
        (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          pgUcylAContinuumAbsOmega α b h βSq Rmax G ω)

theorem psiUcylAContinuumAbsOmega_def (lam α b h βSq Rmax : ℝ) (G : ℂ → ℝ) (ω : ℝ) :
    psiUcylAContinuumAbsOmega lam α b h βSq Rmax G ω =
      if ω = 0 then 1 else
        Complex.exp (-((Real.pi * lam * Rmax ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              pgUcylAContinuumAbsOmega α b h βSq Rmax G ω) := by
  rfl

private lemma point_integral_bounds :
    (0 < ∫ r in (0 : ℝ)..1, r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) ∧
      (∫ r in (0 : ℝ)..1, r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) ≤ 1 / 4 ∧
      (0 < ∫ r in (0 : ℝ)..1, r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ))) := by
  have hcont_sin : ContinuousOn (fun r : ℝ ↦ r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) (Icc 0 1) := by
    refine ContinuousOn.mul continuousOn_id (Real.continuous_sin.comp_continuousOn ?_)
    exact ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity)
  have hcont_cos : ContinuousOn (fun r : ℝ ↦ r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ))) (Icc 0 1) := by
    refine ContinuousOn.mul continuousOn_id (Real.continuous_cos.comp_continuousOn ?_)
    exact ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity)
  have harg_bounds : ∀ r ∈ Icc (0 : ℝ) 1, (1 / 4 : ℝ) ≤ (r ^ 2 + 1) ^ (-2 : ℝ) ∧
      (r ^ 2 + 1) ^ (-2 : ℝ) ≤ 1 := by
    intro r hr
    have h1 : 1 ≤ r ^ 2 + 1 := by nlinarith [hr.1, hr.2]
    have h2 : r ^ 2 + 1 ≤ 2 := by nlinarith [hr.1, hr.2]
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
    constructor
    · rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith
    · exact inv_le_one_of_one_le₀ (by nlinarith)
  have h_sin_pos : 0 < ∫ r in (0 : ℝ)..1, r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) := by
    refine intervalIntegral.integral_pos zero_lt_one hcont_sin (fun r hr ↦ ?_)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · have hb := harg_bounds r (Ioc_subset_Icc_self hr)
      have hsin : 0 ≤ Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (hb.2.trans (by linarith [Real.two_le_pi]))
      exact mul_nonneg hr.1.le hsin
    · have hb := harg_bounds (1 / 2) ⟨by norm_num, by norm_num⟩
      have hsin : 0 < Real.sin (((1 / 2 : ℝ) ^ 2 + 1) ^ (-2 : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (hb.2.trans_lt (by linarith [Real.two_le_pi]))
      exact mul_pos (by norm_num) hsin
  have h_cos_pos : 0 < ∫ r in (0 : ℝ)..1, r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) := by
    refine intervalIntegral.integral_pos zero_lt_one hcont_cos (fun r hr ↦ ?_)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · have hb := harg_bounds r (Ioc_subset_Icc_self hr)
      have hcos : 0 ≤ Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) :=
        Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos], hb.2.trans (by linarith [Real.pi_gt_three])⟩
      exact mul_nonneg hr.1.le hcos
    · have hb := harg_bounds (1 / 2) ⟨by norm_num, by norm_num⟩
      have hcos : 0 < Real.cos (((1 / 2 : ℝ) ^ 2 + 1) ^ (-2 : ℝ)) :=
        Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos], hb.2.trans_lt (by linarith [Real.pi_gt_three])⟩
      exact mul_pos (by norm_num) hcos
  have h_sin_le : (∫ r in (0 : ℝ)..1, r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) ≤ 1 / 4 := by
    have hcont_ub : ContinuousOn (fun r : ℝ ↦ r * (r ^ 2 + 1) ^ (-2 : ℝ)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.mul continuousOn_id ?_
      exact ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity)
    have h_le : (∫ r in (0 : ℝ)..1, r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) ≤
        ∫ r in (0 : ℝ)..1, r * (r ^ 2 + 1) ^ (-2 : ℝ) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcont_sin.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
        hcont_ub.intervalIntegrable fun r hr ↦ ?_
      have hb := harg_bounds r hr
      exact mul_le_mul_of_nonneg_left (Real.sin_le (by linarith)) hr.1
    have h_ub_val : (∫ r in (0 : ℝ)..1, r * (r ^ 2 + 1) ^ (-2 : ℝ)) = 1 / 4 := by
      have h_deriv : ∀ r ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ -1 / 2 * (x ^ 2 + 1) ^ (-1 : ℝ))
            (r * (r ^ 2 + 1) ^ (-2 : ℝ)) r := by
        intro r _
        have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r).add_const (1 : ℝ)
        have hpow := (HasDerivAt.rpow_const hinner (p := (-1 : ℝ))
          (Or.inl (by positivity))).const_mul (-1 / 2 : ℝ)
        refine hpow.congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hcont_ub.intervalIntegrable]
      norm_num
    linarith
  exact ⟨h_sin_pos, h_sin_le, h_cos_pos⟩

private lemma point_unit_polar_integral :
    (∫ r in (0 : ℝ)..1, (r : ℂ) * ∫ _ in (-Real.pi)..Real.pi,
      (Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) - 1)) =
      -((Real.pi : ℝ) : ℂ) +
        ((2 * Real.pi : ℝ) : ℂ) *
          (((∫ r in (0 : ℝ)..1, r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ) +
            Complex.I * ((∫ r in (0 : ℝ)..1, r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ)) := by
  have hcont_cos :
      ContinuousOn (fun r : ℝ ↦ r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul continuousOn_id (Real.continuous_cos.comp_continuousOn ?_)
    exact ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity)
  have hcont_sin :
      ContinuousOn (fun r : ℝ ↦ r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul continuousOn_id (Real.continuous_sin.comp_continuousOn ?_)
    exact ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity)
  have h_const_φ : ∀ r : ℝ,
      (∫ _ in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) - 1)) =
        ((2 * Real.pi : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) - 1) := by
    intro r
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  simp_rw [h_const_φ]
  have h_rw : (fun r : ℝ ↦
      (r : ℂ) * (((2 * Real.pi : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) - 1))) =
      fun r : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) *
        ((r : ℂ) * Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) - (r : ℂ)) := by
    ext r; ring
  have hint_e : IntervalIntegrable
      (fun r : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul Complex.continuous_ofReal.continuousOn (ContinuousOn.cexp ?_)
    refine continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp ?_
      (Set.mapsTo_univ _ _))
    exact ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity)
  have hint_id : IntervalIntegrable (fun r : ℝ ↦ (r : ℂ)) volume 0 1 :=
    Complex.continuous_ofReal.intervalIntegrable 0 1
  rw [h_rw, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_e hint_id]
  have h_id_val : (∫ r in (0 : ℝ)..1, (r : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, integral_id]
    norm_num
  have h_exp_split :
      (∫ r in (0 : ℝ)..1,
          (r : ℂ) * Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ))) =
        ((∫ r in (0 : ℝ)..1, r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ) +
          Complex.I * ((∫ r in (0 : ℝ)..1, r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ) := by
    have h_eq :
        (fun r : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ))) =
        fun r : ℝ ↦ ((r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ) +
          Complex.I * ((r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ) := by
      ext r
      rw [mul_comm Complex.I _, Complex.exp_mul_I]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]
      ring
    have hint_cos : IntervalIntegrable
        (fun r : ℝ ↦ ((r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ)) volume 0 1 :=
      (Complex.continuous_ofReal.continuousOn.comp hcont_cos
        (Set.mapsTo_univ _ _)).intervalIntegrable
    have hint_sin : IntervalIntegrable
        (fun r : ℝ ↦ ((r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ)) volume 0 1 :=
      (Complex.continuous_ofReal.continuousOn.comp hcont_sin
        (Set.mapsTo_univ _ _)).intervalIntegrable
    rw [h_eq, intervalIntegral.integral_add hint_cos (hint_sin.const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  rw [h_id_val, h_exp_split]
  push_cast
  ring

private lemma cell_unit_exponent_eq :
    let ρ : Fin 2 → ℝ := ![0, 1];
    let Gcell : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1;
    -((Real.pi / cAlpha (1 / 2) * |1| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign (1 : ℝ) : ℂ) * (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
        pgUcylACell (1 / 2) 2 1 1 ρ Gcell 1 =
      ((2 * Real.pi : ℝ) : ℂ) *
        (((∫ r in (0 : ℝ)..1, r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ) +
          Complex.I * ((∫ r in (0 : ℝ)..1, r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ)) := by
  let ρ : Fin 2 → ℝ := ![0, 1]
  let Gcell : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hρ0 : ρ 0 = 0 := rfl
  have hρ_mono : StrictMono ρ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [ρ]
  have hG_ne : ∀ k m : Fin 1, Gcell k m ≠ 0 := fun _ _ ↦ one_ne_zero
  have h_cell := cellGrid_polar_exponent_eq (K := 1) (M := 1) one_pos (lam := 1)
    (hb := (by norm_num : (1 : ℝ) < 2)) one_ne_zero one_pos hρ0 hρ_mono hG_ne (ω := 1) one_ne_zero
  have h_gain_eq : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ φ : ℝ,
      cellGridGain ρ Gcell (circleMap 0 r φ) = 1 := by
    intro r hr φ
    have hφ_mem : Complex.arg (circleMap 0 r φ) ∈ Ioc (-Real.pi) Real.pi :=
      Complex.arg_mem_Ioc _
    have hnorm : ‖circleMap 0 r φ‖ = r := by simp [norm_circleMap_zero, abs_of_pos hr.1]
    rw [cellGridGain_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    refine (ite_eq_left ⟨?_, ?_⟩).trans rfl
    · simpa [sectorLower_zero, sectorLower_self one_pos] using hφ_mem
    · simpa [hnorm, ρ] using hr
  have h_lhs_eq :
      ((1 : ℝ) : ℂ) * (∫ r in (0 : ℝ)..(ρ (Fin.last 1)),
          (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
            (Complex.exp (Complex.I * ((1 : ℝ) : ℂ) *
              ((1 * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 / (r ^ 2 + 1 ^ 2) ^ (2 : ℝ) :
                ℝ) : ℂ)) - 1)) =
        ∫ r in (0 : ℝ)..1, (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) - 1) := by
    have hlast : ρ (Fin.last 1) = 1 := rfl
    rw [hlast, Complex.ofReal_one, one_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hr
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    simp only [h_gain_eq r hr φ, one_pow, mul_one]
    congr 3
    rw [Real.rpow_neg (by positivity), one_div]
  rw [h_lhs_eq, point_unit_polar_integral] at h_cell
  have h_b2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  have h_last : ρ (Fin.last 1) = 1 := rfl
  simp only [h_b2, h_last, one_pow, mul_one] at h_cell
  linear_combination -h_cell

/-- Erratum (`CF.tex:48`, `eq:PgUcylA`): replacing `ω` with `|ω|` inside `P(-α, -j |ω| ξ)`
violates modulus symmetry `|Ψ(-ω)| = |Ψ(ω)|` at `ω = -1` (hence cannot be a characteristic
function). -/
theorem erratum_pgUcylA_abs_omega_not_hermitian :
    let ρ : Fin 2 → ℝ := ![0, 1]
    let Gcell : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    ‖psiUcylACellAbsOmega 1 (1 / 2) 2 1 1 ρ Gcell (-1)‖ <
        ‖psiUcylACellAbsOmega 1 (1 / 2) 2 1 1 ρ Gcell 1‖ ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ ω, MeasureTheory.charFun μ ω = psiUcylACellAbsOmega 1 (1 / 2) 2 1 1 ρ Gcell ω := by
  let ρ : Fin 2 → ℝ := ![0, 1]
  let Gcell : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  set C := ∫ r in (0 : ℝ)..1, r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ))
  set S := ∫ r in (0 : ℝ)..1, r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))
  obtain ⟨hS_pos, _, hC_pos⟩ := point_integral_bounds
  have hexp := cell_unit_exponent_eq
  have htan : Real.tan (Real.pi * (1 / 2 : ℝ) / 2) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  set E1 : ℂ := -((Real.pi / cAlpha (1 / 2) * 1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign (1 : ℝ) : ℂ) * (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
      pgUcylACell (1 / 2) 2 1 1 ρ Gcell 1
  have hE1_eq : E1 = ((2 * Real.pi : ℝ) : ℂ) * ((C : ℂ) + Complex.I * (S : ℂ)) := by
    simpa only [E1, abs_one] using hexp
  have hψ1 : ‖psiUcylACellAbsOmega 1 (1 / 2) 2 1 1 ρ Gcell 1‖ =
      Real.exp (-Real.pi + 2 * Real.pi * C) := by
    have hlast : ρ (Fin.last 1) = 1 := rfl
    rw [psiUcylACellAbsOmega, ite_eq_right one_ne_zero,
      pgUcylACellAbsOmega, abs_one, hlast, ← Complex.exp_add]
    have hexp_eq : -((Real.pi * 1 * 1 ^ 2 : ℝ) : ℂ) +
        -((Real.pi * 1 / cAlpha (1 / 2) * 1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign (1 : ℝ) : ℂ) * (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
          pgUcylACell (1 / 2) 2 1 1 ρ Gcell 1 =
        ((-Real.pi + 2 * Real.pi * C : ℝ) : ℂ) + ((2 * Real.pi * S : ℝ) : ℂ) * Complex.I := by
      have hid : -((Real.pi * 1 / cAlpha (1 / 2) * 1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign (1 : ℝ) : ℂ) * (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
          pgUcylACell (1 / 2) 2 1 1 ρ Gcell 1 = E1 := by
        dsimp only [E1]; simp only [mul_one]
      rw [hid, hE1_eq]
      push_cast
      ring
    rw [hexp_eq, Complex.norm_exp]
    simp
  have hψm1 : ‖psiUcylACellAbsOmega 1 (1 / 2) 2 1 1 ρ Gcell (-1)‖ =
      Real.exp (-Real.pi - 2 * Real.pi * S) := by
    have hlast : ρ (Fin.last 1) = 1 := rfl
    rw [psiUcylACellAbsOmega, ite_eq_right (by norm_num),
      pgUcylACellAbsOmega, abs_neg, abs_one, hlast, ← Complex.exp_add]
    have h_mul_I :
        -((Real.pi * 1 / cAlpha (1 / 2) * (1 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign (-1 : ℝ) : ℂ) *
              (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
            pgUcylACell (1 / 2) 2 1 1 ρ Gcell 1 =
          Complex.I * E1 := by
      have h_id_I :
          (1 - Complex.I * (Real.sign (-1 : ℝ) : ℂ) *
            (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) =
          Complex.I * (1 - Complex.I * (Real.sign (1 : ℝ) : ℂ) *
            (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) := by
        rw [htan]
        simp only [Real.sign_neg, Real.sign_one, Complex.ofReal_neg, Complex.ofReal_one]
        calc
          1 - Complex.I * (-1) * 1 = 1 + Complex.I := by ring
          _ = Complex.I * (1 - Complex.I) := by
            rw [mul_sub, mul_one, Complex.I_mul_I]; ring
          _ = Complex.I * (1 - Complex.I * 1 * 1) := by ring
      rw [h_id_I]
      dsimp only [E1]
      simp only [mul_one]
      ring
    have hexp_eq : -((Real.pi * 1 * 1 ^ 2 : ℝ) : ℂ) +
        -((Real.pi * 1 / cAlpha (1 / 2) * |(-1 : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign (-1 : ℝ) : ℂ) *
            (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
          pgUcylACell (1 / 2) 2 1 1 ρ Gcell 1 =
        ((-Real.pi - 2 * Real.pi * S : ℝ) : ℂ) + ((2 * Real.pi * C : ℝ) : ℂ) * Complex.I := by
      rw [abs_neg, abs_one, h_mul_I, hE1_eq]
      push_cast
      simp only [mul_one, one_pow]
      calc
        -(Real.pi : ℂ) + Complex.I * (2 * Real.pi * ((C : ℂ) + Complex.I * (S : ℂ)))
            = -(Real.pi : ℂ) + 2 * Real.pi * Complex.I * C +
                2 * Real.pi * (Complex.I * Complex.I) * S := by ring
        _ = (-(Real.pi : ℂ) - 2 * Real.pi * S) + 2 * Real.pi * C * Complex.I := by
            rw [Complex.I_mul_I]; ring
    rw [abs_neg, abs_one] at hexp_eq
    rw [hexp_eq, Complex.norm_exp]
    simp
  have hlt : ‖psiUcylACellAbsOmega 1 (1 / 2) 2 1 1 ρ Gcell (-1)‖ <
      ‖psiUcylACellAbsOmega 1 (1 / 2) 2 1 1 ρ Gcell 1‖ := by
    rw [hψm1, hψ1, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]
  refine ⟨hlt, ?_⟩
  rintro ⟨μ, _, hμ⟩
  have hsym := MeasureTheory.charFun_neg (μ := μ) 1
  rw [hμ (-1), hμ 1] at hsym
  have hnorm : ‖psiUcylACellAbsOmega 1 (1 / 2) 2 1 1 ρ Gcell (-1)‖ =
      ‖psiUcylACellAbsOmega 1 (1 / 2) 2 1 1 ρ Gcell 1‖ := by
    rw [hsym, Complex.norm_conj]
  exact hlt.ne hnorm

/-- Erratum (`CF.tex:61`, `eq:PGUcylAAssymptotic`): replacing `ω` with `|ω|` inside `exp(j |ω| ξ)`
makes `Ψ(-1) = Ψ(1)` with nonzero imaginary part, violating Hermitian symmetry `Ψ(-ω) = conj(Ψ(ω))`
so `psiUcylAContinuumAbsOmega` cannot be a probability characteristic function. -/
theorem erratum_cfUcylA_abs_omega_not_charFun :
    let G : ℂ → ℝ := fun _ ↦ 1
    psiUcylAContinuumAbsOmega 1 (1 / 2) 2 1 1 1 G (-1) =
        psiUcylAContinuumAbsOmega 1 (1 / 2) 2 1 1 1 G 1 ∧
      0 < (psiUcylAContinuumAbsOmega 1 (1 / 2) 2 1 1 1 G 1).im ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ ω, MeasureTheory.charFun μ ω = psiUcylAContinuumAbsOmega 1 (1 / 2) 2 1 1 1 G ω := by
  let G : ℂ → ℝ := fun _ ↦ 1
  set C := ∫ r in (0 : ℝ)..1, r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ))
  set S := ∫ r in (0 : ℝ)..1, r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))
  obtain ⟨hS_pos, hS_le, _⟩ := point_integral_bounds
  have h_eval : ∀ ω : ℝ, ω ≠ 0 → |ω| = 1 →
      psiUcylAContinuumAbsOmega 1 (1 / 2) 2 1 1 1 G ω =
        Complex.exp (((-Real.pi + 2 * Real.pi * C : ℝ) : ℂ) +
          ((2 * Real.pi * S : ℝ) : ℂ) * Complex.I) := by
    intro ω hω habs
    rw [psiUcylAContinuumAbsOmega, ite_eq_right hω,
      pgUcylAContinuumAbsOmega, ← Complex.exp_add]
    congr 1
    have h_ang_const : ∀ r : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((|ω| : ℝ) : ℂ) *
            ((1 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 1 ^ 2) ^ (2 : ℝ) : ℝ) : ℂ))) =
          ((2 * Real.pi : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) := by
      intro r
      have h_in : (fun φ : ℝ ↦
          Complex.exp (Complex.I * ((|ω| : ℝ) : ℂ) *
            ((1 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + 1 ^ 2) ^ (2 : ℝ) : ℝ) : ℂ))) =
          fun _ ↦ Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) := by
        ext φ
        dsimp only [G]
        simp only [habs, one_pow, mul_one]
        rw [Real.rpow_neg (by positivity), one_div]
        congr 2
        norm_num
      rw [h_in, intervalIntegral.integral_const, Complex.real_smul]
      push_cast
      ring
    simp_rw [h_ang_const]
    have h_move :
        (∫ r in (0 : ℝ)..1,
            (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              (((2 * Real.pi : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)))) =
          ∫ r in (0 : ℝ)..1,
            (r : ℂ) * Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp [hpi]
    have hcont_cos :
        ContinuousOn (fun r : ℝ ↦ r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ))) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.mul continuousOn_id (Real.continuous_cos.comp_continuousOn ?_)
      exact ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity)
    have hcont_sin :
        ContinuousOn (fun r : ℝ ↦ r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ))) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.mul continuousOn_id (Real.continuous_sin.comp_continuousOn ?_)
      exact ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity)
    have h_exp_split :
        (∫ r in (0 : ℝ)..1,
            (r : ℂ) * Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ))) =
          (C : ℂ) + Complex.I * (S : ℂ) := by
      have h_eq :
          (fun r : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (((r ^ 2 + 1) ^ (-2 : ℝ) : ℝ) : ℂ))) =
          fun r : ℝ ↦ ((r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ) +
            Complex.I * ((r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ) := by
        ext r
        rw [mul_comm Complex.I _, Complex.exp_mul_I]
        simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]
        ring
      have hint_cos : IntervalIntegrable
          (fun r : ℝ ↦ ((r * Real.cos ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ)) volume 0 1 :=
        (Complex.continuous_ofReal.continuousOn.comp hcont_cos
          (Set.mapsTo_univ _ _)).intervalIntegrable
      have hint_sin : IntervalIntegrable
          (fun r : ℝ ↦ ((r * Real.sin ((r ^ 2 + 1) ^ (-2 : ℝ)) : ℝ) : ℂ)) volume 0 1 :=
        (Complex.continuous_ofReal.continuousOn.comp hcont_sin
          (Set.mapsTo_univ _ _)).intervalIntegrable
      rw [h_eq, intervalIntegral.integral_add hint_cos (hint_sin.const_mul Complex.I),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal]
    rw [h_move, h_exp_split]
    have h_factor := continuum_prefactor_simplify (lam := 1) (hb := (by norm_num : (1 : ℝ) < 2)) hω
    rw [← mul_assoc]
    have h_f' :
        -((Real.pi * 1 / cAlpha (1 / 2) * |ω| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
            (((2 * 2 : ℝ) : ℂ) /
              ((-Complex.I * (ω : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) * Complex.Gamma (-((1 / 2 : ℝ) : ℂ)))) =
          ((2 * Real.pi : ℝ) : ℂ) := by
      simpa [one_div] using h_factor
    rw [h_f']
    push_cast
    ring
  have h1 : psiUcylAContinuumAbsOmega 1 (1 / 2) 2 1 1 1 G 1 =
      Complex.exp (((-Real.pi + 2 * Real.pi * C : ℝ) : ℂ) +
        ((2 * Real.pi * S : ℝ) : ℂ) * Complex.I) :=
    h_eval 1 one_ne_zero abs_one
  have hm1 : psiUcylAContinuumAbsOmega 1 (1 / 2) 2 1 1 1 G (-1) =
      Complex.exp (((-Real.pi + 2 * Real.pi * C : ℝ) : ℂ) +
        ((2 * Real.pi * S : ℝ) : ℂ) * Complex.I) :=
    h_eval (-1) (by norm_num) (by norm_num)
  have him : 0 < (psiUcylAContinuumAbsOmega 1 (1 / 2) 2 1 1 1 G 1).im := by
    rw [h1, Complex.exp_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have hsin_pos : 0 < Real.sin (2 * Real.pi * S) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    exact mul_pos (Real.exp_pos _) hsin_pos
  refine ⟨hm1.trans h1.symm, him, ?_⟩
  rintro ⟨μ, _, hμ⟩
  have hsym := MeasureTheory.charFun_neg (μ := μ) 1
  rw [hμ (-1), hμ 1, hm1.trans h1.symm] at hsym
  have him_eq := congrArg Complex.im hsym
  simp only [Complex.conj_im] at him_eq
  linarith

/-- Erratum (`Content/CF.tex:27` vs `CF.tex:30`): defining `t = ω / (r² + h²)^b` without `|ω|`
yields `t < 0` for negative frequencies `ω < 0`, contradicting the positive integration domain
`(0, |ω| / h^(2b))` used immediately below in `CF.tex:30`. -/
theorem erratum_cf27_negative_omega_substitution {r h b ω : ℝ} (_hh : h ≠ 0) (hω : ω < 0) :
    ω / (r ^ 2 + h ^ 2) ^ b < 0 ∧ 0 < |ω| / (r ^ 2 + h ^ 2) ^ b := by
  have hden : 0 < (r ^ 2 + h ^ 2) ^ b := Real.rpow_pos_of_pos (by positivity) b
  exact ⟨div_neg_of_neg_of_pos hω hden, div_pos (abs_pos.mpr hω.ne) hden⟩

/-- Small-frequency limit `ω → 0⁺` of the real part of the scaled regularized incomplete gamma
term appearing in `eq:PgUcylA` (`CF.tex:48`) and `eq:CFpoint_antenna_h>0` (`CF.tex:156`),
derived from continuity of the point-antenna characteristic function at `ω = 0`. -/
theorem tendsto_re_scaled_regularizedLowerGamma_zero_right {b h βSq g : ℝ} (hb : 1 < b)
    (hh : h ≠ 0) (hβ : 0 < βSq) (hg : g ≠ 0) (r : ℝ) :
    Tendsto (fun ω : ℝ ↦
      (-((Real.pi / cAlpha b⁻¹ * |ω| ^ b⁻¹ * βSq ^ b⁻¹ * |g| ^ (2 * b⁻¹) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
        regularizedLowerGamma (-(b⁻¹ : ℂ))
          (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((h ^ 2 + r ^ 2) ^ b : ℝ) : ℂ))).re)
      (𝓝[>] 0) (𝓝 (-Real.pi * (h ^ 2 + r ^ 2))) := by
  let h' : ℝ := Real.sqrt (h ^ 2 + r ^ 2)
  let β' : ℝ := βSq * g ^ 2
  have hh'_pos : 0 < h' := Real.sqrt_pos.mpr (by positivity)
  have hh' : h' ≠ 0 := hh'_pos.ne'
  have hh'2 : h' ^ 2 = h ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hβ' : 0 < β' := mul_pos hβ (sq_pos_of_ne_zero hg)
  let Λ := planarMarkedIntensity (1 : ℝ) (Measure.dirac β')
  let _ : SigmaFinite Λ := sigmaFinite_planarMarkedIntensity 1 (Measure.dirac β')
  let P := Λ.poissonLaw
  let I := losInterference id b h' (fun _ ↦ 1) ⊤
  have hP : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let _ := hP.isProbabilityMeasure
  have hI_meas : Measurable I := measurable_losInterference hP.measurable b h' measurable_const ⊤
  have h0 : MeasureTheory.charFun (P.map I) 0 = 1 := by
    rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply hI_meas MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.toReal_one, Complex.ofReal_one]
  have hnorm_lim : Tendsto (fun ω : ℝ ↦ ‖MeasureTheory.charFun (P.map I) ω‖) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun ω : ℝ ↦ ‖MeasureTheory.charFun (P.map I) ω‖) :=
      continuous_norm.comp MeasureTheory.continuous_charFun
    have ht :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [h0] using ht
  have hlog_lim :
      Tendsto (fun ω : ℝ ↦ Real.log ‖MeasureTheory.charFun (P.map I) ω‖) (𝓝[>] 0) (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm_lim
    simpa [Function.comp_def, Real.log_one] using hlog
  let Z : ℝ → ℂ := fun ω ↦
    -((Real.pi / cAlpha b⁻¹ * |ω| ^ b⁻¹ * βSq ^ b⁻¹ * |g| ^ (2 * b⁻¹) : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
      regularizedLowerGamma (-(b⁻¹ : ℂ))
        (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
          (((h ^ 2 + r ^ 2) ^ b : ℝ) : ℂ))
  have hlog_eq : ∀ ω : ℝ, ω ∈ Ioi (0 : ℝ) →
      Real.log ‖MeasureTheory.charFun (P.map I) ω‖ = (Z ω).re + Real.pi * (h ^ 2 + r ^ 2) := by
    intro ω (hω : 0 < ω)
    rw [charFun_losInterference_point_eq_psiPointAntenna zero_le_one hb hh' hβ' hP ω,
      psiPointAntenna_def, ite_eq_right hω.ne']
    have hβ_pow : β' ^ b⁻¹ = βSq ^ b⁻¹ * |g| ^ (2 * b⁻¹) := by
      dsimp only [β']
      rw [Real.mul_rpow hβ.le (sq_nonneg g), ← sq_abs g, ← Real.rpow_natCast |g| 2,
        ← Real.rpow_mul (abs_nonneg g), Nat.cast_ofNat]
    have hexp_eq :
        -((Real.pi * 1 / cAlpha b⁻¹ * |ω| ^ b⁻¹ * β' ^ b⁻¹ : ℝ) : ℂ) *
            regularizedLowerGamma (-(b⁻¹ : ℂ))
              (-Complex.I * (ω : ℂ) * (β' : ℂ) / (((h' ^ 2) ^ b : ℝ) : ℂ)) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) +
            ((Real.pi * 1 * h' ^ 2 : ℝ) : ℂ) =
          Z ω + ((Real.pi * (h ^ 2 + r ^ 2) : ℝ) : ℂ) := by
      have harg :
          -Complex.I * (ω : ℂ) * (β' : ℂ) / (((h' ^ 2) ^ b : ℝ) : ℂ) =
            -Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + r ^ 2) ^ b : ℝ) : ℂ) := by
        dsimp only [β']
        rw [hh'2]
        push_cast
        ring
      dsimp only [Z, β']
      rw [harg, hβ_pow, hh'2]
      push_cast
      ring
    simp only [Complex.ofReal_inv]
    rw [hexp_eq, Complex.norm_exp, Real.log_exp, Complex.add_re, Complex.ofReal_re]
  have hz_add : Tendsto (fun ω : ℝ ↦ (Z ω).re + Real.pi * (h ^ 2 + r ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    hlog_lim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ω hω
      exact hlog_eq ω hω)
  have hz_sub := hz_add.sub_const (Real.pi * (h ^ 2 + r ^ 2))
  simpa [Z, zero_sub, neg_mul] using hz_sub

/-- The paper's `eq:PgUcylA` (`CF.tex:48`) evaluating the radial denominators at `ρbar m` and
`ρbar (m + 1)` instead of ring boundaries `ρ m` and `ρ (m + 1)` (with signed `ω` to isolate the
bisector discrepancy). -/
def pgUcylACellPaperBisector {K M : ℕ} (α b h βSq : ℝ) (ρbar : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) : ℂ :=
  ((βSq ^ α / K : ℝ) : ℂ) *
    ∑ k : Fin K, ∑ m : Fin M,
      ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) *
        (regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρbar m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
          regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρbar m.succ ^ 2) ^ b : ℝ) : ℂ)))

theorem pgUcylACellPaperBisector_def {K M : ℕ} (α b h βSq : ℝ) (ρbar : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) :
    pgUcylACellPaperBisector α b h βSq ρbar Gcell ω =
      ((βSq ^ α / K : ℝ) : ℂ) *
        ∑ k : Fin K, ∑ m : Fin M,
          ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) *
            (regularizedLowerGamma (-α)
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρbar m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
              regularizedLowerGamma (-α)
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρbar m.succ ^ 2) ^ b : ℝ) : ℂ))) := by
  rfl

/-- The paper's `eq:CFUcylA` (`CF.tex:44, 48`) using `pgUcylACellPaperBisector`. -/
def psiUcylACellPaperBisector {K M : ℕ} (lam α b h βSq : ℝ) (ρ ρbar : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
      Complex.exp
        (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          pgUcylACellPaperBisector α b h βSq ρbar Gcell ω)

theorem psiUcylACellPaperBisector_def {K M : ℕ} (lam α b h βSq : ℝ) (ρ ρbar : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) :
    psiUcylACellPaperBisector lam α b h βSq ρ ρbar Gcell ω =
      if ω = 0 then 1 else
        Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              pgUcylACellPaperBisector α b h βSq ρbar Gcell ω) := by
  rfl

/-- Erratum (`CF.tex:48`, `eq:PgUcylA`): evaluating `P(-α, ...)` at cell bisectors `ρbar`
instead of ring endpoints `ρ` breaks cancellation with `exp(-π λ R_max²)`. For `K = 1, M = 2`,
`ρ = ![0, 1, 2]`, `ρbar = ![1/2, 3/2, 5/2]`, `G ≡ 1`, `b = 2`, `h = 1`, `λ = 1`, `β² = 1`,
`‖psiUcylACellPaperBisector ... ω‖ → exp(2π) > 1` as `ω → 0⁺`, so it exceeds `1` and cannot be
any probability characteristic function (in particular `≠ charFun (P.map I)`). -/
theorem erratum_pgUcylA_bisector_disproof :
    let ρ : Fin 3 → ℝ := ![0, 1, 2]
    let ρbar : Fin 3 → ℝ := ![1 / 2, 3 / 2, 5 / 2]
    let Gcell : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let Λ := planarMarkedIntensity (1 : ℝ) (Measure.dirac (1 : ℝ))
    let _ : SigmaFinite Λ := sigmaFinite_planarMarkedIntensity 1 (Measure.dirac (1 : ℝ))
    let P := Λ.poissonLaw
    let I := losInterference id 2 1 (cellGridGain ρ Gcell) (ENNReal.ofReal (ρ (Fin.last 2)))
    Tendsto (fun ω ↦ ‖psiUcylACellPaperBisector 1 (1 / 2) 2 1 1 ρ ρbar Gcell ω‖)
        (𝓝[>] 0) (𝓝 (Real.exp (2 * Real.pi))) ∧
      1 < Real.exp (2 * Real.pi) ∧
      (∃ ω > 0, 1 < ‖psiUcylACellPaperBisector 1 (1 / 2) 2 1 1 ρ ρbar Gcell ω‖) ∧
      (∃ ω > 0, psiUcylACellPaperBisector 1 (1 / 2) 2 1 1 ρ ρbar Gcell ω ≠
        MeasureTheory.charFun (P.map I) ω) ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ ω, MeasureTheory.charFun μ ω =
          psiUcylACellPaperBisector 1 (1 / 2) 2 1 1 ρ ρbar Gcell ω := by
  intro ρ ρbar Gcell Λ _ P I
  let Z : ℝ → ℝ → ℂ := fun r ω ↦
    -((Real.pi / cAlpha (2 : ℝ)⁻¹ * |ω| ^ (2 : ℝ)⁻¹ * (1 : ℝ) ^ (2 : ℝ)⁻¹ *
        |(1 : ℝ)| ^ (2 * (2 : ℝ)⁻¹) : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * (2 : ℝ)⁻¹ / 2) : ℂ)) *
      regularizedLowerGamma (-((2 : ℝ)⁻¹ : ℂ))
        (-Complex.I * (ω : ℂ) * (1 : ℂ) * (((1 : ℝ) ^ 2 : ℝ) : ℂ) /
          ((((1 : ℝ) ^ 2 + r ^ 2) ^ (2 : ℝ) : ℝ) : ℂ))
  have hZ : ∀ r : ℝ, Tendsto (fun ω ↦ (Z r ω).re) (𝓝[>] 0) (𝓝 (-Real.pi * (1 ^ 2 + r ^ 2))) :=
    fun r ↦ tendsto_re_scaled_regularizedLowerGamma_zero_right (b := 2) (h := 1) (βSq := 1)
      (g := 1) (by norm_num) one_ne_zero one_pos one_ne_zero r
  have h_norm : ∀ ω : ℝ, 0 < ω →
      ‖psiUcylACellPaperBisector 1 (1 / 2) 2 1 1 ρ ρbar Gcell ω‖ =
        Real.exp (-4 * Real.pi +
          (((Z (1 / 2) ω).re - (Z (3 / 2) ω).re) + ((Z (3 / 2) ω).re - (Z (5 / 2) ω).re))) := by
    intro ω hω
    rw [psiUcylACellPaperBisector_def, ite_eq_right hω.ne', ← Complex.exp_add, Complex.norm_exp]
    congr 1
    have h_exp_eq :
        -((Real.pi * 1 * (ρ (Fin.last 2)) ^ 2 : ℝ) : ℂ) +
            -((Real.pi * 1 / cAlpha (1 / 2) * |ω| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) *
                (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
              pgUcylACellPaperBisector (1 / 2) 2 1 1 ρbar Gcell ω =
          -((4 * Real.pi : ℝ) : ℂ) +
            ((Z (1 / 2) ω - Z (3 / 2) ω) + (Z (3 / 2) ω - Z (5 / 2) ω)) := by
      rw [pgUcylACellPaperBisector_def]
      have hlast : ρ (Fin.last 2) = 2 := rfl
      have hr0 : ρbar 0 = 1 / 2 := rfl
      have hr1 : ρbar 1 = 3 / 2 := rfl
      have hr2 : ρbar 2 = 5 / 2 := rfl
      have hb2 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      have hc0 : (0 : Fin 2).castSucc = 0 := rfl
      have hs0 : (0 : Fin 2).succ = 1 := rfl
      have hc1 : (1 : Fin 2).castSucc = 1 := rfl
      have hs1 : (1 : Fin 2).succ = 2 := rfl
      rw [hlast, Fin.sum_univ_one, Fin.sum_univ_two]
      dsimp only [Z, Gcell]
      simp only [hc0, hs0, hc1, hs1, hr0, hr1, hr2, Nat.cast_one, div_one, abs_one,
        Real.one_rpow, one_pow, mul_one, one_mul, Complex.ofReal_one, hb2, Complex.ofReal_inv]
      push_cast
      ring
    rw [h_exp_eq]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.sub_re]
    ring
  have h_re_lim : Tendsto (fun ω : ℝ ↦ -4 * Real.pi +
      (((Z (1 / 2) ω).re - (Z (3 / 2) ω).re) + ((Z (3 / 2) ω).re - (Z (5 / 2) ω).re)))
      (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
    have ht := (tendsto_const_nhds (x := -4 * Real.pi)).add
      (((hZ (1 / 2)).sub (hZ (3 / 2))).add ((hZ (3 / 2)).sub (hZ (5 / 2))))
    convert ht using 2
    ring
  have h_lim : Tendsto (fun ω ↦ ‖psiUcylACellPaperBisector 1 (1 / 2) 2 1 1 ρ ρbar Gcell ω‖)
      (𝓝[>] 0) (𝓝 (Real.exp (2 * Real.pi))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp h_re_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    exact (h_norm ω hω).symm
  have h1lt : 1 < Real.exp (2 * Real.pi) := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨ω, hω_gt1, hω_pos⟩ :=
    ((h_lim.eventually (Ioi_mem_nhds h1lt)).and self_mem_nhdsWithin).exists
  have hP : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let _ := hP.isProbabilityMeasure
  have h_ne_char : psiUcylACellPaperBisector 1 (1 / 2) 2 1 1 ρ ρbar Gcell ω ≠
      MeasureTheory.charFun (P.map I) ω := by
    intro heq
    have hle := MeasureTheory.norm_charFun_le_one (μ := P.map I) ω
    rw [← heq] at hle
    exact not_lt_of_ge hle hω_gt1
  have h_no_prob : ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ t, MeasureTheory.charFun μ t =
        psiUcylACellPaperBisector 1 (1 / 2) 2 1 1 ρ ρbar Gcell t := by
    rintro ⟨μ, _, hμ⟩
    have hle := MeasureTheory.norm_charFun_le_one (μ := μ) ω
    rw [hμ ω] at hle
    exact not_lt_of_ge hle hω_gt1
  exact ⟨h_lim, h1lt, ⟨ω, hω_pos, hω_gt1⟩, ⟨ω, hω_pos, h_ne_char⟩, h_no_prob⟩

/-- The paper's `eq:PgUcylA` (`CF.tex:48, 53`) evaluating the second-term gain inside
`P(-α, -j ω ξ)` at `m.succ` (`Gbar k m.succ`) rather than keeping cell `(k, m)`'s constant gain
`Gbar k m.castSucc` (with ring boundaries `ρ` and signed `ω` to isolate the shifted-gain error).
-/
def pgUcylACellPaperShiftedGain {K M : ℕ} (α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gbar : Fin K → Fin (M + 1) → ℝ) (ω : ℝ) : ℂ :=
  ((βSq ^ α / K : ℝ) : ℂ) *
    ∑ k : Fin K, ∑ m : Fin M,
      ((|Gbar k m.castSucc| ^ (2 * α) : ℝ) : ℂ) *
        (regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gbar k m.castSucc ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
          regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gbar k m.succ ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ)))

theorem pgUcylACellPaperShiftedGain_def {K M : ℕ} (α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gbar : Fin K → Fin (M + 1) → ℝ) (ω : ℝ) :
    pgUcylACellPaperShiftedGain α b h βSq ρ Gbar ω =
      ((βSq ^ α / K : ℝ) : ℂ) *
        ∑ k : Fin K, ∑ m : Fin M,
          ((|Gbar k m.castSucc| ^ (2 * α) : ℝ) : ℂ) *
            (regularizedLowerGamma (-α)
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gbar k m.castSucc ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
              regularizedLowerGamma (-α)
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gbar k m.succ ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))) := by
  rfl

/-- The paper's `eq:CFUcylA` (`CF.tex:44, 48, 53`) using `pgUcylACellPaperShiftedGain`. -/
def psiUcylACellPaperShiftedGain {K M : ℕ} (lam α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gbar : Fin K → Fin (M + 1) → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
      Complex.exp
        (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          pgUcylACellPaperShiftedGain α b h βSq ρ Gbar ω)

theorem psiUcylACellPaperShiftedGain_def {K M : ℕ} (lam α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gbar : Fin K → Fin (M + 1) → ℝ) (ω : ℝ) :
    psiUcylACellPaperShiftedGain lam α b h βSq ρ Gbar ω =
      if ω = 0 then 1 else
        Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              pgUcylACellPaperShiftedGain α b h βSq ρ Gbar ω) := by
  rfl

/-- Erratum (`CF.tex:48, 53`, `eq:PgUcylA`): evaluating the second-term gain in cell `(k, m)` at
`m + 1` (`Gbar k m.succ`) instead of `Gbar k m.castSucc` breaks boundary cancellation. For
`K = 1, M = 2`, `ρ = ![0, 1, 2]`, `Gbar 0 = ![1/2, 1, 1]`, `b = 2`, `h = 1`, `λ = 1`, `β² = 1`,
`‖psiUcylACellPaperShiftedGain ... ω‖ → exp(-π) < 1` as `ω → 0⁺`, contradicting continuity of any
probability characteristic function at `ω = 0` (`charFun μ 0 = 1`), and disagreeing with
`charFun (P.map I)` for positive `ω`. -/
theorem erratum_pgUcylA_shifted_gain_disproof :
    let ρ : Fin 3 → ℝ := ![0, 1, 2]
    let Gbar : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![1 / 2, 1, 1]
    let Gcell : Fin 1 → Fin 2 → ℝ := fun k m ↦ Gbar k m.castSucc
    let Λ := planarMarkedIntensity (1 : ℝ) (Measure.dirac (1 : ℝ))
    let _ : SigmaFinite Λ := sigmaFinite_planarMarkedIntensity 1 (Measure.dirac (1 : ℝ))
    let P := Λ.poissonLaw
    let I := losInterference id 2 1 (cellGridGain ρ Gcell) (ENNReal.ofReal (ρ (Fin.last 2)))
    Tendsto (fun ω ↦ ‖psiUcylACellPaperShiftedGain 1 (1 / 2) 2 1 1 ρ Gbar ω‖)
        (𝓝[>] 0) (𝓝 (Real.exp (-Real.pi))) ∧
      Real.exp (-Real.pi) < 1 ∧
      (∃ ω > 0, psiUcylACellPaperShiftedGain 1 (1 / 2) 2 1 1 ρ Gbar ω ≠
        MeasureTheory.charFun (P.map I) ω) ∧
      ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        ∀ ω, MeasureTheory.charFun μ ω =
          psiUcylACellPaperShiftedGain 1 (1 / 2) 2 1 1 ρ Gbar ω := by
  intro ρ Gbar Gcell Λ _ P I
  let Z : ℝ → ℝ → ℝ → ℂ := fun g r ω ↦
    -((Real.pi / cAlpha (2 : ℝ)⁻¹ * |ω| ^ (2 : ℝ)⁻¹ * (1 : ℝ) ^ (2 : ℝ)⁻¹ *
        |g| ^ (2 * (2 : ℝ)⁻¹) : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * (2 : ℝ)⁻¹ / 2) : ℂ)) *
      regularizedLowerGamma (-((2 : ℝ)⁻¹ : ℂ))
        (-Complex.I * (ω : ℂ) * (1 : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
          ((((1 : ℝ) ^ 2 + r ^ 2) ^ (2 : ℝ) : ℝ) : ℂ))
  have hZ : ∀ {g : ℝ}, g ≠ 0 → ∀ r : ℝ,
      Tendsto (fun ω ↦ (Z g r ω).re) (𝓝[>] 0) (𝓝 (-Real.pi * (1 ^ 2 + r ^ 2))) :=
    fun {g} hg r ↦ tendsto_re_scaled_regularizedLowerGamma_zero_right (b := 2) (h := 1) (βSq := 1)
      (g := g) (by norm_num) one_ne_zero one_pos hg r
  have h_norm : ∀ ω : ℝ, 0 < ω →
      ‖psiUcylACellPaperShiftedGain 1 (1 / 2) 2 1 1 ρ Gbar ω‖ =
        Real.exp (-4 * Real.pi +
          (((Z (1 / 2) 0 ω).re - (1 / 2 : ℝ) * (Z 1 1 ω).re) +
            ((Z 1 1 ω).re - (Z 1 2 ω).re))) := by
    intro ω hω
    rw [psiUcylACellPaperShiftedGain_def, ite_eq_right hω.ne', ← Complex.exp_add, Complex.norm_exp]
    congr 1
    have h_exp_eq :
        -((Real.pi * 1 * (ρ (Fin.last 2)) ^ 2 : ℝ) : ℂ) +
            -((Real.pi * 1 / cAlpha (1 / 2) * |ω| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) *
                (Real.tan (Real.pi * (1 / 2 : ℝ) / 2) : ℂ)) *
              pgUcylACellPaperShiftedGain (1 / 2) 2 1 1 ρ Gbar ω =
          -((4 * Real.pi : ℝ) : ℂ) +
            ((Z (1 / 2) 0 ω - ((1 / 2 : ℝ) : ℂ) * Z 1 1 ω) + (Z 1 1 ω - Z 1 2 ω)) := by
      rw [pgUcylACellPaperShiftedGain_def]
      have hlast : ρ (Fin.last 2) = 2 := rfl
      have hr0 : ρ 0 = 0 := rfl
      have hr1 : ρ 1 = 1 := rfl
      have hr2 : ρ 2 = 2 := rfl
      have hg0 : Gbar 0 0 = 1 / 2 := rfl
      have hg1 : Gbar 0 1 = 1 := rfl
      have hg2 : Gbar 0 2 = 1 := rfl
      have hb2' : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      have habs_half : |(1 / 2 : ℝ)| ^ (2 * (1 / 2 : ℝ)) = 1 / 2 := by
        rw [abs_of_pos (by norm_num), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      have hhalf_c : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
      have hc0 : (0 : Fin 2).castSucc = 0 := rfl
      have hs0 : (0 : Fin 2).succ = 1 := rfl
      have hc1 : (1 : Fin 2).castSucc = 1 := rfl
      have hs1 : (1 : Fin 2).succ = 2 := rfl
      rw [hlast, Fin.sum_univ_one, Fin.sum_univ_two]
      dsimp only [Z]
      simp only [hc0, hs0, hc1, hs1, hr0, hr1, hr2, hg0, hg1, hg2, Nat.cast_one, div_one,
        abs_one, Real.one_rpow, one_pow, mul_one, one_mul, Complex.ofReal_one, hb2', habs_half,
        hhalf_c]
      push_cast
      ring_nf
    rw [h_exp_eq]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have h_re_lim : Tendsto (fun ω : ℝ ↦ -4 * Real.pi +
      (((Z (1 / 2) 0 ω).re - (1 / 2 : ℝ) * (Z 1 1 ω).re) +
        ((Z 1 1 ω).re - (Z 1 2 ω).re)))
      (𝓝[>] 0) (𝓝 (-Real.pi)) := by
    have ht := (tendsto_const_nhds (x := -4 * Real.pi)).add
      (((hZ (by norm_num : (1 / 2 : ℝ) ≠ 0) 0).sub ((hZ one_ne_zero 1).const_mul (1 / 2))).add
        ((hZ one_ne_zero 1).sub (hZ one_ne_zero 2)))
    convert ht using 2
    ring
  have h_lim : Tendsto (fun ω ↦ ‖psiUcylACellPaperShiftedGain 1 (1 / 2) 2 1 1 ρ Gbar ω‖)
      (𝓝[>] 0) (𝓝 (Real.exp (-Real.pi))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp h_re_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    exact (h_norm ω hω).symm
  have hlt1 : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have h_no_prob : ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ t, MeasureTheory.charFun μ t =
        psiUcylACellPaperShiftedGain 1 (1 / 2) 2 1 1 ρ Gbar t := by
    rintro ⟨μ, hμ_prob, hμ⟩
    have h0 : MeasureTheory.charFun μ 0 = 1 := by
      rw [MeasureTheory.charFun_zero, measureReal_def, measure_univ, ENNReal.toReal_one,
        Complex.ofReal_one]
    have h_cf_lim : Tendsto (fun ω : ℝ ↦ ‖MeasureTheory.charFun μ ω‖) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous (fun ω : ℝ ↦ ‖MeasureTheory.charFun μ ω‖) :=
        continuous_norm.comp MeasureTheory.continuous_charFun
      have ht :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [h0] using ht
    have h_cf_eq : Tendsto (fun ω : ℝ ↦ ‖MeasureTheory.charFun μ ω‖) (𝓝[>] 0)
        (𝓝 (Real.exp (-Real.pi))) :=
      h_lim.congr (fun ω ↦ by rw [hμ ω])
    exact hlt1.ne (tendsto_nhds_unique h_cf_eq h_cf_lim)
  have hP : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let _ := hP.isProbabilityMeasure
  have hI_meas : Measurable I :=
    measurable_losInterference hP.measurable 2 1 (measurable_cellGridGain ρ Gcell) _
  have h_cf_lim : Tendsto (fun ω : ℝ ↦ ‖MeasureTheory.charFun (P.map I) ω‖) (𝓝[>] 0) (𝓝 1) := by
    have h0 : MeasureTheory.charFun (P.map I) 0 = 1 := by
      rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply hI_meas MeasurableSet.univ,
        Set.preimage_univ, measure_univ, ENNReal.toReal_one, Complex.ofReal_one]
    have hcont : Continuous (fun ω : ℝ ↦ ‖MeasureTheory.charFun (P.map I) ω‖) :=
      continuous_norm.comp MeasureTheory.continuous_charFun
    have ht :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [h0] using ht
  let mid : ℝ := (Real.exp (-Real.pi) + 1) / 2
  have h_ev_lt : ∀ᶠ ω in 𝓝[>] 0, ‖psiUcylACellPaperShiftedGain 1 (1 / 2) 2 1 1 ρ Gbar ω‖ < mid :=
    h_lim.eventually (Iio_mem_nhds (by dsimp only [mid]; linarith))
  have h_ev_gt : ∀ᶠ ω in 𝓝[>] 0, mid < ‖MeasureTheory.charFun (P.map I) ω‖ :=
    h_cf_lim.eventually (Ioi_mem_nhds (by dsimp only [mid]; linarith))
  obtain ⟨ω, ⟨h1, _⟩, hω_pos⟩ := ((h_ev_lt.and h_ev_gt).and self_mem_nhdsWithin).exists
  have h_ne_char : psiUcylACellPaperShiftedGain 1 (1 / 2) 2 1 1 ρ Gbar ω ≠
      MeasureTheory.charFun (P.map I) ω := by
    intro heq
    rw [heq] at h1
    linarith
  exact ⟨h_lim, hlt1, ⟨ω, hω_pos, h_ne_char⟩, h_no_prob⟩

end Papers.arxiv_2202_10363
