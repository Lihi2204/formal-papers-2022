module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.CarlesonNecessity

import PaperLib.Analysis.CoronaCauchyBeltrami.DiskCarleson
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Carleson Embedding for $1 < p \le 2$ and Divergence Counterexample for $2 < p < \infty$

Third part of Section 7 (Propositions 7.5 and 7.6, lines 1629--1703) of Raymond Cheng and
Christopher Felder, *On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.IsDiskCarlesonMeasure.exists_lintegral_norm_rpow_le`,
  `Papers.arxiv_2210_05823.IsDiskCarlesonMeasure.exists_integrableOn_and_integral_norm_rpow_le`:
  Carleson embedding $\ell^p_A \hookrightarrow L^p(\mu)$ for $1 < p \le 2$.
* `Papers.arxiv_2210_05823.exists_isDiskCarlesonMeasure_lintegral_eq_top_of_two_lt`,
  `Papers.arxiv_2210_05823.exists_isDiskCarlesonMeasure_not_exists_bound_of_two_lt`: failure of
  the Carleson embedding $\ell^p_A \to L^p(\mu)$ for every $2 < p < \infty$.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 7 (Proposition 7.5, lines 1629--1653):
  `IsDiskCarlesonMeasure.exists_lintegral_norm_rpow_le`,
  `IsDiskCarlesonMeasure.exists_integrableOn_and_integral_norm_rpow_le`.
* `Cheng_Felder_Interpolation.tex`, Section 7 (Proposition 7.6, lines 1665--1703):
  `exists_isDiskCarlesonMeasure_lintegral_eq_top_of_two_lt`,
  `exists_isDiskCarlesonMeasure_not_exists_bound_of_two_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### Proposition 7.5: Carleson Embedding $\ell^p_A \hookrightarrow L^p(\mu)$ for
$1 < p \le 2$ -/

section CarlesonSufficiency

private lemma exists_isDiskCarlesonWith_restrict {μ : Measure ℂ} (hμ : IsDiskCarlesonMeasure μ) :
    ∃ K : ℝ≥0, Complex.IsDiskCarlesonWith K (μ.restrict (ball (0 : ℂ) 1)) := by
  rcases isDiskCarlesonMeasure_iff.mp hμ with ⟨hball_lt, C, hC, hwin⟩
  let M₀ : ℝ≥0 := 8 * (μ (ball (0 : ℂ) 1)).toNNReal
  let M₁ : ℝ≥0 := ⟨6 * Real.pi * C, by positivity⟩
  refine ⟨max M₀ M₁, fun t h hh ↦ ?_⟩
  have hbox_sub : Complex.diskCarlesonBox t h ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
  rw [Measure.restrict_apply' measurableSet_ball, inter_eq_left.mpr hbox_sub]
  by_cases hh8 : 1 / 8 ≤ h
  · have hvol : ENNReal.ofReal (1 / 8) ≤ volume (ball t h) :=
      (ENNReal.ofReal_le_ofReal (le_min (by norm_num) hh8)).trans
        (Complex.volume_ball_unitAddCircle_ge t hh)
    have h8 : (1 : ℝ≥0∞) ≤ (8 : ℝ≥0∞) * ENNReal.ofReal (1 / 8) := by
      rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    calc μ (Complex.diskCarlesonBox t h)
        ≤ μ (ball (0 : ℂ) 1) := measure_mono hbox_sub
      _ = ((μ (ball (0 : ℂ) 1)).toNNReal : ℝ≥0∞) * 1 := by
          rw [ENNReal.coe_toNNReal hball_lt.ne, mul_one]
      _ ≤ ((μ (ball (0 : ℂ) 1)).toNNReal : ℝ≥0∞) * ((8 : ℝ≥0∞) * volume (ball t h)) :=
          mul_le_mul_right (h8.trans (mul_le_mul_right hvol _)) _
      _ = (M₀ : ℝ≥0∞) * volume (ball t h) := by dsimp [M₀]; ring
      _ ≤ (max M₀ M₁ : ℝ≥0∞) * volume (ball t h) :=
          mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _
  · push Not at hh8
    let h' : ℝ := 2 * Real.pi * h
    have hh'_pos : 0 < h' := by dsimp [h']; positivity
    have hh'_lt1 : h' < 1 := by dsimp [h']; nlinarith [Real.pi_lt_four]
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective t
    let u₀ : ℝ := Int.fract u
    have hu₀_coe : (u₀ : UnitAddCircle) = t := by
      rw [← hu]
      have hu₀_def : u₀ = u - (⌊u⌋ : ℝ) := rfl
      rw [hu₀_def, QuotientAddGroup.mk_sub, show ((⌊u⌋ : ℝ) : UnitAddCircle) = 0 by
        rw [show (⌊u⌋ : ℝ) = ⌊u⌋ • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
          AddCircle.coe_period, smul_zero], sub_zero]
    have hu₀_nn : 0 ≤ u₀ := Int.fract_nonneg u
    have hu₀_lt : u₀ < 1 := Int.fract_lt_one u
    let α₀ : ℝ := 2 * Real.pi * u₀
    have hα₀_nn : 0 ≤ α₀ := mul_nonneg (by positivity) hu₀_nn
    have hα₀_lt : α₀ < 2 * Real.pi :=
      (mul_lt_mul_of_pos_left hu₀_lt (by positivity : 0 < 2 * Real.pi)).trans_eq (mul_one _)
    let θ₁ : ℝ := max 0 (α₀ - h')
    let θ₂ : ℝ := α₀
    let θ₃ : ℝ := 2 * Real.pi - h'
    have hcov : Complex.diskCarlesonBox t h ⊆
        carlesonWindow θ₁ h' ∪ carlesonWindow θ₂ h' ∪ carlesonWindow θ₃ h' := by
      intro z ⟨hz_ball, hdist, hrad⟩
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
      have hr_ge : 1 - h' ≤ ‖z‖ := by dsimp [h']; nlinarith [Real.two_le_pi]
      obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (Complex.diskAngle z - t)
      let k : ℤ := round w
      let v : ℝ := w - (k : ℝ)
      have hv_dist : |v| < h := by
        have hd : dist (Complex.diskAngle z) t = |v| := by
          rw [dist_eq_norm, ← hw, AddCircle.norm_eq]; simp [v, k]
        rwa [← hd]
      have hdisk_coe : ((v + u₀ : ℝ) : UnitAddCircle) = Complex.diskAngle z := by
        have hk_zero : ((k : ℝ) : UnitAddCircle) = 0 := by
          rw [show (k : ℝ) = k • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
            AddCircle.coe_period, smul_zero]
        calc ((v + u₀ : ℝ) : UnitAddCircle)
            = (v : UnitAddCircle) + (u₀ : UnitAddCircle) := by rw [AddCircle.coe_add]
          _ = ((w : UnitAddCircle) - ((k : ℝ) : UnitAddCircle)) + (u₀ : UnitAddCircle) := by
              rw [show v = w - (k : ℝ) from rfl, AddCircle.coe_sub]
          _ = Complex.diskAngle z := by rw [hk_zero, sub_zero, hw, hu₀_coe, sub_add_cancel]
      let θ : ℝ := 2 * Real.pi * (v + u₀)
      have hθ_diff : |θ - α₀| < h' := by
        have hid : θ - α₀ = 2 * Real.pi * v := by dsimp [θ, α₀]; ring
        rw [hid, abs_mul, abs_of_pos (by positivity)]
        dsimp [h']; nlinarith [Real.pi_pos]
      have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        have hcirc : (AddCircle.toCircle (Complex.diskAngle z) : ℂ) =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [← hdisk_coe, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
        rw [← hcirc, Complex.norm_mul_toCircle_diskAngle z]
      rcases abs_lt.mp hθ_diff with ⟨hθ_gt, hθ_lt⟩
      by_cases hθ0 : 0 ≤ θ
      · by_cases hθα : θ ≤ α₀
        · left; left
          exact mem_carlesonWindow_iff.mpr ⟨hz_ball, ‖z‖, θ, hr_ge, hz1,
            by dsimp [θ₁]; exact max_le hθ0 (by linarith),
            by dsimp [θ₁]; linarith [le_max_right (0 : ℝ) (α₀ - h')], hz_polar⟩
        · left; right
          exact mem_carlesonWindow_iff.mpr ⟨hz_ball, ‖z‖, θ, hr_ge, hz1,
            le_of_not_ge hθα, by dsimp [θ₂]; linarith, hz_polar⟩
      · right
        push Not at hθ0
        refine mem_carlesonWindow_iff.mpr ⟨hz_ball, ‖z‖, θ + 2 * Real.pi, hr_ge, hz1,
          by dsimp [θ₃]; linarith, by dsimp [θ₃]; linarith, ?_⟩
        calc z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := hz_polar
          _ = (‖z‖ : ℂ) * Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
              congr 1
              rw [show (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
                  (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
                Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hw1 : μ (carlesonWindow θ₁ h') ≤ ENNReal.ofReal (C * h') :=
      hwin θ₁ h' (le_max_left _ _) (max_le (by positivity) (by linarith)) hh'_pos hh'_lt1
    have hw2 : μ (carlesonWindow θ₂ h') ≤ ENNReal.ofReal (C * h') :=
      hwin θ₂ h' hα₀_nn hα₀_lt.le hh'_pos hh'_lt1
    have hw3 : μ (carlesonWindow θ₃ h') ≤ ENNReal.ofReal (C * h') :=
      hwin θ₃ h' (by dsimp [θ₃]; nlinarith [Real.two_le_pi]) (by dsimp [θ₃]; linarith)
        hh'_pos hh'_lt1
    have hvol : ENNReal.ofReal h ≤ volume (ball t h) :=
      (ENNReal.ofReal_le_ofReal (le_min (by linarith) le_rfl)).trans
        (Complex.volume_ball_unitAddCircle_ge t hh)
    calc μ (Complex.diskCarlesonBox t h)
        ≤ μ (carlesonWindow θ₁ h' ∪ carlesonWindow θ₂ h' ∪ carlesonWindow θ₃ h') :=
          measure_mono hcov
      _ ≤ μ (carlesonWindow θ₁ h' ∪ carlesonWindow θ₂ h') + μ (carlesonWindow θ₃ h') :=
          measure_union_le _ _
      _ ≤ μ (carlesonWindow θ₁ h') + μ (carlesonWindow θ₂ h') + μ (carlesonWindow θ₃ h') :=
          add_le_add_left (measure_union_le _ _) _
      _ ≤ ENNReal.ofReal (C * h') + ENNReal.ofReal (C * h') + ENNReal.ofReal (C * h') :=
          add_le_add (add_le_add hw1 hw2) hw3
      _ = (M₁ : ℝ≥0∞) * ENNReal.ofReal h := by
          have h3 : ENNReal.ofReal (C * h') + ENNReal.ofReal (C * h') + ENNReal.ofReal (C * h') =
              ENNReal.ofReal ((6 * Real.pi * C) * h) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hC.le hh'_pos.le) (mul_nonneg hC.le hh'_pos.le),
              ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC.le hh'_pos.le)]
            congr 1; dsimp [h']; ring
          rw [h3, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg M₁)]
          rfl
      _ ≤ (max M₀ M₁ : ℝ≥0∞) * volume (ball t h) :=
          mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_right _ _)) hvol

private lemma fourier_unitAddCircle_nat (n : ℕ) (s : UnitAddCircle) :
    @fourier (1 : ℝ) (n : ℤ) s = (AddCircle.toCircle s : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, fourier_add, ih, fourier_one, pow_succ]

private lemma lintegral_unitAddCircle_poly_sq (N : ℕ) (g : ℕ → ℂ) :
    ∫⁻ s : UnitAddCircle,
        ‖∑ n ∈ Finset.range N, g n * (AddCircle.toCircle s : ℂ) ^ n‖ₑ ^ (2 : ℝ) =
      ∑ n ∈ Finset.range N, ‖g n‖ₑ ^ (2 : ℝ) := by
  let hT : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hvol : (volume : Measure UnitAddCircle) = @AddCircle.haarAddCircle 1 hT := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  let F : C(UnitAddCircle, ℂ) := ∑ n ∈ Finset.range N, g n • @fourier (1 : ℝ) (n : ℤ)
  have hF_apply : ∀ s : UnitAddCircle,
      F s = ∑ n ∈ Finset.range N, g n * (AddCircle.toCircle s : ℂ) ^ n := fun s ↦ by
    simp only [F, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, fourier_unitAddCircle_nat]
  let u : Lp ℂ 2 (@AddCircle.haarAddCircle 1 hT) :=
    ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle 1 hT) ℂ F
  have hu_sum : u = ∑ n ∈ Finset.range N, g n • @fourierLp (1 : ℝ) hT 2 _ (n : ℤ) := by
    dsimp [u, F]; rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ map_smul _ _ _
  have horth := orthonormal_iff_ite.mp (@orthonormal_fourier (1 : ℝ) hT)
  have hnorm_sq : ‖u‖ ^ 2 = ∑ n ∈ Finset.range N, ‖g n‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u, hu_sum, inner_sum]
    simp_rw [sum_inner, inner_smul_left, inner_smul_right, horth]
    simp only [Nat.cast_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', map_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ite_eq_left_iff.mpr (absurd hn), RCLike.conj_mul]
    change Complex.re ((‖g n‖ : ℂ) ^ 2) = _
    rw [← ofReal_pow, Complex.ofReal_re]
  have henorm_u : eLpNorm F 2 (@AddCircle.haarAddCircle 1 hT) =
      (∫⁻ s : UnitAddCircle, ‖F s‖ₑ ^ (2 : ℝ) ∂@AddCircle.haarAddCircle 1 hT) ^ (1 / 2 : ℝ) := by
    simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top F.continuous.aestronglyMeasurable
  have hint_lt : ∫⁻ s : UnitAddCircle, ‖F s‖ₑ ^ (2 : ℝ) ∂@AddCircle.haarAddCircle 1 hT < ∞ := by
    have hlt : eLpNorm F 2 (@AddCircle.haarAddCircle 1 hT) < ∞ := by
      rw [← eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ F)]
      exact (Lp.memLp u).eLpNorm_lt_top
    rw [henorm_u] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
  have hu_norm : ‖u‖ = (eLpNorm F 2 (@AddCircle.haarAddCircle 1 hT)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ F)]
  have hLHS : ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ s : UnitAddCircle, ‖F s‖ₑ ^ (2 : ℝ) ∂@AddCircle.haarAddCircle 1 hT := by
    rw [hu_norm, henorm_u, ← Real.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.toReal_rpow,
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_toReal hint_lt.ne]
  have hRHS : ENNReal.ofReal (∑ n ∈ Finset.range N, ‖g n‖ ^ 2) =
      ∑ n ∈ Finset.range N, ‖g n‖ₑ ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Real.rpow_natCast ‖g n‖ 2, Nat.cast_ofNat,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
  rw [hvol, ← Finset.sum_congr rfl fun _ _ ↦ rfl]
  simp_rw [← hF_apply]
  rw [← hLHS, hnorm_sq, hRHS]

/-- **Carleson embedding for $1 < p \le 2$** (Proposition 7.5): if $1 < p \le 2$ and $\mu$ is a
Carleson measure on $B(0, 1)$, then there exists $C > 0$ such that
$\int_{B(0, 1)} \|f(z)\|^p \, d\mu \le C \|f\|_p^p$ for every $f \in \ell^p_A$. -/
theorem IsDiskCarlesonMeasure.exists_lintegral_norm_rpow_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {μ : Measure ℂ} (hμ : IsDiskCarlesonMeasure μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : LpAnalytic p,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p) := by
  let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  set q : ℝ := Real.conjExponent p
  have hq2 : 2 ≤ q := by
    have h := hpq.inv_add_inv_eq_one
    have hp_inv : (2 : ℝ)⁻¹ ≤ p⁻¹ := inv_anti₀ hp0 hp2
    have hq_inv : q⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith
    exact (inv_le_inv₀ hpq.symm.pos zero_lt_two).mp hq_inv
  obtain ⟨K, hν_carl⟩ := exists_isDiskCarlesonWith_restrict hμ
  let ν : Measure ℂ := μ.restrict (ball (0 : ℂ) 1)
  have hν_univ : ν univ = μ (ball (0 : ℂ) 1) := Measure.restrict_apply_univ _
  have hν_fin : ν univ < ∞ := hν_univ.trans_lt (isDiskCarlesonMeasure_iff.mp hμ).1
  let p_enn : ℝ≥0∞ := ENNReal.ofReal p
  let q_enn : ℝ≥0∞ := p_enn.conjExponent
  have hq_enn_eq : q_enn = ENNReal.ofReal q := by
    have hconj : p_enn.HolderConjugate (ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
        ← ENNReal.ofReal_add (by positivity) (by positivity), hpq.inv_add_inv_eq_one,
        ENNReal.ofReal_one, inv_one]⟩
    exact @ENNReal.HolderConjugate.conjExponent_eq p_enn (ENNReal.ofReal q) hconj
  have hp_le_q_enn : p_enn ≤ q_enn := by
    rw [hq_enn_eq]; exact ENNReal.ofReal_le_ofReal (hp2.trans hq2)
  let M₁ : ℝ≥0 := NNReal.sqrt (Complex.diskCarlesonConst * K)
  let M_unif : ℝ≥0 := max 1 M₁
  have hpoly_bound : ∀ (N : ℕ) (f : LpAnalytic p),
      eLpNorm (fun z : ℂ ↦ ∑ n ∈ Finset.range N, f.coeff n * z ^ n) q_enn ν ≤
        (M_unif : ℝ≥0∞) * ENNReal.ofReal ‖f‖ := by
    intro N f
    let μ_N : Measure ℕ := Measure.count.restrict (Finset.range N : Set ℕ)
    let T_N : SimpleFunc ℕ ℂ →ₗ[ℂ] (ℂ →ₘ[ν] ℂ) :=
      { toFun := fun g ↦ AEEqFun.mk (fun z : ℂ ↦ ∑ n ∈ Finset.range N, g n * z ^ n) (by fun_prop)
        map_add' := fun g₁ g₂ ↦ by
          rw [AEEqFun.mk_add_mk]; congr 1; ext z; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c g ↦ by
          rw [AEEqFun.smul_mk]; congr 1; ext z; simp [mul_assoc, Finset.mul_sum] }
    have hT_zero : ∀ g : SimpleFunc ℕ ℂ, ∀ r : ℝ≥0∞,
        eLpNorm (T_N g) r ν = eLpNorm (fun z : ℂ ↦ ∑ n ∈ Finset.range N, g n * z ^ n) r ν :=
      fun g r ↦ eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
    have h₀ : ∀ g : SimpleFunc ℕ ℂ, eLpNorm (T_N g) ∞ ν ≤ (1 : ℝ≥0) * eLpNorm g 1 μ_N := by
      intro g
      rw [hT_zero, eLpNorm_exponent_top (Continuous.aestronglyMeasurable (by fun_prop)),
        ENNReal.coe_one, one_mul, eLpNorm_one_eq_lintegral_eNorm]
      · dsimp [μ_N]
        rw [lintegral_finset (Finset.range N)]
        simp_rw [Measure.count_singleton, mul_one]
        refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        have hz1 : ‖z‖ₑ ≤ 1 := by
          rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact (mem_ball_zero_iff.mp hz).le
        calc ‖∑ n ∈ Finset.range N, g n * z ^ n‖ₑ
            ≤ ∑ n ∈ Finset.range N, ‖g n * z ^ n‖ₑ := eNorm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.range N, ‖g n‖ₑ := Finset.sum_le_sum fun n _ ↦ by
              rw [eNorm_mul, eNorm_pow]
              exact mul_le_of_le_one_right' (pow_le_one₀ (by positivity) hz1)
      · exact g.aestronglyMeasurable
    have h₁ : ∀ g : SimpleFunc ℕ ℂ, eLpNorm (T_N g) 2 ν ≤ M₁ * eLpNorm g 2 μ_N := by
      intro g
      rw [hT_zero]
      let P : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N, g n * z ^ n
      have hP_diff : Differentiable ℂ P := by dsimp [P]; fun_prop
      have hcarl2 := Complex.lintegral_sq_le_carleson_h2 hν_carl hP_diff.diffContOnCl
      rw [Measure.restrict_eq_self_of_ae_mem (ae_restrict_mem measurableSet_ball),
        lintegral_unitAddCircle_poly_sq N g] at hcarl2
      have heP : eLpNorm P 2 ν = (∫⁻ z, ‖P z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
        simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          ENNReal.ofNat_ne_top hP_diff.continuous.aestronglyMeasurable
      have heg : eLpNorm g 2 μ_N = (∑ n ∈ Finset.range N, ‖g n‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          ENNReal.ofNat_ne_top g.aestronglyMeasurable]
        dsimp [μ_N]
        simp only [ENNReal.toReal_ofNat, lintegral_finset (Finset.range N),
          Measure.count_singleton, mul_one]
      have hM₁_sq : ((Complex.diskCarlesonConst : ℝ≥0∞) * K) ^ (1 / 2 : ℝ) = M₁ := by
        dsimp [M₁]
        rw [← ENNReal.coe_mul, ← ENNReal.coe_rpow_of_nonneg _ (by positivity),
          NNReal.sqrt_eq_rpow]
      rw [heP, heg]
      calc (∫⁻ z, ‖P z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
          ≤ ((Complex.diskCarlesonConst : ℝ≥0∞) * K *
              ∑ n ∈ Finset.range N, ‖g n‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hcarl2 (by positivity)
        _ = (M₁ : ℝ≥0∞) * (∑ n ∈ Finset.range N, ‖g n‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hM₁_sq]
    let g_N : SimpleFunc ℕ ℂ :=
      ∑ n ∈ Finset.range N, f.coeff n • (SimpleFunc.const ℕ (1 : ℂ)).restrict {n}
    have coe_finset_sum : ∀ (s : Finset ℕ) (φ : ℕ → SimpleFunc ℕ ℂ) (k : ℕ),
        (∑ n ∈ s, φ n) k = ∑ n ∈ s, φ n k := fun s φ k ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hg_N_apply : ∀ k ∈ Finset.range N, g_N k = f.coeff k := fun k hk ↦ by
      dsimp [g_N]; rw [coe_finset_sum]
      refine (Finset.sum_eq_single k (fun n _ hne ↦ ?_) (fun hnot ↦ absurd hk hnot)).trans ?_
      · simp [SimpleFunc.restrict_apply _ (measurableSet_singleton _), hne]
      · simp [SimpleFunc.restrict_apply _ (measurableSet_singleton _)]
    have hP_eq : (fun z : ℂ ↦ ∑ n ∈ Finset.range N, g_N n * z ^ n) =
        fun z : ℂ ↦ ∑ n ∈ Finset.range N, f.coeff n * z ^ n :=
      funext fun z ↦ Finset.sum_congr rfl fun n hn ↦ by rw [hg_N_apply n hn]
    have hg_N_norm : eLpNorm g_N p_enn μ_N ≤ ENNReal.ofReal ‖f‖ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top g_N.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      dsimp [μ_N]
      rw [lintegral_finset (Finset.range N)]
      simp_rw [Measure.count_singleton, mul_one]
      have hsum_eq : (∑ n ∈ Finset.range N, ‖g_N n‖ₑ ^ p) =
          ENNReal.ofReal (∑ n ∈ Finset.range N, ‖f.coeff n‖ ^ p) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [hg_N_apply n hn, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      rw [hsum_eq, ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hle := f.summable_norm_coeff_rpow.sum_le_tsum (Finset.range N)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      rw [← f.norm_rpow_eq_tsum] at hle
      exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        hle (by positivity)).trans_eq
        (by rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp0.ne', Real.rpow_one])
    rcases hp2.eq_or_lt with rfl | hp2_lt
    · have hp_enn2 : p_enn = 2 := by simp [p_enn]
      have hq_enn2 : q_enn = 2 := by rw [hq_enn_eq]; simp [q, Real.conjExponent]; norm_num
      rw [← hP_eq, ← hT_zero, hq_enn2]
      calc eLpNorm (T_N g_N) 2 ν
          ≤ (M₁ : ℝ≥0∞) * eLpNorm g_N 2 μ_N := h₁ g_N
        _ ≤ (M_unif : ℝ≥0∞) * ENNReal.ofReal ‖f‖ :=
            mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_right _ _)) (hp_enn2 ▸ hg_N_norm)
    · have hp_mem : p_enn ∈ Ioo (1 : ℝ≥0∞) 2 :=
        ⟨ENNReal.one_lt_ofReal.mpr hp1, by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr hp2_lt⟩
      obtain ⟨θ, hθ, hpθ⟩ := TauCeti.exists_inv_eq_of_mem_Ioo one_ne_zero hp_mem
      have hc₁ : (1 : ℝ≥0∞).conjExponent = ∞ :=
        ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
      have hc₂ : (2 : ℝ≥0∞).conjExponent = 2 := ENNReal.HolderConjugate.conjExponent_eq
      have hqθ : q_enn⁻¹ = ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
        dsimp [q_enn]; rw [← hc₁, ← hc₂]
        exact TauCeti.inv_conjExponent_eq_of_inv_eq le_rfl one_le_two (Ioo_subset_Icc_self hθ) hpθ
      have hRT := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := T_N) (μ := μ_N)
        le_top one_le_two hθ hpθ hqθ (hq_enn_eq ▸ ENNReal.ofReal_ne_top) h₀ h₁ g_N
      have hM_le : (1 : ℝ≥0) ^ (1 - θ) * M₁ ^ θ ≤ M_unif := by
        rw [NNReal.one_rpow, one_mul]
        rcases le_total M₁ 1 with hle | hge
        · exact (NNReal.rpow_le_one hle hθ.1.le).trans (le_max_left 1 M₁)
        · exact ((NNReal.rpow_le_rpow_of_exponent_le hge hθ.2.le).trans_eq
            (NNReal.rpow_one M₁)).trans (le_max_right 1 M₁)
      rw [← hP_eq, ← hT_zero]
      exact hRT.trans (mul_le_mul' (ENNReal.coe_le_coe.mpr hM_le) hg_N_norm)
  let V : ℝ≥0 := (ν univ ^ (1 / p_enn.toReal - 1 / q_enn.toReal)).toNNReal
  have hV_ne_top : ν univ ^ (1 / p_enn.toReal - 1 / q_enn.toReal) ≠ ∞ := by
    have hexp_nn : 0 ≤ 1 / p_enn.toReal - 1 / q_enn.toReal := by
      rw [hq_enn_eq, ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hpq.symm.pos.le]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hp0 (hp2.trans hq2))
    exact ENNReal.rpow_ne_top_of_nonneg hexp_nn hν_fin.ne
  let K_tot : ℝ := ((M_unif * V : ℝ≥0) : ℝ) ^ p + 1
  refine ⟨K_tot, by positivity, fun f ↦ ?_⟩
  have hPN_int : ∀ N : ℕ,
      ∫⁻ z, ‖∑ n ∈ Finset.range N, f.coeff n * z ^ n‖ₑ ^ p ∂ν ≤
        ENNReal.ofReal (K_tot * ‖f‖ ^ p) := fun N ↦ by
    let P_N : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N, f.coeff n * z ^ n
    have hPN_meas : AEStronglyMeasurable P_N ν :=
      (Continuous.aestronglyMeasurable (by dsimp [P_N]; fun_prop))
    have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_le_q_enn hPN_meas
    have heLp_p : eLpNorm P_N p_enn ν ≤ ((M_unif * V : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖f‖ := by
      calc eLpNorm P_N p_enn ν
          ≤ eLpNorm P_N q_enn ν * ν univ ^ (1 / p_enn.toReal - 1 / q_enn.toReal) := hhold
        _ ≤ ((M_unif : ℝ≥0∞) * ENNReal.ofReal ‖f‖) * (V : ℝ≥0∞) :=
            mul_le_mul' (hpoly_bound N f) (ENNReal.coe_toNNReal hV_ne_top).ge
        _ = ((M_unif * V : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖f‖ := by rw [ENNReal.coe_mul]; ring
    have hint_eq : ∫⁻ z, ‖P_N z‖ₑ ^ p ∂ν = (eLpNorm P_N p_enn ν) ^ p := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hPN_meas, ENNReal.toReal_ofReal hp0.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [hint_eq]
    calc (eLpNorm P_N p_enn ν) ^ p
        ≤ (((M_unif * V : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖f‖) ^ p :=
          ENNReal.rpow_le_rpow heLp_p hp0.le
      _ = ENNReal.ofReal (((M_unif * V : ℝ≥0) : ℝ) ^ p * ‖f‖ ^ p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg (M_unif * V)) hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg f) hp0.le,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (K_tot * ‖f‖ ^ p) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by dsimp [K_tot]; linarith)
            (Real.rpow_nonneg (norm_nonneg f) p))
  rw [← lintegral_enorm_rpow_eq_lintegral_ofReal_rpow hp0.le μ f]
  have hae_lim : ∀ z ∈ ball (0 : ℂ) 1,
      ‖f z‖ₑ ^ p ≤ liminf (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, f.coeff n * z ^ n‖ₑ ^ p) atTop := by
    intro z hz
    have htend : Tendsto (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, f.coeff n * z ^ n‖ₑ ^ p)
        atTop (𝓝 (‖f z‖ₑ ^ p)) :=
      ((ENNReal.continuous_rpow_const.tendsto _).comp
        (continuous_eNorm.tendsto _)).comp (f.hasSum_coeff_mul_pow hz).tendsto_sum_nat
    exact htend.liminf_eq.ge
  calc ∫⁻ z, ‖f z‖ₑ ^ p ∂ν
      ≤ ∫⁻ z, liminf (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, f.coeff n * z ^ n‖ₑ ^ p) atTop ∂ν :=
        setLIntegral_mono' measurableSet_ball hae_lim
    _ ≤ liminf (fun N : ℕ ↦ ∫⁻ z, ‖∑ n ∈ Finset.range N, f.coeff n * z ^ n‖ₑ ^ p ∂ν) atTop :=
        lintegral_liminf_le fun N ↦
          ((by fun_prop : Continuous fun z : ℂ ↦
            ∑ n ∈ Finset.range N, f.coeff n * z ^ n).eNorm.measurable.pow_const p)
    _ ≤ ENNReal.ofReal (K_tot * ‖f‖ ^ p) :=
        (liminf_le_liminf (Eventually.of_forall hPN_int)).trans (by simp)

/-- Bochner-integral counterpart of `IsDiskCarlesonMeasure.exists_lintegral_norm_rpow_le`
(Proposition 7.5). -/
theorem IsDiskCarlesonMeasure.exists_integrableOn_and_integral_norm_rpow_le {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) {μ : Measure ℂ} (hμ : IsDiskCarlesonMeasure μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : LpAnalytic p,
      IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ p) (ball (0 : ℂ) 1) μ ∧
        ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ p ∂μ ≤ C * ‖f‖ ^ p := by
  obtain ⟨C, hC, hbound⟩ := hμ.exists_lintegral_norm_rpow_le hp1 hp2
  exact ⟨C, hC,
    (forall_lintegral_norm_rpow_le_iff_integrableOn_and_integral_le hp1.le hC.le).mp hbound⟩

end CarlesonSufficiency

/-! ### Proposition 7.6: Failure of Carleson Embedding for $2 < p < \infty$ -/

section CarlesonCounterexampleLargeP

private lemma inv_mul_succ_hasSum_tail (M : ℕ) :
    HasSum (fun k : ℕ ↦ ((k + M + 1 : ℝ) * (k + M + 2))⁻¹) ((M + 1 : ℝ)⁻¹) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have htel : ∀ N : ℕ, (∑ k ∈ Finset.range N, ((k + M + 1 : ℝ) * (k + M + 2))⁻¹) =
      (M + 1 : ℝ)⁻¹ - (N + M + 1 : ℝ)⁻¹ := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (N + M + 1 : ℝ) ≠ 0 := by positivity
      have h2 : (N + M + 2 : ℝ) ≠ 0 := by positivity
      have h3 : ((N + 1 : ℕ) + M + 1 : ℝ) = N + M + 2 := by push_cast; ring
      rw [h3]; field_simp; ring
  simp_rw [htel]
  have ht0 : Tendsto (fun N : ℕ ↦ (N + M + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (by
      simpa only [add_assoc] using
        tendsto_atTop_add_const_right _ ((M : ℝ) + 1) tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub ht0

/-- **Failure of the $\ell^p_A \to L^p(\mu)$ Carleson embedding for $2 < p < \infty$**
(Proposition 7.6, explicit divergence form): for every $2 < p < \infty$, the discrete measure
$\mu = \sum_{n=0}^\infty \frac{1}{(n + 1)(n + 2)} \delta_{1 - (n + 1)^{-1}}$ is a Carleson measure
concentrated on $B(0, 1)$, while $f(z) = \sum_{k=0}^\infty (k + 1)^{-(\varepsilon + 1/p)} z^k \in
\ell^p_A$ ($\varepsilon = (p - 2) / (2 p)$) satisfies
$\int_{B(0, 1)} \|f(z)\|^p \, d\mu(z) = \infty$. -/
theorem exists_isDiskCarlesonMeasure_lintegral_eq_top_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ (μ : Measure ℂ) (f : LpAnalytic p),
      IsDiskCarlesonMeasure μ ∧ μ (ball (0 : ℂ) 1)ᶜ = 0 ∧
        ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ = ∞ := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  have hp0 : 0 < p := by linarith
  let r : ℕ → ℝ := fun n ↦ 1 - (n + 1 : ℝ)⁻¹
  let w : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) * (n + 2))⁻¹
  let μ : Measure ℂ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)
  have hr_nn : ∀ n : ℕ, 0 ≤ r n := fun n ↦ by
    dsimp [r]; have hle : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith
  have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
    dsimp [r]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)]
  have hzn_mem : ∀ n : ℕ, (r n : ℂ) ∈ ball (0 : ℂ) 1 := fun n ↦ by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (hr_nn n)]; exact hr_lt n
  have hμ_compl : μ (ball (0 : ℂ) 1)ᶜ = 0 := by
    rw [Measure.sum_apply _ measurableSet_ball.compl]
    have h0 : ∀ n : ℕ,
        (ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)) (ball (0 : ℂ) 1)ᶜ = 0 :=
      fun n ↦ by simp [Measure.dirac_apply' _ measurableSet_ball.compl, hzn_mem n]
    simp_rw [h0, tsum_zero]
  have hw_hasSum0 := inv_mul_succ_hasSum_tail 0
  simp only [Nat.cast_zero, add_zero, zero_add, inv_one] at hw_hasSum0
  have hcarl : IsDiskCarlesonMeasure μ := by
    refine isDiskCarlesonMeasure_iff.mpr ⟨?_, 1, zero_lt_one, fun θ₀ h _ _ hh0 hh1 ↦ ?_⟩
    · rw [Measure.sum_apply _ measurableSet_ball]
      have heq : (∑' n : ℕ, (ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)) (ball (0 : ℂ) 1)) =
          ENNReal.ofReal (∑' n : ℕ, w n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hw_hasSum0.summable]
        exact tsum_congr fun n ↦ by
          simp [w, Measure.dirac_apply' _ measurableSet_ball, hzn_mem n, mul_comm]
      rw [heq]; exact ENNReal.ofReal_lt_top
    · rw [one_mul]
      have hh_inv_gt1 : 1 < h⁻¹ := one_lt_inv_iff₀.mpr ⟨hh0, hh1⟩
      let M : ℕ := ⌈h⁻¹⌉₊ - 1
      have hM_succ : M + 1 = ⌈h⁻¹⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (by linarith))
      let tailSet : Set ℂ := Set.range fun k : ℕ ↦ (r (k + M) : ℂ)
      have hwin_sub_tail :
          carlesonWindow θ₀ h ∩ Set.range (fun n : ℕ ↦ (r n : ℂ)) ⊆ tailSet := by
        rintro z ⟨hz_win, ⟨n, rfl⟩⟩
        rcases mem_carlesonWindow_iff.mp hz_win with ⟨_, ρ, θ, hρ_ge, _, _, _, hpolar⟩
        have hρ_pos : 0 < ρ := by linarith
        have hr_eq_ρ : r n = ρ := by
          have hn_eq := congrArg norm hpolar
          rwa [Complex.norm_of_nonneg (hr_nn n), norm_mul, Complex.norm_of_nonneg hρ_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one] at hn_eq
        have hn_ge : h⁻¹ ≤ ((n + 1 : ℕ) : ℝ) := by
          have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ h := by dsimp [r] at hr_eq_ρ; push_cast; linarith
          exact (inv_le_comm₀ (Nat.cast_pos.mpr (Nat.succ_pos n)) hh0).mp h1
        have hceil_le : ⌈h⁻¹⌉₊ ≤ n + 1 := Nat.ceil_le.mpr hn_ge
        have hM_le : M ≤ n := by omega
        exact ⟨n - M, by dsimp; rw [Nat.sub_add_cancel hM_le]⟩
      have htail_meas : MeasurableSet tailSet := (Set.countable_range _).measurableSet
      have hrange_compl : μ (Set.range fun n : ℕ ↦ (r n : ℂ))ᶜ = 0 := by
        rw [Measure.sum_apply _ (Set.countable_range _).measurableSet.compl]
        have h0 : ∀ n : ℕ, (ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ))
            (Set.range fun m : ℕ ↦ (r m : ℂ))ᶜ = 0 := fun n ↦ by
          simp [Measure.dirac_apply' _ (Set.countable_range _).measurableSet.compl,
            Set.mem_range_self n]
        simp_rw [h0, tsum_zero]
      have hwin_le_tail : μ (carlesonWindow θ₀ h) ≤ μ tailSet := by
        let S : Set ℂ := Set.range fun n : ℕ ↦ (r n : ℂ)
        have hsub : carlesonWindow θ₀ h ⊆ (carlesonWindow θ₀ h ∩ S) ∪ Sᶜ := fun z hz ↦
          (em (z ∈ S)).elim (fun hzr ↦ Or.inl ⟨hz, hzr⟩) Or.inr
        calc μ (carlesonWindow θ₀ h)
            ≤ μ ((carlesonWindow θ₀ h ∩ S) ∪ Sᶜ) := measure_mono hsub
          _ ≤ μ (carlesonWindow θ₀ h ∩ S) + μ Sᶜ := measure_union_le _ _
          _ ≤ μ tailSet + 0 := add_le_add (measure_mono hwin_sub_tail) hrange_compl.le
          _ = μ tailSet := add_zero _
      have hr_inj : Function.Injective (fun n : ℕ ↦ (r n : ℂ)) := fun n₁ n₂ heq ↦ by
        have heq' : r n₁ = r n₂ := Complex.ofReal_injective heq
        dsimp [r] at heq'
        have hinv : (n₁ + 1 : ℝ) = n₂ + 1 := inv_injective (by linarith)
        exact_mod_cast (by linarith : (n₁ : ℝ) = n₂)
      have hmem_tail (n : ℕ) : (r n : ℂ) ∈ tailSet ↔ M ≤ n :=
        ⟨fun ⟨k, hk⟩ ↦ by have := hr_inj hk; omega,
         fun hle ↦ ⟨n - M, by dsimp; rw [Nat.sub_add_cancel hle]⟩⟩
      have htail_eq : μ tailSet = ENNReal.ofReal ((M + 1 : ℝ)⁻¹) := by
        rw [Measure.sum_apply _ htail_meas]
        have hterm (n : ℕ) : (ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)) tailSet =
            if M ≤ n then ENNReal.ofReal (w n) else 0 := by
          simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ htail_meas]
          by_cases hMn : M ≤ n
          · simp [(hmem_tail n).mpr hMn, hMn]
          · simp [show (r n : ℂ) ∉ tailSet from fun hm ↦ hMn ((hmem_tail n).mp hm), hMn]
        simp_rw [hterm]
        let g : ℕ → ℝ≥0∞ := fun n ↦ if M ≤ n then ENNReal.ofReal (w n) else 0
        have hshift : (∑' n : ℕ, g n) = ∑' k : ℕ, ENNReal.ofReal (w (k + M)) := by
          have h1 := (CompleteLattice.summable (f := fun k ↦ g (k + M))).sum_add_tsum_nat_add'
            (k := M)
          have hpre : ∑ i ∈ Finset.range M, g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
            dsimp [g]; simp [Nat.not_le.mpr (Finset.mem_range.mp hi)]
          rw [hpre, zero_add] at h1; rw [← h1]; exact tsum_congr fun k ↦ by dsimp [g]; simp
        have htail_sum : HasSum (fun k : ℕ ↦ w (k + M)) ((M + 1 : ℝ)⁻¹) :=
          (inv_mul_succ_hasSum_tail M).congr_fun fun k ↦ by dsimp [w]; push_cast; ring
        change (∑' n : ℕ, g n) = ENNReal.ofReal ((M + 1 : ℝ)⁻¹)
        rw [hshift, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [w]; positivity)
          htail_sum.summable, htail_sum.tsum_eq]
      have hM_inv_le : ((M : ℝ) + 1)⁻¹ ≤ h := by
        have hceil_ge : h⁻¹ ≤ ((M + 1 : ℕ) : ℝ) := by rw [hM_succ]; exact Nat.le_ceil _
        push_cast at hceil_ge
        exact (inv_le_comm₀ hh0 (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mp hceil_ge
      exact hwin_le_tail.trans (htail_eq.le.trans (ENNReal.ofReal_le_ofReal hM_inv_le))
  let ε : ℝ := (p - 2) / (2 * p)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hp) (by positivity)
  let α_exp : ℝ := ε + 1 / p
  have hα_pos : 0 < α_exp := by positivity
  have hpα : 1 < p * α_exp := by
    have heq : p * α_exp = p / 2 := by dsimp [α_exp, ε]; field_simp [hp0.ne']; ring
    linarith
  let c : ℕ → ℂ := fun k ↦ (((k + 1 : ℝ) ^ (-α_exp) : ℝ) : ℂ)
  have hc_sum : Summable (fun k : ℕ ↦ ‖c k‖ ^ p) := by
    refine ((Real.summable_one_div_nat_add_rpow 1 (p * α_exp)).mpr hpα).congr fun k ↦ ?_
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    dsimp [c]
    rw [abs_of_pos hk1, one_div, ← Real.rpow_neg hk1.le, Complex.norm_of_nonneg (by positivity),
      ← Real.rpow_mul hk1.le, neg_mul, mul_comm α_exp p]
  have hc_mem : Memℓp c (ENNReal.ofReal p) := by
    rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0),
      ENNReal.toReal_ofReal hp0.le]
    exact hc_sum
  let f : LpAnalytic p := (LpAnalytic.coeffEquiv p).symm ⟨c, hc_mem⟩
  have hf_coeff : ∀ k : ℕ, f.coeff k = (((k + 1 : ℝ) ^ (-α_exp) : ℝ) : ℂ) := fun k ↦
    LpAnalytic.coeff_coeffEquiv_symm ⟨c, hc_mem⟩ k
  have hf_lower : ∀ n : ℕ,
      Real.exp (-1) * (n + 1 : ℝ) ^ (1 - α_exp) ≤ ‖f (r n : ℂ)‖ := fun n ↦ by
    have hre : HasSum (fun k : ℕ ↦ (f.coeff k * (r n : ℂ) ^ k).re) (f (r n : ℂ)).re :=
      Complex.reCLM.hasSum (f.hasSum_coeff_mul_pow (hzn_mem n))
    have hterm_eq : ∀ k : ℕ, (f.coeff k * (r n : ℂ) ^ k).re =
        (k + 1 : ℝ) ^ (-α_exp) * r n ^ k := fun k ↦ by
      rw [hf_coeff k, ← ofReal_pow, ← ofReal_mul, Complex.ofReal_re]
    have hpart_le : ∑ k ∈ Finset.range (n + 1), (k + 1 : ℝ) ^ (-α_exp) * r n ^ k ≤
        ‖f (r n : ℂ)‖ := by
      have hs := hre.summable.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ by
        rw [hterm_eq k]; exact mul_nonneg (by positivity) (pow_nonneg (hr_nn n) k)
      rw [hre.tsum_eq] at hs
      exact (Finset.sum_congr rfl fun k _ ↦ (hterm_eq k).symm).trans_le
        (hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    have hrn_pow : Real.exp (-1) ≤ r n ^ n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [Real.exp_le_one_iff]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have h1inv_pos : 0 < 1 + (n : ℝ)⁻¹ := by positivity
        have hexp_inv : (Real.exp (n : ℝ)⁻¹)⁻¹ ≤ r n := by
          rw [show r n = (1 + (n : ℝ)⁻¹)⁻¹ by dsimp [r]; field_simp [hn_pos.ne']; ring]
          exact inv_anti₀ h1inv_pos (by linarith [Real.add_one_le_exp (n : ℝ)⁻¹])
        calc Real.exp (-1) = (Real.exp (-(n : ℝ)⁻¹)) ^ n := by
              rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
          _ = ((Real.exp (n : ℝ)⁻¹)⁻¹) ^ n := by rw [Real.exp_neg]
          _ ≤ r n ^ n := pow_le_pow_left₀ (by positivity) hexp_inv n
    have hterm_ge : ∀ k ∈ Finset.range (n + 1),
        Real.exp (-1) * (n + 1 : ℝ) ^ (-α_exp) ≤ (k + 1 : ℝ) ^ (-α_exp) * r n ^ k := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hc_ge : (n + 1 : ℝ) ^ (-α_exp) ≤ (k + 1 : ℝ) ^ (-α_exp) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hk_le)
          (neg_nonpos.mpr hα_pos.le)
      have hp_ge : Real.exp (-1) ≤ r n ^ k :=
        hrn_pow.trans (pow_le_pow_of_le_one (hr_nn n) (hr_lt n).le hk_le)
      rw [mul_comm (Real.exp (-1))]
      exact mul_le_mul hc_ge hp_ge (by positivity) (by positivity)
    calc Real.exp (-1) * (n + 1 : ℝ) ^ (1 - α_exp)
        = (n + 1 : ℝ) * (Real.exp (-1) * (n + 1 : ℝ) ^ (-α_exp)) := by
          rw [sub_eq_add_neg, Real.rpow_add (by positivity : (0 : ℝ) < n + 1), Real.rpow_one]; ring
      _ = ∑ _k ∈ Finset.range (n + 1), Real.exp (-1) * (n + 1 : ℝ) ^ (-α_exp) := by
          simp [Finset.card_range]
      _ ≤ ∑ k ∈ Finset.range (n + 1), (k + 1 : ℝ) ^ (-α_exp) * r n ^ k :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ‖f (r n : ℂ)‖ := hpart_le
  let c₀ : ℝ := (2 : ℝ)⁻¹ * (Real.exp (-1)) ^ p
  have hc₀_pos : 0 < c₀ := by positivity
  have hwt_lower : ∀ n : ℕ, c₀ * (n + 1 : ℝ)⁻¹ ≤ w n * ‖f (r n : ℂ)‖ ^ p := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfp : (Real.exp (-1)) ^ p * (n + 1 : ℝ) ^ (p / 2) ≤ ‖f (r n : ℂ)‖ ^ p := by
      have h1 := Real.rpow_le_rpow (by positivity) (hf_lower n) hp0.le
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n + 1)] at h1
      have hexp : (1 - α_exp) * p = p / 2 := by dsimp [α_exp, ε]; field_simp [hp0.ne']; ring
      rwa [hexp] at h1
    have hw_ge : (2 : ℝ)⁻¹ * (n + 1 : ℝ) ^ (-2 : ℝ) ≤ w n := by
      dsimp [w]
      have hn2 : (n + 1 : ℝ) * (n + 2 : ℝ) ≤ 2 * (n + 1 : ℝ) ^ 2 := by nlinarith
      calc (2 : ℝ)⁻¹ * (n + 1 : ℝ) ^ (-2 : ℝ)
          = (2 * (n + 1 : ℝ) ^ 2)⁻¹ := by
            rw [Real.rpow_neg (by positivity), Real.rpow_two, mul_inv]
        _ ≤ ((n + 1 : ℝ) * (n + 2 : ℝ))⁻¹ := inv_anti₀ (by positivity) hn2
    have hpow_ge : (n + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ) ^ (p / 2 - 2) := by
      rw [← Real.rpow_neg_one (n + 1 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc c₀ * (n + 1 : ℝ)⁻¹
        ≤ c₀ * (n + 1 : ℝ) ^ (p / 2 - 2) := mul_le_mul_of_nonneg_left hpow_ge hc₀_pos.le
      _ = ((2 : ℝ)⁻¹ * (n + 1 : ℝ) ^ (-2 : ℝ)) *
            ((Real.exp (-1)) ^ p * (n + 1 : ℝ) ^ (p / 2)) := by
          dsimp [c₀]
          rw [show p / 2 - 2 = -2 + p / 2 by ring,
            Real.rpow_add (by positivity : (0 : ℝ) < n + 1)]; ring
      _ ≤ w n * ‖f (r n : ℂ)‖ ^ p := mul_le_mul hw_ge hfp (by positivity) (by positivity)
  have hdiv_top : (∑' n : ℕ, ENNReal.ofReal (c₀ * (n + 1 : ℝ)⁻¹)) = ∞ := by
    by_contra hne
    let u : ℕ → ℝ≥0 := fun n ↦ ⟨c₀ * (n + 1 : ℝ)⁻¹, by positivity⟩
    have hu_eq :
        (fun n : ℕ ↦ (u n : ℝ≥0∞)) = fun n : ℕ ↦ ENNReal.ofReal (c₀ * (n + 1 : ℝ)⁻¹) :=
      funext fun n ↦ ENNReal.ofReal_coe_nnreal.symm
    have hsum_u : Summable u := ENNReal.tsum_coe_ne_top_iff_summable.mp (hu_eq ▸ hne)
    have hsum_r : Summable (fun n : ℕ ↦ c₀ * (n + 1 : ℝ)⁻¹) := NNReal.summable_coe.mpr hsum_u
    have hsum_inv : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
      simpa [hc₀_pos.ne', one_div] using hsum_r.mul_left c₀⁻¹
    exact Real.not_summable_one_div_natCast ((_root_.summable_nat_add_iff 1).mp (by
      simpa [Nat.cast_add, Nat.cast_one] using hsum_inv))
  have hlint_top : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ = ∞ := by
    have hmeas_g : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ p)) :=
      ENNReal.measurable_ofReal.comp ((measurable_lpAnalytic f).norm.pow_const p)
    rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_compl), lintegral_sum_measure]
    have hterm_eq : ∀ n : ℕ,
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p) ∂(ENNReal.ofReal (w n) • Measure.dirac (r n : ℂ)) =
          ENNReal.ofReal (w n * ‖f (r n : ℂ)‖ ^ p) := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ hmeas_g, smul_eq_mul,
        ← ENNReal.ofReal_mul (by dsimp [w]; positivity)]
    simp_rw [hterm_eq]
    exact top_le_iff.mp
      (hdiv_top ▸ tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (hwt_lower n))
  exact ⟨μ, f, hcarl, hμ_compl, hlint_top⟩

/-- **Failure of Carleson sufficiency for $2 < p < \infty$** (Proposition 7.6): for every
$2 < p < \infty$, there exists a Carleson measure $\mu$ on $B(0, 1)$ for which no $C > 0$
satisfies $\int_{B(0, 1)} \|g(z)\|^p \, d\mu \le C \|g\|_p^p$ across all $g \in \ell^p_A$. -/
theorem exists_isDiskCarlesonMeasure_not_exists_bound_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ μ : Measure ℂ, IsDiskCarlesonMeasure μ ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∀ g : LpAnalytic p,
        ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖g z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖g‖ ^ p)) ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∀ g : LpAnalytic p,
        IntegrableOn (fun z : ℂ ↦ ‖g z‖ ^ p) (ball (0 : ℂ) 1) μ ∧
          ∫ z in ball (0 : ℂ) 1, ‖g z‖ ^ p ∂μ ≤ C * ‖g‖ ^ p) := by
  obtain ⟨μ, f, hcarl, _, htop⟩ := exists_isDiskCarlesonMeasure_lintegral_eq_top_of_two_lt hp
  have hno_lin : ¬ ∃ C : ℝ, 0 < C ∧ ∀ g : LpAnalytic p,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖g z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖g‖ ^ p) := by
    rintro ⟨C, _, hC⟩; have hf := hC f; rw [htop] at hf
    exact lt_irrefl ∞ (hf.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨μ, hcarl, hno_lin, fun ⟨C, hC_pos, hC⟩ ↦ hno_lin ⟨C, hC_pos,
    (forall_lintegral_norm_rpow_le_iff_integrableOn_and_integral_le (by linarith) hC_pos.le).mpr
      hC⟩⟩

end CarlesonCounterexampleLargeP

end Papers.arxiv_2210_05823

end
