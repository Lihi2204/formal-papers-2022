module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2211_04406.GaussianLowerBound
public import Papers.arxiv_2211_04406.Preliminaries

import PaperLib.Probability.LargeDeviations.ChiSquaredTail
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Improved Analysis of Spherical Codes

This module formalizes Section 12.4 (`\label{sec:spherical-improved}`), the improved spherical
lower bound (`\label{thm:lb-spherical-improved}`), and the asymptotic rate-list-size remark
(`\label{rk:lb-asymp}`) of `arXiv:2211.04406` under standard Lean axioms, via the thin-shell
truncated Gaussian `Q`, normalizing-constant scaling (`\label{lem:bound-z}`), Gallager's trick,
and Gaussian integration with the rank-one matrix determinant lemma.

## Main declarations

- `Papers.«arxiv-2211.04406».thinShellSet`, `thinShellConst`, `thinShellMeasure`,
  `thinShellConst_asymp`, `tendsto_inv_mul_log_thinShellConst_zero`: thin spherical shell,
  normalizing constant `Z_n` (`\label{eqn:def-zn}`), conditional law `Q`, and `δ / (2 P √(π n))`
  scaling (`\label{lem:bound-z}`).
- `Papers.«arxiv-2211.04406».gallagerMatrix`, `det_gallagerMatrix`, `posDef_gallagerMatrix`,
  `gallagerExponent`, `gallager_exponent_bound`, `gallagerExponent_optimal`: matrix
  `(a + λ) I_L - (λ / L) J_L`, determinant `(a + λ)^{L - 1} a`, Gallager exponent `E(s, λ)`, and
  optimal parameters `(s*, λ*)`.
- `Papers.«arxiv-2211.04406».sphericalImprovedBound`, `lb_spherical_improved`,
  `tendsto_sphericalImprovedBound_atTop`, `sphericalImprovedBound_large_L_gap`,
  `sphericalImprovedBound_two`, `sphericalImprovedBound_at_plotkin`: improved capacity lower bound
  (`\label{thm:lb-spherical-improved}`) and large-`L`, `L = O((1 / ε) log (1 / ε))`, `L = 2`, and
  Plotkin asymptotics (`\label{rk:lb-asymp}`).

## Source correspondence

Corresponds to Section 12 (`\label{thm:lb-spherical-improved}`, `\label{rk:lb-asymp}`) and
Section 12.4 (`\label{sec:spherical-improved}`, `\label{lem:bound-z}`) of `arXiv:2211.04406`.

-/

namespace Papers.arxiv_2211_04406

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

private lemma log_div_le_half {x : ℝ} (hx : 0 < x) : Real.log x / x ≤ 1 / 2 := by
  have hlog := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' two_ne_zero] at hlog
  rw [div_le_iff₀ hx]; linarith [Real.log_le_sub_one_of_pos two_pos]

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h : (3 / 4 : ℝ) ≤ Real.exp (-((1 : ℝ) / 4)) := by
    linarith [Real.add_one_le_exp (-((1 : ℝ) / 4))]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) h 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (-((1 : ℝ) / 4)) = -((1 : ℝ) / 2) by norm_num,
    Real.exp_neg, show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (1 / 2 : ℝ)).le
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (by linarith)

private lemma tendsto_log_natCast_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h; exact h.comp tendsto_natCast_atTop_atTop

public section

/-! ### Thin-Shell Truncated Gaussian `Q` and Normalizing Constant `Z_n` (`\label{lem:bound-z}`) -/

/-- The thin spherical shell `{x ∈ ℝⁿ | n * P - δ ≤ ‖x‖² ≤ n * P}` (`\label{eqn:def-zn}`). -/
def thinShellSet (n : ℕ) (P δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (n : ℝ) * P - δ ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (n : ℝ) * P}

theorem thinShellSet_def (n : ℕ) (P δ : ℝ) :
    thinShellSet n P δ = {x | (n : ℝ) * P - δ ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (n : ℝ) * P} := by rfl

/-- `thinShellSet n P δ` is a closed (hence Borel measurable) subset of `ℝⁿ`. -/
theorem measurableSet_thinShellSet (n : ℕ) (P δ : ℝ) : MeasurableSet (thinShellSet n P δ) := by
  rw [thinShellSet_def]
  exact ((isClosed_le continuous_const (continuous_norm.pow 2)).inter
    (isClosed_le (continuous_norm.pow 2) continuous_const)).measurableSet

/-- Every vector in `thinShellSet n P δ` lies in `closedBall 0 √(n * P)`. -/
theorem thinShellSet_subset_closedBall (n : ℕ) (P δ : ℝ) :
    thinShellSet n P δ ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) := fun _ hx ↦ by
  rw [thinShellSet_def, mem_ofPred_eq] at hx
  rw [mem_closedBall, dist_zero_right]; exact Real.le_sqrt_of_sq_le hx.2

/-- Normalizing constant `Z_n` (`\label{eqn:def-zn}`): `N(0, P I_n)` mass of `thinShellSet`. -/
noncomputable def thinShellConst (n : ℕ) (P δ : ℝ) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • 1)).real (thinShellSet n P δ)

theorem thinShellConst_def (n : ℕ) (P δ : ℝ) : thinShellConst n P δ =
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • 1)).real (thinShellSet n P δ) := by
  rfl

/-- Exact chi-squared representation: for `P > 0`, `Z_n = P(χ²(n) ∈ [n - δ / P, n])`. -/
theorem thinShellConst_eq_chiSquared (n : ℕ) {P : ℝ} (hP : 0 < P) (δ : ℝ) :
    thinShellConst n P δ = (chiSquaredMeasure n).real (Icc ((n : ℝ) - δ / P) (n : ℝ)) := by
  have hlaw := hasLaw_inv_mul_norm_sq_multivariateGaussian n hP
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ P⁻¹ * ‖x‖ ^ 2) ⁻¹'
      Icc ((n : ℝ) - δ / P) (n : ℝ) = thinShellSet n P δ := by
    ext x; simp only [mem_preimage, mem_Icc, thinShellSet_def, mem_ofPred_eq]
    rw [inv_mul_eq_div, le_div_iff₀' hP, div_le_iff₀' hP,
      show P * ((n : ℝ) - δ / P) = (n : ℝ) * P - δ by field_simp [hP.ne'], mul_comm P (n : ℝ)]
  rw [thinShellConst_def, Measure.real, Measure.real, ← hlaw.map_eq,
    Measure.map_apply (by fun_prop) measurableSet_Icc, hpre]

/-- For `1 ≤ n`, `P > 0`, and `δ > 0`, `Z_n = thinShellConst n P δ` is strictly positive. -/
theorem thinShellConst_pos {n : ℕ} (hn : 1 ≤ n) {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) :
    0 < thinShellConst n P δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set a : ℝ := max ((n : ℝ) - δ / P) ((n : ℝ) / 2)
  have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hn_pos) (le_max_right _ _)
  have ha_lt : a < (n : ℝ) := max_lt (by linarith [div_pos hδ hP]) (half_lt_self hn_pos)
  let b : ℝ := if (n : ℝ) < 2 then (n : ℝ) else a
  have hb_pos : 0 < b := by dsimp only [b]; split_ifs <;> positivity
  let c : ℝ := b ^ ((n : ℝ) / 2 - 1) * Real.exp (-((n : ℝ) / 2)) /
    ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))
  have hc_pos : 0 < c := div_pos (mul_pos (Real.rpow_pos_of_pos hb_pos _) (Real.exp_pos _))
    (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (half_pos hn_pos)))
  have hpdf_ge : ∀ x ∈ Icc a (n : ℝ), c ≤ chiSquaredPDFReal (n : ℝ) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    rw [chiSquaredPDFReal_of_nonneg hx_pos.le]
    refine div_le_div_of_nonneg_right (mul_le_mul ?_ (Real.exp_le_exp.2 (by linarith [hx.2]))
      (Real.exp_pos _).le (Real.rpow_nonneg hx_pos.le _)) (by positivity)
    dsimp only [b]; split_ifs with hn2
    · rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right
        (Real.log_le_log hx_pos hx.2) (by linarith))
    · exact Real.rpow_le_rpow ha_pos.le hx.1 (by linarith)
  have _ : IsProbabilityMeasure (chiSquaredMeasure (n : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  have hint : IntegrableOn (chiSquaredPDFReal (n : ℝ)) (Icc a (n : ℝ)) volume := by
    refine ⟨(measurable_chiSquaredPDFReal _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ chiSquaredPDFReal_nonneg hn_pos.le x)]
    have hlint : ∫⁻ x in Icc a (n : ℝ), ENNReal.ofReal (chiSquaredPDFReal (n : ℝ) x) =
        chiSquaredMeasure (n : ℝ) (Icc a (n : ℝ)) := by
      rw [chiSquaredMeasure_eq_withDensity hn_pos, withDensity_apply _ measurableSet_Icc]
      simp_rw [chiSquaredPDF_eq_ofReal]
    exact hlint ▸ measure_lt_top _ _
  have hlow := setIntegral_mono_on (integrableOn_const (by simp)) hint measurableSet_Icc hpdf_ge
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_pos.2 ha_lt).le] at hlow
  rw [thinShellConst_eq_chiSquared n hP δ]
  exact lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (sub_pos.2 ha_lt) hc_pos)
    (hlow.trans (ProbabilityTheory.chiSquaredMeasure_real_eq_setIntegral hn_pos
      measurableSet_Icc).symm.le)) (measureReal_mono (Icc_subset_Icc_left (le_max_left _ _)))

/-- Polynomial scaling of `Z_n` (`\label{lem:bound-z}`): for `P > 0` and `δ > 0`,
`Z_n / (δ / (2 * P * √(π * n))) → 1` as `n → ∞`. -/
theorem thinShellConst_asymp {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ thinShellConst n P δ / (δ / (2 * P * Real.sqrt (Real.pi * (n : ℝ)))))
      atTop (nhds 1) := by
  refine (ProbabilityTheory.tendsto_chiSquaredMeasure_Icc_asymp (div_pos hδ hP)).congr fun n ↦ ?_
  rw [thinShellConst_eq_chiSquared n hP δ]; congr 1; field_simp [hP.ne']

/-- Because `Z_n` decays polynomially, `n⁻¹ * log Z_n → 0` as `n → ∞`. -/
theorem tendsto_inv_mul_log_thinShellConst_zero {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (thinShellConst n P δ)) atTop (nhds 0) := by
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      Real.log (thinShellConst n P δ / (δ / (2 * P * Real.sqrt (Real.pi * (n : ℝ))))))
      atTop (nhds 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp (thinShellConst_asymp hP hδ)
    rw [Real.log_one] at hlog
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlog
  have hconst : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (δ / (2 * P))) atTop (nhds 0) := by
    simpa [inv_mul_eq_div] using
      (tendsto_const_nhds (x := Real.log (δ / (2 * P)))).div_atTop tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Real.sqrt (Real.pi * (n : ℝ))))
      atTop (nhds 0) := by
    have h2 := (tendsto_const_nhds (x := Real.log Real.pi)).div_atTop tendsto_natCast_atTop_atTop
    refine (show Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) *
        (Real.log Real.pi / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) by
      simpa using (h2.add tendsto_log_natCast_div_atTop).const_mul (1 / 2 : ℝ)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Real.log_sqrt (by positivity), Real.log_mul Real.pi_pos.ne' hn_pos.ne']; ring
  refine (show Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log (thinShellConst n P δ / (δ / (2 * P * Real.sqrt (Real.pi * (n : ℝ))))) +
      (n : ℝ)⁻¹ * Real.log (δ / (2 * P)) -
      (n : ℝ)⁻¹ * Real.log (Real.sqrt (Real.pi * (n : ℝ)))) atTop (nhds 0) by
    simpa using (hratio.add hconst).sub hsqrt).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hz_pos : 0 < thinShellConst n P δ := thinShellConst_pos hn hP hδ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.log_div hz_pos.ne' (by positivity), show δ / (2 * P * Real.sqrt (Real.pi * (n : ℝ))) =
      (δ / (2 * P)) / Real.sqrt (Real.pi * (n : ℝ)) by ring,
    Real.log_div (by positivity) (Real.sqrt_pos.2 (by positivity)).ne']
  ring

/-- Thin-shell truncated Gaussian `Q` (`\label{sec:spherical-improved}`). -/
noncomputable def thinShellMeasure (n : ℕ) (P δ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • 1))[|thinShellSet n P δ]

theorem thinShellMeasure_def (n : ℕ) (P δ : ℝ) : thinShellMeasure n P δ =
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P • 1))[|thinShellSet n P δ] := by rfl

/-- `thinShellMeasure n P δ` is a probability measure for `1 ≤ n`, `P > 0`, and `δ > 0`. -/
theorem isProbabilityMeasure_thinShellMeasure {n : ℕ} (hn : 1 ≤ n) {P δ : ℝ}
    (hP : 0 < P) (hδ : 0 < δ) : IsProbabilityMeasure (thinShellMeasure n P δ) := by
  rw [thinShellMeasure_def]
  refine ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ (thinShellConst_pos hn hP hδ).ne' ?_
  rw [thinShellConst_def, Measure.real, h0, ENNReal.toReal_zero]

/-- `thinShellMeasure n P δ` assigns zero mass to `(closedBall 0 √(n * P))ᶜ`. -/
theorem thinShellMeasure_compl_closedBall_eq_zero (n : ℕ) (P δ : ℝ) :
    thinShellMeasure n P δ (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ = 0 := by
  rw [thinShellMeasure_def, ProbabilityTheory.cond_apply (measurableSet_thinShellSet n P δ),
    Set.disjoint_iff_inter_eq_empty.1
      (Set.disjoint_compl_right_iff_subset.2 (thinShellSet_subset_closedBall n P δ)),
    measure_empty, mul_zero]

/-! ### Gallager's Matrix, Determinant, and Tail Exponent (`\label{sec:spherical-improved}`) -/

/-- The `L × L` matrix `(a + λ) I_L - (λ / L) J_L = a I_L + λ A` (`\label{eqn:int-tbd}`). -/
noncomputable def gallagerMatrix (L : ℕ) (a lam : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  (a + lam) • (1 : Matrix (Fin L) (Fin L) ℝ) - (lam / (L : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))

theorem gallagerMatrix_def (L : ℕ) (a lam : ℝ) : gallagerMatrix L a lam =
    (a + lam) • (1 : Matrix (Fin L) (Fin L) ℝ) -
      (lam / (L : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

/-- Decomposition `gallagerMatrix L a λ = a • I_L + λ • centeringMatrix L`. -/
theorem gallagerMatrix_eq_add_centeringMatrix (L : ℕ) (a lam : ℝ) : gallagerMatrix L a lam =
    a • (1 : Matrix (Fin L) (Fin L) ℝ) + lam • centeringMatrix L := by
  rw [gallagerMatrix_def, centeringMatrix_def, smul_sub, smul_smul, div_eq_mul_inv, add_smul]; abel

/-- Quadratic form of `gallagerMatrix`: `⟪x, M x⟫ = a * ‖x‖² + λ * ⟪x, A x⟫`. -/
theorem gallagerMatrix_quadForm (L : ℕ) (a lam : ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    ⟪x, (gallagerMatrix L a lam).toEuclideanLin x⟫ =
      a * ‖x‖ ^ 2 + lam * ⟪x, (centeringMatrix L).toEuclideanLin x⟫ := by
  rw [gallagerMatrix_eq_add_centeringMatrix, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
  have hone : (1 : Matrix (Fin L) (Fin L) ℝ).toEuclideanLin x = x := by
    change Matrix.toLpLin 2 2 (1 : Matrix (Fin L) (Fin L) ℝ) x = x; simp
  rw [hone, real_inner_self_eq_norm_sq]

/-- For `a > 0` and `λ ≥ 0`, `gallagerMatrix L a λ` is positive definite. -/
theorem posDef_gallagerMatrix (L : ℕ) {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) :
    (gallagerMatrix L a lam).PosDef := by
  have hsymm : (gallagerMatrix L a lam).IsHermitian := by
    ext i j; simp [gallagerMatrix_def, Matrix.one_apply, eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  let y : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 x
  have hy_ne : y ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hdot : dotProduct (star x) ((gallagerMatrix L a lam).mulVec x) =
      ⟪y, (gallagerMatrix L a lam).toEuclideanLin y⟫ := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdot, gallagerMatrix_quadForm]
  linarith [mul_pos ha (sq_pos_of_pos (norm_pos_iff.2 hy_ne)),
    mul_nonneg hlam (centeringMatrix_quadForm_nonneg L y)]

/-- Exact determinant of `gallagerMatrix` (`\label{eqn:int-result}`, `\label{lem:sherman-morrison}`)
for `1 ≤ L`, `a > 0`, and `λ ≥ 0`: `det ((a + λ) I_L - (λ / L) J_L) = (a + λ) ^ (L - 1) * a`. -/
theorem det_gallagerMatrix {L : ℕ} (hL : 1 ≤ L) {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) :
    (gallagerMatrix L a lam).det = (a + lam) ^ (L - 1) * a := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set b : ℝ := a + lam
  have hb_pos : 0 < b := by linarith
  let D : Matrix (Fin L) (Fin L) ℝ := b • (1 : Matrix (Fin L) (Fin L) ℝ)
  have hD_det : D.det = b ^ L := by simp [D]
  have hD_unit : IsUnit D :=
    (Matrix.isUnit_iff_isUnit_det D).2 (hD_det ▸ isUnit_iff_ne_zero.2 (pow_ne_zero L hb_pos.ne'))
  have hD_inv : D⁻¹ = b⁻¹ • (1 : Matrix (Fin L) (Fin L) ℝ) := Matrix.inv_eq_right_inv (by
    dsimp [D]; rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul, inv_mul_cancel₀ hb_pos.ne',
      one_smul])
  let u : Fin L → ℝ := fun _ ↦ -(lam / (L : ℝ))
  let v : Fin L → ℝ := fun _ ↦ 1
  have hEq : gallagerMatrix L a lam = D + Matrix.vecMulVec u v := by
    ext i j; simp [gallagerMatrix_def, D, b, u, v, Matrix.vecMulVec_apply, sub_eq_add_neg]
  rw [hEq, matrix_det_add_vecMulVec hD_unit u v, hD_det, hD_inv]
  have hdot : dotProduct v ((b⁻¹ • (1 : Matrix (Fin L) (Fin L) ℝ)).mulVec u) = -(lam / b) := by
    simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, u, v,
      one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hL0, hb_pos.ne']
  rw [hdot, show b ^ L = b ^ (L - 1) * b by conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ],
    show (1 + -(lam / b)) * (b ^ (L - 1) * b) = b ^ (L - 1) * (b - lam) by
      field_simp [hb_pos.ne']; ring]
  dsimp only [b]; ring

/-- Single-coordinate Gaussian integral (`\label{eqn:integral-sph-improved}`,
`\label{eqn:int-result}`): for `1 ≤ L`, `s < 1 / (2 * P)`, and `0 ≤ λ`,
`∫ x : ℝ^L, exp ((-1/(2P) + s) ‖x‖² - λ ⟪x, A x⟫) = √(π^L / ((1/(2P) - s + λ)^{L-1} (1/(2P) - s)))`.
-/
theorem gaussian_integral_gallager {L : ℕ} (hL : 1 ≤ L) {P s lam : ℝ}
    (hs : s < 1 / (2 * P)) (hlam : 0 ≤ lam) :
    (∫ x : EuclideanSpace ℝ (Fin L), Real.exp ((-1 / (2 * P) + s) * ‖x‖ ^ 2 -
        lam * ⟪x, (centeringMatrix L).toEuclideanLin x⟫)) =
      Real.sqrt (Real.pi ^ L / ((1 / (2 * P) - s + lam) ^ (L - 1) * (1 / (2 * P) - s))) := by
  have ha : 0 < 1 / (2 * P) - s := sub_pos.2 hs
  have hfun : (fun x : EuclideanSpace ℝ (Fin L) ↦ Real.exp ((-1 / (2 * P) + s) * ‖x‖ ^ 2 -
        lam * ⟪x, (centeringMatrix L).toEuclideanLin x⟫)) =
      fun x ↦ Real.exp (-⟪x, (gallagerMatrix L (1 / (2 * P) - s) lam).toEuclideanLin x⟫) := by
    funext x; congr 1; rw [gallagerMatrix_quadForm]; ring
  rw [hfun, gaussian_integral_posDef (posDef_gallagerMatrix L ha hlam),
    det_gallagerMatrix hL ha hlam]

/-- The Gallager tail exponent `E(s, λ)` from `\label{sec:spherical-improved}` (line 1850). -/
noncomputable def gallagerExponent (P N : ℝ) (L : ℕ) (s lam : ℝ) : ℝ :=
  -lam * (L : ℝ) * N + s * (L : ℝ) * P + (1 / 2) * Real.log (1 / (2 * P) - s) +
    (((L : ℝ) - 1) / 2) * Real.log (1 / (2 * P) - s + lam) + ((L : ℝ) / 2) * Real.log (2 * P)

theorem gallagerExponent_def (P N : ℝ) (L : ℕ) (s lam : ℝ) : gallagerExponent P N L s lam =
    -lam * (L : ℝ) * N + s * (L : ℝ) * P + (1 / 2) * Real.log (1 / (2 * P) - s) +
      (((L : ℝ) - 1) / 2) * Real.log (1 / (2 * P) - s + lam) +
      ((L : ℝ) / 2) * Real.log (2 * P) := by rfl

end

private lemma integrable_and_integral_gallager_coord {L : ℕ} (hL1 : 1 ≤ L) {P s lam : ℝ}
    (hP : 0 < P) (hs : s < 1 / (2 * P)) (hlam : 0 ≤ lam) :
    let G : EuclideanSpace ℝ (Fin L) → ℝ := fun z ↦
      Real.exp (s * ‖z‖ ^ 2 - lam * ⟪z, (centeringMatrix L).toEuclideanLin z⟫)
    Integrable G (multivariateGaussian 0 (P • 1)) ∧
      (∫ z, G z ∂multivariateGaussian 0 (P • 1)) =
        Real.exp (-(1 / 2) * Real.log (1 / (2 * P) - s) -
          (((L : ℝ) - 1) / 2) * Real.log (1 / (2 * P) - s + lam) -
          ((L : ℝ) / 2) * Real.log (2 * P)) := by
  dsimp only
  set G : EuclideanSpace ℝ (Fin L) → ℝ := fun z ↦
    Real.exp (s * ‖z‖ ^ 2 - lam * ⟪z, (centeringMatrix L).toEuclideanLin z⟫)
  have ha : 0 < 1 / (2 * P) - s := sub_pos.2 hs
  have hb_pos : 0 < 1 / (2 * P) - s + lam := by linarith
  have hP_posDef : (P • (1 : Matrix (Fin L) (Fin L) ℝ)).PosDef := Matrix.PosDef.one.smul hP
  have hinvP : (P • (1 : Matrix (Fin L) (Fin L) ℝ))⁻¹ = P⁻¹ • (1 : Matrix (Fin L) (Fin L) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul, inv_mul_cancel₀ hP.ne', one_smul])
  have hpdf_G : ∀ z : EuclideanSpace ℝ (Fin L),
      multivariateGaussianPDFReal 0 (P • 1) z * G z = (Real.sqrt (2 * Real.pi * P))⁻¹ ^ L *
        Real.exp ((-1 / (2 * P) + s) * ‖z‖ ^ 2 -
          lam * ⟪z, (centeringMatrix L).toEuclideanLin z⟫) := fun z ↦ by
    rw [multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, sub_zero, Matrix.det_smul, Matrix.det_one, mul_one, hinvP]
    have hone : (P⁻¹ • (1 : Matrix (Fin L) (Fin L) ℝ)).toEuclideanLin z = P⁻¹ • z := by
      rw [map_smul, LinearMap.smul_apply]
      change P⁻¹ • Matrix.toLpLin 2 2 (1 : Matrix (Fin L) (Fin L) ℝ) z = P⁻¹ • z
      rw [Matrix.toLpLin_one]; rfl
    have hinner : -⟪z, (P⁻¹ • (1 : Matrix (Fin L) (Fin L) ℝ)).toEuclideanLin z⟫ / 2 =
        -(1 / (2 * P)) * ‖z‖ ^ 2 := by rw [hone, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hpref : (2 * Real.pi) ^ (-(L : ℝ) / 2) * (P ^ L) ^ (-(1 : ℝ) / 2) =
        (Real.sqrt (2 * Real.pi * P))⁻¹ ^ L := by
      rw [← Real.rpow_natCast P L, ← Real.rpow_mul hP.le,
        show (L : ℝ) * (-(1 : ℝ) / 2) = -(L : ℝ) / 2 by ring,
        ← Real.mul_rpow (by positivity) hP.le, Real.sqrt_eq_rpow,
        ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    dsimp only [G]; rw [hinner, hpref, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_leb : Integrable (fun z : EuclideanSpace ℝ (Fin L) ↦
      Real.exp ((-1 / (2 * P) + s) * ‖z‖ ^ 2 -
        lam * ⟪z, (centeringMatrix L).toEuclideanLin z⟫)) volume := by
    by_contra hnot
    have hzero := integral_undef hnot
    rw [gaussian_integral_gallager hL1 hs hlam] at hzero
    exact (Real.sqrt_pos.2 (div_pos (pow_pos Real.pi_pos L)
      (mul_pos (pow_pos hb_pos _) ha))).ne' hzero
  have hfn_int : (fun z ↦ (multivariateGaussianPDF 0 (P • 1) z).toReal • G z) =
      fun z ↦ (Real.sqrt (2 * Real.pi * P))⁻¹ ^ L * Real.exp ((-1 / (2 * P) + s) * ‖z‖ ^ 2 -
        lam * ⟪z, (centeringMatrix L).toEuclideanLin z⟫) :=
    funext fun z ↦ by rw [toReal_multivariateGaussianPDF, smul_eq_mul, hpdf_G]
  have hint_G : Integrable G (multivariateGaussian 0 (P • 1)) := by
    rw [multivariateGaussian_eq_withDensity hP_posDef 0, integrable_withDensity_iff (by fun_prop)
      (ae_of_all _ fun z ↦ multivariateGaussianPDF_lt_top 0 (P • 1) z),
      show (fun z ↦ G z * (multivariateGaussianPDF 0 (P • 1) z).toReal) =
        fun z ↦ (multivariateGaussianPDF 0 (P • 1) z).toReal • G z from
        funext fun _ ↦ mul_comm _ _, hfn_int]
    exact hint_leb.const_mul _
  refine ⟨hint_G, ?_⟩
  rw [multivariateGaussian_eq_withDensity hP_posDef 0,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun z ↦ multivariateGaussianPDF_lt_top 0 (P • 1) z),
    hfn_int, integral_const_mul, gaussian_integral_gallager hL1 hs hlam]
  have hbase_pos : 0 < (Real.sqrt (2 * Real.pi * P))⁻¹ ^ L *
      Real.sqrt (Real.pi ^ L / ((1 / (2 * P) - s + lam) ^ (L - 1) * (1 / (2 * P) - s))) :=
    mul_pos (pow_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) L)
      (Real.sqrt_pos.2 (div_pos (pow_pos Real.pi_pos L) (mul_pos (pow_pos hb_pos _) ha)))
  rw [← Real.exp_log hbase_pos]; congr 1
  rw [Real.log_mul (pow_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) L).ne'
      (Real.sqrt_pos.2 (div_pos (pow_pos Real.pi_pos L) (mul_pos (pow_pos hb_pos _) ha))).ne',
    Real.log_pow, Real.log_inv, Real.log_sqrt (by positivity),
    show 2 * Real.pi * P = Real.pi * (2 * P) by ring, Real.log_mul Real.pi_pos.ne' (by positivity),
    Real.log_sqrt (div_pos (pow_pos Real.pi_pos L) (mul_pos (pow_pos hb_pos _) ha)).le,
    Real.log_div (pow_pos Real.pi_pos L).ne' (mul_pos (pow_pos hb_pos _) ha).ne',
    Real.log_pow, Real.log_mul (pow_pos hb_pos _).ne' ha.ne', Real.log_pow,
    Nat.cast_sub hL1, Nat.cast_one]
  ring

public section

/-- Gallager's non-asymptotic upper bound on the average-radius error probability under `Q^{⊗ L}`
(`\label{eqn:gallager-trick}`, `\label{eqn:gallager-trick-err-event}`, `\label{eqn:int-in-paren}`,
`\label{eqn:int-result}`): for `1 ≤ n`, `2 ≤ L`, `0 < P`, `0 < δ`, `0 ≤ s < 1 / (2 * P)`, and
`0 ≤ λ`, `Q^{⊗ L}(avgRadSq X ≤ n N) ≤ Z_n^{-L} exp(L s δ) exp(-n E(s, λ))`. -/
theorem gallager_exponent_bound {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L) {P N δ s lam : ℝ}
    (hP : 0 < P) (hδ : 0 < δ) (hs0 : 0 ≤ s) (hs : s < 1 / (2 * P)) (hlam : 0 ≤ lam) :
    (Measure.pi fun _ : Fin L ↦ thinShellMeasure n P δ).real {x | avgRadSq x ≤ (n : ℝ) * N} ≤
      (thinShellConst n P δ)⁻¹ ^ L * Real.exp ((L : ℝ) * s * δ) *
        Real.exp (-(n : ℝ) * gallagerExponent P N L s lam) := by
  have hL1 : 1 ≤ L := by omega
  let γn : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian 0 (P • 1)
  let γL : Measure (EuclideanSpace ℝ (Fin L)) := multivariateGaussian 0 (P • 1)
  let S : Set (EuclideanSpace ℝ (Fin n)) := thinShellSet n P δ
  have hS_meas : MeasurableSet S := measurableSet_thinShellSet n P δ
  have hz_pos : 0 < thinShellConst n P δ := thinShellConst_pos hn hP hδ
  let E_set : Set (Fin L → EuclideanSpace ℝ (Fin n)) := {x | avgRadSq x ≤ (n : ℝ) * N}
  have hE_meas : MeasurableSet E_set := measurableSet_le (measurable_avgRadSq n L) measurable_const
  have hprod_cond : (Measure.pi fun _ : Fin L ↦ thinShellMeasure n P δ).real E_set =
      (thinShellConst n P δ)⁻¹ ^ L *
        (Measure.pi fun _ : Fin L ↦ γn).real ((Set.univ.pi fun _ : Fin L ↦ S) ∩ E_set) := by
    have _ : IsProbabilityMeasure (thinShellMeasure n P δ) :=
      isProbabilityMeasure_thinShellMeasure hn hP hδ
    have hmeas_eq : (γn S)⁻¹ ^ L • (Measure.pi fun _ : Fin L ↦ γn).restrict
        (Set.univ.pi fun _ : Fin L ↦ S) = Measure.pi fun _ : Fin L ↦ thinShellMeasure n P δ := by
      symm; refine Measure.pi_eq fun t ht ↦ ?_
      rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi ht), ← Set.pi_inter_distrib,
        Measure.pi_pi, smul_eq_mul, show ((γn S)⁻¹) ^ L = ∏ _ : Fin L, (γn S)⁻¹ by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [thinShellMeasure_def, ProbabilityTheory.cond_apply hS_meas γn (t i), Set.inter_comm]
    rw [Measure.real, ← hmeas_eq, smul_apply, Measure.restrict_apply hE_meas, Set.inter_comm,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ← Measure.real,
      ← thinShellConst_def, Measure.real]
  rw [hprod_cond, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.2 hz_pos.le) L)
  obtain ⟨hint_G, heval_G⟩ := integrable_and_integral_gallager_coord hL1 hP hs hlam
  let G : EuclideanSpace ℝ (Fin L) → ℝ := fun z ↦
    Real.exp (s * ‖z‖ ^ 2 - lam * ⟪z, (centeringMatrix L).toEuclideanLin z⟫)
  let F : (Fin L → EuclideanSpace ℝ (Fin n)) → ℝ := fun x ↦
    Real.exp ((L : ℝ) * s * δ + lam * (L : ℝ) * (n : ℝ) * N - s * (L : ℝ) * (n : ℝ) * P) *
      ∏ j : Fin n, G (coordCol x j)
  have hmp_col := measurePreserving_coordCol_multivariateGaussian n L hP
  have hint_prod : Integrable (fun y : Fin n → EuclideanSpace ℝ (Fin L) ↦ ∏ j : Fin n, G (y j))
      (Measure.pi fun _ : Fin n ↦ γL) := Integrable.fintype_prod (f := fun _ ↦ G) fun _ ↦ hint_G
  have hint_F : Integrable F (Measure.pi fun _ : Fin L ↦ γn) :=
    (hmp_col.integrable_comp_of_integrable hint_prod).const_mul _
  have hind_le : ∀ x : Fin L → EuclideanSpace ℝ (Fin n),
      ((Set.univ.pi fun _ : Fin L ↦ S) ∩ E_set).indicator (fun _ ↦ (1 : ℝ)) x ≤ F x := fun x ↦ by
    by_cases hx : x ∈ (Set.univ.pi fun _ : Fin L ↦ S) ∩ E_set
    · rw [Set.indicator_of_mem hx]
      have hsum_norm : (L : ℝ) * ((n : ℝ) * P - δ) ≤ ∑ j : Fin n, ‖coordCol x j‖ ^ 2 := by
        rw [sum_norm_sq_coordCol_eq, show (L : ℝ) * ((n : ℝ) * P - δ) =
          ∑ _ : Fin L, ((n : ℝ) * P - δ) by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]]
        exact Finset.sum_le_sum fun i _ ↦ (hx.1 i (Set.mem_univ i)).1
      have hrad : ∑ j : Fin n,
          ⟪coordCol x j, (centeringMatrix L).toEuclideanLin (coordCol x j)⟫ ≤
            (L : ℝ) * (n : ℝ) * N := by
        rw [← mul_avgRadSq_eq_sum_centeringMatrix hL1 x]
        have h1 : avgRadSq x ≤ (n : ℝ) * N := hx.2
        nlinarith
      dsimp only [F, G]; rw [← Real.exp_sum, ← Real.exp_add]
      refine Real.one_le_exp ?_
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left hsum_norm hs0, mul_le_mul_of_nonneg_left hrad hlam]
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
  have hmeas_inter : MeasurableSet ((Set.univ.pi fun _ : Fin L ↦ S) ∩ E_set) :=
    (MeasurableSet.univ_pi fun _ ↦ hS_meas).inter hE_meas
  have hprob_le : (Measure.pi fun _ : Fin L ↦ γn).real
      ((Set.univ.pi fun _ : Fin L ↦ S) ∩ E_set) ≤ ∫ x, F x ∂(Measure.pi fun _ : Fin L ↦ γn) := by
    have hle := integral_mono ((integrable_const (1 : ℝ)).indicator hmeas_inter) hint_F hind_le
    rwa [integral_indicator_const _ hmeas_inter, smul_eq_mul, mul_one] at hle
  have hint_F_eval : ∫ x, F x ∂(Measure.pi fun _ : Fin L ↦ γn) =
      Real.exp ((L : ℝ) * s * δ + lam * (L : ℝ) * (n : ℝ) * N - s * (L : ℝ) * (n : ℝ) * P) *
        (∫ z, G z ∂γL) ^ n := by
    dsimp only [F]; rw [integral_const_mul]; congr 1
    have hae : AEStronglyMeasurable
        (fun y : Fin n → EuclideanSpace ℝ (Fin L) ↦ ∏ j : Fin n, G (y j))
        ((Measure.pi fun _ : Fin L ↦ γn).map (fun x j ↦ coordCol x j)) := by
      rw [hmp_col.map_eq]; exact hint_prod.aestronglyMeasurable
    rw [← integral_map hmp_col.measurable.aemeasurable hae, hmp_col.map_eq,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun _ ↦ G)]
    simp [γL]
  calc (Measure.pi fun _ : Fin L ↦ γn).real ((Set.univ.pi fun _ : Fin L ↦ S) ∩ E_set)
      ≤ ∫ x, F x ∂(Measure.pi fun _ : Fin L ↦ γn) := hprob_le
    _ = Real.exp ((L : ℝ) * s * δ + lam * (L : ℝ) * (n : ℝ) * N - s * (L : ℝ) * (n : ℝ) * P) *
          (∫ z, G z ∂γL) ^ n := hint_F_eval
    _ = Real.exp ((L : ℝ) * s * δ) * Real.exp (-(n : ℝ) * gallagerExponent P N L s lam) := by
      change _ * (∫ z, G z ∂multivariateGaussian 0 (P • 1)) ^ n = _
      rw [heval_G, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, gallagerExponent_def]
      congr 1; ring

/-- Optimal Gallager parameters `s*` and `λ*` (`\label{sec:spherical-improved}`, lines 1856–1857)
satisfy `0 ≤ s* < 1 / (2 P)`, `0 ≤ λ*`, and evaluate `gallagerExponent P N L s* λ*` to
`((L - 1) / 2) log (((L - 1) P) / (L N)) + (1 / 2) log (P / (L (P - N)))`. -/
theorem gallagerExponent_optimal {P N : ℝ} {L : ℕ} (hL : 2 ≤ L) (hP : 0 < P) (hN : 0 < N)
    (hNP : N / P ≤ ((L : ℝ) - 1) / (L : ℝ)) :
    let sOpt : ℝ := (1 / 2) * (1 / P - 1 / ((L : ℝ) * (P - N)))
    let lamOpt : ℝ := ((L : ℝ) - 1) / (2 * (L : ℝ) * N) - 1 / (2 * P) + sOpt
    0 ≤ sOpt ∧ sOpt < 1 / (2 * P) ∧ 0 ≤ lamOpt ∧
      gallagerExponent P N L sOpt lamOpt =
        (((L : ℝ) - 1) / 2) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) +
          (1 / 2) * Real.log (P / ((L : ℝ) * (P - N))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL]
  have hLN_le : (L : ℝ) * N ≤ ((L : ℝ) - 1) * P := by linarith [(div_le_div_iff₀ hP hL_pos).1 hNP]
  have hPmN_pos : 0 < P - N := by nlinarith
  dsimp only
  set sOpt : ℝ := (1 / 2) * (1 / P - 1 / ((L : ℝ) * (P - N)))
  set lamOpt : ℝ := ((L : ℝ) - 1) / (2 * (L : ℝ) * N) - 1 / (2 * P) + sOpt
  have hs0 : 0 ≤ sOpt :=
    mul_nonneg (by norm_num) (sub_nonneg.2 (one_div_le_one_div_of_le hP (by linarith)))
  have h1 : 1 / (2 * P) - sOpt = 1 / (2 * (L : ℝ) * (P - N)) := by
    dsimp only [sOpt]; field_simp [hP.ne', hL_pos.ne', hPmN_pos.ne']; ring
  have hs_lt : sOpt < 1 / (2 * P) := sub_pos.1 (h1 ▸ by positivity)
  have hlam0 : 0 ≤ lamOpt := by
    rw [show lamOpt = (((L : ℝ) - 1) * P - (L : ℝ) * N) / (2 * (L : ℝ) * N * (P - N)) by
      dsimp only [lamOpt, sOpt]; field_simp [hP.ne', hN.ne', hL_pos.ne', hPmN_pos.ne']; ring]
    exact div_nonneg (by linarith) (by positivity)
  refine ⟨hs0, hs_lt, hlam0, ?_⟩
  have h2 : 1 / (2 * P) - sOpt + lamOpt = ((L : ℝ) - 1) / (2 * (L : ℝ) * N) := by
    dsimp only [lamOpt]; ring
  have hlin : -lamOpt * (L : ℝ) * N + sOpt * (L : ℝ) * P = 0 := by
    dsimp only [lamOpt, sOpt]; field_simp [hP.ne', hN.ne', hL_pos.ne', hPmN_pos.ne']; ring
  have hlog1 : Real.log (1 / (2 * (L : ℝ) * (P - N))) =
      Real.log (P / ((L : ℝ) * (P - N))) - Real.log (2 * P) := by
    rw [show (1 : ℝ) / (2 * (L : ℝ) * (P - N)) = (P / ((L : ℝ) * (P - N))) / (2 * P) by
      field_simp [hP.ne', hL_pos.ne', hPmN_pos.ne'], Real.log_div (by positivity) (by positivity)]
  have hlog2 : Real.log (((L : ℝ) - 1) / (2 * (L : ℝ) * N)) =
      Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) - Real.log (2 * P) := by
    rw [show ((L : ℝ) - 1) / (2 * (L : ℝ) * N) =
        (((L : ℝ) - 1) * P / ((L : ℝ) * N)) / (2 * P) by field_simp [hP.ne', hN.ne', hL_pos.ne'],
      Real.log_div (by positivity) (by positivity)]
  rw [gallagerExponent_def, h2, h1, hlin, zero_add, hlog1, hlog2]; ring

/-! ### Improved Spherical Lower Bound and Large-`L` Asymptotics -/

/-- Improved spherical-code average-radius capacity lower bound
(`\label{eqn:bound-spherical-improved}`). -/
noncomputable def sphericalImprovedBound (P N : ℝ) (L : ℕ) : ℝ :=
  (1 / 2) * (Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) +
    ((L : ℝ) - 1)⁻¹ * Real.log (P / ((L : ℝ) * (P - N))))

theorem sphericalImprovedBound_def (P N : ℝ) (L : ℕ) : sphericalImprovedBound P N L =
    (1 / 2) * (Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) +
      ((L : ℝ) - 1)⁻¹ * Real.log (P / ((L : ℝ) * (P - N)))) := by rfl

/-- At the Plotkin point `N = ((L - 1) / L) * P`, `sphericalImprovedBound P N L = 0`
(`\label{rk:lb-asymp}`). -/
theorem sphericalImprovedBound_at_plotkin {P : ℝ} (hP : 0 < P) {L : ℕ} (hL : 2 ≤ L) :
    sphericalImprovedBound P (((L : ℝ) - 1) / (L : ℝ) * P) L = 0 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL]
  rw [sphericalImprovedBound_def,
    show ((L : ℝ) - 1) * P / ((L : ℝ) * (((L : ℝ) - 1) / (L : ℝ) * P)) = 1 by
      field_simp [hP.ne', hL_pos.ne', hLm1_pos.ne'],
    show P - ((L : ℝ) - 1) / (L : ℝ) * P = P / (L : ℝ) by field_simp [hL_pos.ne']; ring,
    show P / ((L : ℝ) * (P / (L : ℝ))) = 1 by field_simp [hP.ne', hL_pos.ne'], Real.log_one]
  ring

/-- Improved lower bound on `(P, N, L - 1)`-average-radius list-decoding capacity via thin-shell
spherical codes (`\label{thm:lb-spherical-improved}`, `\label{eqn:bound-spherical-improved}`). -/
theorem lb_spherical_improved {P N : ℝ} {L : ℕ} (hL : 2 ≤ L) (hP : 0 < P) (hN : 0 < N)
    (hNP : N / P ≤ ((L : ℝ) - 1) / (L : ℝ)) :
    ((sphericalImprovedBound P N L : ℝ) : EReal) ≤ boundedAvgRadCapacity P N L := by
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL]
  rcases hNP.eq_or_lt with hEq | _hlt
  · rw [show N = ((L : ℝ) - 1) / (L : ℝ) * P by linarith [(div_eq_iff hP.ne').1 hEq],
      sphericalImprovedBound_at_plotkin hP hL, EReal.coe_zero]
    exact zero_le_boundedAvgRadCapacity hL
  obtain ⟨hs0, hs_lt, hlam0, hE_opt⟩ := gallagerExponent_optimal hL hP hN hNP
  set sOpt : ℝ := (1 / 2) * (1 / P - 1 / ((L : ℝ) * (P - N)))
  set lamOpt : ℝ := ((L : ℝ) - 1) / (2 * (L : ℝ) * N) - 1 / (2 * P) + sOpt
  set E : ℝ := gallagerExponent P N L sOpt lamOpt
  let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) := fun n ↦
    if n = 0 then Measure.dirac 0 else thinShellMeasure n P 1
  have hprob_μ : ∀ n : ℕ, IsProbabilityMeasure (μ n) := fun n ↦ by
    dsimp only [μ]; split_ifs with hn0
    · infer_instance
    · exact isProbabilityMeasure_thinShellMeasure (Nat.pos_of_ne_zero hn0) hP one_pos
  have hsupp : ∀ᶠ n : ℕ in atTop, (μ n) (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [μ, Nat.ne_of_gt (by omega : 0 < n), ↓reduceIte]
    exact thinShellMeasure_compl_closedBall_eq_zero n P 1
  have htail_rad : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (Measure.pi (fun _ : Fin L ↦ μ n)).real {x | avgRadSq x ≤ (n : ℝ) * N} ≤
        Real.exp (-(n : ℝ) * (E - ε)) := by
    intro ε hε
    have hlogZ := (tendsto_inv_mul_log_thinShellConst_zero hP one_pos).const_mul (-(L : ℝ))
    rw [mul_zero] at hlogZ
    have hsum_zero : Tendsto
        (fun n : ℕ ↦ -(L : ℝ) * ((n : ℝ)⁻¹ * Real.log (thinShellConst n P 1)) +
          ((L : ℝ) * sOpt * 1) / (n : ℝ)) atTop (nhds 0) := by
      simpa using hlogZ.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hsum_zero.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with n hn_err hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [show (fun _ : Fin L ↦ μ n) = fun _ : Fin L ↦ thinShellMeasure n P 1 by
      funext _; simp only [μ, Nat.ne_of_gt (by omega : 0 < n), ↓reduceIte]]
    refine (gallager_exponent_bound (N := N) (s := sOpt) (lam := lamOpt)
      hn1 hL hP one_pos hs0 hs_lt hlam0).trans ?_
    have hz_pos : 0 < thinShellConst n P 1 := thinShellConst_pos hn1 hP one_pos
    rw [← Real.exp_log (pow_pos (inv_pos.2 hz_pos) L), Real.log_pow, Real.log_inv,
      ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hmul := mul_le_mul_of_nonneg_left hn_err.le hn_pos.le
    rw [show (n : ℝ) * (-(L : ℝ) * ((n : ℝ)⁻¹ * Real.log (thinShellConst n P 1)) +
        ((L : ℝ) * sOpt * 1) / (n : ℝ)) =
        -(L : ℝ) * Real.log (thinShellConst n P 1) + (L : ℝ) * sOpt * 1 by
      field_simp [hn_pos.ne']] at hmul
    change _ ≤ -(n : ℝ) * (E - ε); linarith
  have hcap := @rand_cod_expurg_boundedAvgRadCapacity P N E hN.le L hL μ hprob_μ hsupp htail_rad
  rwa [show E / ((L : ℝ) - 1) = sphericalImprovedBound P N L by
    rw [hE_opt, sphericalImprovedBound_def]; field_simp [hLm1_pos.ne']] at hcap

/-- Large-`L` convergence of `sphericalImprovedBound` to `(1 / 2) log (P / N)`
(`\label{rk:lb-asymp}`). -/
theorem tendsto_sphericalImprovedBound_atTop {P N : ℝ} (hN : 0 < N) (hNP : N < P) :
    Tendsto (fun L : ℕ ↦ sphericalImprovedBound P N L) atTop
      (nhds ((1 / 2) * Real.log (P / N))) := by
  have hP : 0 < P := lt_trans hN hNP
  have hPmN : 0 < P - N := sub_pos.2 hNP
  have hfrac : Tendsto (fun L : ℕ ↦ ((L : ℝ) - 1) / (L : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun L : ℕ ↦ (1 : ℝ) - (L : ℝ)⁻¹) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1; refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    field_simp [Nat.cast_ne_zero.2 (by omega : L ≠ 0)]
  have hlog1 : Tendsto (fun L : ℕ ↦ Real.log ((((L : ℝ) - 1) / (L : ℝ)) * (P / N))) atTop
      (nhds (Real.log (P / N))) :=
    (Real.continuousAt_log (div_pos hP hN).ne').tendsto.comp
      (by simpa using hfrac.mul_const (P / N))
  have ha : Tendsto (fun L : ℕ ↦ ((L : ℝ) - 1)⁻¹ * Real.log (P / (P - N))) atTop (nhds 0) :=
    (show Tendsto (fun L : ℕ ↦ ((L : ℝ) + -1)⁻¹ * Real.log (P / (P - N))) atTop (nhds 0) by
      simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right
        atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)).mul_const (Real.log (P / (P - N)))).congr
      fun _ ↦ by ring
  have hb : Tendsto (fun L : ℕ ↦ ((L : ℝ) / ((L : ℝ) - 1)) * (Real.log (L : ℝ) / (L : ℝ)))
      atTop (nhds 0) := by
    simpa using (show Tendsto (fun L : ℕ ↦ (L : ℝ) / ((L : ℝ) - 1)) atTop (nhds 1) by
      simpa [inv_div] using hfrac.inv₀ one_ne_zero).mul tendsto_log_natCast_div_atTop
  refine (show Tendsto (fun L : ℕ ↦ (1 / 2 : ℝ) *
      (Real.log ((((L : ℝ) - 1) / (L : ℝ)) * (P / N)) +
        (((L : ℝ) - 1)⁻¹ * Real.log (P / (P - N)) -
          (((L : ℝ) / ((L : ℝ) - 1)) * (Real.log (L : ℝ) / (L : ℝ))))))
      atTop (nhds ((1 / 2) * Real.log (P / N))) by
    simpa using (hlog1.add (ha.sub hb)).const_mul (1 / 2 : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL]
  rw [sphericalImprovedBound_def,
    show ((L : ℝ) - 1) * P / ((L : ℝ) * N) = (((L : ℝ) - 1) / (L : ℝ)) * (P / N) by
      field_simp [hL_pos.ne', hN.ne'],
    show P / ((L : ℝ) * (P - N)) = (P / (P - N)) / (L : ℝ) by field_simp [hL_pos.ne', hPmN.ne'],
    Real.log_div (div_pos hP hPmN).ne' hL_pos.ne']
  congr 1; field_simp [hL_pos.ne', hLm1_pos.ne']

/-- Quantitative rate-list-size tradeoff (`\label{rk:lb-asymp}`, lines 1508–1527): for `0 < N < P`,
`0 < ε ≤ 1 / 2`, and `L ≥ ⌈(1 / ε) log (1 / ε)⌉₊ + 1` (with universal constant `5 / 2` independent
of `P` and `N`), `sphericalImprovedBound P N L ≥ (1 / 2) * log (P / N) - (5 / 2) * ε`. -/
theorem sphericalImprovedBound_large_L_gap {P N ε : ℝ} (hN : 0 < N) (hNP : N < P)
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) {L : ℕ}
    (hL_ge : Nat.ceil ((1 / ε) * Real.log (1 / ε)) + 1 ≤ L) :
    (1 / 2) * Real.log (P / N) - (5 / 2) * ε ≤ sphericalImprovedBound P N L := by
  have hP : 0 < P := lt_trans hN hNP
  have hPmN : 0 < P - N := sub_pos.2 hNP
  set u : ℝ := 1 / ε
  have hu_ge_two : 2 ≤ u := by dsimp only [u]; rw [le_div_iff₀ hε0]; linarith
  have hu_pos : 0 < u := by linarith
  have hlog_u_gt : 1 / 2 < Real.log u :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log two_pos hu_ge_two)
  set m : ℝ := u * Real.log u
  have hm_gt : 1 < m := by dsimp only [m]; nlinarith
  have hm_pos : 0 < m := by linarith
  have hLm1_ge_m : m ≤ (L : ℝ) - 1 := by
    have hcast : (Nat.ceil m : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈m⌉₊ ≤ L - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hcast
    exact (Nat.le_ceil m).trans hcast
  have hLm1_pos : 0 < (L : ℝ) - 1 := by linarith
  have hL_pos : 0 < (L : ℝ) := by linarith
  have hc_pos : 0 < Real.log (P / (P - N)) := Real.log_pos (by rw [one_lt_div hPmN]; linarith)
  have hdecomp : sphericalImprovedBound P N L = (1 / 2) * Real.log (P / N) -
      (1 / 2) * (Real.log (L : ℝ) / ((L : ℝ) - 1) - Real.log (P / (P - N)) / ((L : ℝ) - 1) +
        Real.log ((L : ℝ) / ((L : ℝ) - 1))) := by
    rw [sphericalImprovedBound_def,
      show ((L : ℝ) - 1) * P / ((L : ℝ) * N) = (P / N) / ((L : ℝ) / ((L : ℝ) - 1)) by
        field_simp [hL_pos.ne', hLm1_pos.ne', hN.ne'],
      Real.log_div (div_pos hP hN).ne' (div_pos hL_pos hLm1_pos).ne',
      show P / ((L : ℝ) * (P - N)) = (P / (P - N)) / (L : ℝ) by field_simp [hL_pos.ne', hPmN.ne'],
      Real.log_div (div_pos hP hPmN).ne' hL_pos.ne']
    field_simp [hLm1_pos.ne']; ring
  have hlog_ratio_le : Real.log ((L : ℝ) / ((L : ℝ) - 1)) ≤ 1 / ((L : ℝ) - 1) := by
    linarith [Real.log_le_sub_one_of_pos (div_pos hL_pos hLm1_pos),
      show (L : ℝ) / ((L : ℝ) - 1) - 1 = 1 / ((L : ℝ) - 1) by field_simp [hLm1_pos.ne']; ring]
  have hlogL_split : Real.log (L : ℝ) ≤ Real.log ((L : ℝ) - 1) + 1 / ((L : ℝ) - 1) := by
    linarith [Real.log_div hL_pos.ne' hLm1_pos.ne']
  set r : ℝ := ((L : ℝ) - 1) / m
  have hr_ge_one : 1 ≤ r := (one_le_div hm_pos).2 hLm1_ge_m
  have hlog_Lm1_div :
      Real.log ((L : ℝ) - 1) / ((L : ℝ) - 1) ≤ Real.log m / m + (1 / 2) * (1 / m) := by
    rw [show (L : ℝ) - 1 = m * r by dsimp only [r]; field_simp [hm_pos.ne'],
      Real.log_mul hm_pos.ne' (by linarith), add_div]
    have h1 : Real.log m / (m * r) ≤ Real.log m / m :=
      div_le_div_of_nonneg_left (Real.log_nonneg hm_gt.le) hm_pos
        (le_mul_of_one_le_right hm_pos.le hr_ge_one)
    have h2 : Real.log r / (m * r) ≤ (1 / 2) * (1 / m) := by
      rw [show Real.log r / (m * r) = (Real.log r / r) * (1 / m) by ring]
      exact mul_le_mul_of_nonneg_right (log_div_le_half (by linarith)) (by positivity)
    linarith
  have hinv_Lm1_le : 1 / ((L : ℝ) - 1) ≤ 1 / m := one_div_le_one_div_of_le hm_pos hLm1_ge_m
  have hsq_Lm1_le : 1 / ((L : ℝ) - 1) ^ 2 ≤ 1 / m :=
    one_div_le_one_div_of_le hm_pos (by nlinarith)
  have hlog_m_le : Real.log m / m ≤ 2 * ε - 1 / m := by
    have hm_eq := Real.log_mul hu_pos.ne' (by positivity : Real.log u ≠ 0)
    have hllu := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log u)
    calc Real.log m / m ≤ (2 * Real.log u - 1) / m :=
          div_le_div_of_nonneg_right (by dsimp only [m] at *; linarith) hm_pos.le
      _ = 2 * ε - 1 / m := by
          have hlu_ne : Real.log u ≠ 0 := by positivity
          have hu_eps : 1 / u = ε := one_div_one_div ε
          rw [show (2 * Real.log u - 1) / m = 2 * (1 / u) - 1 / m by
            dsimp only [m]; field_simp [hu_pos.ne', hlu_ne], hu_eps]
  have hinv_m_le : 1 / m ≤ 2 * ε := by
    rw [show 1 / m = ε / Real.log u by
      dsimp only [m, u]; field_simp [hε0.ne', (by positivity : Real.log (1 / ε) ≠ 0)],
      div_le_iff₀ (by positivity)]
    nlinarith
  have h1 : Real.log (L : ℝ) / ((L : ℝ) - 1) ≤
      Real.log ((L : ℝ) - 1) / ((L : ℝ) - 1) + 1 / ((L : ℝ) - 1) ^ 2 :=
    (div_le_div_of_nonneg_right hlogL_split hLm1_pos.le).trans_eq (by field_simp [hLm1_pos.ne'])
  rw [hdecomp]; linarith [div_nonneg hc_pos.le hLm1_pos.le]

/-- Explicit `L = 2` formula for `sphericalImprovedBound`, recovering Blachman's bound
`(1 / 2) log (P² / (4 N (P - N)))` (`\label{rk:lb-asymp}`, line 1530). -/
theorem sphericalImprovedBound_two {P N : ℝ} (hN : 0 < N) (hNP : N < P) :
    sphericalImprovedBound P N 2 = (1 / 2) * Real.log (P ^ 2 / (4 * N * (P - N))) := by
  have hP : 0 < P := lt_trans hN hNP; have hPmN : 0 < P - N := sub_pos.2 hNP
  rw [sphericalImprovedBound_def, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, one_mul, inv_one, one_mul,
    ← Real.log_mul (by positivity) (by positivity)]
  congr 2; field_simp [hN.ne', hPmN.ne']; ring

end

end Papers.arxiv_2211_04406
