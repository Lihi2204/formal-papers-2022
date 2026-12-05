module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Regions exhibiting
   stationary values of average cross section", arXiv:2211.09704 (v1),
   https://arxiv.org/abs/2211.09704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2211_09704.AxisymmetricSymmetry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Eccentricity Regimes, Stationary Virial Identity, and Rescaled Critical Polynomials

Formalization of Sections 7.1 and 7.6 of `arXiv:2211.09704v1` (*Regions exhibiting stationary
values of average cross section* by Kyeong Min Kim):

* **Section 7.1**: unique positive double-root characterization of `(criticalZPlus, criticalMu)`
  (Eqs. 7.1--7.3), classification of the $e = 0$ sphere, $0 < e < 1$ egg, $e = 1$ critical, and
  $e > 1$ open infinite-volume regimes (Eq. 7.4), repaired `stationary_virial_identity`
  (Eqs. 7.5--7.6), and unit-disc counterexample `erratum_eq76_plus_sign_counterexample`.
* **Section 7.6**: polynomial factorization Eq. (7.35), sign repair for Eq. (7.34), even- versus
  odd-codimension negative-root parity, and counterexample
  `erratum_eq734_735_odd_codim_counterexample` at $k = 3$ ($n = 4, m = 1$).

## Main declarations

* `Papers.«arxiv-2211.09704».criticalZPlus`,
  `Papers.«arxiv-2211.09704».critical_double_root_iff`,
  `Papers.«arxiv-2211.09704».hasDerivAt_cylRadiusSq_criticalZPlus`.
* `Papers.«arxiv-2211.09704».cylindricalRegion_eccentricity_zero_eq_closedBall`,
  `Papers.«arxiv-2211.09704».existsUnique_neg_root_cylRadiusSq`,
  `Papers.«arxiv-2211.09704».egg_regime_roots_and_positivity`,
  `Papers.«arxiv-2211.09704».critical_regime_roots_and_positivity`,
  `Papers.«arxiv-2211.09704».open_regime_pos_and_infinite_volume`.
* `Papers.«arxiv-2211.09704».stationary_sphere_integral_identity`,
  `Papers.«arxiv-2211.09704».stationary_virial_identity`,
  `Papers.«arxiv-2211.09704».stationary_virial_identity_of_polar`,
  `Papers.«arxiv-2211.09704».erratum_eq76_plus_sign_counterexample`.
* `Papers.«arxiv-2211.09704».rescaled_critical_poly_factor`,
  `Papers.«arxiv-2211.09704».rescaled_critical_eq_repair`,
  `Papers.«arxiv-2211.09704».even_codim_neg_root_iff_and_unique`,
  `Papers.«arxiv-2211.09704».odd_codim_rescaled_poly_gt_one_of_neg`,
  `Papers.«arxiv-2211.09704».odd_codim_neg_root_iff_and_unique`,
  `Papers.«arxiv-2211.09704».erratum_eq734_735_odd_codim_counterexample`.

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Sections 7.1 and 7.6, Eqs.
  (7.1)--(7.6), (7.34)--(7.35) (`arXiv:2211.09704v1`).

## Formalization notes

* Eq. (7.6) prints `+ \lambda n V + \mu (n + 1) M` in place of `- \lambda n V - \mu (n + 1) M`;
  see `stationary_virial_identity` and `erratum_eq76_plus_sign_counterexample`.
* Eq. (7.34) prints `-` instead of `+` before $(n - m) z^{n - m + 1}$, and Eqs. (7.34)--(7.35)
  govern negative $z < 0$ only for even $n - m$; see `rescaled_critical_eq_repair`,
  `odd_codim_rescaled_poly_gt_one_of_neg`, and `erratum_eq734_735_odd_codim_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Section 7.1: Critical multiplier, eccentricity regimes, and repaired virial identity -/

/-- Positive double-root axial coordinate $z_+ = ((k + 1) / \lambda)^{1/k}$ of the critical
stationary shape. -/
def criticalZPlus (k : ℕ) (lam : ℝ) : ℝ :=
  (((k : ℝ) + 1) / lam) ^ ((1 : ℝ) / (k : ℝ))

theorem criticalZPlus_def (k : ℕ) (lam : ℝ) :
    criticalZPlus k lam = (((k : ℝ) + 1) / lam) ^ ((1 : ℝ) / (k : ℝ)) := by rfl

/-- Strict positivity of `criticalZPlus k lam` for $\lambda > 0$. -/
theorem criticalZPlus_pos (k : ℕ) {lam : ℝ} (hlam : 0 < lam) : 0 < criticalZPlus k lam := by
  rw [criticalZPlus_def]; exact Real.rpow_pos_of_pos (div_pos (by positivity) hlam) _

/-- Exact $k$-th power `criticalZPlus k lam ^ k = (k + 1) / lam` for $k \ge 1$ and $\lambda > 0$. -/
theorem criticalZPlus_pow {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    criticalZPlus k lam ^ k = ((k : ℝ) + 1) / lam := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [criticalZPlus_def, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos (by positivity) hlam).le,
    one_div_mul_cancel hk0, Real.rpow_one]

/-- Product identity $\mu_{\mathrm{crit}}(k, \lambda) z_+(k, \lambda) = -k \lambda / (k + 1)$. -/
theorem criticalMu_mul_criticalZPlus {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    criticalMu k lam * criticalZPlus k lam = -(k : ℝ) * lam / ((k : ℝ) + 1) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [criticalMu_def, criticalZPlus_def, ← Real.div_rpow hlam.le hk1.le,
    show ((k : ℝ) + 1) / (k : ℝ) = 1 + (1 : ℝ) / (k : ℝ) by field_simp [hk0],
    Real.rpow_add (div_pos hlam hk1), Real.rpow_one]
  have hmul : (lam / ((k : ℝ) + 1)) ^ ((1 : ℝ) / (k : ℝ)) *
      (((k : ℝ) + 1) / lam) ^ ((1 : ℝ) / (k : ℝ)) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (lam / ((k : ℝ) + 1)) * (((k : ℝ) + 1) / lam) = 1 by field_simp [hlam.ne', hk1.ne'],
      Real.one_rpow]
  calc -(k : ℝ) * (lam / ((k : ℝ) + 1) * (lam / ((k : ℝ) + 1)) ^ ((1 : ℝ) / (k : ℝ))) *
        (((k : ℝ) + 1) / lam) ^ ((1 : ℝ) / (k : ℝ))
      = -(k : ℝ) * (lam / ((k : ℝ) + 1)) *
          ((lam / ((k : ℝ) + 1)) ^ ((1 : ℝ) / (k : ℝ)) *
            (((k : ℝ) + 1) / lam) ^ ((1 : ℝ) / (k : ℝ))) := by ring
    _ = -(k : ℝ) * lam / ((k : ℝ) + 1) := by rw [hmul]; ring

/-- Strict negativity of `criticalMu k lam` for $k \ge 1$ and $\lambda > 0$. -/
theorem criticalMu_neg {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    criticalMu k lam < 0 := by
  have hprod := criticalMu_mul_criticalZPlus hk hlam
  have hz := criticalZPlus_pos k hlam
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hneg : criticalMu k lam * criticalZPlus k lam < 0 :=
    hprod ▸ div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  nlinarith

/-- Unique positive double-root characterization of `(criticalZPlus k lam, criticalMu k lam)` for
the polynomial $1 - \lambda z^k - \mu z^{k+1}$ and its derivative on $(0, \infty)$. -/
theorem critical_double_root_iff {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) {z mu : ℝ}
    (hz : 0 < z) :
    (1 - lam * z ^ k - mu * z ^ (k + 1) = 0 ∧
      -(k : ℝ) * lam * z ^ (k - 1) - mu * ((k : ℝ) + 1) * z ^ k = 0) ↔
      z = criticalZPlus k lam ∧ mu = criticalMu k lam := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hp : ∀ x : ℝ, x ^ (k - 1) * x = x ^ k := fun x ↦ by rw [← pow_succ, Nat.sub_add_cancel hk]
  constructor
  · rintro ⟨h1, h2⟩
    have hlin : mu * ((k : ℝ) + 1) * z ^ (k + 1) = -(k : ℝ) * (lam * z ^ k) := by
      have hz_mul : (-(k : ℝ) * lam * z ^ (k - 1) - mu * ((k : ℝ) + 1) * z ^ k) * z = 0 := by
        rw [h2, zero_mul]
      calc mu * ((k : ℝ) + 1) * z ^ (k + 1)
          = -(k : ℝ) * lam * (z ^ (k - 1) * z) -
              (-(k : ℝ) * lam * z ^ (k - 1) - mu * ((k : ℝ) + 1) * z ^ k) * z := by
                rw [pow_succ]; ring
        _ = -(k : ℝ) * (lam * z ^ k) := by rw [hp z, hz_mul]; ring
    have hmu_zk1 : mu * z ^ (k + 1) = -((k : ℝ) / ((k : ℝ) + 1)) * (lam * z ^ k) := by
      field_simp [hk1_pos.ne'] at hlin ⊢; linarith
    have hzk : z ^ k = ((k : ℝ) + 1) / lam := by
      rw [hmu_zk1] at h1
      exact eq_div_of_mul_eq hlam.ne' (by field_simp [hk1_pos.ne'] at h1; linarith)
    have hz_eq : z = criticalZPlus k lam := by
      have h : (z ^ k) ^ ((1 : ℝ) / (k : ℝ)) = criticalZPlus k lam := by
        rw [hzk, criticalZPlus_def]
      rwa [← Real.rpow_natCast z k, ← Real.rpow_mul hz.le, mul_one_div_cancel hk_pos.ne',
        Real.rpow_one] at h
    refine ⟨hz_eq, ?_⟩; subst hz_eq
    rw [pow_succ, criticalZPlus_pow hk hlam] at hmu_zk1
    have hmu_z : mu * criticalZPlus k lam = -(k : ℝ) * lam / ((k : ℝ) + 1) := by
      field_simp [hlam.ne', hk1_pos.ne'] at hmu_zk1 ⊢; linarith
    exact mul_right_cancel₀ hz.ne' (hmu_z.trans (criticalMu_mul_criticalZPlus hk hlam).symm)
  · rintro ⟨rfl, rfl⟩
    have hzk := criticalZPlus_pow hk hlam
    have hprod := criticalMu_mul_criticalZPlus hk hlam
    refine ⟨?_, mul_right_cancel₀ (criticalZPlus_pos k hlam).ne' ?_⟩
    · rw [pow_succ, hzk, show criticalMu k lam * ((((k : ℝ) + 1) / lam) * criticalZPlus k lam) =
        (criticalMu k lam * criticalZPlus k lam) * (((k : ℝ) + 1) / lam) by ring, hprod]
      field_simp [hlam.ne', hk1_pos.ne']; ring
    · rw [zero_mul, show (-(k : ℝ) * lam * criticalZPlus k lam ^ (k - 1) -
          criticalMu k lam * ((k : ℝ) + 1) * criticalZPlus k lam ^ k) * criticalZPlus k lam =
          -(k : ℝ) * lam * (criticalZPlus k lam ^ (k - 1) * criticalZPlus k lam) -
            (criticalMu k lam * criticalZPlus k lam) * ((k : ℝ) + 1) * criticalZPlus k lam ^ k
          by ring, hp, hprod]
      field_simp [hk1_pos.ne']; ring

private lemma cylRadiusSq_sign_trichotomy {k : ℕ} (hk : 1 ≤ k) {lam mu z : ℝ}
    (hpos : 0 < lam + mu * z) :
    (0 < cylRadiusSq k lam mu z ↔ (lam + mu * z) * |z| ^ k < 1) ∧
    (cylRadiusSq k lam mu z = 0 ↔ (lam + mu * z) * |z| ^ k = 1) ∧
    (cylRadiusSq k lam mu z < 0 ↔ 1 < (lam + mu * z) * |z| ^ k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ha_pos : 0 < 1 / (lam + mu * z) := one_div_pos.mpr hpos
  by_cases hz0 : z = 0
  · subst hz0
    rw [mul_zero] at ha_pos
    have hA : 0 < (1 / (lam + 0)) ^ ((2 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos ha_pos _
    rw [cylRadiusSq_apply]
    simp only [abs_zero, zero_pow (by omega : k ≠ 0), mul_zero, sq, sub_zero]
    exact ⟨⟨fun _ ↦ zero_lt_one, fun _ ↦ hA⟩,
      ⟨fun h ↦ absurd h hA.ne', fun h ↦ absurd h zero_ne_one⟩,
      ⟨fun h ↦ absurd h (not_lt_of_gt hA), fun h ↦ absurd h (by norm_num)⟩⟩
  · have hb_pos : 0 < z ^ 2 := sq_pos_of_ne_zero hz0
    set A := (1 / (lam + mu * z)) ^ ((2 : ℝ) / (k : ℝ))
    have hA_pos : 0 < A := Real.rpow_pos_of_pos ha_pos _
    have hAk : A ^ ((k : ℝ) / 2) = 1 / (lam + mu * z) := by
      rw [← Real.rpow_mul ha_pos.le,
        show ((2 : ℝ) / (k : ℝ)) * ((k : ℝ) / 2) = 1 by field_simp [hk_pos.ne'], Real.rpow_one]
    have hBk : (z ^ 2) ^ ((k : ℝ) / 2) = |z| ^ k := by
      rw [← sq_abs z, ← Real.rpow_two |z|, ← Real.rpow_mul (abs_nonneg z),
        show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
    have hlt1 : z ^ 2 < A ↔ (lam + mu * z) * |z| ^ k < 1 := by
      rw [← Real.rpow_lt_rpow_iff hb_pos.le hA_pos.le (by positivity : (0 : ℝ) < (k : ℝ) / 2),
        hAk, hBk, lt_div_iff₀ hpos, mul_comm]
    have hlt2 : A < z ^ 2 ↔ 1 < (lam + mu * z) * |z| ^ k := by
      rw [← Real.rpow_lt_rpow_iff hA_pos.le hb_pos.le (by positivity : (0 : ℝ) < (k : ℝ) / 2),
        hAk, hBk, div_lt_iff₀ hpos, mul_comm]
    have heq : A = z ^ 2 ↔ (lam + mu * z) * |z| ^ k = 1 :=
      ⟨fun h ↦ le_antisymm (not_lt.mp (hlt2.not.mp (by linarith)))
          (not_lt.mp (hlt1.not.mp (by linarith))),
        fun h ↦ le_antisymm (not_lt.mp (hlt1.not.mpr (by linarith)))
          (not_lt.mp (hlt2.not.mpr (by linarith)))⟩
    rw [cylRadiusSq_apply, sub_pos, sub_eq_zero, sub_neg]
    exact ⟨hlt1, heq, hlt2⟩

private lemma lam_add_eccentricityMu_mul {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (e z : ℝ) :
    lam + eccentricityMu k lam e * z =
      lam * (1 - e * (k : ℝ) * (z / criticalZPlus k lam) / ((k : ℝ) + 1)) := by
  have hz_ne := (criticalZPlus_pos k hlam).ne'
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [eccentricityMu_apply]
  calc lam + criticalMu k lam * e * z
      = lam + e * (criticalMu k lam * criticalZPlus k lam) * (z / criticalZPlus k lam) := by
          field_simp [hz_ne]
    _ = lam * (1 - e * (k : ℝ) * (z / criticalZPlus k lam) / ((k : ℝ) + 1)) := by
          rw [criticalMu_mul_criticalZPlus hk hlam]; field_simp [hk1_ne]; ring

private lemma rescaled_product_eq {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (e z : ℝ) :
    (lam + eccentricityMu k lam e * z) * |z| ^ k =
      (((k : ℝ) + 1) - e * (k : ℝ) * (z / criticalZPlus k lam)) *
        |z / criticalZPlus k lam| ^ k := by
  have hz_pos := criticalZPlus_pos k hlam
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have habs : |z| ^ k = |z / criticalZPlus k lam| ^ k * criticalZPlus k lam ^ k := by
    rw [abs_div, abs_of_pos hz_pos, div_pow, div_mul_cancel₀ _ (pow_ne_zero k hz_pos.ne')]
  rw [lam_add_eccentricityMu_mul hk hlam, habs, criticalZPlus_pow hk hlam]
  field_simp [hlam.ne', hk1_ne]

/-- Strict positivity of $\lambda + \mu_{\mathrm{crit}}(k, \lambda) z_+(k, \lambda)$ for $k \ge 1$
and $\lambda > 0$. -/
theorem pos_lam_add_criticalMu_mul_criticalZPlus {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    0 < lam + criticalMu k lam * criticalZPlus k lam := by
  rw [criticalMu_mul_criticalZPlus hk hlam]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [show lam + -(k : ℝ) * lam / ((k : ℝ) + 1) = lam / ((k : ℝ) + 1) by
    field_simp [hk1.ne']; ring]
  positivity

/-- At $\mu = \mu_{\mathrm{crit}}(k, \lambda)$, `cylRadiusSq` vanishes at
$z_+ = \mathrm{criticalZPlus}(k, \lambda)$. -/
theorem cylRadiusSq_criticalMu_criticalZPlus {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    cylRadiusSq k lam (criticalMu k lam) (criticalZPlus k lam) = 0 := by
  rw [(cylRadiusSq_sign_trichotomy hk (pos_lam_add_criticalMu_mul_criticalZPlus hk hlam)).2.1,
    show criticalMu k lam = eccentricityMu k lam 1 by rw [eccentricityMu_apply, mul_one],
    rescaled_product_eq hk hlam 1 (criticalZPlus k lam),
    div_self (criticalZPlus_pos k hlam).ne', abs_one, one_pow]; ring

/-- At $\mu = \mu_{\mathrm{crit}}(k, \lambda)$, `cylRadiusSq` has vanishing derivative at
$z_+ = \mathrm{criticalZPlus}(k, \lambda)$ (double root). -/
theorem hasDerivAt_cylRadiusSq_criticalZPlus {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (cylRadiusSq k lam (criticalMu k lam)) 0 (criticalZPlus k lam) := by
  set z₀ := criticalZPlus k lam
  set mu := criticalMu k lam
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hz₀_pos : 0 < z₀ := criticalZPlus_pos k hlam
  have hlin_pos : 0 < lam + mu * z₀ := pos_lam_add_criticalMu_mul_criticalZPlus hk hlam
  have hev : (fun y ↦ (lam + mu * y) ^ (-(2 : ℝ) / (k : ℝ)) - y ^ 2) =ᶠ[𝓝 z₀]
      cylRadiusSq k lam mu := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add
      (continuous_const.mul continuous_id))).mem_nhds hlin_pos] with y (hy : 0 < lam + mu * y)
    rw [cylRadiusSq_apply, one_div, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_div]
  have hd1 := (((hasDerivAt_id z₀).const_mul mu).const_add lam).rpow_const
    (p := -(2 : ℝ) / (k : ℝ)) (Or.inl hlin_pos.ne')
  have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * z₀) z₀ := by simpa using hasDerivAt_pow 2 z₀
  refine (hd1.sub hd2).congr_of_eventuallyEq hev.symm |>.congr_deriv ?_
  have hlin_inv : lam + mu * z₀ = z₀ ^ (-(k : ℝ)) := by
    have htri := (cylRadiusSq_sign_trichotomy hk hlin_pos).2.1.mp
      (cylRadiusSq_criticalMu_criticalZPlus hk hlam)
    rw [abs_of_pos hz₀_pos] at htri
    rw [eq_inv_of_mul_eq_one_left htri, ← Real.rpow_natCast z₀ k, ← Real.rpow_neg hz₀_pos.le]
  have hrpow : (lam + mu * z₀) ^ (-(2 : ℝ) / (k : ℝ) - 1) = z₀ ^ (k + 2) := by
    rw [hlin_inv, ← Real.rpow_mul hz₀_pos.le,
      show -(k : ℝ) * (-(2 : ℝ) / (k : ℝ) - 1) = ((k + 2 : ℕ) : ℝ) by
        push_cast; field_simp [hk_pos.ne']; ring,
      Real.rpow_natCast]
  have hmuz : mu * z₀ ^ (k + 2) = -(k : ℝ) * z₀ := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    calc mu * z₀ ^ (k + 2) = (mu * z₀) * z₀ ^ k * z₀ := by rw [pow_succ, pow_succ]; ring
      _ = (-(k : ℝ) * lam / ((k : ℝ) + 1)) * (((k : ℝ) + 1) / lam) * z₀ := by
          rw [criticalMu_mul_criticalZPlus hk hlam, criticalZPlus_pow hk hlam]
      _ = -(k : ℝ) * z₀ := by field_simp [hlam.ne', hk1]
  dsimp only [id]
  rw [hrpow]
  calc mu * 1 * (-(2 : ℝ) / (k : ℝ)) * z₀ ^ (k + 2) - 2 * z₀
      = (-(2 : ℝ) / (k : ℝ)) * (mu * z₀ ^ (k + 2)) - 2 * z₀ := by ring
    _ = 0 := by rw [hmuz]; field_simp [hk_pos.ne']; ring

/-- Sphere regime ($e = 0$): `eccentricityMu k lam 0 = 0`, `cylRadiusSq` reduces to
$\lambda^{-2/k} - z^2$, and `cylindricalRegion` is $\overline{B}(0, \lambda^{-1/k})$. -/
theorem cylindricalRegion_eccentricity_zero_eq_closedBall (d : ℕ) {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) :
    eccentricityMu k lam 0 = 0 ∧
      (∀ z : ℝ, cylRadiusSq k lam (eccentricityMu k lam 0) z =
        lam ^ (-(2 : ℝ) / (k : ℝ)) - z ^ 2) ∧
      cylindricalRegion d (-lam ^ (-(1 : ℝ) / (k : ℝ))) (lam ^ (-(1 : ℝ) / (k : ℝ)))
        (cylRadiusSq k lam (eccentricityMu k lam 0)) =
        closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (lam ^ (-(1 : ℝ) / (k : ℝ))) := by
  have hmu0 : eccentricityMu k lam 0 = 0 := by simp
  have hrad : ∀ z : ℝ, cylRadiusSq k lam 0 z = lam ^ (-(2 : ℝ) / (k : ℝ)) - z ^ 2 := fun z ↦ by
    rw [cylRadiusSq_apply, zero_mul, add_zero, one_div, Real.inv_rpow hlam.le,
      ← Real.rpow_neg hlam.le, neg_div]
  refine ⟨hmu0, fun z ↦ by rw [hmu0, hrad], ?_⟩
  rw [hmu0]
  set R := lam ^ (-(1 : ℝ) / (k : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hlam _
  have hR2 : R ^ 2 = lam ^ (-(2 : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_two R, ← Real.rpow_mul hlam.le]; congr 1; ring
  ext x
  rw [mem_cylindricalRegion_iff, hrad, ← hR2, mem_closedBall_zero_iff]
  have hpyth := transverseRadiusSq_add_axialCoord_sq x
  have htr_nn : 0 ≤ transverseRadiusSq x := by
    rw [transverseRadiusSq_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨fun ⟨_, _, hle⟩ ↦ Real.le_sqrt_of_sq_le (by linarith) |>.trans_eq (Real.sqrt_sq hR_pos.le),
    fun hnorm ↦ by
      have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hnorm
      have hz_abs := abs_le_of_sq_le_sq' (show axialCoord x ^ 2 ≤ R ^ 2 by linarith) hR_pos.le
      exact ⟨hz_abs.1, hz_abs.2, by linarith⟩⟩

private lemma neg_root_cylRadiusSq_full {k : ℕ} (hk : 1 ≤ k) {lam e : ℝ} (hlam : 0 < lam)
    (he : 0 ≤ e) :
    ∃ zNeg : ℝ, zNeg ∈ Ioo (-criticalZPlus k lam) 0 ∧
      cylRadiusSq k lam (eccentricityMu k lam e) zNeg = 0 ∧
      (∀ z < 0, cylRadiusSq k lam (eccentricityMu k lam e) z = 0 ↔ z = zNeg) ∧
      (∀ z ∈ Ioc zNeg 0, 0 < cylRadiusSq k lam (eccentricityMu k lam e) z) := by
  set z₀ := criticalZPlus k lam
  have hz₀ : 0 < z₀ := criticalZPlus_pos k hlam
  have hmu_np : eccentricityMu k lam e ≤ 0 :=
    eccentricityMu_apply k lam e ▸ mul_nonpos_of_nonpos_of_nonneg (criticalMu_neg hk hlam).le he
  set Q : ℝ → ℝ := fun u ↦ 1 - ((k : ℝ) + 1) * u ^ k - e * (k : ℝ) * u ^ (k + 1)
  have hQ_anti : StrictAntiOn Q (Ici 0) := fun u (hu : 0 ≤ u) v _ huv ↦ by
    have hk_lt : u ^ k < v ^ k := pow_lt_pow_left₀ huv hu (by omega)
    have hk1_le : u ^ (k + 1) ≤ v ^ (k + 1) := pow_le_pow_left₀ hu huv.le _
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hek_nn : 0 ≤ e * (k : ℝ) := mul_nonneg he (Nat.cast_nonneg k)
    dsimp only [Q]
    linarith [mul_lt_mul_of_pos_left hk_lt hk1_pos, mul_le_mul_of_nonneg_left hk1_le hek_nn]
  have hQ0 : Q 0 = 1 := by simp [Q, zero_pow (by omega : k ≠ 0)]
  have hQ1 : Q 1 < 0 := by
    dsimp only [Q]; simp only [one_pow, mul_one]
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have : 0 ≤ e * (k : ℝ) := mul_nonneg he (Nat.cast_nonneg k)
    linarith
  obtain ⟨u₀, hu₀_Icc, hu₀_eq⟩ := intermediate_value_Icc' zero_le_one
    (by fun_prop : Continuous Q).continuousOn
    (show (0 : ℝ) ∈ Icc (Q 1) (Q 0) by rw [hQ0]; exact ⟨hQ1.le, zero_le_one⟩)
  have hu₀_pos : 0 < u₀ := hu₀_Icc.1.lt_of_ne' fun h ↦ by subst h; linarith
  have hu₀_lt1 : u₀ < 1 := hu₀_Icc.2.lt_of_ne fun h ↦ by subst h; linarith
  have hQ_sign : ∀ z ≤ 0,
      (0 < cylRadiusSq k lam (eccentricityMu k lam e) z ↔ 0 < Q (-z / z₀)) ∧
      (cylRadiusSq k lam (eccentricityMu k lam e) z = 0 ↔ Q (-z / z₀) = 0) := fun z hz ↦ by
    have hpos : 0 < lam + eccentricityMu k lam e * z := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hmu_np hz]
    have htri := cylRadiusSq_sign_trichotomy hk hpos
    have hprod := rescaled_product_eq hk hlam e z
    have hw_np : z / z₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hz₀.le
    rw [abs_of_nonpos hw_np] at hprod
    have hQ_id : 1 - (lam + eccentricityMu k lam e * z) * |z| ^ k = Q (-z / z₀) := by
      rw [hprod, show z / criticalZPlus k lam = -(-z / z₀) by ring]
      dsimp only [Q]; rw [pow_succ]; ring
    exact ⟨htri.1.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      htri.2.1.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  set zNeg := -u₀ * z₀
  have hzNeg_Ioo : zNeg ∈ Ioo (-z₀) 0 := ⟨by nlinarith, by nlinarith⟩
  have hzNeg_root : cylRadiusSq k lam (eccentricityMu k lam e) zNeg = 0 :=
    (hQ_sign zNeg hzNeg_Ioo.2.le).2.mpr
      (by simpa [zNeg, mul_div_cancel_right₀ _ hz₀.ne'] using hu₀_eq)
  refine ⟨zNeg, hzNeg_Ioo, hzNeg_root, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ hzNeg_root⟩
    have hu_eq : -z / z₀ = u₀ := hQ_anti.injOn (div_pos (neg_pos.mpr hz) hz₀).le hu₀_pos.le
      (((hQ_sign z hz.le).2.mp hr).trans hu₀_eq.symm)
    linarith [(div_eq_iff hz₀.ne').mp hu_eq]
  · rw [(hQ_sign z hz.2).1, ← hu₀_eq]
    have hu_lt : -z / z₀ < u₀ := by
      rw [div_lt_iff₀ hz₀]; linarith [hz.1]
    exact hQ_anti (div_nonneg (neg_nonneg.mpr hz.2) hz₀.le) hu₀_pos.le hu_lt

/-- For every $e \ge 0$ ($1 \le k, \lambda > 0$), `cylRadiusSq` has a unique negative root
$z_- < 0$. -/
theorem existsUnique_neg_root_cylRadiusSq {k : ℕ} (hk : 1 ≤ k) {lam e : ℝ} (hlam : 0 < lam)
    (he : 0 ≤ e) :
    ∃! z : ℝ, z < 0 ∧ cylRadiusSq k lam (eccentricityMu k lam e) z = 0 := by
  obtain ⟨zNeg, hzIoo, hroot, huniq, _⟩ := neg_root_cylRadiusSq_full hk hlam he
  exact ⟨zNeg, ⟨hzIoo.2, hroot⟩, fun z hz ↦ (huniq z hz.1).mp hz.2⟩

private lemma hasDerivAt_rescaledPoly (k : ℕ) (hk : 1 ≤ k) (e w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - ((k : ℝ) + 1) * t ^ k + e * (k : ℝ) * t ^ (k + 1))
      ((k : ℝ) * ((k : ℝ) + 1) * w ^ (k - 1) * (e * w - 1)) w := by
  have h1 := ((hasDerivAt_pow k w).const_mul ((k : ℝ) + 1)).const_sub 1
  have h2 := (hasDerivAt_pow (k + 1) w).const_mul (e * (k : ℝ))
  have hp : w ^ k = w ^ (k - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel hk]
  convert h1.add h2 using 1
  rw [Nat.add_sub_cancel, hp]; push_cast; ring

private lemma strictAntiOn_rescaledPoly {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 0 < e) :
    StrictAntiOn (fun w : ℝ ↦ 1 - ((k : ℝ) + 1) * w ^ k + e * (k : ℝ) * w ^ (k + 1))
      (Icc 0 (1 / e)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / e)) (by fun_prop) fun w hw ↦ ?_
  rw [interior_Icc] at hw; rw [(hasDerivAt_rescaledPoly k hk e w).deriv]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (Nat.cast_pos.mpr hk) (by positivity)) (pow_pos hw.1 _))
    (by linarith [(lt_div_iff₀' he).mp hw.2])

private lemma strictMonoOn_rescaledPoly {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 0 < e) :
    StrictMonoOn (fun w : ℝ ↦ 1 - ((k : ℝ) + 1) * w ^ k + e * (k : ℝ) * w ^ (k + 1))
      (Ici (1 / e)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (1 / e)) (by fun_prop) fun w hw ↦ ?_
  rw [interior_Ici] at hw; rw [(hasDerivAt_rescaledPoly k hk e w).deriv]
  exact mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hk) (by positivity))
    (pow_pos ((one_div_pos.mpr he).trans hw) _)) (by linarith [(div_lt_iff₀' he).mp hw])

private lemma pole_eccentricityMu_eq {k : ℕ} (hk : 1 ≤ k) {lam e : ℝ} (hlam : 0 < lam)
    (he : 0 < e) :
    -lam / eccentricityMu k lam e = (((k : ℝ) + 1) / (e * (k : ℝ))) * criticalZPlus k lam := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hmu_ne : eccentricityMu k lam e ≠ 0 :=
    eccentricityMu_apply k lam e ▸ mul_ne_zero (criticalMu_neg hk hlam).ne he.ne'
  apply (div_eq_iff hmu_ne).mpr; symm; rw [eccentricityMu_apply]
  calc (((k : ℝ) + 1) / (e * (k : ℝ))) * criticalZPlus k lam * (criticalMu k lam * e)
      = (((k : ℝ) + 1) / (e * (k : ℝ))) * e * (criticalMu k lam * criticalZPlus k lam) := by ring
    _ = -lam := by rw [criticalMu_mul_criticalZPlus hk hlam]; field_simp [he.ne', hk0, hk1]

private lemma pos_lam_add_eccentricityMu {k : ℕ} (hk : 1 ≤ k) {lam e z : ℝ} (hlam : 0 < lam)
    (he : 0 < e) (hz : z < -lam / eccentricityMu k lam e) :
    0 < lam + eccentricityMu k lam e * z := by
  have hz₀ := criticalZPlus_pos k hlam
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [pole_eccentricityMu_eq hk hlam he] at hz
  have hw := mul_lt_mul_of_pos_left ((div_lt_iff₀ hz₀).mpr hz) (mul_pos he hk_pos)
  rw [mul_div_cancel₀ _ (mul_pos he hk_pos).ne'] at hw
  rw [lam_add_eccentricityMu_mul hk hlam]
  exact mul_pos hlam (sub_pos.mpr ((div_lt_one hk1_pos).mpr (by linarith)))

private lemma cylRadiusSq_sign_nonneg {k : ℕ} (hk : 1 ≤ k) {lam e z : ℝ} (hlam : 0 < lam)
    (he : 0 < e) (hz0 : 0 ≤ z) (hz : z < -lam / eccentricityMu k lam e) :
    let w := z / criticalZPlus k lam
    let P := 1 - ((k : ℝ) + 1) * w ^ k + e * (k : ℝ) * w ^ (k + 1)
    (0 < cylRadiusSq k lam (eccentricityMu k lam e) z ↔ 0 < P) ∧
    (cylRadiusSq k lam (eccentricityMu k lam e) z = 0 ↔ P = 0) ∧
    (cylRadiusSq k lam (eccentricityMu k lam e) z < 0 ↔ P < 0) := by
  have htri := cylRadiusSq_sign_trichotomy hk (pos_lam_add_eccentricityMu hk hlam he hz)
  have hprod := rescaled_product_eq hk hlam e z
  rw [abs_of_nonneg (div_nonneg hz0 (criticalZPlus_pos k hlam).le)] at hprod
  have hid : 1 - (lam + eccentricityMu k lam e * z) * |z| ^ k =
      1 - ((k : ℝ) + 1) * (z / criticalZPlus k lam) ^ k +
        e * (k : ℝ) * (z / criticalZPlus k lam) ^ (k + 1) := by
    rw [hprod, pow_succ]; ring
  exact ⟨htri.1.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
     htri.2.1.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    htri.2.2.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

private lemma continuousOn_cylRadiusSq_of_lt_pole {k : ℕ} (hk : 1 ≤ k) {lam e a b : ℝ}
    (hlam : 0 < lam) (he : 0 < e) (hb : b < -lam / eccentricityMu k lam e) :
    ContinuousOn (cylRadiusSq k lam (eccentricityMu k lam e)) (Icc a b) := by
  have hfun : cylRadiusSq k lam (eccentricityMu k lam e) =
      fun t ↦ (1 / (lam + eccentricityMu k lam e * t)) ^ ((2 : ℝ) / (k : ℝ)) - t ^ 2 :=
    funext (cylRadiusSq_apply k lam _)
  rw [hfun]; intro z hz
  have hp := pos_lam_add_eccentricityMu hk hlam he (hz.2.trans_lt hb)
  exact ContinuousAt.continuousWithinAt <|
    ((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      hp.ne').rpow_const (Or.inl (one_div_pos.mpr hp).ne')).sub (continuousAt_id.pow 2)

/-- Bounded egg regime ($0 < e < 1$): `cylRadiusSq` has two distinct positive roots
$0 < z_1 < z_+ < z_2 < -\lambda / \mu$ and a unique negative root $z_- < 0$, is positive on
$(z_-, z_1)$ and negative on $(z_1, z_2)$, and defines a compact positive-volume region. -/
theorem egg_regime_roots_and_positivity (d : ℕ) {k : ℕ} (hk : 1 ≤ k) {lam e : ℝ} (hlam : 0 < lam)
    (he0 : 0 < e) (he1 : e < 1) :
    let mu := eccentricityMu k lam e
    ∃ zNeg z₁ z₂ : ℝ,
      zNeg < 0 ∧ 0 < z₁ ∧ z₁ < criticalZPlus k lam ∧
      criticalZPlus k lam < z₂ ∧ z₂ < -lam / mu ∧
      cylRadiusSq k lam mu zNeg = 0 ∧ cylRadiusSq k lam mu z₁ = 0 ∧ cylRadiusSq k lam mu z₂ = 0 ∧
      (∀ z ∈ Ioo 0 (-lam / mu), cylRadiusSq k lam mu z = 0 ↔ z = z₁ ∨ z = z₂) ∧
      (∀ z ∈ Ioo zNeg z₁, 0 < cylRadiusSq k lam mu z) ∧
      (∀ z ∈ Ioo z₁ z₂, cylRadiusSq k lam mu z < 0) ∧
      IsCompact (cylindricalRegion d zNeg z₁ (cylRadiusSq k lam mu)) ∧
      0 < volume.real (cylindricalRegion d zNeg z₁ (cylRadiusSq k lam mu)) := by
  intro mu
  set z₀ := criticalZPlus k lam
  have hz₀ : 0 < z₀ := criticalZPlus_pos k hlam
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨zNeg, hzNeg_Ioo, hzNeg_eq, _, hzNeg_pos⟩ := neg_root_cylRadiusSq_full hk hlam he0.le
  set P : ℝ → ℝ := fun w ↦ 1 - ((k : ℝ) + 1) * w ^ k + e * (k : ℝ) * w ^ (k + 1)
  set wPole := ((k : ℝ) + 1) / (e * (k : ℝ))
  have h1_inv : 1 < 1 / e := one_lt_one_div he0 he1
  have hinv_pole : 1 / e < wPole := by
    dsimp only [wPole]
    rw [div_lt_div_iff₀ he0 (mul_pos he0 hk_pos)]
    nlinarith
  have hanti := strictAntiOn_rescaledPoly hk he0
  have hmono := strictMonoOn_rescaledPoly hk he0
  have hP0 : P 0 = 1 := by simp [P, zero_pow (by omega : k ≠ 0)]
  have hP1 : P 1 < 0 := by dsimp only [P]; simp only [one_pow, mul_one]; nlinarith
  have hPinv : P (1 / e) < 0 :=
    (hanti ⟨zero_le_one, h1_inv.le⟩ ⟨(one_div_pos.mpr he0).le, le_rfl⟩ h1_inv).trans hP1
  have hPpole : P wPole = 1 := by
    dsimp only [P, wPole]; rw [pow_succ]; field_simp [he0.ne', hk_pos.ne']; ring
  have hP_cont : Continuous P := by fun_prop
  obtain ⟨w₁, hw₁_Icc, hw₁_eq⟩ := intermediate_value_Icc' zero_le_one hP_cont.continuousOn
    (show (0 : ℝ) ∈ Icc (P 1) (P 0) by rw [hP0]; exact ⟨hP1.le, zero_le_one⟩)
  have hw₁_pos : 0 < w₁ := hw₁_Icc.1.lt_of_ne' fun h ↦ by subst h; linarith
  have hw₁_lt1 : w₁ < 1 := hw₁_Icc.2.lt_of_ne fun h ↦ by subst h; linarith
  obtain ⟨w₂, hw₂_Icc, hw₂_eq⟩ := intermediate_value_Icc hinv_pole.le hP_cont.continuousOn
    (show (0 : ℝ) ∈ Icc (P (1 / e)) (P wPole) by rw [hPpole]; exact ⟨hPinv.le, zero_le_one⟩)
  have hw₂_gt : 1 / e < w₂ := hw₂_Icc.1.lt_of_ne' fun h ↦ by subst h; linarith
  have hw₂_lt : w₂ < wPole := hw₂_Icc.2.lt_of_ne fun h ↦ by subst h; linarith
  set z₁ := w₁ * z₀; set z₂ := w₂ * z₀
  have hz₁_pos : 0 < z₁ := mul_pos hw₁_pos hz₀
  have hz₁_lt_z₀ : z₁ < z₀ := by simpa [z₁] using mul_lt_mul_of_pos_right hw₁_lt1 hz₀
  have hz₀_lt_z₂ : z₀ < z₂ := by simpa [z₂] using mul_lt_mul_of_pos_right (h1_inv.trans hw₂_gt) hz₀
  have hz₂_pole : z₂ < -lam / mu := by
    rw [pole_eccentricityMu_eq hk hlam he0]; exact mul_lt_mul_of_pos_right hw₂_lt hz₀
  have hz₁_pole : z₁ < -lam / mu := (hz₁_lt_z₀.trans hz₀_lt_z₂).trans hz₂_pole
  have hz₁_root : cylRadiusSq k lam mu z₁ = 0 :=
    (cylRadiusSq_sign_nonneg hk hlam he0 hz₁_pos.le hz₁_pole).2.1.mpr
      (by change P (w₁ * z₀ / z₀) = 0; rwa [mul_div_cancel_right₀ w₁ hz₀.ne'])
  have hz₂_root : cylRadiusSq k lam mu z₂ = 0 :=
    (cylRadiusSq_sign_nonneg hk hlam he0 (hz₁_pos.trans (hz₁_lt_z₀.trans hz₀_lt_z₂)).le
      hz₂_pole).2.1.mpr (by change P (w₂ * z₀ / z₀) = 0; rwa [mul_div_cancel_right₀ w₂ hz₀.ne'])
  have hpos_egg : ∀ z ∈ Ioo zNeg z₁, 0 < cylRadiusSq k lam mu z := fun z hz ↦ by
    rcases le_or_gt z 0 with hle | hgt
    · exact hzNeg_pos z ⟨hz.1, hle⟩
    · rw [(cylRadiusSq_sign_nonneg hk hlam he0 hgt.le (hz.2.trans hz₁_pole)).1]
      change 0 < P (z / z₀); rw [← hw₁_eq]
      have hw_lt : z / z₀ < w₁ := (div_lt_iff₀ hz₀).mpr hz.2
      exact hanti ⟨div_nonneg hgt.le hz₀.le, (hw_lt.trans hw₁_lt1).le.trans h1_inv.le⟩
        ⟨hw₁_pos.le, hw₁_lt1.le.trans h1_inv.le⟩ hw_lt
  have hcont_egg := continuousOn_cylRadiusSq_of_lt_pole (a := zNeg) hk hlam he0 hz₁_pole
  refine ⟨zNeg, z₁, z₂, hzNeg_Ioo.2, hz₁_pos, hz₁_lt_z₀, hz₀_lt_z₂, hz₂_pole, hzNeg_eq, hz₁_root,
    hz₂_root, fun z hz ↦ ?_, hpos_egg, fun z hz ↦ ?_,
    isCompact_cylindricalRegion d hcont_egg,
    volume_real_cylindricalRegion_pos d (hzNeg_Ioo.2.trans hz₁_pos) hcont_egg hpos_egg⟩
  · refine ⟨fun hr ↦ ?_, ?_⟩
    · have hPz : P (z / z₀) = 0 := (cylRadiusSq_sign_nonneg hk hlam he0 hz.1.le hz.2).2.1.mp hr
      rcases le_or_gt (z / z₀) (1 / e) with hle | hgt
      · left
        have hw : z / z₀ = w₁ := hanti.injOn ⟨div_nonneg hz.1.le hz₀.le, hle⟩
          ⟨hw₁_pos.le, hw₁_lt1.le.trans h1_inv.le⟩ (hPz.trans hw₁_eq.symm)
        exact (div_eq_iff hz₀.ne').mp hw
      · right
        have hw : z / z₀ = w₂ := hmono.injOn hgt.le hw₂_gt.le (hPz.trans hw₂_eq.symm)
        exact (div_eq_iff hz₀.ne').mp hw
    · rintro (rfl | rfl) <;> assumption
  · rw [(cylRadiusSq_sign_nonneg hk hlam he0 (hz₁_pos.trans hz.1).le (hz.2.trans hz₂_pole)).2.2]
    change P (z / z₀) < 0
    rcases le_or_gt (z / z₀) (1 / e) with hle | hgt
    · rw [← hw₁_eq]
      exact hanti ⟨hw₁_pos.le, hw₁_lt1.le.trans h1_inv.le⟩
        ⟨div_nonneg (hz₁_pos.trans hz.1).le hz₀.le, hle⟩ ((lt_div_iff₀ hz₀).mpr hz.1)
    · rw [← hw₂_eq]
      exact hmono hgt.le hw₂_gt.le ((div_lt_iff₀ hz₀).mpr hz.2)

/-- Critical shape regime ($e = 1$): $z_+ = \mathrm{criticalZPlus}(k, \lambda)$ is the unique
positive root on $(0, -\lambda / \mu)$ (touching $0$ without crossing), paired with a unique
negative root $z_- < 0$, defining a compact positive-volume critical region. -/
theorem critical_regime_roots_and_positivity (d : ℕ) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : 0 < lam) :
    let mu := eccentricityMu k lam 1
    ∃ zNeg : ℝ,
      zNeg < 0 ∧ criticalZPlus k lam < -lam / mu ∧
      cylRadiusSq k lam mu zNeg = 0 ∧ cylRadiusSq k lam mu (criticalZPlus k lam) = 0 ∧
      (∀ z ∈ Ioo 0 (-lam / mu), cylRadiusSq k lam mu z = 0 ↔ z = criticalZPlus k lam) ∧
      (∀ z ∈ Ioo 0 (-lam / mu), z ≠ criticalZPlus k lam → 0 < cylRadiusSq k lam mu z) ∧
      (∀ z ∈ Ioo zNeg (criticalZPlus k lam), 0 < cylRadiusSq k lam mu z) ∧
      IsCompact (cylindricalRegion d zNeg (criticalZPlus k lam) (cylRadiusSq k lam mu)) ∧
      0 < volume.real (cylindricalRegion d zNeg (criticalZPlus k lam) (cylRadiusSq k lam mu)) := by
  intro mu
  set z₀ := criticalZPlus k lam
  have hz₀ : 0 < z₀ := criticalZPlus_pos k hlam
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmu_eq : mu = criticalMu k lam := by simp [mu]
  obtain ⟨zNeg, hzNeg_Ioo, hzNeg_eq, _, hzNeg_pos⟩ := neg_root_cylRadiusSq_full hk hlam zero_le_one
  have hz₀_pole : z₀ < -lam / mu := by
    rw [pole_eccentricityMu_eq hk hlam zero_lt_one, one_mul]
    exact lt_mul_of_one_lt_left hz₀ ((one_lt_div hk_pos).mpr (by linarith))
  set P : ℝ → ℝ := fun w ↦ 1 - ((k : ℝ) + 1) * w ^ k + 1 * (k : ℝ) * w ^ (k + 1)
  have hP1 : P 1 = 0 := by simp [P]
  have hP_pos : ∀ w ≥ 0, w ≠ 1 → 0 < P w := fun w hw hne ↦ by
    rw [← hP1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact strictAntiOn_rescaledPoly hk zero_lt_one ⟨hw, by simpa using hlt.le⟩
        ⟨zero_le_one, by simp⟩ hlt
    · exact strictMonoOn_rescaledPoly hk zero_lt_one (by simp) (by simpa using hgt.le) hgt
  have hz₀_root : cylRadiusSq k lam mu z₀ = 0 :=
    hmu_eq ▸ cylRadiusSq_criticalMu_criticalZPlus hk hlam
  have hpos_touch : ∀ z ∈ Ioo 0 (-lam / mu), z ≠ z₀ → 0 < cylRadiusSq k lam mu z := fun z hz hne ↦
    (cylRadiusSq_sign_nonneg hk hlam zero_lt_one hz.1.le hz.2).1.mpr <|
      hP_pos (z / z₀) (div_nonneg hz.1.le hz₀.le) fun hw ↦ hne ((div_eq_one_iff_eq hz₀.ne').mp hw)
  have hpos_crit : ∀ z ∈ Ioo zNeg z₀, 0 < cylRadiusSq k lam mu z := fun z hz ↦ by
    rcases le_or_gt z 0 with hle | hgt
    · exact hzNeg_pos z ⟨hz.1, hle⟩
    · exact hpos_touch z ⟨hgt, hz.2.trans hz₀_pole⟩ hz.2.ne
  have hcont_crit := continuousOn_cylRadiusSq_of_lt_pole (a := zNeg) hk hlam zero_lt_one hz₀_pole
  refine ⟨zNeg, hzNeg_Ioo.2, hz₀_pole, hzNeg_eq, hz₀_root, fun z hz ↦ ?_, hpos_touch, hpos_crit,
    isCompact_cylindricalRegion d hcont_crit,
    volume_real_cylindricalRegion_pos d (hzNeg_Ioo.2.trans hz₀) hcont_crit hpos_crit⟩
  refine ⟨fun hr ↦ by_contra fun hne ↦ (hpos_touch z hz hne).ne' hr, fun h ↦ h ▸ hz₀_root⟩

/-- Open unbounded-volume regime ($e > 1$): `cylRadiusSq` is strictly positive on all of
$[0, -\lambda / \mu)$ (zero nonnegative roots, unique negative root $z_- < 0$), and for all
$1 \le k \le d$ the region over $[z_-, -\lambda / \mu)$ has infinite $(d+1)$-dimensional volume
$\mathrm{vol}_{d+1} = \top$. -/
theorem open_regime_pos_and_infinite_volume {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {lam e : ℝ}
    (hlam : 0 < lam) (he : 1 < e) :
    let mu := eccentricityMu k lam e
    ∃ zNeg : ℝ,
      zNeg < 0 ∧ cylRadiusSq k lam mu zNeg = 0 ∧
      (∀ z ∈ Ico 0 (-lam / mu), 0 < cylRadiusSq k lam mu z) ∧
      (∀ z ∈ Ioo zNeg (-lam / mu), 0 < cylRadiusSq k lam mu z) ∧
      volume {x : EuclideanSpace ℝ (Fin (d + 1)) |
        zNeg ≤ axialCoord x ∧ axialCoord x < -lam / mu ∧
          transverseRadiusSq x ≤ cylRadiusSq k lam mu (axialCoord x)} = ⊤ := by
  intro mu
  have he0 : 0 < e := zero_lt_one.trans he
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hk.trans hkd)
  obtain ⟨zNeg, hzNeg_Ioo, hzNeg_eq, _, hzNeg_pos⟩ := neg_root_cylRadiusSq_full hk hlam he0.le
  set zPole := -lam / mu
  have hmu_neg : mu < 0 := by
    rw [show mu = criticalMu k lam * e from eccentricityMu_apply k lam e]
    exact mul_neg_of_neg_of_pos (criticalMu_neg hk hlam) he0
  have hzPole_pos : 0 < zPole := div_pos_of_neg_of_neg (neg_neg_of_pos hlam) hmu_neg
  set P : ℝ → ℝ := fun w ↦ 1 - ((k : ℝ) + 1) * w ^ k + e * (k : ℝ) * w ^ (k + 1)
  have hP_min : 0 < P (1 / e) := by
    have hek_gt : 1 < e ^ k := one_lt_pow₀ he (by omega)
    have hinv_lt : (1 / e) ^ k < 1 := by rw [one_div, inv_pow]; exact inv_lt_one_of_one_lt₀ hek_gt
    have hcalc : P (1 / e) = 1 - (1 / e) ^ k := by
      dsimp only [P]; rw [pow_succ]; field_simp [he0.ne']; ring
    linarith
  have hP_pos : ∀ w ≥ 0, 0 < P w := fun w hw ↦ by
    rcases lt_or_ge w (1 / e) with hlt | hge
    · exact hP_min.trans (strictAntiOn_rescaledPoly hk he0 ⟨hw, hlt.le⟩
        ⟨(one_div_pos.mpr he0).le, le_rfl⟩ hlt)
    · rcases hge.eq_or_lt with rfl | hgt
      · exact hP_min
      · exact hP_min.trans (strictMonoOn_rescaledPoly hk he0 le_rfl hgt.le hgt)
  have hpos_Ico : ∀ z ∈ Ico 0 zPole, 0 < cylRadiusSq k lam mu z := fun z hz ↦
    (cylRadiusSq_sign_nonneg hk hlam he0 hz.1 hz.2).1.mpr
      (hP_pos _ (div_nonneg hz.1 (criticalZPlus_pos k hlam).le))
  have hpos_Ioo : ∀ z ∈ Ioo zNeg zPole, 0 < cylRadiusSq k lam mu z := fun z hz ↦ by
    rcases le_or_gt z 0 with hle | hgt
    · exact hzNeg_pos z ⟨hz.1, hle⟩
    · exact hpos_Ico z ⟨hgt.le, hz.2⟩
  refine ⟨zNeg, hzNeg_Ioo.2, hzNeg_eq, hpos_Ico, hpos_Ioo, ?_⟩
  by_contra hne_top
  set Ω := {x : EuclideanSpace ℝ (Fin (d + 1)) |
    zNeg ≤ axialCoord x ∧ axialCoord x < zPole ∧
      transverseRadiusSq x ≤ cylRadiusSq k lam mu (axialCoord x)}
  set c := -mu
  have hc_pos : 0 < c := neg_pos.mpr hmu_neg
  have hlin_eq : ∀ z, lam + mu * z = c * (zPole - z) := fun z ↦ by
    calc lam + mu * z
        = -(mu * (-lam / mu)) + mu * z := by rw [mul_div_cancel₀ (-lam) hmu_neg.ne, neg_neg]
      _ = c * (zPole - z) := by dsimp only [c, zPole]; ring
  set B := (2 * zPole ^ 2) ^ (-(k : ℝ) / 2)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  set δ := min (zPole / 2) (min (1 / c) (B / c))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set K := EuclideanSpace.unitBallVolume d * (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * c⁻¹
  have hK_pos : 0 < K :=
    mul_pos (mul_pos (EuclideanSpace.unitBallVolume_pos d) (Real.rpow_pos_of_pos (by norm_num) _))
      (inv_pos.mpr hc_pos)
  have hslice_lb : ∀ z ∈ Ico (zPole - δ) zPole,
      K * (zPole - z)⁻¹ ≤
        EuclideanSpace.unitBallVolume d * Real.sqrt (cylRadiusSq k lam mu z) ^ d := by
    intro z hz
    set t := zPole - z
    have ht_pos : 0 < t := sub_pos.mpr hz.2
    have ht_le_δ : t ≤ δ := by linarith [hz.1]
    have hct_pos : 0 < c * t := mul_pos hc_pos ht_pos
    have hct_le1 : c * t ≤ 1 := by
      have : t ≤ 1 / c := ht_le_δ.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (le_div_iff₀' hc_pos).mp this
    have hct_leB : c * t ≤ B := by
      have : t ≤ B / c := ht_le_δ.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (le_div_iff₀' hc_pos).mp this
    have hrpow_ge : 2 * zPole ^ 2 ≤ (1 / (lam + mu * z)) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [hlin_eq, one_div, Real.inv_rpow hct_pos.le, ← Real.rpow_neg hct_pos.le]
      calc 2 * zPole ^ 2
          = B ^ (-((2 : ℝ) / (k : ℝ))) := by
              rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * zPole ^ 2),
                show (-(k : ℝ) / 2) * (-((2 : ℝ) / (k : ℝ))) = 1 by field_simp [hk_pos.ne'],
                Real.rpow_one]
        _ ≤ (c * t) ^ (-((2 : ℝ) / (k : ℝ))) :=
              Real.rpow_le_rpow_of_nonpos hct_pos hct_leB (neg_nonpos.mpr (by positivity))
    have hz_pos : 0 < z := by
      have : δ ≤ zPole / 2 := min_le_left _ _
      linarith [hz.1]
    have hz2_le : z ^ 2 ≤ zPole ^ 2 := sq_le_sq' (by linarith) hz.2.le
    have hrad_ge : (1 / 2 : ℝ) * (c * t) ^ (-((2 : ℝ) / (k : ℝ))) ≤ cylRadiusSq k lam mu z := by
      rw [cylRadiusSq_apply]
      have h1 : (1 / (lam + mu * z)) ^ ((2 : ℝ) / (k : ℝ)) =
          (c * t) ^ (-((2 : ℝ) / (k : ℝ))) := by
        rw [hlin_eq, one_div, Real.inv_rpow hct_pos.le, ← Real.rpow_neg hct_pos.le]
      linarith
    have hsqrt_pow : Real.sqrt (cylRadiusSq k lam mu z) ^ d =
        cylRadiusSq k lam mu z ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (hpos_Ico z ⟨hz_pos.le, hz.2⟩).le]; ring_nf
    have hpow_lb : (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * (c * t) ^ (-(d : ℝ) / (k : ℝ)) ≤
        cylRadiusSq k lam mu z ^ ((d : ℝ) / 2) := by
      calc (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * (c * t) ^ (-(d : ℝ) / (k : ℝ))
          = ((1 / 2 : ℝ) * (c * t) ^ (-((2 : ℝ) / (k : ℝ)))) ^ ((d : ℝ) / 2) := by
              rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hct_pos.le _),
                ← Real.rpow_mul hct_pos.le]
              congr 2; ring
        _ ≤ cylRadiusSq k lam mu z ^ ((d : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hrad_ge (by positivity)
    have hexp_le : -(d : ℝ) / (k : ℝ) ≤ -1 := by
      rw [neg_div, neg_le_neg_iff, one_le_div hk_pos]
      exact Nat.cast_le.mpr hkd
    have hinv_le : c⁻¹ * t⁻¹ ≤ (c * t) ^ (-(d : ℝ) / (k : ℝ)) := by
      calc c⁻¹ * t⁻¹ = (c * t) ^ (-1 : ℝ) := by rw [← mul_inv, Real.rpow_neg_one]
        _ ≤ (c * t) ^ (-(d : ℝ) / (k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hct_pos hct_le1 hexp_le
    rw [hsqrt_pow]
    calc K * t⁻¹
        = EuclideanSpace.unitBallVolume d * ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) * (c⁻¹ * t⁻¹)) := by
            dsimp only [K]; ring
      _ ≤ EuclideanSpace.unitBallVolume d *
            ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) * (c * t) ^ (-(d : ℝ) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg (by norm_num) _))
            (unitBallVolume_nonneg d)
      _ ≤ EuclideanSpace.unitBallVolume d * cylRadiusSq k lam mu z ^ ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow_lb (unitBallVolume_nonneg d)
  set M := max 0 (volume.real Ω)
  have hM_nn : 0 ≤ M := le_max_left _ _
  set ε := δ * Real.exp (-(M / K + 1))
  have hε_pos : 0 < ε := mul_pos hδ_pos (Real.exp_pos _)
  have hε_lt_δ : ε < δ :=
    mul_lt_of_lt_one_right hδ_pos (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hab_le : zPole - δ ≤ zPole - ε := by linarith
  have hcont_sub := continuousOn_cylRadiusSq_of_lt_pole (a := zPole - δ) (b := zPole - ε)
    hk hlam he0 (by linarith)
  have hsub_Ω : cylindricalRegion d (zPole - δ) (zPole - ε) (cylRadiusSq k lam mu) ⊆ Ω :=
    fun x hx ↦ by
      rw [mem_cylindricalRegion_iff] at hx
      have hδ_half : δ ≤ zPole / 2 := min_le_left _ _
      exact ⟨by linarith [hzNeg_Ioo.2, hx.1], by linarith [hx.2.1], hx.2.2⟩
  have hvol_le : volume.real (cylindricalRegion d (zPole - δ) (zPole - ε) (cylRadiusSq k lam mu)) ≤
      M := (measureReal_mono hsub_Ω hne_top).trans (le_max_right _ _)
  have hint_lhs : IntervalIntegrable (fun z ↦ K * (zPole - z)⁻¹) volume (zPole - δ) (zPole - ε) :=
    (ContinuousOn.intervalIntegrable_of_Icc hab_le fun z hz ↦ ContinuousAt.continuousWithinAt <|
      continuousAt_const.mul
        ((continuousAt_const.sub continuousAt_id).inv₀ (by change zPole - z ≠ 0; linarith [hz.2])))
  have hint_rhs : IntervalIntegrable
      (fun z ↦ EuclideanSpace.unitBallVolume d * Real.sqrt (cylRadiusSq k lam mu z) ^ d)
      volume (zPole - δ) (zPole - ε) :=
    (continuousOn_const.mul ((Real.continuous_sqrt.comp_continuousOn hcont_sub).pow d))
      |>.intervalIntegrable_of_Icc hab_le
  have hvol_ge : M + K ≤
      volume.real (cylindricalRegion d (zPole - δ) (zPole - ε) (cylRadiusSq k lam mu)) := by
    rw [volume_real_cylindricalRegion d hab_le hcont_sub (fun z hz ↦
      (hpos_Ico z ⟨by linarith [show δ ≤ zPole / 2 from min_le_left _ _, hz.1],
        by linarith [hz.2]⟩).le)]
    have hmono := intervalIntegral.integral_mono_on hab_le hint_lhs hint_rhs
      fun z hz ↦ hslice_lb z ⟨hz.1, by linarith [hz.2]⟩
    have heval : (∫ z in (zPole - δ)..(zPole - ε), K * (zPole - z)⁻¹) = M + K := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun t ↦ t⁻¹) zPole,
        sub_sub_cancel, sub_sub_cancel, integral_inv_of_pos hε_pos hδ_pos]
      have hdiv : δ / ε = Real.exp (M / K + 1) := by
        dsimp only [ε]; rw [div_mul_eq_div_div, div_self hδ_pos.ne', one_div, ← Real.exp_neg,
          neg_neg]
      rw [hdiv, Real.log_exp]; field_simp [hK_pos.ne']
    linarith
  linarith

private lemma isCompact_starSetOfSphereFun_of_nonneg {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (hnn : ∀ u, 0 ≤ f u) : IsCompact (Convex.starSetOfSphereFun f) := by
  have heq : Convex.starSetOfSphereFun f =
      ⋂ ε : {ε : ℝ // 0 < ε}, Convex.starSetOfSphereFun (fun u ↦ f u + ε.1) := by
    ext x; simp only [Convex.mem_starSetOfSphereFun, mem_iInter]
    exact ⟨fun hx ε u hu ↦ (hx u hu).trans (by linarith [ε.2]),
      fun hx u hu ↦ le_of_forall_pos_le_add fun ε hε ↦ hx ⟨ε, hε⟩ u hu⟩
  exact IsCompact.of_isClosed_subset
    (Convex.isStarBody_starSetOfSphereFun (f := fun u ↦ f u + 1)
      (hf.add continuous_const) (fun u ↦ by linarith [hnn u])).isCompact
    (heq ▸ isClosed_iInter fun ε ↦ (Convex.isStarBody_starSetOfSphereFun
      (f := fun u ↦ f u + ε.1) (hf.add continuous_const)
      (fun u ↦ by linarith [hnn u, ε.2])).isClosed)
    (fun x hx u hu ↦ (hx u hu).trans (by linarith))

/-- Polar boundary-integral representation $\frac{1}{n} \int_{S^{n-1}} f(u)^n \, d\sigma_{n-1}(u)$
of the volume of `Convex.starSetOfSphereFun f` ($n \ge 1$). -/
private theorem volume_real_starSetOfSphereFun_local {n : ℕ} (hn : 1 ≤ n)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (hnn : ∀ u, 0 ≤ f u) :
    volume.real (Convex.starSetOfSphereFun f) =
      (∫ u, f u ^ n ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) / (n : ℝ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set Ω := Convex.starSetOfSphereFun f
  have hK := isCompact_starSetOfSphereFun_of_nonneg hf hnn
  have hint : Integrable (Ω.indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet
  rw [show volume.real Ω = ∫ x in Ω, (1 : ℝ) by rw [setIntegral_const, smul_eq_mul, mul_one],
    ← integral_indicator hK.isClosed.measurableSet,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint, finrank_euclideanSpace_fin,
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hray : EqOn (fun r : ℝ ↦ r ^ (n - 1) • Ω.indicator (fun _ ↦ (1 : ℝ)) (r • u.1))
      ((Iic (f u)).indicator fun r : ℝ ↦ r ^ (n - 1)) (Ioi 0) := fun r (hr : 0 < r) ↦ by
    dsimp only; rw [smul_eq_mul]
    by_cases hle : r ≤ f u
    · rw [indicator_of_mem ((smul_mem_starSetOfSphereFun_iff hr u).mpr hle),
        indicator_of_mem hle, mul_one]
    · rw [indicator_of_notMem (mt (smul_mem_starSetOfSphereFun_iff hr u).mp hle),
        indicator_of_notMem hle, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hray, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← intervalIntegral.integral_of_le (hnn u), integral_pow,
    Nat.sub_add_cancel hn, zero_pow (by omega), sub_zero]
  push_cast [Nat.cast_sub hn]; ring

/-- Polar boundary-integral representation
$\frac{1}{n + 1} \int_{S^{n-1}} f(u)^{n+1} \langle e_0, u \rangle \, d\sigma_{n-1}(u)$ of the
axial moment of `Convex.starSetOfSphereFun f` ($n \ge 1$). -/
private theorem axialMoment_starSetOfSphereFun_local {n : ℕ} (hn : 1 ≤ n)
    (e₀ : EuclideanSpace ℝ (Fin n)) {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Continuous f) (hnn : ∀ u, 0 ≤ f u) :
    axialMoment e₀ (Convex.starSetOfSphereFun f) =
      (∫ u, f u ^ (n + 1) * ⟪e₀, (u : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) / ((n : ℝ) + 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set Ω := Convex.starSetOfSphereFun f
  have hK := isCompact_starSetOfSphereFun_of_nonneg hf hnn
  have hint_id : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x) Ω volume :=
    continuous_id.continuousOn.integrableOn_compact hK
  have hinter : ⟪e₀, ∫ x in Ω, x⟫ = innerSL ℝ e₀ (∫ x in Ω, x) := rfl
  rw [axialMoment_apply, regionMoment_def, hinter, ← (innerSL ℝ e₀).integral_comp_comm hint_id]
  have hint_in : Integrable (Ω.indicator fun x ↦ ⟪e₀, x⟫) volume :=
    ((innerSL ℝ e₀).continuous.continuousOn.integrableOn_compact hK).integrable_indicator
      hK.isClosed.measurableSet
  change ∫ x in Ω, ⟪e₀, x⟫ = _
  rw [← integral_indicator hK.isClosed.measurableSet,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_in, finrank_euclideanSpace_fin,
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hray : EqOn (fun r : ℝ ↦ r ^ (n - 1) • Ω.indicator (fun x ↦ ⟪e₀, x⟫) (r • u.1))
      ((Iic (f u)).indicator fun r : ℝ ↦ r ^ n * ⟪e₀, u.1⟫) (Ioi 0) := fun r (hr : 0 < r) ↦ by
    dsimp only; rw [smul_eq_mul]
    by_cases hle : r ≤ f u
    · rw [indicator_of_mem ((smul_mem_starSetOfSphereFun_iff hr u).mpr hle),
        indicator_of_mem hle, inner_smul_right,
        show r ^ (n - 1) * (r * ⟪e₀, u.1⟫) = (r ^ (n - 1) * r) * ⟪e₀, u.1⟫ by ring,
        ← pow_succ, Nat.sub_add_cancel hn]
    · rw [indicator_of_notMem (mt (smul_mem_starSetOfSphereFun_iff hr u).mp hle),
        indicator_of_notMem hle, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hray, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← intervalIntegral.integral_of_le (hnn u),
    intervalIntegral.integral_mul_const, integral_pow, zero_pow (by positivity), sub_zero]
  ring

/-- Spherical boundary integral identity on $S^{n-1}$ for a continuous radial profile $f$
satisfying $f(u)^m - \lambda f(u)^n - \mu f(u)^{n+1} \langle e_0, u \rangle = 0$. -/
theorem stationary_sphere_integral_identity {m n : ℕ} {lam mu : ℝ}
    {e₀ : EuclideanSpace ℝ (Fin n)} {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Continuous f)
    (hstat : ∀ u, f u ^ m - lam * f u ^ n -
      mu * f u ^ (n + 1) * ⟪e₀, (u : EuclideanSpace ℝ (Fin n))⟫ = 0) :
    (∫ u, f u ^ m ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) -
      (∫ u, lam * f u ^ n ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) -
      (∫ u, mu * f u ^ (n + 1) * ⟪e₀, (u : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) = 0 := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hi1 : Integrable (fun u ↦ f u ^ m) σ := (hf.pow m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun u ↦ lam * f u ^ n) σ :=
    (continuous_const.mul (hf.pow n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi12 : Integrable (fun u ↦ f u ^ m - lam * f u ^ n) σ := hi1.sub hi2
  have hi3 : Integrable (fun u ↦ mu * f u ^ (n + 1) * ⟪e₀, u.1⟫) σ :=
    ((continuous_const.mul (hf.pow (n + 1))).mul
      ((innerSL ℝ e₀).continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
  simp [hstat]

/-- Stationary virial identity $(S_{n-1} / V_m) T(m, n) - \lambda n V - \mu (n + 1) M = 0$
relating `starThickness`, Lebesgue volume, and `axialMoment` of `Convex.starSetOfSphereFun f`. -/
theorem stationary_virial_identity {m n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    {e₀ : EuclideanSpace ℝ (Fin n)} {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Continuous f) (hnn : ∀ u, 0 ≤ f u)
    (hstat : ∀ u, f u ^ m - lam * f u ^ n -
      mu * f u ^ (n + 1) * ⟪e₀, (u : EuclideanSpace ℝ (Fin n))⟫ = 0) :
    (TauCeti.roundSphereVolume (n - 1) / EuclideanSpace.unitBallVolume m) * starThickness m n f -
      lam * (n : ℝ) * volume.real (Convex.starSetOfSphereFun f) -
      mu * ((n : ℝ) + 1) * axialMoment e₀ (Convex.starSetOfSphereFun f) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hVm : EuclideanSpace.unitBallVolume m ≠ 0 := (EuclideanSpace.unitBallVolume_pos m).ne'
  have hSn : TauCeti.roundSphereVolume (n - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos (n - 1)).ne'
  have h75 := stationary_sphere_integral_identity hf hstat
  rw [starThickness_def, volume_real_starSetOfSphereFun_local hn hf hnn,
    axialMoment_starSetOfSphereFun_local hn e₀ hf hnn]
  have h1 : (TauCeti.roundSphereVolume (n - 1) / EuclideanSpace.unitBallVolume m) *
      (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1) *
        ∫ u, f u ^ m ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ∫ u, f u ^ m ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    field_simp [hVm, hSn]
  have h2 : lam * (n : ℝ) *
      ((∫ u, f u ^ n ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) / (n : ℝ)) =
      ∫ u, lam * f u ^ n ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    rw [integral_const_mul]; field_simp [hn0]
  have h3 : mu * ((n : ℝ) + 1) *
      ((∫ u, f u ^ (n + 1) * ⟪e₀, (u : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) / ((n : ℝ) + 1)) =
      ∫ u, mu * f u ^ (n + 1) * ⟪e₀, (u : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    have hm : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ mu * f u ^ (n + 1) * ⟪e₀, u.1⟫) =
        fun u ↦ mu * (f u ^ (n + 1) * ⟪e₀, u.1⟫) := funext fun _ ↦ mul_assoc _ _ _
    rw [hm, integral_const_mul]; field_simp [hn1]
  rw [h1, h2, h3]; exact h75

/-- Corollary of `stationary_virial_identity` when $f$ satisfies the reduced polar stationary
equation $1 - \lambda f(u)^{n-m} - \mu f(u)^{n-m+1} \langle e_0, u \rangle = 0$ for
$1 \le m \le n$. -/
theorem stationary_virial_identity_of_polar {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {lam mu : ℝ}
    {e₀ : EuclideanSpace ℝ (Fin n)} {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Continuous f) (hnn : ∀ u, 0 ≤ f u)
    (hpol : ∀ u, 1 - lam * f u ^ (n - m) -
      mu * f u ^ (n - m + 1) * ⟪e₀, (u : EuclideanSpace ℝ (Fin n))⟫ = 0) :
    (TauCeti.roundSphereVolume (n - 1) / EuclideanSpace.unitBallVolume m) * starThickness m n f -
      lam * (n : ℝ) * volume.real (Convex.starSetOfSphereFun f) -
      mu * ((n : ℝ) + 1) * axialMoment e₀ (Convex.starSetOfSphereFun f) = 0 := by
  refine stationary_virial_identity (hm.trans hmn) hf hnn fun u ↦ ?_
  have h1 : f u ^ m * f u ^ (n - m) = f u ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
  have h2 : f u ^ m * f u ^ (n - m + 1) = f u ^ (n + 1) := by
    rw [← pow_add, show m + (n - m + 1) = n + 1 by omega]
  calc f u ^ m - lam * f u ^ n - mu * f u ^ (n + 1) * ⟪e₀, u.1⟫
      = f u ^ m * (1 - lam * f u ^ (n - m) - mu * f u ^ (n - m + 1) * ⟪e₀, u.1⟫) := by
          rw [← h1, ← h2]; ring
    _ = 0 := by rw [hpol u, mul_zero]

/-- Counterexample to the plus-sign stationary virial expression on the unit disc
$\overline{B}(0, 1) \subseteq \mathbb{R}^2$ ($n = 2, m = 1, \lambda = 1, \mu = 0, f \equiv 1$):
every boundary point satisfies `polarStationaryEq`, the plus-sign sum evaluates to $4\pi \ne 0$,
and the minus-sign stationary virial expression evaluates to $0$. -/
theorem erratum_eq76_plus_sign_counterexample :
    let f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun _ ↦ 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    Convex.starSetOfSphereFun f = closedBall 0 1 ∧
      (∀ u θ, polarStationaryEq (2 - 1) 1 0 (f u) θ) ∧
      (TauCeti.roundSphereVolume (2 - 1) / EuclideanSpace.unitBallVolume 1) *
          starThickness 1 2 f +
        (1 : ℝ) * (2 : ℝ) * volume.real (Convex.starSetOfSphereFun f) +
        (0 : ℝ) * ((2 : ℝ) + 1) * axialMoment e₀ (Convex.starSetOfSphereFun f) = 4 * Real.pi ∧
      4 * Real.pi ≠ 0 ∧
      (TauCeti.roundSphereVolume (2 - 1) / EuclideanSpace.unitBallVolume 1) *
          starThickness 1 2 f -
        (1 : ℝ) * (2 : ℝ) * volume.real (Convex.starSetOfSphereFun f) -
        (0 : ℝ) * ((2 : ℝ) + 1) * axialMoment e₀ (Convex.starSetOfSphereFun f) = 0 := by
  intro f e₀
  have hset : Convex.starSetOfSphereFun f = closedBall 0 1 := starSetOfSphereFun_const zero_le_one
  have hpol : ∀ u θ, polarStationaryEq (2 - 1) 1 0 (f u) θ := fun _ _ ↦ by
    simp [polarStationaryEq_iff, f]
  have hvol : volume.real (Convex.starSetOfSphereFun f) = Real.pi := by
    rw [hset, measureReal_def, EuclideanSpace.volume_closedBall_toReal_eq 2 zero_le_one,
      EuclideanSpace.unitBallVolume_two]; ring
  have hT : starThickness 1 2 f = 2 := by
    rw [starThickness_def, show 2 - 1 = 1 from rfl]
    simp only [f, pow_one, integral_const, smul_eq_mul, mul_one,
      toSphere_real_univ_eq_roundSphereVolume 1, EuclideanSpace.unitBallVolume_one,
      roundSphereVolume_one]
    exact div_mul_cancel₀ 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hvir := stationary_virial_identity_of_polar (m := 1) (n := 2) le_rfl (by omega)
    (lam := 1) (mu := 0) (e₀ := e₀) (f := f) continuous_const (fun _ ↦ zero_le_one)
    (fun _ ↦ by simp [f])
  refine ⟨hset, hpol, ?_, mul_ne_zero (by norm_num) Real.pi_ne_zero, hvir⟩
  rw [hT, hvol, show 2 - 1 = 1 from rfl, roundSphereVolume_one, EuclideanSpace.unitBallVolume_one]
  ring

/-! ### Section 7.6: Rescaled polynomial factorization and odd- vs even-codimension parity -/

/-- Exact polynomial factorization
$1 - (k + 1) w^k + k w^{k+1} = (w - 1)^2 \sum_{j=0}^{k-1} (j + 1) w^j$. -/
theorem rescaled_critical_poly_factor (k : ℕ) (w : ℝ) :
    1 - ((k : ℝ) + 1) * w ^ k + (k : ℝ) * w ^ (k + 1) =
      (w - 1) ^ 2 * ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * w ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]; push_cast; ring

/-- Rescaling identity $1 - \lambda z^k - \mu_{\mathrm{crit}} z^{k+1} = 1 - (k + 1) w^k + k w^{k+1}$
under $w = z / \mathrm{criticalZPlus}(k, \lambda)$ for $k \ge 1$ and $\lambda > 0$. -/
theorem rescaled_critical_eq_repair {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    let w := z / criticalZPlus k lam
    1 - lam * z ^ k +
        (k : ℝ) * (lam ^ (((k : ℝ) + 1) / (k : ℝ)) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))) *
          z ^ (k + 1) =
      1 - ((k : ℝ) + 1) * w ^ k + (k : ℝ) * w ^ (k + 1) := by
  intro w
  have hz₀ := criticalZPlus_pos k hlam
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hmu : (k : ℝ) *
      (lam ^ (((k : ℝ) + 1) / (k : ℝ)) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))) =
      -criticalMu k lam := by rw [criticalMu_def]; ring
  have hz_eq : z = w * criticalZPlus k lam := (div_mul_cancel₀ z hz₀.ne').symm
  rw [hmu, hz_eq, pow_succ (w * criticalZPlus k lam) k, mul_pow, criticalZPlus_pow hk hlam]
  calc 1 - lam * (w ^ k * (((k : ℝ) + 1) / lam)) +
        -criticalMu k lam * (w ^ k * (((k : ℝ) + 1) / lam) * (w * criticalZPlus k lam))
      = 1 - ((k : ℝ) + 1) * w ^ k -
          (criticalMu k lam * criticalZPlus k lam) * (((k : ℝ) + 1) / lam) * w ^ (k + 1) := by
            rw [pow_succ w k]; field_simp [hlam.ne']; ring
    _ = 1 - ((k : ℝ) + 1) * w ^ k + (k : ℝ) * w ^ (k + 1) := by
          rw [criticalMu_mul_criticalZPlus hk hlam]; field_simp [hlam.ne', hk1]; ring

/-- For even codimension `Even k` ($k \ge 1$), negative roots $z < 0$ of `cylRadiusSq` at
$\mu = \mu_{\mathrm{crit}}$ correspond to negative roots of $\sum_{j=0}^{k-1} (j + 1) w^j = 0$,
and there is a unique negative root $w_- \in (-1, 0)$. -/
theorem even_codim_neg_root_iff_and_unique {k : ℕ} (hk : 1 ≤ k) (heven : Even k) {lam : ℝ}
    (hlam : 0 < lam) :
    (∀ z < 0, cylRadiusSq k lam (criticalMu k lam) z = 0 ↔
      ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * (z / criticalZPlus k lam) ^ j = 0) ∧
    ∃! w : ℝ, w < 0 ∧ ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * w ^ j = 0 ∧ w ∈ Ioo (-1) 0 := by
  set z₀ := criticalZPlus k lam
  have hz₀ := criticalZPlus_pos k hlam
  have hmu1 : criticalMu k lam = eccentricityMu k lam 1 := by simp
  have hiff : ∀ z < 0, cylRadiusSq k lam (criticalMu k lam) z = 0 ↔
      ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * (z / z₀) ^ j = 0 := fun z hz ↦ by
    have hpos : 0 < lam + criticalMu k lam * z := by
      nlinarith [criticalMu_neg hk hlam]
    rw [(cylRadiusSq_sign_trichotomy hk hpos).2.1, hmu1, rescaled_product_eq hk hlam 1 z]
    set w := z / z₀
    have hw_neg : w < 0 := div_neg_of_neg_of_pos hz hz₀
    have habs_even : |w| ^ k = w ^ k := by rw [abs_of_neg hw_neg, heven.neg_pow]
    change (((k : ℝ) + 1) - 1 * (k : ℝ) * w) * |w| ^ k = 1 ↔ _
    rw [habs_even]
    have hpoly : (((k : ℝ) + 1) - 1 * (k : ℝ) * w) * w ^ k = 1 ↔
        1 - ((k : ℝ) + 1) * w ^ k + (k : ℝ) * w ^ (k + 1) = 0 := by
      rw [pow_succ]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpoly, rescaled_critical_poly_factor k w, mul_eq_zero,
      or_iff_right (pow_ne_zero 2 (by linarith : w - 1 ≠ 0))]
  refine ⟨hiff, ?_⟩
  obtain ⟨zNeg, hzNeg_Ioo, hzNeg_eq, huniq, _⟩ := neg_root_cylRadiusSq_full hk hlam zero_le_one
  rw [← hmu1] at hzNeg_eq huniq
  set wNeg := zNeg / z₀
  have hwNeg_Ioo : wNeg ∈ Ioo (-1) 0 :=
    ⟨(lt_div_iff₀ hz₀).mpr (by linarith [hzNeg_Ioo.1]), div_neg_of_neg_of_pos hzNeg_Ioo.2 hz₀⟩
  refine ⟨wNeg, ⟨hwNeg_Ioo.2, (hiff zNeg hzNeg_Ioo.2).mp hzNeg_eq, hwNeg_Ioo⟩, ?_⟩
  rintro w ⟨hw_neg, hw_sum, _⟩
  have hz_neg : w * z₀ < 0 := mul_neg_of_neg_of_pos hw_neg hz₀
  have hz_eq : w * z₀ = zNeg := (huniq (w * z₀) hz_neg).mp
    ((hiff (w * z₀) hz_neg).mpr (by rwa [mul_div_cancel_right₀ w hz₀.ne']))
  exact (div_eq_iff hz₀.ne').mpr hz_eq.symm |>.symm

/-- For odd codimension `Odd k`, the polynomial $1 - (k + 1) w^k + k w^{k+1}$ is strictly greater
than $1$ for all $w < 0$ (hence has no negative real roots). -/
theorem odd_codim_rescaled_poly_gt_one_of_neg {k : ℕ} (hodd : Odd k) {w : ℝ} (hw : w < 0) :
    1 < 1 - ((k : ℝ) + 1) * w ^ k + (k : ℝ) * w ^ (k + 1) := by
  have hwk_neg : w ^ k < 0 := hodd.pow_neg hw
  have hwk1_pos : 0 < w ^ (k + 1) := (hodd.add_odd odd_one).pow_pos hw.ne
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  nlinarith

/-- For odd codimension `Odd k`, negative roots $z < 0$ of `cylRadiusSq` at
$\mu = \mu_{\mathrm{crit}}$ satisfy $1 + (k + 1) w^k - k w^{k+1} = 0$ ($w = z / z_+$), which has a
unique negative root $w_- \in (-1, 0)$. -/
theorem odd_codim_neg_root_iff_and_unique {k : ℕ} (hk : 1 ≤ k) (hodd : Odd k) {lam : ℝ}
    (hlam : 0 < lam) :
    (∀ z < 0, cylRadiusSq k lam (criticalMu k lam) z = 0 ↔
      1 + ((k : ℝ) + 1) * (z / criticalZPlus k lam) ^ k -
        (k : ℝ) * (z / criticalZPlus k lam) ^ (k + 1) = 0) ∧
    ∃! w : ℝ, w < 0 ∧ 1 + ((k : ℝ) + 1) * w ^ k - (k : ℝ) * w ^ (k + 1) = 0 ∧ w ∈ Ioo (-1) 0 := by
  set z₀ := criticalZPlus k lam
  have hz₀ := criticalZPlus_pos k hlam
  have hmu1 : criticalMu k lam = eccentricityMu k lam 1 := by simp
  have hiff : ∀ z < 0, cylRadiusSq k lam (criticalMu k lam) z = 0 ↔
      1 + ((k : ℝ) + 1) * (z / z₀) ^ k - (k : ℝ) * (z / z₀) ^ (k + 1) = 0 := fun z hz ↦ by
    have hpos : 0 < lam + criticalMu k lam * z := by nlinarith [criticalMu_neg hk hlam]
    rw [(cylRadiusSq_sign_trichotomy hk hpos).2.1, hmu1, rescaled_product_eq hk hlam 1 z]
    set w := z / z₀
    have hw_neg : w < 0 := div_neg_of_neg_of_pos hz hz₀
    have habs_odd : |w| ^ k = -(w ^ k) := by rw [abs_of_neg hw_neg, hodd.neg_pow]
    change (((k : ℝ) + 1) - 1 * (k : ℝ) * w) * |w| ^ k = 1 ↔ _
    rw [habs_odd, pow_succ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨hiff, ?_⟩
  obtain ⟨zNeg, hzNeg_Ioo, hzNeg_eq, huniq, _⟩ := neg_root_cylRadiusSq_full hk hlam zero_le_one
  rw [← hmu1] at hzNeg_eq huniq
  set wNeg := zNeg / z₀
  have hwNeg_Ioo : wNeg ∈ Ioo (-1) 0 :=
    ⟨(lt_div_iff₀ hz₀).mpr (by linarith [hzNeg_Ioo.1]), div_neg_of_neg_of_pos hzNeg_Ioo.2 hz₀⟩
  refine ⟨wNeg, ⟨hwNeg_Ioo.2, (hiff zNeg hzNeg_Ioo.2).mp hzNeg_eq, hwNeg_Ioo⟩, ?_⟩
  rintro w ⟨hw_neg, hw_eq, _⟩
  have hz_neg : w * z₀ < 0 := mul_neg_of_neg_of_pos hw_neg hz₀
  have hz_eq : w * z₀ = zNeg := (huniq (w * z₀) hz_neg).mp
    ((hiff (w * z₀) hz_neg).mpr (by rwa [mul_div_cancel_right₀ w hz₀.ne']))
  exact (div_eq_iff hz₀.ne').mpr hz_eq.symm |>.symm

/-- Odd-codimension counterexample at $n = 4, m = 1$ ($k = 3, \lambda = 4, z_+ = 1,
\mu_{\mathrm{crit}} = -3$): the minus-sign polynomial evaluates to $-6 \ne 0$ at $z = 1$,
$(w - 1)^2 (3 w^2 + 2 w + 1)$ is strictly positive for all $w < 0$, while `cylRadiusSq 3 4 (-3)`
has a unique negative root $z_- \in (-1, 0)$ satisfying $1 + 4 z_-^3 - 3 z_-^4 = 0$. -/
theorem erratum_eq734_735_odd_codim_counterexample :
    criticalZPlus 3 4 = 1 ∧ criticalMu 3 4 = -3 ∧
      (1 : ℝ) - 4 * (1 : ℝ) ^ 3 -
        ((4 : ℝ) ^ (((3 : ℝ) + 1) / 3) / (((3 : ℝ) + 1) ^ (((3 : ℝ) + 1) / 3))) * 3 * (1 : ℝ) ^ 4 =
        -6 ∧ (-6 : ℝ) ≠ 0 ∧
      (∀ w : ℝ, w < 0 → 0 < (w - 1) ^ 2 * (3 * w ^ 2 + 2 * w + 1)) ∧
      ∃! z : ℝ, z < 0 ∧ cylRadiusSq 3 4 (-3) z = 0 ∧ z ∈ Ioo (-1) 0 ∧
        1 + 4 * z ^ 3 - 3 * z ^ 4 = 0 := by
  have hz₀ : criticalZPlus 3 4 = 1 := by
    rw [criticalZPlus_def]; norm_num
  have hmu : criticalMu 3 4 = -3 := by
    rw [criticalMu_def]; push_cast
    rw [show ((3 : ℝ) + 1) = 4 by norm_num,
      div_self (Real.rpow_pos_of_pos (by norm_num) _).ne']
    norm_num
  have heq734 : (1 : ℝ) - 4 * (1 : ℝ) ^ 3 -
      ((4 : ℝ) ^ (((3 : ℝ) + 1) / 3) / (((3 : ℝ) + 1) ^ (((3 : ℝ) + 1) / 3))) * 3 * (1 : ℝ) ^ 4 =
      -6 := by
    rw [show ((3 : ℝ) + 1) = 4 by norm_num, div_self (Real.rpow_pos_of_pos (by norm_num) _).ne']
    norm_num
  have hno_neg : ∀ w : ℝ, w < 0 → 0 < (w - 1) ^ 2 * (3 * w ^ 2 + 2 * w + 1) := fun w hw ↦
    mul_pos (sq_pos_of_ne_zero (by linarith))
      (by have : 3 * w ^ 2 + 2 * w + 1 = 2 * w ^ 2 + (w + 1) ^ 2 := by ring
          rw [this]; nlinarith [sq_pos_of_ne_zero hw.ne, sq_nonneg (w + 1)])
  obtain ⟨hiff, wNeg, ⟨hw_neg, hw_eq, hw_Ioo⟩, hw_uniq⟩ :=
    odd_codim_neg_root_iff_and_unique (k := 3) (by omega) ⟨1, by ring⟩ (lam := 4) (by norm_num)
  rw [hz₀, hmu] at hiff
  simp only [div_one] at hiff
  have hw_poly : 1 + 4 * wNeg ^ 3 - 3 * wNeg ^ 4 = 0 := by norm_num at hw_eq; exact hw_eq
  refine ⟨hz₀, hmu, heq734, by norm_num, hno_neg, wNeg,
    ⟨hw_neg, (hiff wNeg hw_neg).mpr hw_eq, hw_Ioo, hw_poly⟩, ?_⟩
  rintro z ⟨hz_neg, hz_cyl, hz_Ioo, _⟩
  exact hw_uniq z ⟨hz_neg, (hiff z hz_neg).mp hz_cyl, hz_Ioo⟩

end Papers.arxiv_2211_09704

end

end
