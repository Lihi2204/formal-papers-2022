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

public import Papers.arxiv_2211_09704.CrossSection
public import Papers.arxiv_2211_09704.EccentricityRegimes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cubic Stationary Shapes ($n = 3, m = 1$)

Formalization of Section 7.3 (Eqs. 7.14--7.22) of `arXiv:2211.09704v1` (*Regions exhibiting
stationary values of average cross section* by Kyeong Min Kim) on canonical
`EuclideanSpace ℝ (Fin 3)`, `Convex.starSetOfSphereFun`, `cylindricalRegion`, `avgCrossSection`,
`axialMoment`, and `MeasureTheory.volume` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
cubic polar stationary equation `polarStationaryEq 2`, Cardano / Vieta rescaling
$\rho^3 - 3\rho + 2 e \cos\theta = 0$ and $\omega^6 + 2 e \cos\theta \, \omega^3 + 1 = 0$,
three secant radial branches `cubicSecantBranch` ($j \in \{0, 1, 2\}$), sign classification on
$\cos\theta > 0$ versus $\cos\theta < 0$, and exact critical ($e = 1$) cylindrical evaluations of
volume $V$, axial moment $M$, and average chord length $T(1, 3)$ via
`stationary_virial_identity_of_polar`.

## Main declarations

* `Papers.«arxiv-2211.09704».eccentricityMu_two_eq`,
  `Papers.«arxiv-2211.09704».polarStationaryEq_two_iff_depressedCubic`,
  `Papers.«arxiv-2211.09704».depressedCubic_cardano_poly_iff`,
  `Papers.«arxiv-2211.09704».cubicSecantBranch`,
  `Papers.«arxiv-2211.09704».polarStationaryEq_two_cubicSecantBranch`,
  `Papers.«arxiv-2211.09704».cubicSecantBranch_sign_classification`,
  `Papers.«arxiv-2211.09704».criticalZNegTwo`,
  `Papers.«arxiv-2211.09704».critical_three_one_volume_moment_and_thickness`.

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Section 7.3, Eqs. (7.14)--(7.22)
  (`arXiv:2211.09704v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Section 7.3: $n = 3, m = 1$ (Eqs. 7.14--7.22) -/

/-- Exact value `eccentricityMu 2 lam e = -(2 * Real.sqrt 3 / 9) * lam ^ ((3 : ℝ) / 2) * e` for
codimension $k = 2$ (Eq. 7.15). -/
theorem eccentricityMu_two_eq (lam e : ℝ) :
    eccentricityMu 2 lam e = -(2 * Real.sqrt 3 / 9) * lam ^ ((3 : ℝ) / 2) * e := by
  rw [eccentricityMu_apply, criticalMu_def]
  push_cast
  have h3_eq : ((2 : ℝ) + 1) ^ (((2 : ℝ) + 1) / (2 : ℝ)) = 3 * Real.sqrt 3 := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h3_eq, show ((2 : ℝ) + 1) / (2 : ℝ) = (3 : ℝ) / 2 by norm_num]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hne]; ring_nf; rw [hsq3]; ring

/-- Depressed cubic reduction (Eqs. 7.16--7.17): under $\rho = \sqrt{3} / (\sqrt{\lambda} r)$,
`polarStationaryEq 2 lam (eccentricityMu 2 lam e) r θ` is equivalent to
$\rho^3 - 3\rho + 2 e \cos\theta = 0$ for $\lambda > 0$ and $r \ne 0$. -/
theorem polarStationaryEq_two_iff_depressedCubic {lam e r θ : ℝ} (hlam : 0 < lam) (hr : r ≠ 0) :
    let rho := Real.sqrt 3 / (Real.sqrt lam * r)
    polarStationaryEq 2 lam (eccentricityMu 2 lam e) r θ ↔
      rho ^ 3 - 3 * rho + 2 * e * Real.cos θ = 0 := by
  intro rho
  rw [polarStationaryEq_iff, eccentricityMu_two_eq]
  have hrpow : lam ^ ((3 : ℝ) / 2) = lam * Real.sqrt lam := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hlam, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqlam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hlam_ne := (Real.sqrt_pos.mpr hlam).ne'
  have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hrho_ne : rho ≠ 0 := div_ne_zero h3_ne (mul_ne_zero hlam_ne hr)
  have hr_eq : r = Real.sqrt 3 / (Real.sqrt lam * rho) := by
    dsimp only [rho]; field_simp [hlam_ne, hr]
  have hpow3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  have hlam3 : Real.sqrt lam ^ 3 = lam * Real.sqrt lam := by rw [pow_succ, hsqlam]
  have hsq : r ^ 2 = 3 / (lam * rho ^ 2) := by
    rw [hr_eq, div_pow, hsq3, mul_pow, hsqlam]
  have hcube : r ^ (2 + 1) = 3 * Real.sqrt 3 / (lam * Real.sqrt lam * rho ^ 3) := by
    rw [show (2 + 1 : ℕ) = 3 by rfl, hr_eq, div_pow, hpow3, mul_pow, hlam3]
  have hident : 1 - lam * r ^ 2 - (-(2 * Real.sqrt 3 / 9) * lam ^ ((3 : ℝ) / 2) * e) *
      r ^ (2 + 1) * Real.cos θ = (rho ^ 3 - 3 * rho + 2 * e * Real.cos θ) / rho ^ 3 := by
    rw [hsq, hcube, hrpow]
    field_simp [hlam.ne', hlam_ne, hrho_ne]
    rw [hsq3]
    ring
  rw [hident, div_eq_zero_iff, or_iff_left (pow_ne_zero 3 hrho_ne)]

/-- Complex Cardano sextic identity (Eq. 7.18): for $\omega \ne 0$ and
$\rho = \omega + \omega^{-1}$, $\rho^3 - 3\rho + 2 e \cos\theta = 0 \iff
\omega^6 + 2 e \cos\theta \, \omega^3 + 1 = 0$. -/
theorem depressedCubic_cardano_poly_iff {ω : ℂ} (hω : ω ≠ 0) (e θ : ℝ) :
    let rho : ℂ := ω + ω⁻¹
    rho ^ 3 - 3 * rho + 2 * (e : ℂ) * Complex.cos (θ : ℂ) = 0 ↔
      ω ^ 6 + 2 * (e : ℂ) * Complex.cos (θ : ℂ) * ω ^ 3 + 1 = 0 := by
  intro rho
  have hident : rho ^ 3 - 3 * rho + 2 * (e : ℂ) * Complex.cos (θ : ℂ) =
      (ω ^ 6 + 2 * (e : ℂ) * Complex.cos (θ : ℂ) * ω ^ 3 + 1) / ω ^ 3 := by
    dsimp only [rho]
    field_simp [hω]
    ring
  rw [hident, div_eq_zero_iff, or_iff_left (pow_ne_zero 3 hω)]

/-- Three secant branches $r_j(\theta) = \frac{\sqrt{3}}{2\sqrt{\lambda}} \sec\!\left(
\frac{(2j+1)\pi - \arccos(e\cos\theta)}{3}\right)$ ($j = 0, 1, 2$) solving the $n = 3, m = 1$
polar stationary equation (Eq. 7.19). -/
def cubicSecantBranch (j : Fin 3) (lam e θ : ℝ) : ℝ :=
  (Real.sqrt 3 / (2 * Real.sqrt lam)) /
    Real.cos (((2 * (j : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ)) / 3)

theorem cubicSecantBranch_def (j : Fin 3) (lam e θ : ℝ) :
    cubicSecantBranch j lam e θ =
      (Real.sqrt 3 / (2 * Real.sqrt lam)) /
        Real.cos (((2 * (j : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ)) / 3) := by rfl

@[simp]
theorem cubicSecantBranch_apply (j : Fin 3) (lam e θ : ℝ) :
    cubicSecantBranch j lam e θ =
      (Real.sqrt 3 / (2 * Real.sqrt lam)) /
        Real.cos (((2 * (j : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ)) / 3) := by rfl

private lemma cos_three_mul_real (α : ℝ) :
    Real.cos (3 * α) = 4 * Real.cos α ^ 3 - 3 * Real.cos α := by
  have h := congrArg Complex.re (Complex.cos_three_mul (α : ℂ))
  have hL : (Complex.cos (3 * (α : ℂ))).re = Real.cos (3 * α) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re]
  have hR : (4 * Complex.cos (α : ℂ) ^ 3 - 3 * Complex.cos (α : ℂ)).re =
      4 * Real.cos α ^ 3 - 3 * Real.cos α := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  exact hL.symm.trans (h.trans hR)

private lemma cos_cubicBranchAngle_eq_root {e θ : ℝ} (j : Fin 3) (hecos : |e * Real.cos θ| ≤ 1) :
    let α := ((2 * (j : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ)) / 3
    (2 * Real.cos α) ^ 3 - 3 * (2 * Real.cos α) + 2 * e * Real.cos θ = 0 := by
  intro α
  have h3 : 3 * α = (2 * (j : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ) := by
    dsimp only [α]; ring
  have hcos3 : Real.cos (3 * α) = -e * Real.cos θ := by
    rw [h3]
    have hc : Real.cos (Real.arccos (e * Real.cos θ)) = e * Real.cos θ :=
      Real.cos_arccos (abs_le.mp hecos).1 (abs_le.mp hecos).2
    fin_cases j
    · change Real.cos ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ)) = _
      rw [Nat.cast_zero, mul_zero, zero_add, one_mul, Real.cos_pi_sub, hc]; ring
    · change Real.cos ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ)) = _
      rw [show (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ) =
        (Real.pi - Real.arccos (e * Real.cos θ)) + 2 * Real.pi by norm_num; ring,
        Real.cos_add_two_pi, Real.cos_pi_sub, hc]; ring
    · change Real.cos ((2 * ((2 : ℕ) : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ)) = _
      rw [show (2 * ((2 : ℕ) : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ) =
        ((Real.pi - Real.arccos (e * Real.cos θ)) + 2 * Real.pi) + 2 * Real.pi by norm_num; ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_pi_sub, hc]; ring
  have htriple := cos_three_mul_real α
  linarith

/-- For $|e\cos\theta| \le 1$, $\lambda > 0$, and nonvanishing branch denominator
$\cos\alpha_j \ne 0$, each secant branch `cubicSecantBranch j lam e θ` solves
`polarStationaryEq 2 lam (eccentricityMu 2 lam e) (cubicSecantBranch j lam e θ) θ` (Eq. 7.19),
and the corresponding unit complex root $\omega_j = e^{i \alpha_j}$ solves Eq. (7.18). -/
theorem polarStationaryEq_two_cubicSecantBranch (j : Fin 3) {lam e θ : ℝ} (hlam : 0 < lam)
    (hecos : |e * Real.cos θ| ≤ 1)
    (hcos_ne : Real.cos (((2 * (j : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ)) / 3) ≠ 0) :
    let α := ((2 * (j : ℝ) + 1) * Real.pi - Real.arccos (e * Real.cos θ)) / 3
    let ω : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    ω ≠ 0 ∧ ω ^ 6 + 2 * (e : ℂ) * Complex.cos (θ : ℂ) * ω ^ 3 + 1 = 0 ∧
      polarStationaryEq 2 lam (eccentricityMu 2 lam e) (cubicSecantBranch j lam e θ) θ := by
  intro α ω
  have hr_ne : cubicSecantBranch j lam e θ ≠ 0 := by
    rw [cubicSecantBranch_apply]
    exact div_ne_zero (by positivity) hcos_ne
  have hrho : Real.sqrt 3 / (Real.sqrt lam * cubicSecantBranch j lam e θ) = 2 * Real.cos α := by
    rw [cubicSecantBranch_apply]
    change Real.sqrt 3 / (Real.sqrt lam * ((Real.sqrt 3 / (2 * Real.sqrt lam)) / Real.cos α)) =
      2 * Real.cos α
    field_simp [(Real.sqrt_pos.mpr hlam).ne', (by positivity : Real.sqrt 3 ≠ 0), hcos_ne]
  have hpol : polarStationaryEq 2 lam (eccentricityMu 2 lam e) (cubicSecantBranch j lam e θ) θ :=
    (polarStationaryEq_two_iff_depressedCubic hlam hr_ne).mpr
      (hrho ▸ cos_cubicBranchAngle_eq_root j hecos)
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hρ_eq : ω + ω⁻¹ = ((2 * Real.cos α : ℝ) : ℂ) := by
    dsimp only [ω]
    rw [← Complex.exp_neg, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have h6 : ω ^ 6 + 2 * (e : ℂ) * Complex.cos (θ : ℂ) * ω ^ 3 + 1 = 0 := by
    have hiff := depressedCubic_cardano_poly_iff hω_ne e θ
    dsimp only at hiff
    rw [← hiff, hρ_eq]
    have hre := congrArg (fun x : ℝ ↦ (x : ℂ)) (cos_cubicBranchAngle_eq_root j hecos)
    simpa [α, Complex.ofReal_cos] using hre
  exact ⟨hω_ne, h6, hpol⟩

/-- Sign classification and ordering of the three secant branches (Section 7.3 prose, line 688):
for $\lambda > 0$ and $0 < e \le 1$,
* when $e\cos\theta \in (0, 1]$ ($\cos\theta > 0$): $r_0 > 0, r_1 < 0, r_2 > 0$, $r_0 \le r_2$, and
  $r_0 < r_2$ whenever $e < 1$ or $\cos\theta < 1$ (with double cusp $r_0 = r_2$ at $e = 1,
  \cos\theta = 1$),
* when $e\cos\theta \in [-1, 0)$ ($\cos\theta < 0$): $r_0 > 0, r_1 < 0, r_2 < 0$
  (one positive root and two negative roots),
* for all $\theta \in \mathbb{R}$: $r_0 > 0$ and $r_0 \le \frac{\sqrt{3}}{\sqrt{\lambda}}$. -/
theorem cubicSecantBranch_sign_classification {lam e : ℝ} (hlam : 0 < lam) (he0 : 0 < e)
    (_he1 : e ≤ 1) :
    (∀ θ, 0 < cubicSecantBranch 0 lam e θ ∧
        cubicSecantBranch 0 lam e θ ≤ Real.sqrt 3 / Real.sqrt lam) ∧
      (∀ θ, cubicSecantBranch 1 lam e θ < 0) ∧
      (∀ θ, 0 < Real.cos θ →
        0 < cubicSecantBranch 0 lam e θ ∧ cubicSecantBranch 1 lam e θ < 0 ∧
          0 < cubicSecantBranch 2 lam e θ ∧
          cubicSecantBranch 0 lam e θ ≤ cubicSecantBranch 2 lam e θ ∧
          (e * Real.cos θ < 1 →
            cubicSecantBranch 0 lam e θ < cubicSecantBranch 2 lam e θ)) ∧
      (∀ θ, Real.cos θ < 0 →
        0 < cubicSecantBranch 0 lam e θ ∧ cubicSecantBranch 1 lam e θ < 0 ∧
          cubicSecantBranch 2 lam e θ < 0) := by
  have hnum_pos : 0 < Real.sqrt 3 / (2 * Real.sqrt lam) := by positivity
  have hr0_bound : ∀ θ, 0 < cubicSecantBranch 0 lam e θ ∧
      cubicSecantBranch 0 lam e θ ≤ Real.sqrt 3 / Real.sqrt lam := fun θ ↦ by
    set θe := Real.arccos (e * Real.cos θ)
    have hθe_mem : θe ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hα_mem : (Real.pi - θe) / 3 ∈ Icc 0 (Real.pi / 3) :=
      ⟨by linarith [hθe_mem.2], by linarith [hθe_mem.1]⟩
    have hcos_ge : 1 / 2 ≤ Real.cos ((Real.pi - θe) / 3) := by
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hα_mem.1], by linarith [hα_mem.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα_mem.2
      simpa [Real.cos_pi_div_three] using h1
    rw [cubicSecantBranch_apply]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, zero_add, one_mul]
    have hpos : 0 < Real.cos ((Real.pi - θe) / 3) := lt_of_lt_of_le (by norm_num) hcos_ge
    refine ⟨div_pos hnum_pos hpos, ?_⟩
    calc Real.sqrt 3 / (2 * Real.sqrt lam) / Real.cos ((Real.pi - θe) / 3)
        ≤ Real.sqrt 3 / (2 * Real.sqrt lam) / (1 / 2) :=
          div_le_div_of_nonneg_left hnum_pos.le (by norm_num) hcos_ge
      _ = Real.sqrt 3 / Real.sqrt lam := by ring
  have hr1_neg : ∀ θ, cubicSecantBranch 1 lam e θ < 0 := fun θ ↦ by
    set θe := Real.arccos (e * Real.cos θ)
    have hθe_mem : θe ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hα_mem : (3 * Real.pi - θe) / 3 ∈ Icc (2 * Real.pi / 3) Real.pi :=
      ⟨by linarith [hθe_mem.2], by linarith [hθe_mem.1]⟩
    have hcos_le : Real.cos ((3 * Real.pi - θe) / 3) ≤ -(1 / 2) := by
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hα_mem.1, Real.pi_pos], hα_mem.2⟩ hα_mem.1
      have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      simpa [hc23] using h1
    rw [cubicSecantBranch_apply]
    rw [show (((1 : Fin 3) : ℕ) : ℝ) = 1 by norm_num,
      show (2 * (1 : ℝ) + 1) * Real.pi = 3 * Real.pi by ring]
    exact div_neg_of_pos_of_neg hnum_pos (lt_of_le_of_lt hcos_le (by norm_num))
  have hcos_pos_r2 : ∀ θ, 0 < Real.cos θ →
      0 < cubicSecantBranch 2 lam e θ ∧
        cubicSecantBranch 0 lam e θ ≤ cubicSecantBranch 2 lam e θ ∧
        (e * Real.cos θ < 1 → cubicSecantBranch 0 lam e θ < cubicSecantBranch 2 lam e θ) :=
    fun θ hcosθ ↦ by
    set θe := Real.arccos (e * Real.cos θ)
    have hθe_Ico : θe ∈ Ico 0 (Real.pi / 2) :=
      ⟨Real.arccos_nonneg _, Real.arccos_lt_pi_div_two.mpr (mul_pos he0 hcosθ)⟩
    have hc2 : Real.cos ((5 * Real.pi - θe) / 3) = Real.cos ((Real.pi + θe) / 3) := by
      rw [show (5 * Real.pi - θe) / 3 = 2 * Real.pi - (Real.pi + θe) / 3 by ring,
        Real.cos_two_pi_sub]
    have hc2_pos : 0 < Real.cos ((Real.pi + θe) / 3) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθe_Ico.1, Real.pi_pos],
        by linarith [hθe_Ico.2, Real.pi_pos]⟩
    have hc2_le_c0 : Real.cos ((Real.pi + θe) / 3) ≤ Real.cos ((Real.pi - θe) / 3) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hθe_Ico.1, hθe_Ico.2, Real.pi_pos],
          by linarith [hθe_Ico.1, hθe_Ico.2, Real.pi_pos]⟩
        ⟨by linarith [hθe_Ico.1, hθe_Ico.2, Real.pi_pos],
          by linarith [hθe_Ico.1, hθe_Ico.2, Real.pi_pos]⟩
        (by linarith [hθe_Ico.1])
    have hc2_lt_c0 : e * Real.cos θ < 1 →
        Real.cos ((Real.pi + θe) / 3) < Real.cos ((Real.pi - θe) / 3) := fun hlt1 ↦ by
      have hθe_pos : 0 < θe := hθe_Ico.1.lt_of_ne' fun h0 ↦ by
        have hc1 : Real.cos θe = e * Real.cos θ :=
          Real.cos_arccos (by nlinarith [Real.neg_one_le_cos θ]) (by nlinarith [Real.cos_le_one θ])
        rw [h0, Real.cos_zero] at hc1; linarith
      exact Real.strictAntiOn_cos
        ⟨by linarith [hθe_Ico.1, hθe_Ico.2, Real.pi_pos],
          by linarith [hθe_Ico.1, hθe_Ico.2, Real.pi_pos]⟩
        ⟨by linarith [hθe_Ico.1, hθe_Ico.2, Real.pi_pos],
          by linarith [hθe_Ico.1, hθe_Ico.2, Real.pi_pos]⟩
        (by linarith)
    rw [cubicSecantBranch_apply, cubicSecantBranch_apply]
    rw [show (((0 : Fin 3) : ℕ) : ℝ) = 0 by norm_num,
      show (((2 : Fin 3) : ℕ) : ℝ) = 2 by norm_num,
      show (2 * (0 : ℝ) + 1) * Real.pi = Real.pi by ring,
      show (2 * (2 : ℝ) + 1) * Real.pi = 5 * Real.pi by ring, hc2]
    refine ⟨div_pos hnum_pos hc2_pos,
      div_le_div_of_nonneg_left hnum_pos.le hc2_pos hc2_le_c0,
      fun hlt1 ↦ div_lt_div_of_pos_left hnum_pos hc2_pos (hc2_lt_c0 hlt1)⟩
  have hcos_neg_r2 : ∀ θ, Real.cos θ < 0 → cubicSecantBranch 2 lam e θ < 0 := fun θ hcosθ ↦ by
    set θe := Real.arccos (e * Real.cos θ)
    have hθe_Ioc : θe ∈ Ioc (Real.pi / 2) Real.pi :=
      ⟨Real.pi_div_two_lt_arccos.mpr (mul_neg_of_pos_of_neg he0 hcosθ), Real.arccos_le_pi _⟩
    have hc2 : Real.cos ((5 * Real.pi - θe) / 3) = Real.cos ((Real.pi + θe) / 3) := by
      rw [show (5 * Real.pi - θe) / 3 = 2 * Real.pi - (Real.pi + θe) / 3 by ring,
        Real.cos_two_pi_sub]
    have hc2_neg : Real.cos ((Real.pi + θe) / 3) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθe_Ioc.1])
        (by linarith [hθe_Ioc.2, Real.pi_pos])
    rw [cubicSecantBranch_apply]
    rw [show (((2 : Fin 3) : ℕ) : ℝ) = 2 by norm_num,
      show (2 * (2 : ℝ) + 1) * Real.pi = 5 * Real.pi by ring, hc2]
    exact div_neg_of_pos_of_neg hnum_pos hc2_neg
  refine ⟨hr0_bound, hr1_neg,
    fun θ h ↦ ⟨(hr0_bound θ).1, hr1_neg θ, (hcos_pos_r2 θ h).1, (hcos_pos_r2 θ h).2.1,
      (hcos_pos_r2 θ h).2.2⟩,
    fun θ h ↦ ⟨(hr0_bound θ).1, hr1_neg θ, hcos_neg_r2 θ h⟩⟩

/-- Unique negative cylindrical root $z_- = -\frac{\sqrt{3}}{2\sqrt{\lambda}}$ for the critical
($e = 1$) $n = 3, m = 1$ shape (Section 7.3, line 698). -/
def criticalZNegTwo (lam : ℝ) : ℝ :=
  -Real.sqrt 3 / (2 * Real.sqrt lam)

theorem criticalZNegTwo_def (lam : ℝ) :
    criticalZNegTwo lam = -Real.sqrt 3 / (2 * Real.sqrt lam) := by rfl

private lemma criticalZPlus_two_eq {lam : ℝ} (_hlam : 0 < lam) :
    criticalZPlus 2 lam = Real.sqrt 3 / Real.sqrt lam := by
  rw [criticalZPlus_def]
  push_cast
  rw [show ((2 : ℝ) + 1) / lam = 3 / lam by norm_num, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num)]

private lemma criticalMu_two_eq {lam : ℝ} (hlam : 0 < lam) :
    criticalMu 2 lam = -(2 * Real.sqrt 3 / 9) * lam * Real.sqrt lam := by
  rw [show criticalMu 2 lam = eccentricityMu 2 lam 1 by simp, eccentricityMu_two_eq,
    mul_one, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hlam, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  ring

private lemma cylRadiusSq_two_eq (lam mu z : ℝ) :
    cylRadiusSq 2 lam mu z = 1 / (lam + mu * z) - z ^ 2 := by
  rw [cylRadiusSq_apply]; push_cast
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

private lemma critical_three_one_sqrt_facts {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt 3 ^ 2 = 3 ∧ Real.sqrt lam ^ 2 = lam ∧
      Real.sqrt lam ≠ 0 ∧ Real.sqrt 3 ≠ 0 ∧
      Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 ∧ Real.sqrt lam ^ 3 = lam * Real.sqrt lam := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqlam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  refine ⟨hsq3, hsqlam, (Real.sqrt_pos.mpr hlam).ne', by positivity,
    by rw [pow_succ, hsq3], by rw [pow_succ, hsqlam]⟩

private lemma critical_three_one_cyl_facts {lam : ℝ} (hlam : 0 < lam) :
    let mu := criticalMu 2 lam
    let zNeg := criticalZNegTwo lam
    let zPlus := criticalZPlus 2 lam
    zNeg < 0 ∧ zNeg < zPlus ∧
      lam + mu * zNeg = 4 * lam / 3 ∧ lam + mu * zPlus = lam / 3 ∧
      (∀ z ∈ Icc zNeg zPlus, 0 < lam + mu * z) ∧
      cylRadiusSq 2 lam mu zNeg = 0 ∧
      (∀ z < 0, cylRadiusSq 2 lam mu z = 0 → z = zNeg) ∧
      (∀ z ∈ Icc zNeg zPlus, 0 ≤ cylRadiusSq 2 lam mu z) ∧
      ContinuousOn (cylRadiusSq 2 lam mu) (Icc zNeg zPlus) := by
  intro mu zNeg zPlus
  obtain ⟨hsq3, hsqlam, hlam_s, h3_s, hpow3, hlam3⟩ := critical_three_one_sqrt_facts hlam
  have hpow4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3]; norm_num
  have hzPlus_eq := criticalZPlus_two_eq hlam
  have hmu_eq := criticalMu_two_eq hlam
  have hzNeg_neg : zNeg < 0 := by
    dsimp only [zNeg, criticalZNegTwo]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr (by norm_num)))
      (mul_pos two_pos (Real.sqrt_pos.mpr hlam))
  have hlin_zNeg : lam + mu * zNeg = 4 * lam / 3 := by
    dsimp only [mu, zNeg, criticalZNegTwo]; rw [hmu_eq]
    field_simp [hlam_s]; ring_nf; rw [hsq3]; ring
  have hlin_zPlus : lam + mu * zPlus = lam / 3 := by
    dsimp only [mu, zPlus]; rw [hzPlus_eq, hmu_eq]
    field_simp [hlam_s]; ring_nf; rw [hsq3]; ring
  have hzNeg_lt_zPlus : zNeg < zPlus := hzNeg_neg.trans (criticalZPlus_pos 2 hlam)
  have hlin_pos : ∀ z ∈ Icc zNeg zPlus, 0 < lam + mu * z := fun z hz ↦ by
    have hmu_neg : mu < 0 := criticalMu_neg (k := 2) (by decide) hlam
    have hle : lam + mu * zPlus ≤ lam + mu * z := by nlinarith [hz.2, hmu_neg]
    linarith [show 0 < lam / 3 by positivity]
  have hrad_zNeg : cylRadiusSq 2 lam mu zNeg = 0 := by
    rw [cylRadiusSq_two_eq, hlin_zNeg]
    dsimp only [zNeg, criticalZNegTwo]
    field_simp [hlam_s, hlam.ne']; ring_nf; rw [hsq3, hsqlam]; ring
  obtain ⟨zU, ⟨_, _⟩, hzU_uniq⟩ :=
    existsUnique_neg_root_cylRadiusSq (k := 2) (by decide) hlam zero_le_one
  have hzNeg_uniq : ∀ z < 0, cylRadiusSq 2 lam mu z = 0 → z = zNeg := fun z hz hrz ↦ by
    have heq1 : z = zU := hzU_uniq z ⟨hz, by simpa [mu] using hrz⟩
    have heq2 : zNeg = zU := hzU_uniq zNeg ⟨hzNeg_neg, by simpa [mu] using hrad_zNeg⟩
    exact heq1.trans heq2.symm
  have hrad_nn : ∀ z ∈ Icc zNeg zPlus, 0 ≤ cylRadiusSq 2 lam mu z := fun z hz ↦ by
    have hp := hlin_pos z hz
    rw [cylRadiusSq_two_eq, sub_nonneg, le_div_iff₀ hp]
    have hzP_pos : 0 < zPlus := criticalZPlus_pos 2 hlam
    have hpoly : 1 - (lam + mu * z) * z ^ 2 =
        (2 / zPlus ^ 3) * (zPlus - z) ^ 2 * (z - zNeg) := by
      dsimp only [mu, zPlus, zNeg, criticalZNegTwo]; rw [hzPlus_eq, hmu_eq]
      field_simp [hlam_s, h3_s]
      ring_nf; simp only [hpow4, hpow3, hlam3, hsqlam]; ring
    have hnn : 0 ≤ (2 / zPlus ^ 3) * (zPlus - z) ^ 2 * (z - zNeg) := by
      have h1 : 0 ≤ 2 / zPlus ^ 3 := by positivity
      have h2 : 0 ≤ (zPlus - z) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ z - zNeg := sub_nonneg.mpr hz.1
      positivity
    linarith
  have hcont : ContinuousOn (cylRadiusSq 2 lam mu) (Icc zNeg zPlus) := by
    have hfun : cylRadiusSq 2 lam mu = fun t ↦ 1 / (lam + mu * t) - t ^ 2 :=
      funext (cylRadiusSq_two_eq lam mu)
    rw [hfun]
    intro z hz
    exact ((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (hlin_pos z hz).ne').sub (continuousAt_id.pow 2)).continuousWithinAt
  exact ⟨hzNeg_neg, hzNeg_lt_zPlus, hlin_zNeg, hlin_zPlus, hlin_pos, hrad_zNeg, hzNeg_uniq,
    hrad_nn, hcont⟩

private lemma critical_three_one_volume {lam : ℝ} (hlam : 0 < lam) :
    let mu := criticalMu 2 lam
    let zNeg := criticalZNegTwo lam
    let zPlus := criticalZPlus 2 lam
    let Ω := cylindricalRegion 2 zNeg zPlus (cylRadiusSq 2 lam mu)
    volume.real Ω = 3 * Real.sqrt 3 * Real.pi * lam ^ (-(3 : ℝ) / 2) *
      (Real.log 2 - 3 / 8) := by
  intro mu zNeg zPlus Ω
  obtain ⟨_, hzNeg_lt_zPlus, hlin_zNeg, hlin_zPlus, hlin_pos, _, _, hrad_nn, hcont⟩ :=
    critical_three_one_cyl_facts hlam
  obtain ⟨hsq3, hsqlam, hlam_s, h3_s, hpow3, hlam3⟩ := critical_three_one_sqrt_facts hlam
  have h3_4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3]; norm_num
  have hmu_ne : mu ≠ 0 := (criticalMu_neg (k := 2) (by decide) hlam).ne
  rw [volume_real_cylindricalRegion 2 hzNeg_lt_zPlus.le hcont hrad_nn,
    EuclideanSpace.unitBallVolume_two]
  have hcongr : ∫ z in zNeg..zPlus, Real.pi * Real.sqrt (cylRadiusSq 2 lam mu z) ^ 2 =
      Real.pi * ∫ z in zNeg..zPlus, (1 / (lam + mu * z) - z ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hzNeg_lt_zPlus.le] at hz
    rw [Real.sq_sqrt (hrad_nn z hz), cylRadiusSq_two_eq]
  let FV : ℝ → ℝ := fun z ↦ Real.log (lam + mu * z) / mu - z ^ 3 / 3
  have hFV_cont : ContinuousOn FV (Icc zNeg zPlus) := fun z hz ↦
    (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).log
      (hlin_pos z hz).ne').div_const mu |>.sub
        ((continuousAt_id.pow 3).div_const 3)).continuousWithinAt
  have hFV_deriv : ∀ z ∈ Ioo zNeg zPlus, HasDerivAt FV (1 / (lam + mu * z) - z ^ 2) z := by
    intro z hz
    have hp := hlin_pos z ⟨hz.1.le, hz.2.le⟩
    have hd1 : HasDerivAt (fun t ↦ Real.log (lam + mu * t) / mu) (1 / (lam + mu * z)) z := by
      have hlin : HasDerivAt (fun t : ℝ ↦ lam + mu * t) mu z := by
        simpa using ((hasDerivAt_id z).const_mul mu).const_add lam
      refine ((hlin.log hp.ne').div_const mu).congr_deriv ?_
      field_simp [hmu_ne, hp.ne']
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (z ^ 2) z := by
      simpa using (hasDerivAt_pow 3 z).div_const 3
    exact hd1.sub hd2
  have hint_c : ContinuousOn (fun z : ℝ ↦ 1 / (lam + mu * z) - z ^ 2) (uIcc zNeg zPlus) := by
    rw [uIcc_of_le hzNeg_lt_zPlus.le]
    exact fun z hz ↦ ((continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (hlin_pos z hz).ne').sub (continuousAt_id.pow 2)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzNeg_lt_zPlus.le hFV_cont
    hFV_deriv hint_c.intervalIntegrable
  rw [hcongr, hftc]
  dsimp only [FV]
  rw [hlin_zPlus, hlin_zNeg,
    show Real.log (lam / 3) / mu - zPlus ^ 3 / 3 -
      (Real.log (4 * lam / 3) / mu - zNeg ^ 3 / 3) =
      -(Real.log (4 * lam / 3) - Real.log (lam / 3)) / mu -
        (zPlus ^ 3 - zNeg ^ 3) / 3 by ring,
    ← Real.log_div (by positivity) (by positivity),
    show (4 * lam / 3) / (lam / 3) = (2 : ℝ) ^ 2 by field_simp [hlam.ne']; norm_num,
    Real.log_pow, show zPlus = Real.sqrt 3 / Real.sqrt lam from criticalZPlus_two_eq hlam,
    show mu = -(2 * Real.sqrt 3 / 9) * lam * Real.sqrt lam from criticalMu_two_eq hlam]
  dsimp only [zNeg, criticalZNegTwo]
  have hrpow_m32 : lam ^ (-(3 : ℝ) / 2) = 1 / (lam * Real.sqrt lam) := by
    rw [neg_div, Real.rpow_neg hlam.le, one_div,
      show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hlam, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hrpow_m32]
  push_cast
  field_simp [hlam.ne', hlam_s, h3_s]
  ring_nf; simp only [h3_4, hsq3, hsqlam]; ring

private lemma critical_three_one_moment {lam : ℝ} (hlam : 0 < lam) :
    let mu := criticalMu 2 lam
    let zNeg := criticalZNegTwo lam
    let zPlus := criticalZPlus 2 lam
    let Ω := cylindricalRegion 2 zNeg zPlus (cylRadiusSq 2 lam mu)
    axialMoment (EuclideanSpace.single (Fin.last 2) 1) Ω =
      (27 / 32 : ℝ) * Real.pi * lam ^ (-2 : ℝ) * (16 * Real.log 2 - 21 / 2) := by
  intro mu zNeg zPlus Ω
  obtain ⟨_, hzNeg_lt_zPlus, hlin_zNeg, hlin_zPlus, hlin_pos, _, _, hrad_nn, hcont⟩ :=
    critical_three_one_cyl_facts hlam
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqlam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hlam_s : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have h3_s : Real.sqrt 3 ≠ 0 := by positivity
  have h3_6 : Real.sqrt 3 ^ 6 = 27 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hsq3]; norm_num
  have hlam_4 : Real.sqrt lam ^ 4 = lam ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsqlam]
  have hmu_ne : mu ≠ 0 := (criticalMu_neg (k := 2) (by decide) hlam).ne
  rw [axialMoment_cylindricalRegion 2 hzNeg_lt_zPlus.le hcont hrad_nn,
    EuclideanSpace.unitBallVolume_two]
  have hcongr : ∫ z in zNeg..zPlus, Real.pi * Real.sqrt (cylRadiusSq 2 lam mu z) ^ 2 * z =
      Real.pi * ∫ z in zNeg..zPlus, (z / (lam + mu * z) - z ^ 3) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hzNeg_lt_zPlus.le] at hz
    rw [Real.sq_sqrt (hrad_nn z hz), cylRadiusSq_two_eq]; ring
  let FM : ℝ → ℝ := fun z ↦ z / mu - lam / mu ^ 2 * Real.log (lam + mu * z) - z ^ 4 / 4
  have hFM_cont : ContinuousOn FM (Icc zNeg zPlus) := fun z hz ↦
    (((continuousAt_id.div_const mu).sub
      (continuousAt_const.mul ((continuousAt_const.add
        (continuousAt_const.mul continuousAt_id)).log (hlin_pos z hz).ne'))).sub
      ((continuousAt_id.pow 4).div_const 4)).continuousWithinAt
  have hFM_deriv : ∀ z ∈ Ioo zNeg zPlus, HasDerivAt FM (z / (lam + mu * z) - z ^ 3) z := by
    intro z hz
    have hp := hlin_pos z ⟨hz.1.le, hz.2.le⟩
    have hd1 : HasDerivAt (fun t ↦ t / mu) (1 / mu) z := (hasDerivAt_id z).div_const mu
    have hd2 : HasDerivAt (fun t ↦ lam / mu ^ 2 * Real.log (lam + mu * t))
        (lam / (mu * (lam + mu * z))) z := by
      have hlin : HasDerivAt (fun t : ℝ ↦ lam + mu * t) mu z := by
        simpa using ((hasDerivAt_id z).const_mul mu).const_add lam
      refine ((hlin.log hp.ne').const_mul (lam / mu ^ 2)).congr_deriv ?_
      field_simp [hmu_ne, hp.ne']
    have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4) (z ^ 3) z := by
      simpa using (hasDerivAt_pow 4 z).div_const 4
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    change 1 / mu - lam / (mu * (lam + mu * z)) - z ^ 3 = z / (lam + mu * z) - z ^ 3
    have hp' : lam + mu * z ≠ 0 := hp.ne'
    field_simp [hmu_ne, hp']; ring
  have hint_c : ContinuousOn (fun z : ℝ ↦ z / (lam + mu * z) - z ^ 3) (uIcc zNeg zPlus) := by
    rw [uIcc_of_le hzNeg_lt_zPlus.le]
    exact fun z hz ↦ ((continuousAt_id.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (hlin_pos z hz).ne').sub (continuousAt_id.pow 3)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzNeg_lt_zPlus.le hFM_cont
    hFM_deriv hint_c.intervalIntegrable
  rw [hcongr, hftc]
  dsimp only [FM]
  rw [hlin_zPlus, hlin_zNeg,
    show zPlus / mu - lam / mu ^ 2 * Real.log (lam / 3) - zPlus ^ 4 / 4 -
      (zNeg / mu - lam / mu ^ 2 * Real.log (4 * lam / 3) - zNeg ^ 4 / 4) =
      (zPlus - zNeg) / mu + (lam / mu ^ 2) * (Real.log (4 * lam / 3) - Real.log (lam / 3)) -
        (zPlus ^ 4 - zNeg ^ 4) / 4 by ring,
    ← Real.log_div (by positivity) (by positivity),
    show (4 * lam / 3) / (lam / 3) = (2 : ℝ) ^ 2 by field_simp [hlam.ne']; norm_num,
    Real.log_pow, show zPlus = Real.sqrt 3 / Real.sqrt lam from criticalZPlus_two_eq hlam,
    show mu = -(2 * Real.sqrt 3 / 9) * lam * Real.sqrt lam from criticalMu_two_eq hlam,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le, Real.rpow_natCast]
  dsimp only [zNeg, criticalZNegTwo]
  push_cast
  field_simp [hlam.ne', hlam_s, h3_s]
  ring_nf; simp only [h3_6, hlam_4, hsq3, hsqlam]; ring

private lemma critical_three_one_star_eq {lam : ℝ} (hlam : 0 < lam) :
    let mu := criticalMu 2 lam
    let zNeg := criticalZNegTwo lam
    let zPlus := criticalZPlus 2 lam
    let Ω := cylindricalRegion 2 zNeg zPlus (cylRadiusSq 2 lam mu)
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) 1
    let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun u ↦ (Real.sqrt 3 / (2 * Real.sqrt lam)) /
        Real.cos ((Real.pi - Real.arccos (u.1 (Fin.last 2))) / 3)
    Continuous f ∧ (∀ u, 0 < f u) ∧
      (∀ u, 1 - lam * f u ^ (3 - 1) -
        mu * f u ^ (3 - 1 + 1) * ⟪e₂, (u : EuclideanSpace ℝ (Fin 3))⟫ = 0) ∧
      Convex.starSetOfSphereFun f = Ω := by
  intro mu zNeg zPlus Ω e₂ f
  obtain ⟨hzNeg_neg, hzNeg_lt_zPlus, _, _, hlin_pos, hrad_zNeg, _, hrad_nn, _⟩ :=
    critical_three_one_cyl_facts hlam
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqlam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hlam_s : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have h3_s : Real.sqrt 3 ≠ 0 := by positivity
  have hzPlus_eq := criticalZPlus_two_eq hlam
  have hmu_eq := criticalMu_two_eq hlam
  have hmu_neg : mu < 0 := criticalMu_neg (k := 2) (by decide) hlam
  have hf_cont : Continuous f := by
    refine continuous_const.div (Real.continuous_cos.comp
      ((continuous_const.sub (Real.continuous_arccos.comp
        ((EuclideanSpace.proj (Fin.last 2)).continuous.comp continuous_subtype_val))).div_const 3))
      fun u ↦ ?_
    have hmem : Real.arccos (u.1 (Fin.last 2)) ∈ Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hα_lo : 0 ≤ (Real.pi - Real.arccos (u.1 (Fin.last 2))) / 3 := by linarith [hmem.2]
    have hα_hi : (Real.pi - Real.arccos (u.1 (Fin.last 2))) / 3 ≤ Real.pi / 3 := by
      linarith [hmem.1]
    have hcos_ge : 1 / 2 ≤ Real.cos ((Real.pi - Real.arccos (u.1 (Fin.last 2))) / 3) := by
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨hα_lo, hα_hi.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα_hi
      simpa [Real.cos_pi_div_three] using h1
    linarith
  have hf_branch : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      f u = cubicSecantBranch 0 lam 1 (Real.arccos (u.1 (Fin.last 2))) := fun u ↦ by
    have hu2 : |u.1 (Fin.last 2)| ≤ 1 := by
      have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simpa [Real.norm_eq_abs, hu] using PiLp.norm_apply_le u.1 (Fin.last 2)
    rw [cubicSecantBranch_apply]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, zero_add, one_mul,
      Real.cos_arccos (abs_le.mp hu2).1 (abs_le.mp hu2).2]
    rfl
  have hf_bound : ∀ u, 0 < f u ∧ f u ≤ zPlus := fun u ↦ by
    rw [hf_branch u]; dsimp only [zPlus]; rw [hzPlus_eq]
    exact (cubicSecantBranch_sign_classification hlam zero_lt_one le_rfl).1 _
  have hf_pol : ∀ u, 1 - lam * f u ^ (3 - 1) -
      mu * f u ^ (3 - 1 + 1) * ⟪e₂, (u : EuclideanSpace ℝ (Fin 3))⟫ = 0 := fun u ↦ by
    have hu2 : |u.1 (Fin.last 2)| ≤ 1 := by
      have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simpa [Real.norm_eq_abs, hu] using PiLp.norm_apply_le u.1 (Fin.last 2)
    have hinner : ⟪e₂, (u : EuclideanSpace ℝ (Fin 3))⟫ = u.1 (Fin.last 2) := by
      dsimp only [e₂]; rw [EuclideanSpace.inner_single_left]; simp
    have hcos_arcc : Real.cos (Real.arccos (u.1 (Fin.last 2))) = u.1 (Fin.last 2) :=
      Real.cos_arccos (abs_le.mp hu2).1 (abs_le.mp hu2).2
    have hcos_ne : Real.cos (((2 * ((0 : Fin 3) : ℝ) + 1) * Real.pi -
        Real.arccos (1 * Real.cos (Real.arccos (u.1 (Fin.last 2))))) / 3) ≠ 0 := by
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, zero_add, one_mul,
        hcos_arcc]
      have hmem : Real.arccos (u.1 (Fin.last 2)) ∈ Icc 0 Real.pi :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hα_lo : 0 ≤ (Real.pi - Real.arccos (u.1 (Fin.last 2))) / 3 := by linarith [hmem.2]
      have hα_hi : (Real.pi - Real.arccos (u.1 (Fin.last 2))) / 3 ≤ Real.pi / 3 := by
        linarith [hmem.1]
      have hcos_ge : 1 / 2 ≤ Real.cos ((Real.pi - Real.arccos (u.1 (Fin.last 2))) / 3) := by
        have h1 := Real.strictAntiOn_cos.antitoneOn
          ⟨hα_lo, hα_hi.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα_hi
        simpa [Real.cos_pi_div_three] using h1
      linarith
    have hpol := (polarStationaryEq_two_cubicSecantBranch 0 hlam
      (by rwa [one_mul, hcos_arcc]) hcos_ne).2.2
    rw [polarStationaryEq_iff, show eccentricityMu 2 lam 1 = mu by simp [mu],
      hcos_arcc, ← hf_branch u] at hpol
    rwa [show (3 - 1 : ℕ) = 2 from rfl, hinner]
  refine ⟨hf_cont, fun u ↦ (hf_bound u).1, hf_pol, ?_⟩
  ext x
  by_cases hx0 : x = 0
  · subst hx0
    have hz0_in : (0 : ℝ) ∈ Icc zNeg zPlus := ⟨hzNeg_neg.le, (criticalZPlus_pos 2 hlam).le⟩
    simp only [Convex.zero_mem_starSetOfSphereFun (fun u ↦ (hf_bound u).1.le), true_iff, Ω,
      mem_cylindricalRegion_iff, axialCoord_apply, transverseRadiusSq_apply, PiLp.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact ⟨hzNeg_neg.le, (criticalZPlus_pos 2 hlam).le, hrad_nn 0 hz0_in⟩
  · set r := ‖x‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hx0
    set u := radialDir x hx0
    set c := u.1 (Fin.last 2)
    have hc_le1 : |c| ≤ 1 := by
      have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      exact (by simpa [Real.norm_eq_abs, hu] using PiLp.norm_apply_le u.1 (Fin.last 2) :
        |(u : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)| ≤ 1)
    have hz_eq : axialCoord x = r * c := by
      rw [axialCoord_apply]
      have hx_eq : x = r • u.1 := by
        rw [coe_radialDir, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      conv_lhs => rw [hx_eq, PiLp.smul_apply, smul_eq_mul]
    have htr_add := transverseRadiusSq_add_axialCoord_sq x
    have hinner_u : ⟪e₂, (u : EuclideanSpace ℝ (Fin 3))⟫ = c := by
      dsimp only [e₂]; rw [EuclideanSpace.inner_single_left]; simp [c]
    have hfu_eq : 1 - lam * f u ^ 2 - mu * f u ^ 3 * c = 0 := by
      have h := hf_pol u
      rwa [show (3 - 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl, hinner_u] at h
    let Q : ℝ → ℝ := fun t ↦ 1 - lam * t ^ 2 - mu * t ^ 3 * c
    have hQ_anti : StrictAntiOn Q (Icc 0 (if 0 < c then zPlus / c else zPlus)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := ht.1
      have hd : HasDerivAt Q (-t * (2 * lam + 3 * mu * c * t)) t := by
        have h1 := ((hasDerivAt_pow 2 t).const_mul lam).const_sub 1
        have h2 := ((hasDerivAt_pow 3 t).const_mul mu).mul_const c
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]
      have hlin_pos_d : 0 < 2 * lam + 3 * mu * c * t := by
        by_cases hc0 : 0 < c
        · have ht_lt : t < zPlus / c := by simpa [hc0] using ht.2
          have hct : c * t < zPlus := by
            have h1 := (lt_div_iff₀ hc0).mp ht_lt
            linarith
          have hmul : 3 * mu * (c * t) > 3 * mu * zPlus := by nlinarith
          have hval : 2 * lam + 3 * mu * zPlus = 0 := by
            dsimp only [zPlus, mu]; rw [hzPlus_eq, hmu_eq]
            field_simp [hlam_s, h3_s]; ring_nf; rw [hsq3]; ring
          linarith
        · have hc_np : c ≤ 0 := not_lt.mp hc0
          have hnn : 0 ≤ 3 * mu * c * t :=
            mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hc_np) ht_pos.le
          linarith
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht_pos) hlin_pos_d
    have hfu_upper : f u ≤ (if 0 < c then zPlus / c else zPlus) := by
      split_ifs with hc0
      · rw [le_div_iff₀ hc0]
        have h1 : 0 ≤ Real.arccos c := Real.arccos_nonneg c
        have h2 : Real.arccos c < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hc0
        have hα_mem : (Real.pi - Real.arccos c) / 3 ∈ Ioc (Real.pi / 6) (Real.pi / 3) :=
          ⟨by linarith, by linarith⟩
        have hc_α : c = 3 * Real.cos ((Real.pi - Real.arccos c) / 3) -
            4 * Real.cos ((Real.pi - Real.arccos c) / 3) ^ 3 := by
          have h3 : 3 * ((Real.pi - Real.arccos c) / 3) = Real.pi - Real.arccos c := by ring
          have htr := cos_three_mul_real ((Real.pi - Real.arccos c) / 3)
          rw [h3, Real.cos_pi_sub,
            Real.cos_arccos (abs_le.mp hc_le1).1 (abs_le.mp hc_le1).2] at htr
          linarith
        have hcos_pos : 0 < Real.cos ((Real.pi - Real.arccos c) / 3) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_mem.1, Real.pi_pos],
            by linarith [hα_mem.2, Real.pi_pos]⟩
        have hcos_ge : 1 / 2 ≤ Real.cos ((Real.pi - Real.arccos c) / 3) := by
          have h1' := Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [hα_mem.1, Real.pi_pos], by linarith [hα_mem.2, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα_mem.2
          simpa [Real.cos_pi_div_three] using h1'
        have hdiv : f u * c =
            zPlus * ((3 - 4 * Real.cos ((Real.pi - Real.arccos c) / 3) ^ 2) / 2) := by
          dsimp only [zPlus]; rw [hzPlus_eq]; dsimp only [f]
          set α := (Real.pi - Real.arccos c) / 3
          have hc_α' : c = 3 * Real.cos α - 4 * Real.cos α ^ 3 := hc_α
          change (Real.sqrt 3 / (2 * Real.sqrt lam) / Real.cos α) * c =
            (Real.sqrt 3 / Real.sqrt lam) * ((3 - 4 * Real.cos α ^ 2) / 2)
          rw [hc_α']
          field_simp [hcos_pos.ne']
        have hle1 : (3 - 4 * Real.cos ((Real.pi - Real.arccos c) / 3) ^ 2) / 2 ≤ 1 := by
          nlinarith [hcos_ge]
        rw [hdiv]
        exact mul_le_of_le_one_right (criticalZPlus_pos 2 hlam).le hle1
      · exact (hf_bound u).2
    rw [mem_starSetOfSphereFun_of_ne_zero hx0, mem_cylindricalRegion_iff]
    refine ⟨fun hle ↦ ?_, fun ⟨hz1, hz2, htr⟩ ↦ ?_⟩
    · have hr_up : r ≤ (if 0 < c then zPlus / c else zPlus) := hle.trans hfu_upper
      have hz_le_zP : axialCoord x ≤ zPlus := by
        rw [hz_eq]
        by_cases hc0 : 0 < c
        · have hr' : r ≤ zPlus / c := by simpa [hc0] using hr_up
          exact (mul_le_mul_of_nonneg_right hr' hc0.le).trans_eq (div_mul_cancel₀ zPlus hc0.ne')
        · exact (mul_nonpos_of_nonneg_of_nonpos hr_pos.le (not_lt.mp hc0)).trans
            (criticalZPlus_pos 2 hlam).le
      have hQ_r : 0 ≤ Q r := hfu_eq ▸ hQ_anti.antitoneOn ⟨hr_pos.le, hr_up⟩
        ⟨(hf_bound u).1.le, hfu_upper⟩ hle
      have hlin_x : 0 < lam + mu * axialCoord x := by
        have hle' : lam + mu * zPlus ≤ lam + mu * axialCoord x := by
          nlinarith only [hz_le_zP, hmu_neg]
        linarith [show 0 < lam / 3 by positivity]
      have hr2 : r ^ 2 ≤ 1 / (lam + mu * axialCoord x) := by
        rw [le_div_iff₀ hlin_x]; dsimp only [Q] at hQ_r; rw [hz_eq]; linarith
      have htr_le : transverseRadiusSq x ≤ cylRadiusSq 2 lam mu (axialCoord x) := by
        rw [cylRadiusSq_two_eq]; linarith
      have hz_ge_zNeg : zNeg ≤ axialCoord x := by
        by_contra hlt
        have hlt' : axialCoord x < zNeg := not_le.mp hlt
        have htr_nn : 0 ≤ transverseRadiusSq x := by
          rw [transverseRadiusSq_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hrad_nn_x : 0 ≤ cylRadiusSq 2 lam mu (axialCoord x) := htr_nn.trans htr_le
        have hlin_zN := hlin_pos zNeg ⟨le_rfl, hzNeg_lt_zPlus.le⟩
        have hzN2 : (lam + mu * zNeg) * zNeg ^ 2 = 1 := by
          have h := hrad_zNeg; rw [cylRadiusSq_two_eq] at h
          have h1 : 1 / (lam + mu * zNeg) = zNeg ^ 2 := by linarith
          calc (lam + mu * zNeg) * zNeg ^ 2
              = (lam + mu * zNeg) * (1 / (lam + mu * zNeg)) := by rw [h1]
            _ = 1 := mul_one_div_cancel hlin_zN.ne'
        have hlin_lt : lam + mu * zNeg < lam + mu * axialCoord x := by
          nlinarith only [hlt', hmu_neg]
        have hz2_lt : zNeg ^ 2 < axialCoord x ^ 2 := by
          nlinarith only [hlt', hzNeg_neg]
        have hprod_gt : 1 < (lam + mu * axialCoord x) * axialCoord x ^ 2 := by
          calc 1 = (lam + mu * zNeg) * zNeg ^ 2 := hzN2.symm
            _ < (lam + mu * axialCoord x) * zNeg ^ 2 :=
              mul_lt_mul_of_pos_right hlin_lt (sq_pos_of_ne_zero hzNeg_neg.ne)
            _ ≤ (lam + mu * axialCoord x) * axialCoord x ^ 2 :=
              mul_le_mul_of_nonneg_left hz2_lt.le hlin_x.le
        have hinv_lt : 1 / (lam + mu * axialCoord x) < axialCoord x ^ 2 := by
          rw [div_lt_iff₀ hlin_x]; linarith [mul_comm (axialCoord x ^ 2) (lam + mu * axialCoord x)]
        rw [cylRadiusSq_two_eq] at hrad_nn_x; linarith
      exact ⟨hz_ge_zNeg, hz_le_zP, htr_le⟩
    · have hlin_x := hlin_pos (axialCoord x) ⟨hz1, hz2⟩
      have hr2 : r ^ 2 ≤ 1 / (lam + mu * axialCoord x) := by
        rw [cylRadiusSq_two_eq] at htr; linarith
      have hQ_r : 0 ≤ Q r := by
        have hmul := (le_div_iff₀ hlin_x).mp hr2
        rw [hz_eq] at hmul
        dsimp only [Q]
        linarith [hmul]
      have hr_up : r ≤ (if 0 < c then zPlus / c else zPlus) := by
        split_ifs with hc0
        · rw [le_div_iff₀ hc0]; rwa [← hz_eq]
        · have hc_np : c ≤ 0 := not_lt.mp hc0
          have hz_np : axialCoord x ≤ 0 := hz_eq ▸ mul_nonpos_of_nonneg_of_nonpos hr_pos.le hc_np
          have hlam_le : lam ≤ lam + mu * axialCoord x := by nlinarith
          have hr2_le : r ^ 2 < 3 / lam := by
            have h1 : r ^ 2 ≤ 1 / lam :=
              (le_div_iff₀ hlam).mpr ((mul_le_mul_of_nonneg_left hlam_le (sq_nonneg r)).trans
                ((le_div_iff₀ hlin_x).mp hr2))
            linarith [div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 3) hlam]
          have hz2 := criticalZPlus_pow (k := 2) (by decide) hlam
          norm_num at hz2
          by_contra hgt
          linarith [pow_le_pow_left₀ (criticalZPlus_pos 2 hlam).le (not_le.mp hgt).le 2]
      by_contra hgt
      have hlt_Q := hQ_anti ⟨(hf_bound u).1.le, hfu_upper⟩ ⟨hr_pos.le, hr_up⟩ (not_le.mp hgt)
      linarith [hfu_eq]

/-- Exact critical ($e = 1$) $n = 3, m = 1$ identities (Eqs. 7.20--7.22):
$z_+ = \sqrt{3} / \sqrt{\lambda}$, $z_- = -\sqrt{3} / (2\sqrt{\lambda})$ is the unique negative
root of `cylRadiusSq 2 lam (criticalMu 2 lam)`, $R^2(z) \ge 0$ on $[z_-, z_+]$,
$V = 3\sqrt{3}\pi \lambda^{-3/2} (\ln 2 - 3/8)$,
$M = \frac{27}{32}\pi \lambda^{-2} (16\ln 2 - 21/2)$,
and $T(1, 3) = \frac{3\sqrt{3}}{4\sqrt{\lambda}} (3 - 2\ln 2)$ (Eq. 7.22 via
`stationary_virial_identity_of_polar`). -/
theorem critical_three_one_volume_moment_and_thickness {lam : ℝ} (hlam : 0 < lam) :
    let mu := criticalMu 2 lam
    let zNeg := criticalZNegTwo lam
    let zPlus := criticalZPlus 2 lam
    let Ω := cylindricalRegion 2 zNeg zPlus (cylRadiusSq 2 lam mu)
    zPlus = Real.sqrt 3 / Real.sqrt lam ∧
      (zNeg < 0 ∧ cylRadiusSq 2 lam mu zNeg = 0) ∧
      (∀ z < 0, cylRadiusSq 2 lam mu z = 0 → z = zNeg) ∧
      volume.real Ω = 3 * Real.sqrt 3 * Real.pi * lam ^ (-(3 : ℝ) / 2) * (Real.log 2 - 3 / 8) ∧
      axialMoment (EuclideanSpace.single (Fin.last 2) 1) Ω =
        (27 / 32 : ℝ) * Real.pi * lam ^ (-2 : ℝ) * (16 * Real.log 2 - 21 / 2) ∧
      avgCrossSection 1 3 (by decide) Ω =
        (3 * Real.sqrt 3 / (4 * Real.sqrt lam)) * (3 - 2 * Real.log 2) := by
  intro mu zNeg zPlus Ω
  obtain ⟨hzNeg_neg, _, _, _, _, hrad_zNeg, hzNeg_uniq, _, _⟩ :=
    critical_three_one_cyl_facts hlam
  have hV_eq := critical_three_one_volume hlam
  have hM_eq := critical_three_one_moment hlam
  obtain ⟨hf_cont, hf_pos, hf_pol, hstar_eq⟩ := critical_three_one_star_eq hlam
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) 1
  let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun u ↦ (Real.sqrt 3 / (2 * Real.sqrt lam)) /
      Real.cos ((Real.pi - Real.arccos (u.1 (Fin.last 2))) / 3)
  have hT_eq : avgCrossSection 1 3 (by decide) Ω =
      (3 * Real.sqrt 3 / (4 * Real.sqrt lam)) * (3 - 2 * Real.log 2) := by
    have hvir := stationary_virial_identity_of_polar (m := 1) (n := 3) (by decide) (by decide)
      (lam := lam) (mu := mu) (e₀ := e₂) (f := f) hf_cont (fun u ↦ (hf_pos u).le) hf_pol
    have havg := avgCrossSection_starSetOfSphereFun_eq_starThickness (m := 1) (n := 3)
      (by decide) (by decide) hf_cont (fun u ↦ (hf_pos u).le)
    rw [hstar_eq] at hvir havg
    rw [← havg, show (3 - 1 : ℕ) = 2 from rfl, roundSphereVolume_two,
      EuclideanSpace.unitBallVolume_one, show 4 * Real.pi / 2 = 2 * Real.pi by ring] at hvir
    push_cast at hvir
    have hV_M : 2 * Real.pi * avgCrossSection 1 3 (by decide) Ω =
        3 * lam * volume.real Ω + 4 * mu * axialMoment e₂ Ω := by linarith
    dsimp only [mu] at hV_M
    rw [hV_eq, show axialMoment e₂ Ω =
      axialMoment (EuclideanSpace.single (Fin.last 2) 1) Ω from rfl,
      hM_eq, criticalMu_two_eq hlam] at hV_M
    have hrpow_m12 : lam ^ (-(3 : ℝ) / 2) = 1 / (lam * Real.sqrt lam) := by
      rw [neg_div, Real.rpow_neg hlam.le, one_div,
        show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hlam, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hrpow_m2 : lam ^ (-2 : ℝ) = 1 / lam ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le, Real.rpow_natCast,
        one_div]
    rw [hrpow_m12, hrpow_m2] at hV_M
    obtain ⟨hsq3, hsqlam, hlam_s, h3_s, hpow3, hlam3⟩ := critical_three_one_sqrt_facts hlam
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hid : 2 * Real.pi * ((3 * Real.sqrt 3 / (4 * Real.sqrt lam)) * (3 - 2 * Real.log 2)) =
        2 * Real.pi * avgCrossSection 1 3 (by decide) Ω := by
      rw [hV_M]
      field_simp [hpi_ne, hlam.ne', hlam_s, h3_s]
      ring_nf; simp only [hsqlam]; ring
    exact (mul_left_cancel₀ (mul_ne_zero two_pos.ne' hpi_ne) hid).symm
  exact ⟨criticalZPlus_two_eq hlam, ⟨hzNeg_neg, hrad_zNeg⟩, hzNeg_uniq, hV_eq, hM_eq, hT_eq⟩

end Papers.arxiv_2211_09704

end

end
