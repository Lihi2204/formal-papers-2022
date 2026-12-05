module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2205_14767.PeakonHierarchy
public import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
/-!
# Travelling Wave Reductions of the Modified Camassa–Holm Equation

This module formalizes foundational Weierstrass elliptic addition, duplication, and
quasi-periodicity identities together with the complex travelling-wave reduction of the modified
Camassa–Holm (mCH) equation (Section 2.2, Theorem 2.2, and Example 2.3 quasi-periodicity) from
L. E. Barnes, A. N. W. Hone, M. Senthilvelan, and S. Stalin, *Similarity reductions of peakon
equations: integrable cubic equations* (`arXiv:2205.14767v1`), in Lean under standard Lean axioms.

## Main declarations

* **Foundational Weierstrass identities**: `weierstrassSigma_add_diag_period`,
  `weierstrassP_sub_ne_zero`, `derivWeierstrassP_div_weierstrassP_sub`,
  `derivWeierstrassP_right_div_weierstrassP_sub`, `half_derivWeierstrassP_sub_div_weierstrassP_sub`,
  `neg_half_derivWeierstrassP_sub_div_weierstrassP_sub`, `weierstrassP_two_mul`.
* **Section 2.2 & Theorem 2.2**: `mchTravMomentumM`, `mchTravWaveF`, `mchTravFirstIntegralEq`,
  `mchTravEnergyIntegral`, `mchTravSecondDegreeODE`, `mchTravNegMKdVODE`, `mchTravLamePsi`,
  `mchTravVtilde`, `mchTravVelocityC`, `mchTravProfileF`, `mchTravProfileU`, `mchTravExpZ`,
  `mchTravCoordZ`, `mchTravLameRiccati`, `mchTravLameSchrodinger`,
  `mchTravVtilde_solves_negMKdVODE`, `mchTravProfileF_solves_secondDegreeODE`,
  `hasDerivAt_mchTravCoordZ`, `mchTrav_parametric_solution`,
  `mchTrav_parametric_solution_coordZ`.
* **Example 2.3 quasi-periodicity**: `mchTravExpZ_add_period₁`, `mchTravCoordZ_period_shift`,
  `diag_period_eq_two_mul_halfPeriods`, `mchTravVtilde_add_diag_period`,
  `mchTravProfileF_add_diag_period`, `mchTravProfileU_add_diag_period`,
  `mchTravExpZ_add_diag_period`.

## Source correspondence

* `cubicpeakonreduction.tex`: Section 2.2 eqs. (2.22)–(2.42),
  Theorem 2.2, and Example 2.3 (`\label{mchtravplot}`, lines 622–890).

## Formalization Notes

None.
-/
@[expose] public noncomputable section
open Complex Filter PeriodPair Set Topology WeierstrassCurve
namespace Papers.arxiv_2205_14767
/-- Outside the period lattice $\Lambda_L$, the Weierstrass $\sigma$-function is nonzero. -/
theorem weierstrassSigma_ne_zero_of_notMem_lattice (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
  L.weierstrassSigma u ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff u).mp hu
/-- Derivative of the translated Weierstrass $\sigma$-function $u \mapsto \sigma_L(u + W)$ at $Z$.
-/
theorem hasDerivAt_weierstrassSigma_add (L : PeriodPair) {Z W : ℂ} (h : Z + W ∉ L.lattice) :
  HasDerivAt (fun u ↦ L.weierstrassSigma (u + W)) (L.weierstrassZeta (Z + W) * L.weierstrassSigma (Z
  + W)) Z := by simpa using (L.hasDerivAt_weierstrassSigma_of_notMem_lattice h).comp_add_const Z W
/-- Derivative of the translated Weierstrass $\sigma$-function $u \mapsto \sigma_L(u - W)$ at $Z$.
-/
theorem hasDerivAt_weierstrassSigma_sub (L : PeriodPair) {Z W : ℂ} (h : Z - W ∉ L.lattice) :
  HasDerivAt (fun u ↦ L.weierstrassSigma (u - W)) (L.weierstrassZeta (Z - W) * L.weierstrassSigma (Z
  - W)) Z := by simpa using (L.hasDerivAt_weierstrassSigma_of_notMem_lattice h).comp_sub_const Z W
/-- If $\sigma_L(u)$ lies in the slit complex plane, then $u \notin \Lambda_L$. -/
theorem notMem_lattice_of_weierstrassSigma_mem_slitPlane (L : PeriodPair) {u : ℂ} (hu :
  L.weierstrassSigma u ∈ Complex.slitPlane) : u ∉ L.lattice := mt (L.weierstrassSigma_eq_zero_iff
  u).mpr (Complex.slitPlane_ne_zero hu)
/-- Derivative of $u \mapsto \log\sigma_L(u + W)$ on the slit plane. -/
theorem hasDerivAt_log_weierstrassSigma_add (L : PeriodPair) {Z W : ℂ} (h : L.weierstrassSigma (Z +
  W) ∈ Complex.slitPlane) : HasDerivAt (fun u ↦ Complex.log (L.weierstrassSigma (u + W)))
  (L.weierstrassZeta (Z + W)) Z := ((hasDerivAt_weierstrassSigma_add L
  (notMem_lattice_of_weierstrassSigma_mem_slitPlane L h)).clog h).congr_deriv (mul_div_cancel_right₀
  _ (Complex.slitPlane_ne_zero h))
private lemma hasDerivAt_log_weierstrassSigma (L : PeriodPair) {Z : ℂ} (h : L.weierstrassSigma Z ∈
  Complex.slitPlane) : HasDerivAt (fun u ↦ Complex.log (L.weierstrassSigma u)) (L.weierstrassZeta Z)
  Z := by simpa using hasDerivAt_log_weierstrassSigma_add L (Z := Z) (W := 0) (by simpa using h)
/-- Derivative of $u \mapsto \log\sigma_L(u - W)$ on the slit plane. -/
theorem hasDerivAt_log_weierstrassSigma_sub (L : PeriodPair) {Z W : ℂ} (h : L.weierstrassSigma (Z -
  W) ∈ Complex.slitPlane) : HasDerivAt (fun u ↦ Complex.log (L.weierstrassSigma (u - W)))
  (L.weierstrassZeta (Z - W)) Z := by
  simpa [sub_eq_add_neg] using
    hasDerivAt_log_weierstrassSigma_add L (Z := Z) (W := -W) (by simpa [sub_eq_add_neg] using h)
/-- Quasi-periodicity of the Weierstrass $\sigma$-function under translation by the diagonal period
$L.\omega_1 + L.\omega_2$. -/
theorem weierstrassSigma_add_diag_period (L : PeriodPair) (z : ℂ) : L.weierstrassSigma (z + (L.ω₁ +
  L.ω₂)) = -Complex.exp ((L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ + L.quasiPeriod ⟨L.ω₂,
  L.ω₂_mem_lattice⟩) * (z + (L.ω₁ + L.ω₂) / 2)) * L.weierstrassSigma z := by
  have h := L.weierstrassSigma_add_int_mul_add_int_mul z 1 1
  have harg : z + (1 : ℤ) * L.ω₁ + (1 : ℤ) * L.ω₂ = z + (L.ω₁ + L.ω₂) := by norm_num; ring
  have hsign : (-1 : ℂ) ^ ((1 : ℤ) + 1 + 1 * 1) = -1 := by norm_num
  rw [harg, hsign] at h
  simpa [one_mul] using h
/-- When $Z, W, Z + W, Z - W \notin \Lambda_L$, the difference $\wp_L(Z) - \wp_L(W)$ is nonzero. -/
theorem weierstrassP_sub_ne_zero (L : PeriodPair) {Z W : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : ℘[L] Z - ℘[L] W ≠ 0 := by
  rw [L.weierstrassP_sub_eq_weierstrassSigma hZ hW]; exact div_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (weierstrassSigma_ne_zero_of_notMem_lattice L hadd)
      (weierstrassSigma_ne_zero_of_notMem_lattice L hsub)))
    (mul_ne_zero (pow_ne_zero 2 (weierstrassSigma_ne_zero_of_notMem_lattice L hZ))
      (pow_ne_zero 2 (weierstrassSigma_ne_zero_of_notMem_lattice L hW)))
/-- When $Z, W, Z + W, Z - W \notin \Lambda_L$, the Weierstrass $\wp$-values $\wp_L(Z)$ and
$\wp_L(W)$ are distinct. -/
theorem weierstrassP_ne_of_add_sub_notMem_lattice (L : PeriodPair) {Z W : ℂ} (hZ : Z ∉ L.lattice)
  (hW : W ∉ L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : ℘[L] Z ≠ ℘[L] W :=
  sub_ne_zero.mp (weierstrassP_sub_ne_zero L hZ hW hadd hsub)
/-- Logarithmic-derivative addition identity for $\wp_L(Z) - \wp_L(W)$ with respect to $Z$: for $Z,
W, Z \pm W \notin \Lambda_L$, $\frac{\wp'_L(Z)}{\wp_L(Z) - \wp_L(W)} = \zeta_L(Z + W) + \zeta_L(Z -
W) - 2\zeta_L(Z)$. -/
theorem derivWeierstrassP_div_weierstrassP_sub (L : PeriodPair) {Z W : ℂ} (hZ : Z ∉ L.lattice) (hW :
  W ∉ L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : ℘'[L] Z / (℘[L] Z - ℘[L] W)
  = L.weierstrassZeta (Z + W) + L.weierstrassZeta (Z - W) - 2 * L.weierstrassZeta Z := by
  have hσZ := weierstrassSigma_ne_zero_of_notMem_lattice L hZ
  have hσW := weierstrassSigma_ne_zero_of_notMem_lattice L hW
  have hσadd := weierstrassSigma_ne_zero_of_notMem_lattice L hadd
  have hσsub := weierstrassSigma_ne_zero_of_notMem_lattice L hsub
  have hnum : HasDerivAt (fun u ↦ -(L.weierstrassSigma (u + W) * L.weierstrassSigma (u - W)))
      (-((L.weierstrassZeta (Z + W) + L.weierstrassZeta (Z - W)) * L.weierstrassSigma (Z + W) *
        L.weierstrassSigma (Z - W))) Z :=
    ((hasDerivAt_weierstrassSigma_add L hadd).mul
      (hasDerivAt_weierstrassSigma_sub L hsub)).neg.congr_deriv (by ring)
  have hden : HasDerivAt (fun u ↦ L.weierstrassSigma u ^ 2 * L.weierstrassSigma W ^ 2) (2 *
    L.weierstrassZeta Z * L.weierstrassSigma Z ^ 2 * L.weierstrassSigma W ^ 2) Z := by
    refine (((L.hasDerivAt_weierstrassSigma_of_notMem_lattice hZ).pow 2).mul_const
      (L.weierstrassSigma W ^ 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hquot := hnum.div hden (mul_ne_zero (pow_ne_zero 2 hσZ) (pow_ne_zero 2 hσW))
  have hlhs : HasDerivAt (fun u ↦ ℘[L] u - ℘[L] W) (℘'[L] Z) Z := (L.hasDerivAt_weierstrassP
    hZ).sub_const (℘[L] W)
  have hev : (fun u ↦ ℘[L] u - ℘[L] W) =ᶠ[𝓝 Z] fun u ↦ -(L.weierstrassSigma (u + W) *
    L.weierstrassSigma (u - W)) / (L.weierstrassSigma u ^ 2 * L.weierstrassSigma W ^ 2) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hZ] with u hu
    exact L.weierstrassP_sub_eq_weierstrassSigma hu hW
  rw [hlhs.unique (hquot.congr_of_eventuallyEq hev), L.weierstrassP_sub_eq_weierstrassSigma hZ hW]
  field_simp [hσZ, hσW, hσadd, hσsub]; ring
/-- Companion logarithmic-derivative identity for $\wp'_L(W) / (\wp_L(Z) - \wp_L(W))$: for $Z, W, Z
\pm W \notin \Lambda_L$, $\frac{\wp'_L(W)}{\wp_L(Z) - \wp_L(W)} = \zeta_L(Z - W) - \zeta_L(Z + W) +
2\zeta_L(W)$. -/
theorem derivWeierstrassP_right_div_weierstrassP_sub (L : PeriodPair) {Z W : ℂ} (hZ : Z ∉ L.lattice)
  (hW : W ∉ L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : ℘'[L] W / (℘[L] Z -
  ℘[L] W) = L.weierstrassZeta (Z - W) - L.weierstrassZeta (Z + W) + 2 * L.weierstrassZeta W := by
  have hadd' : W + Z ∉ L.lattice := by rwa [add_comm]
  have hsub' : W - Z ∉ L.lattice := by
    rw [show W - Z = -(Z - W) by ring, L.lattice.neg_mem_iff]; exact hsub
  have h := derivWeierstrassP_div_weierstrassP_sub L hW hZ hadd' hsub'
  have hζneg : L.weierstrassZeta (W - Z) = -L.weierstrassZeta (Z - W) := by
    rw [show W - Z = -(Z - W) by ring, L.weierstrassZeta_neg]
  rw [add_comm W Z, hζneg] at h
  have hdiv : ℘'[L] W / (℘[L] Z - ℘[L] W) = -(℘'[L] W / (℘[L] W - ℘[L] Z)) := by
    rw [← div_neg, neg_sub]
  rw [hdiv, h]; ring
/-- Addition identity for the Weierstrass $\zeta$-function: for $Z, W, Z \pm W \notin \Lambda_L$,
$\frac{1}{2}\frac{\wp'_L(Z) - \wp'_L(W)}{\wp_L(Z) - \wp_L(W)} = \zeta_L(Z + W) - \zeta_L(Z) -
\zeta_L(W)$. -/
theorem half_derivWeierstrassP_sub_div_weierstrassP_sub (L : PeriodPair) {Z W : ℂ} (hZ : Z ∉
  L.lattice) (hW : W ∉ L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : 1 / 2 *
  ((℘'[L] Z - ℘'[L] W) / (℘[L] Z - ℘[L] W)) = L.weierstrassZeta (Z + W) - L.weierstrassZeta Z -
  L.weierstrassZeta W := by
  have h1 := derivWeierstrassP_div_weierstrassP_sub L hZ hW hadd hsub
  have h2 := derivWeierstrassP_right_div_weierstrassP_sub L hZ hW hadd hsub; rw [sub_div]
  linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
/-- Negated addition identity for the Weierstrass $\zeta$-function: for $Z, W, Z \pm W \notin
\Lambda_L$, $-\frac{1}{2}\frac{\wp'_L(Z) - \wp'_L(W)}{\wp_L(Z) - \wp_L(W)} = -\zeta_L(Z + W) +
\zeta_L(Z) + \zeta_L(W)$. -/
theorem neg_half_derivWeierstrassP_sub_div_weierstrassP_sub (L : PeriodPair) {Z W : ℂ} (hZ : Z ∉
  L.lattice) (hW : W ∉ L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : -1 / 2 *
  ((℘'[L] Z - ℘'[L] W) / (℘[L] Z - ℘[L] W)) = -L.weierstrassZeta (Z + W) + L.weierstrassZeta Z +
  L.weierstrassZeta W := by
  have h := half_derivWeierstrassP_sub_div_weierstrassP_sub L hZ hW hadd hsub; linear_combination -h
/-- Duplication formula for the Weierstrass $\wp$-function: for $W \notin \Lambda_L$ with $\wp'_L(W)
\neq 0$, $\wp_L(2W) = -2\wp_L(W) + \frac{1}{4}\left(\frac{\wp''_L(W)}{\wp'_L(W)}\right)^2$. -/
theorem weierstrassP_two_mul (L : PeriodPair) {W : ℂ} (hW : W ∉ L.lattice) (hW' : ℘'[L] W ≠ 0) :
  ℘[L] (2 * W) = -2 * ℘[L] W + 1 / 4 * (deriv ℘'[L] W / ℘'[L] W) ^ 2 := by
  have h2W : 2 * W ∉ L.lattice := mt (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hW).mpr
    hW'
  have hpt := L.weierstrassPoint_add W W
  rw [show W + W = 2 * W by ring, L.weierstrassPoint_of_notMem h2W,
    L.weierstrassPoint_of_notMem hW] at hpt
  have hy : ℘'[L] W / 2 ≠ L.weierstrassCurve.toAffine.negY (℘[L] W) (℘'[L] W / 2) := by
    simp only [Affine.negY, weierstrassCurve_a₁, weierstrassCurve_a₃]
    intro heq; apply hW'; linear_combination heq
  rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.some.injEq, Affine.slope_of_Y_ne rfl hy]
    at hpt
  have hx := hpt.1; simp only [Affine.addX, Affine.negY, weierstrassCurve_a₁, weierstrassCurve_a₂,
    weierstrassCurve_a₃, weierstrassCurve_a₄] at hx
  rw [hx, L.deriv_derivWeierstrassP hW]; field_simp [hW']; ring
/-! ### Section 2.2: Travelling Waves of the mCH Equation -/
/-- Travelling-wave momentum profile $M(z) = U(z) - U''(z)$ of the modified Camassa–Holm equation in
the travelling-wave coordinate $z = x - c t$. -/
def mchTravMomentumM (U : ℂ → ℂ) (z : ℂ) : ℂ := U z - deriv (deriv U) z
@[simp, grind =]
theorem mchTravMomentumM_def (U : ℂ → ℂ) (z : ℂ) : mchTravMomentumM U z = U z - deriv (deriv U) z :=
  rfl
/-- Travelling-wave auxiliary profile $F(z) = U(z)^2 - U'(z)^2$ of the modified Camassa–Holm
equation in the travelling-wave coordinate $z = x - c t$. -/
def mchTravWaveF (U : ℂ → ℂ) (z : ℂ) : ℂ := U z ^ 2 - deriv U z ^ 2
@[simp, grind =]
theorem mchTravWaveF_def (U : ℂ → ℂ) (z : ℂ) : mchTravWaveF U z = U z ^ 2 - deriv U z ^ 2 := rfl
/-- The derivative of $F(z) = U(z)^2 - U'(z)^2$ is $F'(z) = 2 U'(z) M(z)$, where $M(z) = U(z) -
U''(z)$. -/
theorem hasDerivAt_mchTravWaveF {U : ℂ → ℂ} {z : ℂ} (hU : HasDerivAt U (deriv U z) z) (hU' :
  HasDerivAt (deriv U) (deriv (deriv U) z) z) : HasDerivAt (mchTravWaveF U) (2 * deriv U z *
  mchTravMomentumM U z) z := by
  refine ((hU.pow 2).sub (hU'.pow 2)).congr_deriv ?_
  simp only [mchTravMomentumM_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
/-- Pointwise derivative formula `deriv (mchTravWaveF U) z = 2 * deriv U z * mchTravMomentumM U z`.
-/
theorem deriv_mchTravWaveF {U : ℂ → ℂ} {z : ℂ} (hU : HasDerivAt U (deriv U z) z) (hU' : HasDerivAt
  (deriv U) (deriv (deriv U) z) z) : deriv (mchTravWaveF U) z = 2 * deriv U z * mchTravMomentumM U z
  := (hasDerivAt_mchTravWaveF hU hU').deriv
/-- First-integrated travelling-wave conservation law $(F(z) - c) M(z) + k = 0$ for the modified
Camassa–Holm equation with wave velocity $c$ and integration constant $k$. -/
def mchTravFirstIntegralEq (c k : ℂ) (U : ℂ → ℂ) (z : ℂ) : Prop := (mchTravWaveF U z - c) *
  mchTravMomentumM U z + k = 0
@[simp, grind =]
theorem mchTravFirstIntegralEq_def (c k : ℂ) (U : ℂ → ℂ) (z : ℂ) : mchTravFirstIntegralEq c k U z ↔
  (mchTravWaveF U z - c) * mchTravMomentumM U z + k = 0 := Iff.rfl
/-- Second-integrated travelling-wave energy quantity $\mathcal{E}(z) = \frac{1}{4}(F(z) - c)^2 + k
U(z)$ for the modified Camassa–Holm equation. -/
def mchTravEnergyIntegral (c k : ℂ) (U : ℂ → ℂ) (z : ℂ) : ℂ := 1 / 4 * (mchTravWaveF U z - c) ^ 2 +
  k * U z
@[simp, grind =]
theorem mchTravEnergyIntegral_def (c k : ℂ) (U : ℂ → ℂ) (z : ℂ) : mchTravEnergyIntegral c k U z = 1
  / 4 * (mchTravWaveF U z - c) ^ 2 + k * U z := rfl
/-- The derivative of the energy quantity $\frac{1}{4}(F(z) - c)^2 + k U(z)$ equals $\big((F(z) - c)
M(z) + k\big) U'(z)$. -/
theorem hasDerivAt_mchTravEnergyIntegral (c k : ℂ) {U : ℂ → ℂ} {z : ℂ} (hU : HasDerivAt U (deriv U
  z) z) (hU' : HasDerivAt (deriv U) (deriv (deriv U) z) z) : HasDerivAt (mchTravEnergyIntegral c k
  U) (((mchTravWaveF U z - c) * mchTravMomentumM U z + k) * deriv U z) z := by
  have hF := hasDerivAt_mchTravWaveF hU hU'
  refine ((((hF.sub_const c).pow 2).const_mul (1 / 4 : ℂ)).add (hU.const_mul k)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
/-- Along any solution of the first-integrated travelling-wave equation $(F(z) - c) M(z) + k = 0$,
the energy integral $\frac{1}{4}(F(z) - c)^2 + k U(z)$ has zero derivative. -/
theorem hasDerivAt_mchTravEnergyIntegral_eq_zero {c k : ℂ} {U : ℂ → ℂ} {z : ℂ} (hU : HasDerivAt U
  (deriv U z) z) (hU' : HasDerivAt (deriv U) (deriv (deriv U) z) z) (heq : mchTravFirstIntegralEq c
  k U z) : HasDerivAt (mchTravEnergyIntegral c k U) 0 z := by
  have h := hasDerivAt_mchTravEnergyIntegral c k hU hU'
  have heq' : (mchTravWaveF U z - c) * mchTravMomentumM U z + k = 0 := heq
  rw [heq', zero_mul] at h; exact h
/-- When $\frac{1}{4}(F(z) - c)^2 + k U(z) = \ell$, the travelling-wave profile $U(z)$ satisfies the
squared first-order ODE $(U'(z)^2 - U(z)^2 + c)^2 = 4(\ell - k U(z))$ corresponding to $U_z^2 - U^2
\pm 2\sqrt{\ell - k U} + c = 0$. -/
theorem mchTravFirstOrderSquaredODE {c k ℓ : ℂ} {U : ℂ → ℂ} {z : ℂ} (hE : mchTravEnergyIntegral c k
  U z = ℓ) : (deriv U z ^ 2 - U z ^ 2 + c) ^ 2 = 4 * (ℓ - k * U z) := by
  simp only [mchTravEnergyIntegral_def, mchTravWaveF_def] at hE; linear_combination 4 * hE
/-- Second-order, second-degree travelling-wave ODE for $F(Z)$ in the reciprocally transformed
coordinate $Z = X - \tilde{c} T$: $\frac{64\tilde{c}^2}{(F(Z) - c)^2}\left(\frac{1}{8}F''(Z) +
1\right)^2 = \frac{1}{16}F'(Z)^2 + F(Z)$. -/
def mchTravSecondDegreeODE (c ctilde : ℂ) (F : ℂ → ℂ) (Z : ℂ) : Prop := 64 * ctilde ^ 2 / (F Z - c)
  ^ 2 * (1 / 8 * deriv (deriv F) Z + 1) ^ 2 = 1 / 16 * deriv F Z ^ 2 + F Z
@[simp, grind =]
theorem mchTravSecondDegreeODE_def (c ctilde : ℂ) (F : ℂ → ℂ) (Z : ℂ) : mchTravSecondDegreeODE c
  ctilde F Z ↔ 64 * ctilde ^ 2 / (F Z - c) ^ 2 * (1 / 8 * deriv (deriv F) Z + 1) ^ 2 = 1 / 16 *
  deriv F Z ^ 2 + F Z := Iff.rfl
/-- Second-order autonomous ODE for the reciprocally transformed travelling-wave variable
$\tilde{v}(Z) = 1 / M(Z) = (c - F(Z)) / (8\tilde{c})$ of the first negative mKdV flow:
$\tilde{c}\tilde{v}''(Z) - 2\tilde{c}\tilde{v}(Z)^3 + \tilde{k}\tilde{v}(Z) - 1 = 0$. -/
def mchTravNegMKdVODE (ctilde ktilde : ℂ) (vtilde : ℂ → ℂ) (Z : ℂ) : Prop := ctilde * deriv (deriv
  vtilde) Z - 2 * ctilde * vtilde Z ^ 3 + ktilde * vtilde Z - 1 = 0
@[simp, grind =]
theorem mchTravNegMKdVODE_def (ctilde ktilde : ℂ) (vtilde : ℂ → ℂ) (Z : ℂ) : mchTravNegMKdVODE
  ctilde ktilde vtilde Z ↔ ctilde * deriv (deriv vtilde) Z - 2 * ctilde * vtilde Z ^ 3 + ktilde *
  vtilde Z - 1 = 0 := Iff.rfl
/-- Under the reciprocally transformed relations $M(Z)(F(Z) - c) + 8\tilde{c} = 0$, $F''(Z) = 2(M
U_Z)_Z$, and $M(Z) = U(Z) - \frac{1}{4}M(Z)(M U_Z)_Z$, the profile $U(Z)$ is given in terms of
$F(Z)$ and $F''(Z)$ by $U(Z) = M(Z)\left(\frac{1}{8}F''(Z) + 1\right) = -\frac{8\tilde{c}}{F(Z) -
c}\left(\frac{1}{8}F''(Z) + 1\right)$. -/
theorem mchTravReciprocalU_eq_from_F {c ctilde : ℂ} {M F U : ℂ → ℂ} {Z : ℂ} (hnmf : M Z * (F Z - c)
  + 8 * ctilde = 0) (hFZZ : deriv (deriv F) Z = 2 * deriv (fun w ↦ M w * deriv U w) Z) (hM : M Z = U
  Z - 1 / 4 * M Z * deriv (fun w ↦ M w * deriv U w) Z) (hFc : F Z - c ≠ 0) : U Z = M Z * (1 / 8 *
  deriv (deriv F) Z + 1) ∧ U Z = -(8 * ctilde / (F Z - c)) * (1 / 8 * deriv (deriv F) Z + 1) := by
  have hU1 : U Z = M Z * (1 / 8 * deriv (deriv F) Z + 1) := by
    linear_combination -hM - (1 / 8 : ℂ) * M Z * hFZZ
  refine ⟨hU1, ?_⟩
  have hM_eq : M Z = -(8 * ctilde / (F Z - c)) := by
    apply mul_right_cancel₀ hFc; rw [neg_mul, div_mul_cancel₀ _ hFc]; linear_combination hnmf
  rw [hU1, hM_eq]
/-- Under the reciprocally transformed relations $F'(Z) = 2 M(Z) U'(Z)$ and $F(Z) = U(Z)^2 -
\frac{1}{4}(M(Z) U'(Z))^2$, the profile $U(Z)$ satisfies $U(Z)^2 = \frac{1}{16}F'(Z)^2 + F(Z)$. -/
theorem mchTravReciprocalUSq_eq_from_F {M F U : ℂ → ℂ} {Z : ℂ} (hFUZ : deriv F Z = 2 * M Z * deriv U
  Z) (hFdef : F Z = U Z ^ 2 - 1 / 4 * (M Z * deriv U Z) ^ 2) : U Z ^ 2 = 1 / 16 * deriv F Z ^ 2 + F
  Z := by linear_combination -hFdef - (1 / 16 : ℂ) * (deriv F Z + 2 * M Z * deriv U Z) * hFUZ
/-- Combining $U(Z) = -\frac{8\tilde{c}}{F(Z) - c}\left(\frac{1}{8}F''(Z) + 1\right)$ and $U(Z)^2 =
\frac{1}{16}F'(Z)^2 + F(Z)$ yields `mchTravSecondDegreeODE c ctilde F Z`. -/
theorem mchTravSecondDegreeODE_of_UF_and_UsqF {c ctilde : ℂ} {F U : ℂ → ℂ} {Z : ℂ} (hUF : U Z = -(8
  * ctilde / (F Z - c)) * (1 / 8 * deriv (deriv F) Z + 1)) (hUsqF : U Z ^ 2 = 1 / 16 * deriv F Z ^ 2
  + F Z) : mchTravSecondDegreeODE c ctilde F Z := by
  rw [mchTravSecondDegreeODE_def, ← hUsqF, hUF, mul_pow, neg_sq, div_pow]; ring
/-- When $F(Z) = c - 8\tilde{c}\tilde{v}(Z)$ and $U(Z) = -2\tilde{c}\tilde{v}(Z)^2 + \tilde{k}$, any
solution $\tilde{v}$ of `mchTravNegMKdVODE ctilde ktilde vtilde Z` with $\tilde{c} \neq 0$ and
$\tilde{v}(Z) \neq 0$ satisfies $U(Z) = -\frac{8\tilde{c}}{F(Z) - c}\left(\frac{1}{8}F''(Z) +
1\right)$. -/
theorem mchTrav_hodograph_UF_from_vtilde {c ctilde ktilde : ℂ} {vtilde F U : ℂ → ℂ} {Z : ℂ} (hF : F
  = fun w ↦ c - 8 * ctilde * vtilde w) (hU : U Z = -2 * ctilde * vtilde Z ^ 2 + ktilde) (hode :
  mchTravNegMKdVODE ctilde ktilde vtilde Z) (hct : ctilde ≠ 0) (hv : vtilde Z ≠ 0) : U Z = -(8 *
  ctilde / (F Z - c)) * (1 / 8 * deriv (deriv F) Z + 1) := by
  have hFZ : F Z - c = -8 * ctilde * vtilde Z := by rw [hF]; ring
  have hF'' : deriv (deriv F) Z = -8 * ctilde * deriv (deriv vtilde) Z := by
    have h1 : deriv F = fun w ↦ -8 * ctilde * deriv vtilde w := by
      ext w; rw [hF, deriv_const_sub, deriv_const_mul_field]; ring
    rw [h1, deriv_const_mul_field]
  rw [mchTravNegMKdVODE_def] at hode; rw [hU, hFZ, hF'']
  field_simp [hct, hv]; linear_combination hode
/-! ### Weierstrass Elliptic Solution of the mCH Travelling-Wave Reduction and Theorem 2.2 -/
/-- The Lamé eigenfunction $\psi(Z) = \frac{\sigma_L(Z + W)}{\sigma_L(Z)}\exp(-\zeta_L(W) Z)$
associated with the travelling-wave reduction of the first negative mKdV flow. -/
def mchTravLamePsi (L : PeriodPair) (W Z : ℂ) : ℂ := L.weierstrassSigma (Z + W) / L.weierstrassSigma
  Z * Complex.exp (-L.weierstrassZeta W * Z)
@[simp, grind =]
theorem mchTravLamePsi_def (L : PeriodPair) (W Z : ℂ) : mchTravLamePsi L W Z = L.weierstrassSigma (Z
  + W) / L.weierstrassSigma Z * Complex.exp (-L.weierstrassZeta W * Z) := rfl
/-- The elliptic travelling-wave solution $\tilde{v}(Z) = -\frac{1}{2}\frac{\wp'_L(Z) -
\wp'_L(W)}{\wp_L(Z) - \wp_L(W)}$ of the negative mKdV travelling-wave ODE. -/
def mchTravVtilde (L : PeriodPair) (W Z : ℂ) : ℂ := -1 / 2 * ((℘'[L] Z - ℘'[L] W) / (℘[L] Z - ℘[L]
  W))
@[simp, grind =]
theorem mchTravVtilde_def (L : PeriodPair) (W Z : ℂ) : mchTravVtilde L W Z = -1 / 2 * ((℘'[L] Z -
  ℘'[L] W) / (℘[L] Z - ℘[L] W)) := rfl
/-- The reciprocally transformed wave velocity parameter $\tilde{c} = -\frac{1}{2\wp'_L(W)}$ for mCH
travelling waves. -/
def mchTravCtilde (L : PeriodPair) (W : ℂ) : ℂ := -1 / (2 * ℘'[L] W)
@[simp, grind =]
theorem mchTravCtilde_def (L : PeriodPair) (W : ℂ) : mchTravCtilde L W = -1 / (2 * ℘'[L] W) := rfl
/-- The integration constant $\tilde{k} = 6\tilde{c}\wp_L(W)$ in the negative mKdV travelling-wave
ODE for mCH travelling waves. -/
def mchTravKtilde (L : PeriodPair) (W : ℂ) : ℂ := 6 * mchTravCtilde L W * ℘[L] W
@[simp, grind =]
theorem mchTravKtilde_def (L : PeriodPair) (W : ℂ) : mchTravKtilde L W = 6 * mchTravCtilde L W *
  ℘[L] W := rfl
/-- The mCH travelling-wave velocity $c = \frac{2\wp''_L(W)}{\wp'_L(W)^2}$. -/
def mchTravVelocityC (L : PeriodPair) (W : ℂ) : ℂ := 2 * deriv ℘'[L] W / ℘'[L] W ^ 2
@[simp, grind =]
theorem mchTravVelocityC_def (L : PeriodPair) (W : ℂ) : mchTravVelocityC L W = 2 * deriv ℘'[L] W /
  ℘'[L] W ^ 2 := rfl
/-- The elliptic travelling-wave profile $F(Z) = c - 8\tilde{c}\tilde{v}(Z)$ solving the
second-order, second-degree mCH reduction equation. -/
def mchTravProfileF (L : PeriodPair) (W Z : ℂ) : ℂ := mchTravVelocityC L W - 8 * mchTravCtilde L W *
  mchTravVtilde L W Z
@[simp, grind =]
theorem mchTravProfileF_def (L : PeriodPair) (W Z : ℂ) : mchTravProfileF L W Z = mchTravVelocityC L
  W - 8 * mchTravCtilde L W * mchTravVtilde L W Z := rfl
/-- The parametric mCH travelling-wave amplitude profile $U(Z) = -2\tilde{c}\tilde{v}(Z)^2 +
\tilde{k}$. -/
def mchTravProfileU (L : PeriodPair) (W Z : ℂ) : ℂ := -2 * mchTravCtilde L W * mchTravVtilde L W Z ^
  2 + mchTravKtilde L W
@[simp, grind =]
theorem mchTravProfileU_def (L : PeriodPair) (W Z : ℂ) : mchTravProfileU L W Z = -2 * mchTravCtilde
  L W * mchTravVtilde L W Z ^ 2 + mchTravKtilde L W := rfl
/-- Travelling-wave profile $P(Z) = (\wp_L(Z) - \wp_L(W)) / \wp'_L(W)$ of the first negative KdV
flow (the reciprocally transformed Camassa–Holm equation). -/
def mchTravNegKdVP (L : PeriodPair) (W Z : ℂ) : ℂ := (℘[L] Z - ℘[L] W) / ℘'[L] W
@[simp, grind =]
theorem mchTravNegKdVP_def (L : PeriodPair) (W Z : ℂ) : mchTravNegKdVP L W Z = (℘[L] Z - ℘[L] W) /
  ℘'[L] W := rfl
/-- Exponential of the parametric travelling-wave spatial coordinate $z(Z)$ for the mCH equation:
$\exp(z(Z)) = \left(\frac{\sigma_L(Z)}{\sigma_L(Z + W)}\right)^2 \exp\big(2\zeta_L(W) Z + c_0\big)$.
-/
def mchTravExpZ (L : PeriodPair) (W c₀ Z : ℂ) : ℂ := (L.weierstrassSigma Z / L.weierstrassSigma (Z +
  W)) ^ 2 * Complex.exp (2 * L.weierstrassZeta W * Z + c₀)
@[simp, grind =]
theorem mchTravExpZ_def (L : PeriodPair) (W c₀ Z : ℂ) : mchTravExpZ L W c₀ Z = (L.weierstrassSigma Z
  / L.weierstrassSigma (Z + W)) ^ 2 * Complex.exp (2 * L.weierstrassZeta W * Z + c₀) := rfl
/-- Parametric travelling-wave coordinate $z(Z) = 2\log\sigma_L(Z) - 2\log\sigma_L(Z + W) +
2\zeta_L(W) Z + c_0$ for the modified Camassa–Holm equation. -/
def mchTravCoordZ (L : PeriodPair) (W c₀ Z : ℂ) : ℂ := 2 * Complex.log (L.weierstrassSigma Z) - 2 *
  Complex.log (L.weierstrassSigma (Z + W)) + 2 * L.weierstrassZeta W * Z + c₀
@[simp, grind =]
theorem mchTravCoordZ_def (L : PeriodPair) (W c₀ Z : ℂ) : mchTravCoordZ L W c₀ Z = 2 * Complex.log
  (L.weierstrassSigma Z) - 2 * Complex.log (L.weierstrassSigma (Z + W)) + 2 * L.weierstrassZeta W *
  Z + c₀ := rfl
/-- Representation of $\tilde{v}(Z)$ in terms of the Weierstrass $\zeta$-function: for $Z, W, Z \pm
W \notin \Lambda_L$, $\tilde{v}(Z) = -\zeta_L(Z + W) + \zeta_L(Z) + \zeta_L(W)$. -/
theorem mchTravVtilde_eq_zeta (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
  (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : mchTravVtilde L W Z = -L.weierstrassZeta
  (Z + W) + L.weierstrassZeta Z + L.weierstrassZeta W :=
  neg_half_derivWeierstrassP_sub_div_weierstrassP_sub L hZ hW hadd hsub
/-- Derivative of the negative KdV travelling-wave profile $P(Z) = (\wp_L(Z) - \wp_L(W)) /
\wp'_L(W)$. -/
theorem hasDerivAt_mchTravNegKdVP (L : PeriodPair) (W : ℂ) {Z : ℂ} (hZ : Z ∉ L.lattice) : HasDerivAt
  (mchTravNegKdVP L W) (℘'[L] Z / ℘'[L] W) Z := ((L.hasDerivAt_weierstrassP hZ).sub_const (℘[L]
  W)).div_const (℘'[L] W)
/-- Derivation of $\tilde{v}(Z)$ from the negative KdV travelling-wave profile $P(Z) = (\wp_L(Z) -
\wp_L(W)) / \wp'_L(W)$ via $\tilde{v} = -(P'(Z) - 1) / (2 P(Z))$. -/
theorem mchTravVtilde_eq_from_negKdVP (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW' : ℘'[L] W
  ≠ 0) : -(deriv (mchTravNegKdVP L W) Z - 1) / (2 * mchTravNegKdVP L W Z) = mchTravVtilde L W Z :=
  by
  rw [(hasDerivAt_mchTravNegKdVP L W hZ).deriv, mchTravNegKdVP_def, mchTravVtilde_def]
  field_simp [hW']
/-- Away from $\Lambda_L$ and $\Lambda_L - W$, the Lamé eigenfunction $\psi(Z)$ is nonzero. -/
theorem mchTravLamePsi_ne_zero (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hadd : Z + W ∉
  L.lattice) : mchTravLamePsi L W Z ≠ 0 := mul_ne_zero (div_ne_zero
  (weierstrassSigma_ne_zero_of_notMem_lattice L hadd) (weierstrassSigma_ne_zero_of_notMem_lattice L
  hZ)) (Complex.exp_ne_zero _)
/-- The Lamé eigenfunction $\psi(Z)$ satisfies $\psi'(Z) = -\tilde{v}(Z)\,\psi(Z)$. -/
theorem hasDerivAt_mchTravLamePsi (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : HasDerivAt (mchTravLamePsi L W)
  (-mchTravVtilde L W Z * mchTravLamePsi L W Z) Z := by
  have hσZ := weierstrassSigma_ne_zero_of_notMem_lattice L hZ
  have h1 := hasDerivAt_weierstrassSigma_add L hadd
  have h2 := L.hasDerivAt_weierstrassSigma_of_notMem_lattice hZ
  have hlin : HasDerivAt (fun u ↦ -L.weierstrassZeta W * u) (-L.weierstrassZeta W) Z := by
    simpa using (hasDerivAt_id Z).const_mul (-L.weierstrassZeta W)
  refine ((h1.div h2 hσZ).mul hlin.cexp).congr_deriv ?_
  rw [mchTravVtilde_eq_zeta L hZ hW hadd hsub, mchTravLamePsi_def]
  simp only [Pi.div_apply]; field_simp [hσZ]; ring
/-- Logarithmic derivative of the Lamé eigenfunction: $-\psi'(Z) / \psi(Z) = \tilde{v}(Z)$. -/
theorem deriv_mchTravLamePsi_div (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : -deriv (mchTravLamePsi L W) Z /
  mchTravLamePsi L W Z = mchTravVtilde L W Z := by
  have hψ : mchTravLamePsi L W Z ≠ 0 := mchTravLamePsi_ne_zero L hZ hadd
  rw [(hasDerivAt_mchTravLamePsi L hZ hW hadd hsub).deriv]; field_simp [hψ]
private lemma eventually_notMem_lattice_add_sub (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice)
  (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : ∀ᶠ u in 𝓝 Z, u ∉ L.lattice ∧ u + W ∉
  L.lattice ∧ u - W ∉ L.lattice := by
  have hopen := L.isClosed_lattice.isOpen_compl
  have h1 : ∀ᶠ u in 𝓝 Z, u ∉ L.lattice := hopen.mem_nhds hZ
  have h2 : ∀ᶠ u in 𝓝 Z, u + W ∉ L.lattice := (continuous_id.add
    continuous_const).continuousAt.eventually (hopen.mem_nhds hadd)
  have h3 : ∀ᶠ u in 𝓝 Z, u - W ∉ L.lattice := (continuous_id.sub
    continuous_const).continuousAt.eventually (hopen.mem_nhds hsub)
  filter_upwards [h1, h2, h3] with u hu1 hu2 hu3 using ⟨hu1, hu2, hu3⟩
/-- Derivative of $\tilde{v}(Z)$: for $Z, W, Z \pm W \notin \Lambda_L$, $\tilde{v}'(Z) = \wp_L(Z +
W) - \wp_L(Z)$. -/
theorem hasDerivAt_mchTravVtilde (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : HasDerivAt (mchTravVtilde L W)
  (℘[L] (Z + W) - ℘[L] Z) Z := by
  have h1 : HasDerivAt (fun u ↦ L.weierstrassZeta (u + W)) (-℘[L] (Z + W)) Z := by
    simpa using (L.hasDerivAt_weierstrassZeta hadd).comp_add_const Z W
  have h2 : HasDerivAt L.weierstrassZeta (-℘[L] Z) Z := L.hasDerivAt_weierstrassZeta hZ
  have hzeta : HasDerivAt (fun u ↦ -L.weierstrassZeta (u + W) + L.weierstrassZeta u +
    L.weierstrassZeta W) (℘[L] (Z + W) - ℘[L] Z) Z := by
    refine ((h1.neg.add h2).add_const (L.weierstrassZeta W)).congr_deriv ?_; ring
  refine hzeta.congr_of_eventuallyEq ?_
  filter_upwards [eventually_notMem_lattice_add_sub L hZ hadd hsub] with u ⟨hu, huadd, husub⟩
  exact mchTravVtilde_eq_zeta L hu hW huadd husub
/-- By the addition theorem for $\wp_L$, the square of $\tilde{v}(Z)$ satisfies $\tilde{v}(Z)^2 =
\wp_L(Z + W) + \wp_L(Z) + \wp_L(W)$. -/
theorem mchTravVtilde_sq_eq (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
  (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : mchTravVtilde L W Z ^ 2 = ℘[L] (Z + W) +
  ℘[L] Z + ℘[L] W := by
  have hne := weierstrassP_ne_of_add_sub_notMem_lattice L hZ hW hadd hsub
  have hadd_thm := L.weierstrassP_add hZ hW hne; rw [mchTravVtilde_def]
  linear_combination -hadd_thm
/-- **Lamé Riccati equation (Miura relation) for $\tilde{v}(Z)$**: for $Z, W, Z \pm W \notin
\Lambda_L$, $\frac{\mathrm{d}\tilde{v}}{\mathrm{d}Z} - \tilde{v}(Z)^2 = -2\wp_L(Z) - \wp_L(W)$. -/
theorem mchTravLameRiccati (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
  (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : deriv (mchTravVtilde L W) Z -
  mchTravVtilde L W Z ^ 2 = -2 * ℘[L] Z - ℘[L] W := by
  rw [(hasDerivAt_mchTravVtilde L hZ hW hadd hsub).deriv, mchTravVtilde_sq_eq L hZ hW hadd hsub]
  ring
/-- **Lamé Schrödinger equation ($n = 1$) for $\psi(Z)$**: for $Z, W, Z \pm W \notin \Lambda_L$,
$\frac{\mathrm{d}^2\psi}{\mathrm{d}Z^2} - 2\wp_L(Z)\psi(Z) = \wp_L(W)\psi(Z)$. -/
theorem mchTravLameSchrodinger (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
  (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : deriv (deriv (mchTravLamePsi L W)) Z - 2 *
  ℘[L] Z * mchTravLamePsi L W Z = ℘[L] W * mchTravLamePsi L W Z := by
  have hv := hasDerivAt_mchTravVtilde L hZ hW hadd hsub
  have hψ := hasDerivAt_mchTravLamePsi L hZ hW hadd hsub
  have hprod : HasDerivAt (fun u ↦ -mchTravVtilde L W u * mchTravLamePsi L W u) (-(℘[L] (Z + W) -
    ℘[L] Z) * mchTravLamePsi L W Z + (-mchTravVtilde L W Z) * (-mchTravVtilde L W Z * mchTravLamePsi
    L W Z)) Z := hv.neg.mul hψ
  have hev : deriv (mchTravLamePsi L W) =ᶠ[𝓝 Z] fun u ↦ -mchTravVtilde L W u * mchTravLamePsi L W u
    := by
    filter_upwards [eventually_notMem_lattice_add_sub L hZ hadd hsub] with u ⟨hu, huadd, husub⟩
    exact (hasDerivAt_mchTravLamePsi L hu hW huadd husub).deriv
  have hψ'' := (hprod.congr_of_eventuallyEq hev).deriv; rw [hψ'']
  linear_combination mchTravLamePsi L W Z * mchTravVtilde_sq_eq L hZ hW hadd hsub
/-- Second derivative of $\tilde{v}(Z)$: for $Z, W, Z \pm W \notin \Lambda_L$, $\tilde{v}''(Z) =
2\tilde{v}(Z)^3 - 6\wp_L(W)\tilde{v}(Z) - 2\wp'_L(W)$. -/
theorem hasDerivAt_deriv_mchTravVtilde (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : HasDerivAt (deriv
  (mchTravVtilde L W)) (2 * mchTravVtilde L W Z ^ 3 - 6 * ℘[L] W * mchTravVtilde L W Z - 2 * ℘'[L]
  W) Z := by
  have hv := hasDerivAt_mchTravVtilde L hZ hW hadd hsub
  have hric : deriv (mchTravVtilde L W) =ᶠ[𝓝 Z] fun u ↦ mchTravVtilde L W u ^ 2 - 2 * ℘[L] u - ℘[L]
    W := by
    filter_upwards [eventually_notMem_lattice_add_sub L hZ hadd hsub] with u ⟨hu, huadd, husub⟩
    linear_combination mchTravLameRiccati L hu hW huadd husub
  have hrhs : HasDerivAt (fun u ↦ mchTravVtilde L W u ^ 2 - 2 * ℘[L] u - ℘[L] W) (2 * mchTravVtilde
    L W Z * (℘[L] (Z + W) - ℘[L] Z) - 2 * ℘'[L] Z) Z := by
    refine (((hv.pow 2).sub ((L.hasDerivAt_weierstrassP hZ).const_mul 2)).sub_const
      (℘[L] W)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  refine (hrhs.congr_of_eventuallyEq hric).congr_deriv ?_
  have hsq := mchTravVtilde_sq_eq L hZ hW hadd hsub
  have hne := weierstrassP_sub_ne_zero L hZ hW hadd hsub
  have hmul : (℘[L] Z - ℘[L] W) * mchTravVtilde L W Z = -1 / 2 * (℘'[L] Z - ℘'[L] W) := by
    rw [mchTravVtilde_def]; field_simp [hne]
  linear_combination -2 * mchTravVtilde L W Z * hsq - 4 * hmul
/-- **Elliptic solution of the negative mKdV travelling-wave ODE**: for $Z, W, Z \pm W \notin
\Lambda_L$ with $\wp'_L(W) \neq 0$, $\tilde{v}(Z)$ satisfies $\tilde{c}\tilde{v}''(Z) -
2\tilde{c}\tilde{v}(Z)^3 + \tilde{k}\tilde{v}(Z) - 1 = 0$. -/
theorem mchTravVtilde_solves_negMKdVODE (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) (hW' : ℘'[L] W ≠ 0) :
  mchTravNegMKdVODE (mchTravCtilde L W) (mchTravKtilde L W) (mchTravVtilde L W) Z := by
  rw [mchTravNegMKdVODE_def, (hasDerivAt_deriv_mchTravVtilde L hZ hW hadd hsub).deriv,
    mchTravKtilde_def, mchTravCtilde_def]; field_simp [hW']; ring
/-- First derivative of `mchTravProfileF`: $F'(Z) = -8\tilde{c}\tilde{v}'(Z)$. -/
theorem hasDerivAt_mchTravProfileF (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : HasDerivAt (mchTravProfileF L
  W) (-8 * mchTravCtilde L W * deriv (mchTravVtilde L W) Z) Z := by
  have hv := hasDerivAt_mchTravVtilde L hZ hW hadd hsub; rw [← hv.deriv] at hv
  refine ((hv.const_mul (8 * mchTravCtilde L W)).const_sub (mchTravVelocityC L W)).congr_deriv ?_
  ring
/-- Second derivative of `mchTravProfileF`: $F''(Z) = -8\tilde{c}\tilde{v}''(Z)$. -/
theorem deriv_deriv_mchTravProfileF (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : deriv (deriv (mchTravProfileF L
  W)) Z = -8 * mchTravCtilde L W * deriv (deriv (mchTravVtilde L W)) Z := by
  have hev : deriv (mchTravProfileF L W) =ᶠ[𝓝 Z] fun u ↦ -8 * mchTravCtilde L W * deriv
    (mchTravVtilde L W) u := by
    filter_upwards [eventually_notMem_lattice_add_sub L hZ hadd hsub] with u ⟨hu, huadd, husub⟩
    exact (hasDerivAt_mchTravProfileF L hu hW huadd husub).deriv
  have hd := ((hasDerivAt_deriv_mchTravVtilde L hZ hW hadd hsub).const_mul (-8 * mchTravCtilde L
    W)).congr_of_eventuallyEq hev
  rw [hd.deriv, (hasDerivAt_deriv_mchTravVtilde L hZ hW hadd hsub).deriv]
/-- The elliptic mCH profile $U(Z)$ satisfies $U(Z) = -\frac{8\tilde{c}}{F(Z) -
c}\left(\frac{1}{8}F''(Z) + 1\right)$. -/
theorem mchTravProfileU_eq_from_profileF (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) (hW' : ℘'[L] W ≠ 0) (hv :
  mchTravVtilde L W Z ≠ 0) : mchTravProfileU L W Z = -(8 * mchTravCtilde L W / (mchTravProfileF L W
  Z - mchTravVelocityC L W)) * (1 / 8 * deriv (deriv (mchTravProfileF L W)) Z + 1) := by
  have hct : mchTravCtilde L W ≠ 0 := by
    rw [mchTravCtilde_def]; exact div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hW')
  exact mchTrav_hodograph_UF_from_vtilde rfl rfl
    (mchTravVtilde_solves_negMKdVODE L hZ hW hadd hsub hW') hct hv
/-- Fundamental quadratic identity for the mCH elliptic profiles $U(Z)$ and $F(Z)$: with wave
velocity $c = \mathrm{mchTravVelocityC}(L, W) = 2\wp''_L(W) / \wp'_L(W)^2$, $U(Z)^2 =
\frac{1}{16}F'(Z)^2 + F(Z)$. -/
theorem mchTravProfileU_sq_eq (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
  (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) (hW' : ℘'[L] W ≠ 0) : mchTravProfileU L W Z
  ^ 2 = 1 / 16 * deriv (mchTravProfileF L W) Z ^ 2 + mchTravProfileF L W Z := by
  have hF' := (hasDerivAt_mchTravProfileF L hZ hW hadd hsub).deriv
  have hric := mchTravLameRiccati L hZ hW hadd hsub
  have hne := weierstrassP_sub_ne_zero L hZ hW hadd hsub
  have hmul : 2 * (℘[L] Z - ℘[L] W) * mchTravVtilde L W Z = -(℘'[L] Z - ℘'[L] W) := by
    rw [mchTravVtilde_def]; field_simp [hne]
  have hsqZ := L.derivWeierstrassP_sq Z hZ; have hsqW := L.derivWeierstrassP_sq W hW
  have hW'' := L.deriv_derivWeierstrassP hW
  have hkey : (℘[L] Z - ℘[L] W) * (deriv (mchTravVtilde L W) Z ^ 2 - (mchTravVtilde L W Z ^ 2 - 3 *
    ℘[L] W) ^ 2 + 4 * ℘'[L] W * mchTravVtilde L W Z + 2 * deriv ℘'[L] W) = 0 := by
    linear_combination
      (℘[L] Z - ℘[L] W) *
          (deriv (mchTravVtilde L W) Z + mchTravVtilde L W Z ^ 2 - 2 * ℘[L] Z - ℘[L] W) * hric -
        (2 * (℘[L] Z - ℘[L] W) * mchTravVtilde L W Z - ℘'[L] Z - ℘'[L] W) * hmul -
        (hsqZ - hsqW) + 2 * (℘[L] Z - ℘[L] W) * hW''
  have hdiff := (mul_eq_zero.mp hkey).resolve_left hne
  have hct_mul : 2 * mchTravCtilde L W * ℘'[L] W = -1 := by rw [mchTravCtilde_def]; field_simp [hW']
  have hvel : mchTravVelocityC L W = 8 * mchTravCtilde L W ^ 2 * deriv ℘'[L] W := by
    rw [mchTravVelocityC_def, mchTravCtilde_def]; field_simp [hW']; ring
  rw [hF', mchTravProfileU_def, mchTravProfileF_def, mchTravKtilde_def, hvel]
  linear_combination
    -4 * mchTravCtilde L W ^ 2 * hdiff + 8 * mchTravCtilde L W * mchTravVtilde L W Z * hct_mul
/-- **Elliptic solution of the second-order, second-degree ODE for $F(Z)$**: for $Z, W, Z \pm W
\notin \Lambda_L$ with $\wp'_L(W) \neq 0$ and $\tilde{v}(Z) \neq 0$, $F(Z) =
\mathrm{mchTravProfileF}(L, W, Z)$ solves `mchTravSecondDegreeODE`. -/
theorem mchTravProfileF_solves_secondDegreeODE (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW :
  W ∉ L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) (hW' : ℘'[L] W ≠ 0) (hv :
  mchTravVtilde L W Z ≠ 0) : mchTravSecondDegreeODE (mchTravVelocityC L W) (mchTravCtilde L W)
  (mchTravProfileF L W) Z := mchTravSecondDegreeODE_of_UF_and_UsqF (mchTravProfileU_eq_from_profileF
  L hZ hW hadd hsub hW' hv) (mchTravProfileU_sq_eq L hZ hW hadd hsub hW')
/-- Away from $\Lambda_L$ and $\Lambda_L - W$, `mchTravExpZ L W c₀ Z` is nonzero. -/
theorem mchTravExpZ_ne_zero (L : PeriodPair) (c₀ : ℂ) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hadd : Z + W ∉
  L.lattice) : mchTravExpZ L W c₀ Z ≠ 0 := mul_ne_zero (pow_ne_zero 2 (div_ne_zero
  (weierstrassSigma_ne_zero_of_notMem_lattice L hZ) (weierstrassSigma_ne_zero_of_notMem_lattice L
  hadd))) (Complex.exp_ne_zero _)
/-- Derivative of `mchTravExpZ`: for $Z, W, Z \pm W \notin \Lambda_L$,
$\frac{\mathrm{d}}{\mathrm{d}Z}\exp(z(Z)) = 2\tilde{v}(Z)\exp(z(Z))$. -/
theorem hasDerivAt_mchTravExpZ (L : PeriodPair) (c₀ : ℂ) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : HasDerivAt (mchTravExpZ L W c₀)
  (2 * mchTravVtilde L W Z * mchTravExpZ L W c₀ Z) Z := by
  have hσadd := weierstrassSigma_ne_zero_of_notMem_lattice L hadd
  have h1 := L.hasDerivAt_weierstrassSigma_of_notMem_lattice hZ
  have h2 := hasDerivAt_weierstrassSigma_add L hadd
  have hlin : HasDerivAt (fun u ↦ 2 * L.weierstrassZeta W * u + c₀) (2 * L.weierstrassZeta W) Z :=
    by
    simpa using ((hasDerivAt_id Z).const_mul (2 * L.weierstrassZeta W)).add_const c₀
  refine (((h1.div h2 hσadd).pow 2).mul hlin.cexp).congr_deriv ?_
  rw [mchTravVtilde_eq_zeta L hZ hW hadd hsub, mchTravExpZ_def]
  simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hσadd]; ring
/-- Logarithmic derivative of `mchTravExpZ`: $\frac{\mathrm{d}}{\mathrm{d}Z}\exp(z(Z)) / \exp(z(Z))
= 2\tilde{v}(Z)$. -/
theorem deriv_mchTravExpZ_div (L : PeriodPair) (c₀ : ℂ) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : deriv (mchTravExpZ L W c₀) Z /
  mchTravExpZ L W c₀ Z = 2 * mchTravVtilde L W Z := by
  have hne := mchTravExpZ_ne_zero L c₀ hZ hadd
  rw [(hasDerivAt_mchTravExpZ L c₀ hZ hW hadd hsub).deriv]; field_simp [hne]
/-- **Derivative of the parametric mCH travelling-wave coordinate $z(Z)$**: when $\sigma_L(Z),
\sigma_L(Z + W) \in \mathrm{slitPlane}$ and $W, Z - W \notin \Lambda_L$,
$\frac{\mathrm{d}z}{\mathrm{d}Z} = 2\tilde{v}(Z)$. -/
theorem hasDerivAt_mchTravCoordZ (L : PeriodPair) (c₀ : ℂ) {W Z : ℂ} (hσZ : L.weierstrassSigma Z ∈
  Complex.slitPlane) (hσadd : L.weierstrassSigma (Z + W) ∈ Complex.slitPlane) (hW : W ∉ L.lattice)
  (hsub : Z - W ∉ L.lattice) : HasDerivAt (mchTravCoordZ L W c₀) (2 * mchTravVtilde L W Z) Z := by
  have h3 : HasDerivAt (fun u ↦ 2 * L.weierstrassZeta W * u) (2 * L.weierstrassZeta W) Z := by
    simpa using (hasDerivAt_id Z).const_mul (2 * L.weierstrassZeta W)
  refine (((((hasDerivAt_log_weierstrassSigma L hσZ).const_mul 2).sub
    ((hasDerivAt_log_weierstrassSigma_add L hσadd).const_mul 2)).add h3).add_const c₀).congr_deriv
    ?_
  rw [mchTravVtilde_eq_zeta L (notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσZ) hW
    (notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσadd) hsub]; ring
/-- Pointwise derivative formula `deriv (mchTravCoordZ L W c₀) Z = 2 * mchTravVtilde L W Z`. -/
theorem deriv_mchTravCoordZ (L : PeriodPair) (c₀ : ℂ) {W Z : ℂ} (hσZ : L.weierstrassSigma Z ∈
  Complex.slitPlane) (hσadd : L.weierstrassSigma (Z + W) ∈ Complex.slitPlane) (hW : W ∉ L.lattice)
  (hsub : Z - W ∉ L.lattice) : deriv (mchTravCoordZ L W c₀) Z = 2 * mchTravVtilde L W Z :=
  (hasDerivAt_mchTravCoordZ L c₀ hσZ hσadd hW hsub).deriv
/-- Derivative of the mCH amplitude profile `mchTravProfileU`: $U'(Z) =
-4\tilde{c}\tilde{v}(Z)\tilde{v}'(Z) = \frac{1}{2}\tilde{v}(Z)F'(Z)$. -/
theorem hasDerivAt_mchTravProfileU (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice) (hW : W ∉
  L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : HasDerivAt (mchTravProfileU L
  W) (-4 * mchTravCtilde L W * mchTravVtilde L W Z * deriv (mchTravVtilde L W) Z) Z := by
  have hv := hasDerivAt_mchTravVtilde L hZ hW hadd hsub; rw [← hv.deriv] at hv
  refine (((hv.pow 2).const_mul (-2 * mchTravCtilde L W)).add_const
    (mchTravKtilde L W)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
/-- **Parametric mCH travelling-wave theorem (Theorem 2.2)**: for $U = \mathrm{mchTravProfileU}(L,
W)$ and $z(Z) = \mathrm{mchTravCoordZ}(L, W, c_0, Z)$, with parametric $z$-derivatives $U_z(Z) =
U'(Z) / z'(Z)$ and $U_{zz}(Z) = (U_z)'(Z) / z'(Z)$ and momentum $M(Z) = U(Z) - U_{zz}(Z)$, the
parametric solution satisfies: 1. $U_z(Z) = \frac{1}{4}F'(Z)$, 2. $U(Z)^2 - U_z(Z)^2 = F(Z)$, 3.
$M(Z) = 1 / \tilde{v}(Z)$, and 4. the mCH travelling-wave equation $(U(Z)^2 - U_z(Z)^2 - c) M(Z) +
8\tilde{c} = 0$. -/
theorem mchTrav_parametric_solution (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice)
    (hW : W ∉ L.lattice) (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice)
    (hW' : ℘'[L] W ≠ 0) (hv : mchTravVtilde L W Z ≠ 0) :
    let Uz : ℂ → ℂ := fun u ↦ deriv (mchTravProfileU L W) u / (2 * mchTravVtilde L W u)
    let Uzz : ℂ := deriv Uz Z / (2 * mchTravVtilde L W Z)
    let M : ℂ := mchTravProfileU L W Z - Uzz
    Uz Z = 1 / 4 * deriv (mchTravProfileF L W) Z ∧
      mchTravProfileU L W Z ^ 2 - Uz Z ^ 2 = mchTravProfileF L W Z ∧
      M = 1 / mchTravVtilde L W Z ∧
      (mchTravProfileU L W Z ^ 2 - Uz Z ^ 2 - mchTravVelocityC L W) * M +
        8 * mchTravCtilde L W = 0 := by
  intro Uz Uzz M
  have hUz_eq : Uz =ᶠ[𝓝 Z] fun u ↦ -2 * mchTravCtilde L W * deriv (mchTravVtilde L W) u := by
    have hv_cont : ContinuousAt (mchTravVtilde L W) Z :=
      (hasDerivAt_mchTravVtilde L hZ hW hadd hsub).continuousAt
    filter_upwards [eventually_notMem_lattice_add_sub L hZ hadd hsub, hv_cont.eventually_ne hv] with
      u ⟨hu, huadd, husub⟩ hvu
    dsimp only [Uz]; rw [(hasDerivAt_mchTravProfileU L hu hW huadd husub).deriv]
    field_simp [hvu]; ring
  have hUzZ : Uz Z = 1 / 4 * deriv (mchTravProfileF L W) Z := by
    rw [hUz_eq.self_of_nhds, (hasDerivAt_mchTravProfileF L hZ hW hadd hsub).deriv]; ring
  have hF_eq : mchTravProfileU L W Z ^ 2 - Uz Z ^ 2 = mchTravProfileF L W Z := by
    rw [hUzZ]; linear_combination mchTravProfileU_sq_eq L hZ hW hadd hsub hW'
  have hdUz : deriv Uz Z = -2 * mchTravCtilde L W * deriv (deriv (mchTravVtilde L W)) Z := by
    have hd := ((hasDerivAt_deriv_mchTravVtilde L hZ hW hadd hsub).const_mul
      (-2 * mchTravCtilde L W)).congr_of_eventuallyEq hUz_eq
    rw [hd.deriv, (hasDerivAt_deriv_mchTravVtilde L hZ hW hadd hsub).deriv]
  have hM_eq : M = 1 / mchTravVtilde L W Z := by
    dsimp only [M, Uzz]; rw [hdUz]
    have hode : mchTravCtilde L W * deriv (deriv (mchTravVtilde L W)) Z -
        2 * mchTravCtilde L W * mchTravVtilde L W Z ^ 3 +
        mchTravKtilde L W * mchTravVtilde L W Z - 1 = 0 :=
      mchTravVtilde_solves_negMKdVODE L hZ hW hadd hsub hW'
    rw [mchTravProfileU_def]; field_simp [hv]; linear_combination hode
  refine ⟨hUzZ, hF_eq, hM_eq, ?_⟩
  rw [hF_eq, hM_eq, mchTravProfileF_def]; field_simp [hv]; ring
/-- **Parametric mCH travelling-wave theorem wired directly to `mchTravCoordZ` (Theorem 2.2)**:
under the slit-plane hypothesis $\sigma_L(Z), \sigma_L(Z + W) \in \mathrm{slitPlane}$ together with
$W, Z - W \notin \Lambda_L$, $\wp'_L(W) \neq 0$, and $\tilde{v}(Z) \neq 0$, defining
$U_z(u) = U'(u) / z'(u)$ and $U_{zz} = (U_z)'(Z) / z'(Z)$ via `deriv (mchTravCoordZ L W c₀)`
recovers all four Theorem 2.2 relations. -/
theorem mchTrav_parametric_solution_coordZ (L : PeriodPair) (c₀ : ℂ) {W Z : ℂ}
    (hσZ : L.weierstrassSigma Z ∈ Complex.slitPlane)
    (hσadd : L.weierstrassSigma (Z + W) ∈ Complex.slitPlane) (hW : W ∉ L.lattice)
    (hsub : Z - W ∉ L.lattice) (hW' : ℘'[L] W ≠ 0) (hv : mchTravVtilde L W Z ≠ 0) :
    let Uz : ℂ → ℂ := fun u ↦ deriv (mchTravProfileU L W) u / deriv (mchTravCoordZ L W c₀) u
    let Uzz : ℂ := deriv Uz Z / deriv (mchTravCoordZ L W c₀) Z
    let M : ℂ := mchTravProfileU L W Z - Uzz
    Uz Z = 1 / 4 * deriv (mchTravProfileF L W) Z ∧
      mchTravProfileU L W Z ^ 2 - Uz Z ^ 2 = mchTravProfileF L W Z ∧
      M = 1 / mchTravVtilde L W Z ∧
      (mchTravProfileU L W Z ^ 2 - Uz Z ^ 2 - mchTravVelocityC L W) * M +
        8 * mchTravCtilde L W = 0 := by
  intro Uz Uzz M
  have hZ := notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσZ
  have hadd := notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσadd
  let Uz0 : ℂ → ℂ := fun u ↦ deriv (mchTravProfileU L W) u / (2 * mchTravVtilde L W u)
  have hσZ_ev : ∀ᶠ u in 𝓝 Z, L.weierstrassSigma u ∈ Complex.slitPlane :=
    (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hZ).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hσZ)
  have hσadd_ev : ∀ᶠ u in 𝓝 Z, L.weierstrassSigma (u + W) ∈ Complex.slitPlane :=
    (hasDerivAt_weierstrassSigma_add L hadd).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hσadd)
  have hUz_ev : Uz =ᶠ[𝓝 Z] Uz0 := by
    filter_upwards [hσZ_ev, hσadd_ev, eventually_notMem_lattice_add_sub L hZ hadd hsub] with
      u huσZ huσadd hu
    dsimp only [Uz, Uz0]
    rw [deriv_mchTravCoordZ L c₀ huσZ huσadd hW hu.2.2]
  have hz' : deriv (mchTravCoordZ L W c₀) Z = 2 * mchTravVtilde L W Z :=
    deriv_mchTravCoordZ L c₀ hσZ hσadd hW hsub
  have hUzZ : Uz Z = Uz0 Z := hUz_ev.eq_of_nhds
  have hdUz : deriv Uz Z = deriv Uz0 Z := hUz_ev.deriv_eq
  have hM : M = mchTravProfileU L W Z - deriv Uz0 Z / (2 * mchTravVtilde L W Z) := by
    dsimp only [M, Uzz]; rw [hdUz, hz']
  rw [hUzZ, hM]
  exact mchTrav_parametric_solution L hZ hW hadd hsub hW' hv
/-! ### Example 2.3: Periodicity, Diagonal Period, and Invariants of mCH Travelling Waves -/
/-- The elliptic negative mKdV profile $\tilde{v}(Z)$ is periodic with respect to every period in
$\Lambda_L$. -/
theorem mchTravVtilde_add_coe (L : PeriodPair) (W Z : ℂ) (l : L.lattice) : mchTravVtilde L W (Z + l)
  = mchTravVtilde L W Z := by simp [mchTravVtilde_def]
/-- The elliptic mCH profile $F(Z)$ is periodic with respect to every period in $\Lambda_L$. -/
theorem mchTravProfileF_add_coe (L : PeriodPair) (W Z : ℂ) (l : L.lattice) : mchTravProfileF L W (Z
  + l) = mchTravProfileF L W Z := by simp [mchTravProfileF_def]
/-- The elliptic mCH amplitude profile $U(Z)$ is periodic with respect to every period in
$\Lambda_L$. -/
theorem mchTravProfileU_add_coe (L : PeriodPair) (W Z : ℂ) (l : L.lattice) : mchTravProfileU L W (Z
  + l) = mchTravProfileU L W Z := by simp [mchTravProfileU_def]
private lemma mchTravExpZ_add_of_sigma (L : PeriodPair) (W c₀ Z ω η : ℂ) (hσ : ∀ u : ℂ,
    L.weierstrassSigma (u + ω) = -Complex.exp (η * (u + ω / 2)) * L.weierstrassSigma u) :
    mchTravExpZ L W c₀ (Z + ω) =
      Complex.exp (2 * (ω * L.weierstrassZeta W - W * η)) * mchTravExpZ L W c₀ Z := by
  rw [mchTravExpZ_def, mchTravExpZ_def, hσ Z, show Z + ω + W = (Z + W) + ω by ring, hσ (Z + W)]
  have hquot : ((-Complex.exp (η * (Z + ω / 2)) * L.weierstrassSigma Z) / (-Complex.exp (η * (Z + W
    + ω / 2)) * L.weierstrassSigma (Z + W))) ^ 2 = (Complex.exp (η * (Z + ω / 2)) / Complex.exp (η *
    (Z + W + ω / 2))) ^ 2 * (L.weierstrassSigma Z / L.weierstrassSigma (Z + W)) ^ 2 := by
    rw [neg_mul, neg_mul, neg_div_neg_eq, mul_div_mul_comm, mul_pow]
  rw [hquot]
  have hexp : (Complex.exp (η * (Z + ω / 2)) / Complex.exp (η * (Z + W + ω / 2))) ^ 2 * Complex.exp
    (2 * L.weierstrassZeta W * (Z + ω) + c₀) = Complex.exp (2 * (ω * L.weierstrassZeta W - W * η)) *
    Complex.exp (2 * L.weierstrassZeta W * Z + c₀) := by
    rw [← Complex.exp_sub, sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  linear_combination (L.weierstrassSigma Z / L.weierstrassSigma (Z + W)) ^ 2 * hexp
/-- Quasi-periodicity of `mchTravExpZ` under translation by the first period $L.\omega_1$: $\exp(z(Z
+ L.\omega_1)) = \exp\big(2(L.\omega_1 \zeta_L(W) - W \eta_L(L.\omega_1))\big)\exp(z(Z))$. -/
theorem mchTravExpZ_add_period₁ (L : PeriodPair) (W c₀ Z : ℂ) : mchTravExpZ L W c₀ (Z + L.ω₁) =
  Complex.exp (2 * (L.ω₁ * L.weierstrassZeta W - W * L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩)) *
  mchTravExpZ L W c₀ Z :=
  mchTravExpZ_add_of_sigma L W c₀ Z L.ω₁ _ L.weierstrassSigma_add_period₁
/-- Equivalence between the period-shift exponent in period notation $L.\omega_1$ and half-period
notation $\omega_1 = L.\mathrm{halfPeriod}_1 = L.\omega_1 / 2$: $2\big(L.\omega_1 \zeta_L(W) - W
\eta_L(L.\omega_1)\big) = 4\big(\omega_1 \zeta_L(W) - W \zeta_L(\omega_1)\big)$. -/
theorem mchTravCoordZ_period_shift (L : PeriodPair) (W : ℂ) : 2 * (L.ω₁ * L.weierstrassZeta W - W *
  L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩) = 4 * (L.halfPeriod₁ * L.weierstrassZeta W - W *
  L.weierstrassZeta L.halfPeriod₁) := by
  rw [L.quasiPeriod_eq_two_mul_weierstrassZeta ⟨L.ω₁, L.ω₁_mem_lattice⟩, L.halfPeriod₁_def]
  dsimp only; ring
/-- The third half-period $\omega_3 = L.\mathrm{halfPeriod}_3$ equals $L.\mathrm{halfPeriod}_1 +
L.\mathrm{halfPeriod}_2$, and the diagonal period $L.\omega_1 + L.\omega_2$ equals
$2(L.\mathrm{halfPeriod}_1 + L.\mathrm{halfPeriod}_2)$. -/
theorem diag_period_eq_two_mul_halfPeriods (L : PeriodPair) : L.halfPeriod₃ = L.halfPeriod₁ +
  L.halfPeriod₂ ∧ L.ω₁ + L.ω₂ = 2 * (L.halfPeriod₁ + L.halfPeriod₂) := by
  rw [L.halfPeriod₃_def, L.halfPeriod₁_def, L.halfPeriod₂_def]; constructor <;> ring
/-- Convenience alias `L.halfPeriod₃ = L.halfPeriod₁ + L.halfPeriod₂` for Example 2.3's shift
$\omega_3 = \omega_1 + \omega_2$. -/
theorem halfPeriod₃_eq_add (L : PeriodPair) : L.halfPeriod₃ = L.halfPeriod₁ + L.halfPeriod₂ :=
  (diag_period_eq_two_mul_halfPeriods L).1
/-- Periodicity of `mchTravVtilde` under the diagonal lattice period $L.\omega_1 + L.\omega_2$. -/
theorem mchTravVtilde_add_diag_period (L : PeriodPair) (W Z : ℂ) : mchTravVtilde L W (Z + (L.ω₁ +
  L.ω₂)) = mchTravVtilde L W Z := mchTravVtilde_add_coe L W Z ⟨L.ω₁ + L.ω₂, L.lattice.add_mem
  L.ω₁_mem_lattice L.ω₂_mem_lattice⟩
/-- Periodicity of `mchTravProfileF` under the diagonal lattice period $L.\omega_1 + L.\omega_2$. -/
theorem mchTravProfileF_add_diag_period (L : PeriodPair) (W Z : ℂ) : mchTravProfileF L W (Z + (L.ω₁
  + L.ω₂)) = mchTravProfileF L W Z := mchTravProfileF_add_coe L W Z ⟨L.ω₁ + L.ω₂, L.lattice.add_mem
  L.ω₁_mem_lattice L.ω₂_mem_lattice⟩
/-- Periodicity of `mchTravProfileU` under the diagonal lattice period $L.\omega_1 + L.\omega_2$. -/
theorem mchTravProfileU_add_diag_period (L : PeriodPair) (W Z : ℂ) : mchTravProfileU L W (Z + (L.ω₁
  + L.ω₂)) = mchTravProfileU L W Z := mchTravProfileU_add_coe L W Z ⟨L.ω₁ + L.ω₂, L.lattice.add_mem
  L.ω₁_mem_lattice L.ω₂_mem_lattice⟩
/-- Quasi-periodicity of `mchTravExpZ` under translation by the diagonal lattice period $L.\omega_1
+ L.\omega_2$: $\exp\big(z(Z + (L.\omega_1 + L.\omega_2))\big) = \exp\Big(2\big((L.\omega_1 +
L.\omega_2)\zeta_L(W) - W(\eta_L(L.\omega_1) + \eta_L(L.\omega_2))\big)\Big)\exp(z(Z))$. -/
theorem mchTravExpZ_add_diag_period (L : PeriodPair) (W c₀ Z : ℂ) : mchTravExpZ L W c₀ (Z + (L.ω₁ +
  L.ω₂)) = Complex.exp (2 * ((L.ω₁ + L.ω₂) * L.weierstrassZeta W - W * (L.quasiPeriod ⟨L.ω₁,
  L.ω₁_mem_lattice⟩ + L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩))) * mchTravExpZ L W c₀ Z :=
  mchTravExpZ_add_of_sigma L W c₀ Z (L.ω₁ + L.ω₂) _ (weierstrassSigma_add_diag_period L)
/-- Diagonal period-shift exponent in terms of $\omega_3 = L.\mathrm{halfPeriod}_3$:
$2\big((L.\omega_1 + L.\omega_2)\zeta_L(W) - W(\eta_L(L.\omega_1) + \eta_L(L.\omega_2))\big) =
4\big(\omega_3 \zeta_L(W) - W \zeta_L(\omega_3)\big)$. -/
theorem mchTravCoordZ_diag_period_shift (L : PeriodPair) (W : ℂ) : 2 * ((L.ω₁ + L.ω₂) *
  L.weierstrassZeta W - W * (L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ + L.quasiPeriod ⟨L.ω₂,
  L.ω₂_mem_lattice⟩)) = 4 * (L.halfPeriod₃ * L.weierstrassZeta W - W * L.weierstrassZeta
  L.halfPeriod₃) := by
  have hadd : L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ + L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ =
    L.quasiPeriod ⟨L.ω₁ + L.ω₂, L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice⟩ :=
    (L.quasiPeriod.map_add ⟨L.ω₁, L.ω₁_mem_lattice⟩ ⟨L.ω₂, L.ω₂_mem_lattice⟩).symm
  rw [hadd, L.quasiPeriod_eq_two_mul_weierstrassZeta, L.halfPeriod₃_def]; dsimp only; ring
end Papers.arxiv_2205_14767
end
