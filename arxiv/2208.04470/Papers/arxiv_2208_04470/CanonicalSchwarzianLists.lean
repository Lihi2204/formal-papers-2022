module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Conte, Liangwen Liao, Chengfa Wu,
   "Equivalence of two canonical lists of elliptic functions", arXiv:2208.04470,
   https://arxiv.org/abs/2208.04470. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04470.BriotBouquetElliptic
import PaperLib.Analysis.Nevanlinna.Schwarzian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Second Canonical List of Autonomous Schwarzian Equations

This module formalizes the second canonical list of six autonomous Schwarzian differential
equations (, Equation (8), `main.tex:295-326`), together with the formal
repairs and counterexamples for the two transcriptional omissions in compiled equations (8)$_3$
and (8)$_5$ (documented in `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2208_04470.schwarzian_weierstrassP_sub_eq`,
  `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_weierstrassP_sub`: Equation (8)$_1$ for
  $u(z) = \wp(z - z_0; g_2, g_3)$ (`main.tex:299`).
* `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_derivWeierstrassP_sub`: Equation (8)$_2$ for
  $u(z) = \wp'(z - z_0; 0, g_3)$ (`main.tex:303`).
* `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_weierstrassP_sq_sub`,
  `Papers.arxiv_2208_04470.not_satisfiesSchwarzianODEAt_weierstrassP_sq_compiled`,
  `Papers.arxiv_2208_04470.exists_periodPair_weierstrassP_sq_counterexample`: repaired Equation
  (8)$_3$ for $u(z) = \wp^2(z - z_0; g_2, 0)$ (`main.tex:307`), general counterexample to the
  literal compiled formula for every lattice with $g_3 = 0$, and concrete non-vacuity witness on
  `UpperHalfPlane.I.periodPair`.
* `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_weierstrassP_cube_sub`: Equation (8)$_4$ for
  $u(z) = \wp^3(z - z_0; 0, g_3)$ (`main.tex:311`).
* `Papers.arxiv_2208_04470.divSinh`,
  `Papers.arxiv_2208_04470.satisfiesBinomialODEAt_divSinh`,
  `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_divSinh`,
  `Papers.arxiv_2208_04470.not_satisfiesSchwarzianODEAt_divSinh_compiled`: Briot–Bouquet binomial
  equation, repaired Equation (8)$_5$ for $u(z) = a / \sinh(a z)$ (`main.tex:315`), and
  counterexample to the literal compiled formula for every $a \ne 0$.
* `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_homography_exp`,
  `Papers.arxiv_2208_04470.cothHalf`,
  `Papers.arxiv_2208_04470.cothHalf_eq_homography_exp`,
  `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_cothHalf`: Equation (8)$_6$ for general
  three-parameter homographic transforms of $e^{a z}$ and $\coth(a z / 2)$
  (`main.tex:225, 267-270, 323`).
-/

public section

namespace Papers.arxiv_2208_04470

open Filter Topology
open scoped PeriodPair

/-! ### Translation and homographic invariance helpers for the Schwarzian derivative -/

/-- Translation invariance of `TauCeti.schwarzian` in the independent variable. -/
theorem schwarzian_comp_sub (f : ℂ → ℂ) (z₀ z : ℂ) :
    TauCeti.schwarzian (fun w ↦ f (w - z₀)) z = TauCeti.schwarzian f (z - z₀) := by
  have hd : deriv (fun w ↦ f (w - z₀)) z = deriv f (z - z₀) := by
    rw [← iteratedDeriv_one, iteratedDeriv_comp_sub_const, iteratedDeriv_one]
  rw [TauCeti.schwarzian_eq_div_sub_sq, TauCeti.schwarzian_eq_div_sub_sq,
    iteratedDeriv_comp_sub_const, iteratedDeriv_comp_sub_const, hd]

/-- Homographic (Möbius) invariance of `TauCeti.schwarzian` under `homography a b c d`. -/
theorem schwarzian_homography_comp {a b c d : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hdet : a * d - b * c ≠ 0) (hf : AnalyticAt ℂ f z) (hden : c * f z + d ≠ 0) :
    TauCeti.schwarzian (fun w ↦ homography a b c d (f w)) z = TauCeti.schwarzian f z := by
  simp only [homography_apply]
  exact TauCeti.schwarzian_moebius hdet hf hden

/-! ### Equation (8)$_1$: $u(z) = \wp(z - z_0; g_2, g_3)$ (`main.tex:299`) -/

/-- Explicit evaluation of `TauCeti.schwarzian` for $u(w) = \wp(w - z_0; g_2, g_3)$, matching the
first row of  (`main.tex:299`). -/
theorem schwarzian_weierstrassP_sub_eq (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hdz : ℘'[L] (z - z₀) ≠ 0) :
    TauCeti.schwarzian (fun w ↦ ℘[L] (w - z₀)) z =
      -(3 / 8) * ((4 * ℘[L] (z - z₀) ^ 2 + L.g₂) ^ 2 + 32 * L.g₃ * ℘[L] (z - z₀)) /
        (4 * ℘[L] (z - z₀) ^ 3 - L.g₂ * ℘[L] (z - z₀) - L.g₃) := by
  rw [schwarzian_comp_sub, L.schwarzian_weierstrassP hz hdz]
  congr 1
  ring

/-- **Equation (8)$_1$ of  (`main.tex:299`)**: $u(w) = \wp(w - z_0; g_2, g_3)$
satisfies $\{u; z\} = -\frac{3}{8} \frac{(4 u^2 + g_2)^2 + 32 g_3 u}{4 u^3 - g_2 u - g_3}$. -/
theorem satisfiesSchwarzianODEAt_weierstrassP_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hdz : ℘'[L] (z - z₀) ≠ 0) :
    SatisfiesSchwarzianODEAt 1 (secondCanonicalRHS1 L.g₂ L.g₃)
      (fun w ↦ ℘[L] (w - z₀)) z := by
  rw [satisfiesSchwarzianODEAt_iff, pow_one, secondCanonicalRHS1_apply]
  exact schwarzian_weierstrassP_sub_eq L z₀ hz hdz

/-! ### Equation (8)$_2$: $u(z) = \wp'(z - z_0; 0, g_3)$ (`main.tex:303`) -/

private lemma deriv_briotBouquetBinomialRHS2 (g₃ : ℂ) :
    deriv (briotBouquetBinomialRHS2 g₃) = fun v ↦ 54 * v * (v ^ 2 + g₃) := by
  ext v
  have hfun : briotBouquetBinomialRHS2 g₃ = fun x : ℂ ↦ (27 / 2 : ℂ) * (x ^ 2 + g₃) ^ 2 := by
    ext x
    exact briotBouquetBinomialRHS2_apply g₃ x
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℂ ↦ x ^ 2 + g₃) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).add_const g₃
  have h2 := ((h1.pow 2).const_mul (27 / 2 : ℂ)).deriv
  simp only [Nat.cast_ofNat] at h2
  linear_combination h2

private lemma deriv_deriv_briotBouquetBinomialRHS2 (g₃ v : ℂ) :
    deriv (deriv (briotBouquetBinomialRHS2 g₃)) v = 54 * (3 * v ^ 2 + g₃) := by
  rw [deriv_briotBouquetBinomialRHS2]
  have h1 : HasDerivAt (fun x : ℂ ↦ 54 * x) 54 v := by
    simpa using (hasDerivAt_id v).const_mul (54 : ℂ)
  have h2 : HasDerivAt (fun x : ℂ ↦ x ^ 2 + g₃) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).add_const g₃
  have h3 := (h1.mul h2).deriv
  linear_combination h3

/-- **Equation (8)$_2$ of  (`main.tex:303`)**: for any lattice $L$ with
$g_2 = 0$, $u(w) = \wp'(w - z_0; 0, g_3)$ satisfies
$\{u; z\}^3 = -16 \frac{(u^2 - 3 g_3)^3}{(u^2 + g_3)^2}$ at every non-lattice point where
$\wp(z - z_0) \ne 0$. -/
theorem satisfiesSchwarzianODEAt_derivWeierstrassP_sub (L : PeriodPair) (hg₂ : L.g₂ = 0)
    (z₀ : ℂ) {z : ℂ} (hz : z - z₀ ∉ L.lattice) (hp : ℘[L] (z - z₀) ≠ 0) :
    SatisfiesSchwarzianODEAt 3 (secondCanonicalRHS2 L.g₃)
      (fun w ↦ ℘'[L] (w - z₀)) z := by
  rw [satisfiesSchwarzianODEAt_iff]
  set u : ℂ → ℂ := fun w ↦ ℘'[L] (w - z₀)
  have hu_an : AnalyticAt ℂ u z := analyticAt_derivWeierstrassP_sub L z₀ hz
  have hdu : deriv u z ≠ 0 := by
    rw [deriv_derivWeierstrassP_sub L z₀ hz, hg₂, zero_div, sub_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hp)
  have hR_an : AnalyticAt ℂ (briotBouquetBinomialRHS2 L.g₃) (u z) := by
    have hfun : briotBouquetBinomialRHS2 L.g₃ =
        fun v : ℂ ↦ (27 / 2 : ℂ) * (v ^ 2 + L.g₃) ^ 2 := by
      ext v
      exact briotBouquetBinomialRHS2_apply L.g₃ v
    rw [hfun]
    fun_prop
  have hode : SatisfiesBinomialODEOnNhd 3 (briotBouquetBinomialRHS2 L.g₃) u z :=
    satisfiesBinomialODEOnNhd_derivWeierstrassP_sub L z₀ hg₂ hz
  have hsum_ne : u z ^ 2 + L.g₃ ≠ 0 := by
    have hsq := L.derivWeierstrassP_sq (z - z₀) hz
    change ℘'[L] (z - z₀) ^ 2 + L.g₃ ≠ 0
    rw [hsq, hg₂]
    have hval : 4 * ℘[L] (z - z₀) ^ 3 - 0 * ℘[L] (z - z₀) - L.g₃ + L.g₃ =
        4 * ℘[L] (z - z₀) ^ 3 := by ring
    rw [hval]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)
  rw [schwarzian_pow_of_binomial_ode (by decide) hu_an hdu hR_an hode,
    deriv_deriv_briotBouquetBinomialRHS2, deriv_briotBouquetBinomialRHS2]
  dsimp only [u] at hsum_ne ⊢
  simp only [briotBouquetBinomialRHS2_apply, secondCanonicalRHS2_apply, Nat.cast_ofNat]
  field_simp [hsum_ne]
  ring

/-! ### Equation (8)$_3$: $u(z) = \wp^2(z - z_0; g_2, 0)$ and counterexample (`main.tex:307`) -/

private lemma deriv_briotBouquetBinomialRHS3 (g₂ : ℂ) :
    deriv (briotBouquetBinomialRHS3 g₂) =
      fun v ↦ 16 * v ^ 2 * (4 * v - g₂) * (20 * v - 3 * g₂) := by
  ext v
  have hfun : briotBouquetBinomialRHS3 g₂ =
      fun x : ℂ ↦ 256 * x ^ 5 - 128 * g₂ * x ^ 4 + 16 * g₂ ^ 2 * x ^ 3 := by
    ext x
    rw [briotBouquetBinomialRHS3_apply]
    ring
  rw [hfun]
  have h1 := (hasDerivAt_pow 5 v).const_mul (256 : ℂ)
  have h2 := (hasDerivAt_pow 4 v).const_mul (128 * g₂)
  have h3 := (hasDerivAt_pow 3 v).const_mul (16 * g₂ ^ 2)
  have h4 := ((h1.sub h2).add h3).deriv
  simp only [Nat.cast_ofNat] at h4
  linear_combination h4

private lemma deriv_deriv_briotBouquetBinomialRHS3 (g₂ v : ℂ) :
    deriv (deriv (briotBouquetBinomialRHS3 g₂)) v =
      32 * v * (160 * v ^ 2 - 48 * g₂ * v + 3 * g₂ ^ 2) := by
  rw [deriv_briotBouquetBinomialRHS3]
  have hpoly : (fun x : ℂ ↦ 16 * x ^ 2 * (4 * x - g₂) * (20 * x - 3 * g₂)) =
      fun x : ℂ ↦ 1280 * x ^ 4 - 512 * g₂ * x ^ 3 + 48 * g₂ ^ 2 * x ^ 2 := by
    ext x
    ring
  rw [hpoly]
  have h1 := (hasDerivAt_pow 4 v).const_mul (1280 : ℂ)
  have h2 := (hasDerivAt_pow 3 v).const_mul (512 * g₂)
  have h3 := (hasDerivAt_pow 2 v).const_mul (48 * g₂ ^ 2)
  have h4 := ((h1.sub h2).add h3).deriv
  simp only [Nat.cast_ofNat] at h4
  linear_combination h4

/-- **Repaired Equation (8)$_3$ of  (`main.tex:307`)**: for any lattice $L$
with $g_3 = 0$, $u(w) = \wp(w - z_0; g_2, 0)^2$ satisfies
$\{u; z\}^2 = \frac{9 (80 u^2 - 24 g_2 u + 5 g_2^2)^2}{64 u (4 u - g_2)^2}$. -/
theorem satisfiesSchwarzianODEAt_weierstrassP_sq_sub (L : PeriodPair) (hg₃ : L.g₃ = 0)
    (z₀ : ℂ) {z : ℂ} (hz : z - z₀ ∉ L.lattice)
    (hp : ℘[L] (z - z₀) ≠ 0) (hdp : ℘'[L] (z - z₀) ≠ 0) :
    SatisfiesSchwarzianODEAt 2 (secondCanonicalRHS3 L.g₂)
      (fun w ↦ ℘[L] (w - z₀) ^ 2) z := by
  rw [satisfiesSchwarzianODEAt_iff]
  set u : ℂ → ℂ := fun w ↦ ℘[L] (w - z₀) ^ 2
  have hu_an : AnalyticAt ℂ u z := analyticAt_weierstrassP_sq_sub L z₀ hz
  have hdu : deriv u z ≠ 0 := by
    rw [deriv_weierstrassP_sq_sub L z₀ hz]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hp) hdp
  have hR_an : AnalyticAt ℂ (briotBouquetBinomialRHS3 L.g₂) (u z) := by
    have hfun : briotBouquetBinomialRHS3 L.g₂ =
        fun v : ℂ ↦ 16 * v ^ 3 * (4 * v - L.g₂) ^ 2 := by
      ext v
      exact briotBouquetBinomialRHS3_apply L.g₂ v
    rw [hfun]
    fun_prop
  have hode : SatisfiesBinomialODEOnNhd (2 * 2) (briotBouquetBinomialRHS3 L.g₂) u z :=
    satisfiesBinomialODEOnNhd_weierstrassP_sq_sub L z₀ hg₃ hz
  have hu_ne : u z ≠ 0 := pow_ne_zero 2 hp
  have h4u_ne : 4 * u z - L.g₂ ≠ 0 := by
    intro h0
    have hsq := L.derivWeierstrassP_sq (z - z₀) hz
    have hzero : ℘'[L] (z - z₀) ^ 2 = 0 := by
      rw [hsq, hg₃]
      linear_combination ℘[L] (z - z₀) * h0
    exact pow_ne_zero 2 hdp hzero
  rw [schwarzian_pow_of_binomial_ode_even (by decide) hu_an hdu hR_an hode,
    deriv_deriv_briotBouquetBinomialRHS3, deriv_briotBouquetBinomialRHS3]
  dsimp only [u] at hu_ne h4u_ne ⊢
  simp only [briotBouquetBinomialRHS3_apply, secondCanonicalRHS3_apply, Nat.cast_ofNat]
  field_simp [hu_ne, h4u_ne]
  ring

/-- **Counterexample to the literal compiled Equation (8)$_3$ (`main.tex:307`,
`README.md#formalization-notes` §1)**:
for every period lattice $L$ with $g_3 = 0$ and every shift $z_0 \in \mathbb{C}$, there exists a
regular, non-critical point $z \in \mathbb{C}$ (with $z - z_0 \notin \Lambda$,
$\wp(z - z_0) \ne 0$, $\wp'(z - z_0) \ne 0$, $4 \wp(z - z_0)^2 - g_2 \ne 0$, and
$(u)'(z) \ne 0$ for $u(w) = \wp(w - z_0)^2$) at which the literal unsquared right-hand side
`secondCanonicalRHS3Compiled` fails. -/
theorem not_satisfiesSchwarzianODEAt_weierstrassP_sq_compiled (L : PeriodPair) (hg₃ : L.g₃ = 0)
    (z₀ : ℂ) :
    ∃ z : ℂ, z - z₀ ∉ L.lattice ∧
      ℘[L] (z - z₀) ≠ 0 ∧
      ℘'[L] (z - z₀) ≠ 0 ∧
      4 * ℘[L] (z - z₀) ^ 2 - L.g₂ ≠ 0 ∧
      deriv (fun w ↦ ℘[L] (w - z₀) ^ 2) z ≠ 0 ∧
      ¬ SatisfiesSchwarzianODEAt 2 (secondCanonicalRHS3Compiled L.g₂)
        (fun w ↦ ℘[L] (w - z₀) ^ 2) z := by
  have hΔ := L.weierstrassCurve_Δ_ne_zero
  rw [L.weierstrassCurve_Δ, hg₃] at hΔ
  have hg₂ : L.g₂ ≠ 0 := by
    intro h0
    apply hΔ
    rw [h0]
    ring
  have hu₀_ex : ∃ u₀ : ℂ, u₀ ≠ 0 ∧ 4 * u₀ - L.g₂ ≠ 0 ∧
      80 * u₀ ^ 2 - 24 * L.g₂ * u₀ + 5 * L.g₂ ^ 2 ≠ 0 ∧
      80 * u₀ ^ 2 - 24 * L.g₂ * u₀ + 5 * L.g₂ ^ 2 ≠ 1 := by
    by_cases h61 : 61 * L.g₂ ^ 2 = 1
    · refine ⟨2 * L.g₂, mul_ne_zero two_ne_zero hg₂, ?_, ?_, ?_⟩
      · have : 4 * (2 * L.g₂) - L.g₂ = 7 * L.g₂ := by ring
        rw [this]
        exact mul_ne_zero (by norm_num) hg₂
      · intro h0
        have : (277 : ℂ) = 0 := by
          linear_combination 61 * h0 - 277 * h61
        norm_num at this
      · intro h1
        have : (216 : ℂ) = 0 := by
          linear_combination 61 * h1 - 277 * h61
        norm_num at this
    · refine ⟨L.g₂, hg₂, ?_, ?_, ?_⟩
      · have : 4 * L.g₂ - L.g₂ = 3 * L.g₂ := by ring
        rw [this]
        exact mul_ne_zero (by norm_num) hg₂
      · have : 80 * L.g₂ ^ 2 - 24 * L.g₂ * L.g₂ + 5 * L.g₂ ^ 2 = 61 * L.g₂ ^ 2 := by ring
        rw [this]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hg₂)
      · have : 80 * L.g₂ ^ 2 - 24 * L.g₂ * L.g₂ + 5 * L.g₂ ^ 2 = 61 * L.g₂ ^ 2 := by ring
        rw [this]
        exact h61
  obtain ⟨u₀, hu₀_ne, h4u₀_ne, hQ0, hQ1⟩ := hu₀_ex
  set x : ℂ := u₀ ^ (1 / 2 : ℂ)
  have hx_sq : x ^ 2 = u₀ := by
    change (u₀ ^ (1 / 2 : ℂ)) ^ 2 = u₀
    rw [sq, ← Complex.cpow_add _ _ hu₀_ne]
    norm_num
  obtain ⟨w, hw_notMem, hpw⟩ := L.exists_weierstrassP_eq x
  refine ⟨w + z₀, ?_⟩
  have hsub : w + z₀ - z₀ = w := add_sub_cancel_right w z₀
  have hpw2 : ℘[L] (w + z₀ - z₀) ^ 2 = u₀ := by rw [hsub, hpw, hx_sq]
  have hp_ne : ℘[L] (w + z₀ - z₀) ≠ 0 := by
    intro h0
    apply hu₀_ne
    rw [← hpw2, h0, zero_pow two_ne_zero]
  have h4p_ne : 4 * ℘[L] (w + z₀ - z₀) ^ 2 - L.g₂ ≠ 0 := by
    rw [hpw2]
    exact h4u₀_ne
  have hdp_ne : ℘'[L] (w + z₀ - z₀) ≠ 0 := by
    intro h0
    have hsq := L.derivWeierstrassP_sq (w + z₀ - z₀) (hsub.symm ▸ hw_notMem)
    rw [h0, hg₃] at hsq
    have hmul : ℘[L] (w + z₀ - z₀) * (4 * ℘[L] (w + z₀ - z₀) ^ 2 - L.g₂) = 0 := by
      linear_combination -hsq
    exact (mul_eq_zero.mp hmul).elim hp_ne h4p_ne
  have hdu_ne : deriv (fun y ↦ ℘[L] (y - z₀) ^ 2) (w + z₀) ≠ 0 := by
    rw [deriv_weierstrassP_sq_sub L z₀ (hsub.symm ▸ hw_notMem)]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hp_ne) hdp_ne
  refine ⟨hsub.symm ▸ hw_notMem, hp_ne, hdp_ne, h4p_ne, hdu_ne, ?_⟩
  intro hcomp
  have hrep := satisfiesSchwarzianODEAt_weierstrassP_sq_sub L hg₃ z₀
    (hsub.symm ▸ hw_notMem) hp_ne hdp_ne
  rw [satisfiesSchwarzianODEAt_iff] at hrep hcomp
  have heq : secondCanonicalRHS3 L.g₂ u₀ = secondCanonicalRHS3Compiled L.g₂ u₀ := by
    simpa only [hpw2] using hrep.symm.trans hcomp
  rw [secondCanonicalRHS3_apply, secondCanonicalRHS3Compiled_apply] at heq
  have hden_ne : 64 * u₀ * (4 * u₀ - L.g₂) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hu₀_ne) (pow_ne_zero 2 h4u₀_ne)
  have hnum_eq : 9 * (80 * u₀ ^ 2 - 24 * L.g₂ * u₀ + 5 * L.g₂ ^ 2) ^ 2 =
      9 * (80 * u₀ ^ 2 - 24 * L.g₂ * u₀ + 5 * L.g₂ ^ 2) :=
    (div_left_inj₀ hden_ne).mp heq
  have hfac : (9 : ℂ) * (80 * u₀ ^ 2 - 24 * L.g₂ * u₀ + 5 * L.g₂ ^ 2) *
      ((80 * u₀ ^ 2 - 24 * L.g₂ * u₀ + 5 * L.g₂ ^ 2) - 1) = 0 := by
    linear_combination hnum_eq
  exact mul_ne_zero (mul_ne_zero (by norm_num) hQ0) (sub_ne_zero.mpr hQ1) hfac

/-- Concrete non-vacuity witness for the Equation (8)$_3$ counterexample on the square lattice
`UpperHalfPlane.I.periodPair` ($g_3 = 0$). -/
theorem exists_periodPair_weierstrassP_sq_counterexample :
    ∃ L : PeriodPair, L.g₃ = 0 ∧
      ∃ z : ℂ, z ∉ L.lattice ∧
        ℘[L] z ≠ 0 ∧
        ℘'[L] z ≠ 0 ∧
        4 * ℘[L] z ^ 2 - L.g₂ ≠ 0 ∧
        deriv (fun w ↦ ℘[L] w ^ 2) z ≠ 0 ∧
        ¬ SatisfiesSchwarzianODEAt 2 (secondCanonicalRHS3Compiled L.g₂)
          (fun w ↦ ℘[L] w ^ 2) z := by
  have hg₃ : UpperHalfPlane.I.periodPair.g₃ = 0 := by
    rw [UpperHalfPlane.g₃_periodPair, TauCeti.ModularForm.E₆_I, mul_zero]
  obtain ⟨z, hz, hp, hdp, h4, hdu, hnot⟩ :=
    not_satisfiesSchwarzianODEAt_weierstrassP_sq_compiled UpperHalfPlane.I.periodPair hg₃ 0
  simp only [sub_zero] at hz hp hdp h4 hdu hnot
  exact ⟨UpperHalfPlane.I.periodPair, hg₃, z, hz, hp, hdp, h4, hdu, hnot⟩

/-! ### Equation (8)$_4$: $u(z) = \wp^3(z - z_0; 0, g_3)$ (`main.tex:311`) -/

private lemma deriv_briotBouquetBinomialRHS4 (g₃ : ℂ) :
    deriv (briotBouquetBinomialRHS4 g₃) =
      fun v ↦ 2916 * v ^ 3 * (4 * v - g₃) ^ 2 * (7 * v - g₃) := by
  ext v
  have hfun : briotBouquetBinomialRHS4 g₃ =
      fun x : ℂ ↦ 46656 * x ^ 7 - 34992 * g₃ * x ^ 6 +
        8748 * g₃ ^ 2 * x ^ 5 - 729 * g₃ ^ 3 * x ^ 4 := by
    ext x
    rw [briotBouquetBinomialRHS4_apply]
    ring
  rw [hfun]
  have h1 := (hasDerivAt_pow 7 v).const_mul (46656 : ℂ)
  have h2 := (hasDerivAt_pow 6 v).const_mul (34992 * g₃)
  have h3 := (hasDerivAt_pow 5 v).const_mul (8748 * g₃ ^ 2)
  have h4 := (hasDerivAt_pow 4 v).const_mul (729 * g₃ ^ 3)
  have h5 := (((h1.sub h2).add h3).sub h4).deriv
  simp only [Nat.cast_ofNat] at h5
  linear_combination h5

private lemma deriv_deriv_briotBouquetBinomialRHS4 (g₃ v : ℂ) :
    deriv (deriv (briotBouquetBinomialRHS4 g₃)) v =
      8748 * v ^ 2 * (4 * v - g₃) * (56 * v ^ 2 - 16 * g₃ * v + g₃ ^ 2) := by
  rw [deriv_briotBouquetBinomialRHS4]
  have hpoly : (fun x : ℂ ↦ 2916 * x ^ 3 * (4 * x - g₃) ^ 2 * (7 * x - g₃)) =
      fun x : ℂ ↦ 326592 * x ^ 6 - 209952 * g₃ * x ^ 5 +
        43740 * g₃ ^ 2 * x ^ 4 - 2916 * g₃ ^ 3 * x ^ 3 := by
    ext x
    ring
  rw [hpoly]
  have h1 := (hasDerivAt_pow 6 v).const_mul (326592 : ℂ)
  have h2 := (hasDerivAt_pow 5 v).const_mul (209952 * g₃)
  have h3 := (hasDerivAt_pow 4 v).const_mul (43740 * g₃ ^ 2)
  have h4 := (hasDerivAt_pow 3 v).const_mul (2916 * g₃ ^ 3)
  have h5 := (((h1.sub h2).add h3).sub h4).deriv
  simp only [Nat.cast_ofNat] at h5
  linear_combination h5

/-- **Equation (8)$_4$ of  (`main.tex:311`)**: for any lattice $L$ with
$g_2 = 0$, $u(w) = \wp(w - z_0; 0, g_3)^3$ satisfies
$\{u; z\}^3 = -8 \frac{(35 u^2 - 10 g_3 u + 2 g_3^2)^3}{u^2 (4 u - g_3)^3}$. -/
theorem satisfiesSchwarzianODEAt_weierstrassP_cube_sub (L : PeriodPair) (hg₂ : L.g₂ = 0)
    (z₀ : ℂ) {z : ℂ} (hz : z - z₀ ∉ L.lattice)
    (hp : ℘[L] (z - z₀) ≠ 0) (hdp : ℘'[L] (z - z₀) ≠ 0) :
    SatisfiesSchwarzianODEAt 3 (secondCanonicalRHS4 L.g₃)
      (fun w ↦ ℘[L] (w - z₀) ^ 3) z := by
  rw [satisfiesSchwarzianODEAt_iff]
  set u : ℂ → ℂ := fun w ↦ ℘[L] (w - z₀) ^ 3
  have hu_an : AnalyticAt ℂ u z := analyticAt_weierstrassP_cube_sub L z₀ hz
  have hdu : deriv u z ≠ 0 := by
    rw [deriv_weierstrassP_cube_sub L z₀ hz]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp)) hdp
  have hR_an : AnalyticAt ℂ (briotBouquetBinomialRHS4 L.g₃) (u z) := by
    have hfun : briotBouquetBinomialRHS4 L.g₃ =
        fun v : ℂ ↦ 729 * v ^ 4 * (4 * v - L.g₃) ^ 3 := by
      ext v
      exact briotBouquetBinomialRHS4_apply L.g₃ v
    rw [hfun]
    fun_prop
  have hode : SatisfiesBinomialODEOnNhd (2 * 3) (briotBouquetBinomialRHS4 L.g₃) u z :=
    satisfiesBinomialODEOnNhd_weierstrassP_cube_sub L z₀ hg₂ hz
  have hu_ne : u z ≠ 0 := pow_ne_zero 3 hp
  have h4u_ne : 4 * u z - L.g₃ ≠ 0 := by
    have hsq := L.derivWeierstrassP_sq (z - z₀) hz
    change 4 * ℘[L] (z - z₀) ^ 3 - L.g₃ ≠ 0
    have hval : 4 * ℘[L] (z - z₀) ^ 3 - L.g₃ = ℘'[L] (z - z₀) ^ 2 := by
      rw [hsq, hg₂]
      ring
    rw [hval]
    exact pow_ne_zero 2 hdp
  rw [schwarzian_pow_of_binomial_ode_even (by decide) hu_an hdu hR_an hode,
    deriv_deriv_briotBouquetBinomialRHS4, deriv_briotBouquetBinomialRHS4]
  dsimp only [u] at hu_ne h4u_ne ⊢
  simp only [briotBouquetBinomialRHS4_apply, secondCanonicalRHS4_apply, Nat.cast_ofNat]
  field_simp [hu_ne, h4u_ne]
  ring

/-! ### Equation (8)$_5$: $u(z) = a / \sinh(a z)$ and counterexample (`main.tex:315`) -/

/-- The canonical trigonometric-hyperbolic solution $u(z) = \frac{a}{\sinh(a z)}$ of the fifth
autonomous Schwarzian equation in  (`main.tex:315`). -/
noncomputable def divSinh (a z : ℂ) : ℂ :=
  a / Complex.sinh (a * z)

theorem divSinh_def (a z : ℂ) :
    divSinh a z = a / Complex.sinh (a * z) := by rfl

@[simp]
theorem divSinh_apply (a z : ℂ) :
    divSinh a z = a / Complex.sinh (a * z) := by rfl

/-- Explicit derivative of `divSinh a` at any point where $\sinh(a z) \ne 0$. -/
theorem hasDerivAt_divSinh (a : ℂ) {z : ℂ} (hsinh : Complex.sinh (a * z) ≠ 0) :
    HasDerivAt (divSinh a) (-a ^ 2 * Complex.cosh (a * z) / Complex.sinh (a * z) ^ 2) z := by
  have h0 : HasDerivAt (fun w : ℂ ↦ a * w) (a * 1) z := (hasDerivAt_id z).const_mul a
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.sinh (a * w))
      (Complex.cosh (a * z) * (a * 1)) z :=
    (Complex.hasDerivAt_sinh (a * z)).comp z h0
  have h2 : HasDerivAt (fun w : ℂ ↦ a / Complex.sinh (a * w))
      ((0 * Complex.sinh (a * z) - a * (Complex.cosh (a * z) * (a * 1))) /
        Complex.sinh (a * z) ^ 2) z :=
    (hasDerivAt_const z a).div h1 hsinh
  have hfun : divSinh a = fun w : ℂ ↦ a / Complex.sinh (a * w) := by
    ext w
    exact divSinh_apply a w
  have hval : (0 * Complex.sinh (a * z) - a * (Complex.cosh (a * z) * (a * 1))) /
      Complex.sinh (a * z) ^ 2 =
      -a ^ 2 * Complex.cosh (a * z) / Complex.sinh (a * z) ^ 2 := by ring
  rw [hfun, ← hval]
  exact h2

/-- **Briot–Bouquet binomial ODE for $u(z) = a / \sinh(a z)$ (`main.tex:170-175, 315`)**:
$(u'(z))^2 = u(z)^4 + a^2 u(z)^2$. -/
theorem satisfiesBinomialODEAt_divSinh (a : ℂ) {z : ℂ} (hsinh : Complex.sinh (a * z) ≠ 0) :
    SatisfiesBinomialODEAt 2 (fun u ↦ u ^ 4 + a ^ 2 * u ^ 2) (divSinh a) z := by
  rw [satisfiesBinomialODEAt_iff, (hasDerivAt_divSinh a hsinh).deriv, divSinh_apply]
  have hcs := Complex.cosh_sq_sub_sinh_sq (a * z)
  field_simp [hsinh]
  linear_combination a ^ 4 * hcs

/-- **Repaired Equation (8)$_5$ of  (`main.tex:315`)**: for $a \ne 0$,
$u(w) = a / \sinh(a w)$ satisfies
$\{u; z\} = \frac{a^2 (2 u^2 - a^2)}{2 (u^2 + a^2)}$ wherever $\sinh(a z) \ne 0$ and
$\cosh(a z) \ne 0$. -/
theorem satisfiesSchwarzianODEAt_divSinh {a z : ℂ} (ha : a ≠ 0)
    (hsinh : Complex.sinh (a * z) ≠ 0) (hcosh : Complex.cosh (a * z) ≠ 0) :
    SatisfiesSchwarzianODEAt 1 (secondCanonicalRHS5 a) (divSinh a) z := by
  rw [satisfiesSchwarzianODEAt_iff, pow_one]
  set R : ℂ → ℂ := fun v ↦ v ^ 4 + a ^ 2 * v ^ 2
  have hu_an : AnalyticAt ℂ (divSinh a) z := by
    have hfun : divSinh a = fun w ↦ a / Complex.sinh (a * w) := by
      ext w
      exact divSinh_apply a w
    rw [hfun]
    have hmul_an : AnalyticAt ℂ (fun w : ℂ ↦ a * w) z := analyticAt_const.mul analyticAt_id
    exact analyticAt_const.div
      (AnalyticAt.comp (f := fun w : ℂ ↦ a * w) Complex.analyticAt_sinh hmul_an) hsinh
  have hdu : deriv (divSinh a) z ≠ 0 := by
    rw [(hasDerivAt_divSinh a hsinh).deriv]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha)) hcosh)
      (pow_ne_zero 2 hsinh)
  have hR_an : AnalyticAt ℂ R (divSinh a z) := by
    change AnalyticAt ℂ (fun v : ℂ ↦ v ^ 4 + a ^ 2 * v ^ 2) (divSinh a z)
    fun_prop
  have hode : SatisfiesBinomialODEOnNhd (2 * 1) R (divSinh a) z := by
    rw [satisfiesBinomialODEOnNhd_iff]
    have hnhd : ∀ᶠ w in 𝓝 z, Complex.sinh (a * w) ≠ 0 :=
      (Complex.continuous_sinh.comp
        (continuous_const.mul continuous_id)).continuousAt.eventually_ne hsinh
    filter_upwards [hnhd] with w hw
    exact (satisfiesBinomialODEAt_iff 2 R (divSinh a) w).mp (satisfiesBinomialODEAt_divSinh a hw)
  have hdR : deriv R = fun v ↦ 4 * v ^ 3 + 2 * a ^ 2 * v := by
    ext v
    have h1 := hasDerivAt_pow 4 v
    have h2 := (hasDerivAt_pow 2 v).const_mul (a ^ 2)
    have h3 := (h1.add h2).deriv
    simp only [Nat.cast_ofNat] at h3
    linear_combination h3
  have hddR : deriv (deriv R) (divSinh a z) = 12 * divSinh a z ^ 2 + 2 * a ^ 2 := by
    rw [hdR]
    have h1 := (hasDerivAt_pow 3 (divSinh a z)).const_mul (4 : ℂ)
    have h2 := (hasDerivAt_id (divSinh a z)).const_mul (2 * a ^ 2)
    have h3 := (h1.add h2).deriv
    change deriv (fun v ↦ 4 * v ^ 3 + 2 * a ^ 2 * v) (divSinh a z) = _ at h3
    simp only [Nat.cast_ofNat] at h3
    linear_combination h3
  have hu_ne : divSinh a z ≠ 0 := div_ne_zero ha hsinh
  have hsum_ne : divSinh a z ^ 2 + a ^ 2 ≠ 0 := by
    rw [divSinh_apply]
    have hcs := Complex.cosh_sq_sub_sinh_sq (a * z)
    have hval : (a / Complex.sinh (a * z)) ^ 2 + a ^ 2 =
        a ^ 2 * Complex.cosh (a * z) ^ 2 / Complex.sinh (a * z) ^ 2 := by
      rw [div_pow, div_add' _ _ _ (pow_ne_zero 2 hsinh),
        div_eq_div_iff (pow_ne_zero 2 hsinh) (pow_ne_zero 2 hsinh)]
      linear_combination -a ^ 2 * Complex.sinh (a * z) ^ 2 * hcs
    rw [hval]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hcosh))
      (pow_ne_zero 2 hsinh)
  have hS := schwarzian_pow_of_binomial_ode_even one_ne_zero hu_an hdu hR_an hode
  rw [pow_one] at hS
  rw [hS, hddR, hdR, secondCanonicalRHS5_apply]
  dsimp only [R]
  have hR_fac : divSinh a z ^ 4 + a ^ 2 * divSinh a z ^ 2 =
      divSinh a z ^ 2 * (divSinh a z ^ 2 + a ^ 2) := by ring
  simp only [Nat.cast_one, pow_one, Nat.reduceMul]
  rw [hR_fac]
  field_simp [hu_ne, hsum_ne]
  ring

/-- **Counterexample to the literal compiled Equation (8)$_5$ (`main.tex:315`,
`README.md#formalization-notes` §2)**:
for every $a \in \mathbb{C} \setminus \{0\}$, at $z = \frac{\log 2}{a}$ we have
$\sinh(a z) = 3 / 4 \ne 0$, $\cosh(a z) = 5 / 4 \ne 0$, $(u)'(z) \ne 0$, and $u(z)^2 + a^2 \ne 0$,
yet the literal compiled right-hand side `secondCanonicalRHS5Compiled` fails. -/
theorem not_satisfiesSchwarzianODEAt_divSinh_compiled {a : ℂ} (ha : a ≠ 0) :
    ∃ z : ℂ, Complex.sinh (a * z) ≠ 0 ∧
      Complex.cosh (a * z) ≠ 0 ∧
      deriv (divSinh a) z ≠ 0 ∧
      divSinh a z ^ 2 + a ^ 2 ≠ 0 ∧
      ¬ SatisfiesSchwarzianODEAt 1 (secondCanonicalRHS5Compiled a) (divSinh a) z := by
  set z : ℂ := (Real.log 2 : ℂ) / a
  have haz : a * z = (Real.log 2 : ℂ) := mul_div_cancel₀ _ ha
  have hexp : Complex.exp (a * z) = 2 := by
    rw [haz, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have hexp_neg : Complex.exp (-(a * z)) = 1 / 2 := by
    rw [Complex.exp_neg, hexp, one_div]
  have hsinh_eq : Complex.sinh (a * z) = 3 / 4 := by
    rw [Complex.sinh, hexp, hexp_neg]
    norm_num
  have hcosh_eq : Complex.cosh (a * z) = 5 / 4 := by
    rw [Complex.cosh, hexp, hexp_neg]
    norm_num
  have hsinh : Complex.sinh (a * z) ≠ 0 := by
    rw [hsinh_eq]
    norm_num
  have hcosh : Complex.cosh (a * z) ≠ 0 := by
    rw [hcosh_eq]
    norm_num
  have hu_eq : divSinh a z = 4 * a / 3 := by
    rw [divSinh_apply, hsinh_eq]
    ring
  have hdu : deriv (divSinh a) z ≠ 0 := by
    rw [(hasDerivAt_divSinh a hsinh).deriv, hsinh_eq, hcosh_eq]
    have : -a ^ 2 * (5 / 4 : ℂ) / (3 / 4 : ℂ) ^ 2 = -(20 / 9 : ℂ) * a ^ 2 := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)
  have hsum : divSinh a z ^ 2 + a ^ 2 ≠ 0 := by
    rw [hu_eq]
    have : (4 * a / 3) ^ 2 + a ^ 2 = (25 / 9 : ℂ) * a ^ 2 := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)
  refine ⟨z, hsinh, hcosh, hdu, hsum, ?_⟩
  intro hcomp
  have hrep := satisfiesSchwarzianODEAt_divSinh ha hsinh hcosh
  rw [satisfiesSchwarzianODEAt_iff, pow_one] at hrep hcomp
  have heq : secondCanonicalRHS5 a (divSinh a z) =
      secondCanonicalRHS5Compiled a (divSinh a z) := hrep.symm.trans hcomp
  have hnum_val : 2 * (4 * a / 3) ^ 2 - a ^ 2 = (23 / 9 : ℂ) * a ^ 2 := by ring
  have hden_val : (4 * a / 3) ^ 2 + a ^ 2 = (25 / 9 : ℂ) * a ^ 2 := by ring
  have hden_ne : (25 / 9 : ℂ) * a ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)
  rw [secondCanonicalRHS5_apply, secondCanonicalRHS5Compiled_apply, hu_eq, hnum_val,
    hden_val] at heq
  have h1 : a ^ 2 * ((23 / 9 : ℂ) * a ^ 2) / (2 * ((25 / 9 : ℂ) * a ^ 2)) *
      (2 * ((25 / 9 : ℂ) * a ^ 2)) =
      a ^ 2 * ((23 / 9 : ℂ) * a ^ 2) :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hden_ne)
  have h2 : a ^ 2 * ((23 / 9 : ℂ) * a ^ 2) / ((25 / 9 : ℂ) * a ^ 2) *
      ((25 / 9 : ℂ) * a ^ 2) =
      a ^ 2 * ((23 / 9 : ℂ) * a ^ 2) :=
    div_mul_cancel₀ _ hden_ne
  have h1' : a ^ 2 * ((23 / 9 : ℂ) * a ^ 2) / ((25 / 9 : ℂ) * a ^ 2) *
      (2 * ((25 / 9 : ℂ) * a ^ 2)) =
      a ^ 2 * ((23 / 9 : ℂ) * a ^ 2) := by
    rw [← heq]
    exact h1
  have hdiff : (23 / 9 : ℂ) * a ^ 4 = 0 := by
    linear_combination h1' - 2 * h2
  exact mul_ne_zero (by norm_num) (pow_ne_zero 4 ha) hdiff

/-! ### Equation (8)$_6$: Homographic transforms of $e^{a z}$ and $\coth(a z / 2)$
(`main.tex:225, 267-270, 323`) -/

/-- **Equation (8)$_6$ of  (`main.tex:323`)**: every non-degenerate homographic
transform $u(w) = \frac{c_1 e^{a w} + c_2}{c_3 e^{a w} + c_4}$ ($a \ne 0$,
$c_1 c_4 - c_2 c_3 \ne 0$) satisfies $\{u; z\} = -a^2 / 2$. -/
theorem satisfiesSchwarzianODEAt_homography_exp {a c₁ c₂ c₃ c₄ z : ℂ}
    (ha : a ≠ 0) (hdet : c₁ * c₄ - c₂ * c₃ ≠ 0)
    (hden : c₃ * Complex.exp (a * z) + c₄ ≠ 0) :
    SatisfiesSchwarzianODEAt 1 (secondCanonicalRHS6 a)
      (fun w ↦ homography c₁ c₂ c₃ c₄ (Complex.exp (a * w))) z := by
  rw [satisfiesSchwarzianODEAt_iff, pow_one, secondCanonicalRHS6_apply]
  have han : AnalyticAt ℂ (fun w ↦ Complex.exp (a * w)) z := by fun_prop
  rw [schwarzian_homography_comp hdet han hden,
    ValueDistribution.schwarzian_exp_mul ha z, neg_div]

/-- The canonical hyperbolic cotangent function
$\coth(a z / 2) = \frac{\cosh(a z / 2)}{\sinh(a z / 2)}$ cited in `main.tex:269` as an equivalent
canonical solution of $\{u; z\} = -a^2 / 2$. -/
noncomputable def cothHalf (a z : ℂ) : ℂ :=
  Complex.cosh (a * z / 2) / Complex.sinh (a * z / 2)

theorem cothHalf_def (a z : ℂ) :
    cothHalf a z = Complex.cosh (a * z / 2) / Complex.sinh (a * z / 2) := by rfl

@[simp]
theorem cothHalf_apply (a z : ℂ) :
    cothHalf a z = Complex.cosh (a * z / 2) / Complex.sinh (a * z / 2) := by rfl

/-- Algebraic identity expressing $\coth(a z / 2)$ as the homographic transform
$\frac{e^{a z} + 1}{e^{a z} - 1} = \text{homography } 1\ 1\ 1\ (-1)\ (e^{a z})$
(`main.tex:268-269`). -/
theorem cothHalf_eq_homography_exp (a z : ℂ) :
    cothHalf a z = homography 1 1 1 (-1) (Complex.exp (a * z)) := by
  rw [cothHalf_apply, homography_apply, Complex.cosh, Complex.sinh]
  have hmul : (2 : ℂ) * Complex.exp (a * z / 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  have hexp2 : Complex.exp (a * z / 2) * Complex.exp (a * z / 2) = Complex.exp (a * z) := by
    rw [← Complex.exp_add]
    ring_nf
  have hexp_inv : Complex.exp (-(a * z / 2)) * Complex.exp (a * z / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hnum : (Complex.exp (a * z / 2) + Complex.exp (-(a * z / 2))) / 2 *
      (2 * Complex.exp (a * z / 2)) = 1 * Complex.exp (a * z) + 1 := by
    calc (Complex.exp (a * z / 2) + Complex.exp (-(a * z / 2))) / 2 *
          (2 * Complex.exp (a * z / 2))
        = Complex.exp (a * z / 2) * Complex.exp (a * z / 2) +
            Complex.exp (-(a * z / 2)) * Complex.exp (a * z / 2) := by ring
      _ = 1 * Complex.exp (a * z) + 1 := by rw [hexp2, hexp_inv, one_mul]
  have hden : (Complex.exp (a * z / 2) - Complex.exp (-(a * z / 2))) / 2 *
      (2 * Complex.exp (a * z / 2)) = 1 * Complex.exp (a * z) + -1 := by
    calc (Complex.exp (a * z / 2) - Complex.exp (-(a * z / 2))) / 2 *
          (2 * Complex.exp (a * z / 2))
        = Complex.exp (a * z / 2) * Complex.exp (a * z / 2) -
            Complex.exp (-(a * z / 2)) * Complex.exp (a * z / 2) := by ring
      _ = 1 * Complex.exp (a * z) + -1 := by
          rw [hexp2, hexp_inv]
          ring
  rw [← mul_div_mul_right _ _ hmul, hnum, hden]

/-- **Equation (8)$_6$ for $\coth(a z / 2)$ (`main.tex:268-269`)**: for $a \ne 0$ and
$\sinh(a z / 2) \ne 0$, $u(w) = \coth(a w / 2)$ satisfies $\{u; z\} = -a^2 / 2$. -/
theorem satisfiesSchwarzianODEAt_cothHalf {a z : ℂ} (ha : a ≠ 0)
    (hsinh : Complex.sinh (a * z / 2) ≠ 0) :
    SatisfiesSchwarzianODEAt 1 (secondCanonicalRHS6 a) (cothHalf a) z := by
  have hfun : cothHalf a = fun w ↦ homography 1 1 1 (-1) (Complex.exp (a * w)) := by
    ext w
    exact cothHalf_eq_homography_exp a w
  have hden : (1 : ℂ) * Complex.exp (a * z) + (-1 : ℂ) ≠ 0 := by
    intro h0
    have hexp_inv : Complex.exp (-(a * z / 2)) * Complex.exp (a * z / 2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hexp2 : Complex.exp (a * z / 2) * Complex.exp (a * z / 2) = Complex.exp (a * z) := by
      rw [← Complex.exp_add]
      ring_nf
    have h1 : Complex.sinh (a * z / 2) * (2 * Complex.exp (a * z / 2)) = 0 := by
      rw [Complex.sinh]
      calc (Complex.exp (a * z / 2) - Complex.exp (-(a * z / 2))) / 2 *
            (2 * Complex.exp (a * z / 2))
          = Complex.exp (a * z / 2) * Complex.exp (a * z / 2) -
              Complex.exp (-(a * z / 2)) * Complex.exp (a * z / 2) := by ring
        _ = 1 * Complex.exp (a * z) + -1 := by
            rw [hexp2, hexp_inv]
            ring
        _ = 0 := h0
    exact mul_ne_zero hsinh (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) h1
  rw [hfun]
  exact satisfiesSchwarzianODEAt_homography_exp ha (by norm_num) hden

end Papers.arxiv_2208_04470

end
