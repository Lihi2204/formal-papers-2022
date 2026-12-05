module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2208_06934.MoebiusNormalization
public import Papers.arxiv_2208_06934.Normalization
public import Papers.arxiv_2208_06934.Preliminaries
public import Papers.arxiv_2208_06934.SchwarzianNorm

import all Papers.arxiv_2208_06934.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_06934.SchwarzianIntegrability
import Papers.arxiv_2208_06934.SmallNormRiccati
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Section 3 Small-Norm Holomorphicity, Distortion, and Pointwise Covering

This module formalizes the remaining Section 3 consequences of Martin Chuaqui and Rodrigo
Hernández, *Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934v1`), proved in
Lean under standard Lean axioms: global holomorphicity and hyperplane avoidance in the small-norm
regime `n √n α ≤ 1 / 6.1`, two-sided norm bounds for normalized solutions of canonical completely
integrable Schwarzian PDE systems, two-sided Jacobian determinant bounds for mappings in
`𝓕_{α,0}`, and pointwise Euclidean ball covering together with the `ℓ^∞` logarithmic Jacobian
gradient estimate for arbitrary mappings in `𝓕_α`.

## Main declarations

* `Papers.arxiv_2208_06934.corollary39_normalizedMap_holomorphic_and_biholomorphic`,
  `Papers.arxiv_2208_06934.corollary39_normalizedPolydiskFamily_holomorphic`: global
  holomorphicity, local biholomorphicity on `polydisk n`, and hyperplane avoidance for
  `normalizedMap f` and `normalizedPolydiskFamily n α` when `2 ≤ n` and `n √n α ≤ 1 / 6.1`.
* `Papers.arxiv_2208_06934.theorem310_pde_solution_norm_bounds`,
  `Papers.arxiv_2208_06934.theorem310_normalizedPDESol_norm_bounds`: two-sided distortion
  `(1 - ‖z‖^2)^(√n / 2) ≤ ‖u z‖ ≤ 1 / (1 - ‖z‖^2)^(√n / 2)` for normalized solutions when
  `2 ≤ n` and `n √n α ≤ 1 / 6.1`.
* `Papers.arxiv_2208_06934.corollary311_normalizedMap_jacobian_bounds`,
  `Papers.arxiv_2208_06934.corollary311_normalizedPolydiskFamily_jacobian_bounds`: two-sided
  Jacobian determinant distortion `(1 - ‖z‖^2)^(√n (n + 1) / 2) ≤ ‖J_f z‖ ≤
  1 / (1 - ‖z‖^2)^(√n (n + 1) / 2)` on `polydisk n` when `2 ≤ n` and `n √n α ≤ 1 / 6.1`.
* `Papers.arxiv_2208_06934.minUnitJacNorm`,
  `Papers.arxiv_2208_06934.exists_euclidNorm_eq_one_minUnitJacNorm`,
  `Papers.arxiv_2208_06934.minUnitJacNorm_pos`,
  `Papers.arxiv_2208_06934.minUnitJacNorm_mul_euclidNorm_le`,
  `Papers.arxiv_2208_06934.theorem312_covering_and_log_jacobian_grad`: minimum unit-sphere
  Jacobian norm `η(z) = min_{|v| = 1} |Df(z) v|`, Euclidean ball covering around `f(z)`, and
  `ℓ^∞` logarithmic Jacobian gradient bound for `f ∈ polydiskFamily n α`.

## Source correspondence

* Section 1 & Section 3, Corollary 3.9 (`main.tex` lines 82, 464, 780–782):
  `corollary39_normalizedMap_holomorphic_and_biholomorphic`,
  `corollary39_normalizedPolydiskFamily_holomorphic`.
* Section 3, Theorem 3.10 (`main.tex` lines 786–803):
  `theorem310_pde_solution_norm_bounds`, `theorem310_normalizedPDESol_norm_bounds`.
* Section 3, Corollary 3.11 (`main.tex` lines 807–812):
  `corollary311_normalizedMap_jacobian_bounds`,
  `corollary311_normalizedPolydiskFamily_jacobian_bounds`.
* Section 3, Theorem 3.12 (, , `main.tex` lines 814–868):
  `minUnitJacNorm`, `theorem312_covering_and_log_jacobian_grad`.

## Formalization Notes

* Corollary 3.9, Theorem 3.10, Corollary 3.11, and Theorem 3.12 require `2 ≤ n` because Oda's
  Schwarzian vanishes identically in dimension `n = 1` (leaving `P^0` and `f''(0)` unconstrained);
  see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2208_06934

/-! ### 1. Global Holomorphicity and Hyperplane Avoidance for Small Norm -/

/-- When `2 ≤ n` and `n √n α ≤ 1 / 6.1`, for every `f ∈ polydiskFamily n α` the Möbius
normalization `normalizedMap f` is holomorphic and locally biholomorphic throughout `polydisk n`,
the denominator `1 + ∑ i, normCoeff f i * f z i` never vanishes on `polydisk n`, and the image
`f '' polydisk n` is disjoint from the affine hyperplane `{w | 1 + ∑ i, normCoeff f i * w i = 0}`.
-/
theorem corollary39_normalizedMap_holomorphic_and_biholomorphic {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α) :
    DifferentiableOn ℂ (normalizedMap f) (polydisk n) ∧
      IsLocallyBiholomorphicOn (normalizedMap f) (polydisk n) ∧
      (∀ z ∈ polydisk n, 1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0) ∧
      Disjoint (f '' polydisk n)
        {w : Fin n → ℂ | 1 + ∑ i : Fin n, normCoeff f i * w i = 0} := by
  have hf' := mem_polydiskFamily_iff.mp hf
  obtain ⟨u₀, _, hu₀_diff, hu₀_0, hpow, rfl, _, _, _, hzero_iff, _, _, _, _⟩ :=
    exists_normalizedPDESol hf'.1 hf'.2.1 hf'.2.2.1
  have hden_ne : ∀ z ∈ polydisk n, 1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0 := fun z hz ↦ by
    have huz_ne :=
      (theorem38_normalizedPDESol_ne_zero_and_log_grad_le hn hsmall hf hu₀_diff hu₀_0 hpow hz).1
    exact (hzero_iff z hz).not.mp huz_ne
  have hbih_full := isLocallyBiholomorphicOn_normalizedMap (isOpen_polydisk n) hf'.1
  have hsub_dom : polydisk n ⊆
      {z ∈ polydisk n | 1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0} :=
    fun z hz ↦ ⟨hz, hden_ne z hz⟩
  have hbih : IsLocallyBiholomorphicOn (normalizedMap f) (polydisk n) := by
    rw [isLocallyBiholomorphicOn_iff] at hbih_full ⊢
    exact ⟨hbih_full.1.mono hsub_dom, fun z hz ↦ hbih_full.2 z (hsub_dom hz)⟩
  have hdisj : Disjoint (f '' polydisk n)
      {w : Fin n → ℂ | 1 + ∑ i : Fin n, normCoeff f i * w i = 0} := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hw
    exact hden_ne z hz hw
  exact ⟨(isLocallyBiholomorphicOn_iff _ _).mp hbih |>.1, hbih, hden_ne, hdisj⟩

/-- When `2 ≤ n` and `n √n α ≤ 1 / 6.1`, every mapping `g ∈ normalizedPolydiskFamily n α` is
holomorphic and locally biholomorphic on the entire unit polydisk `polydisk n`. -/
theorem corollary39_normalizedPolydiskFamily_holomorphic {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {g : (Fin n → ℂ) → (Fin n → ℂ)} (hg : g ∈ normalizedPolydiskFamily n α) :
    DifferentiableOn ℂ g (polydisk n) ∧ IsLocallyBiholomorphicOn g (polydisk n) := by
  rcases mem_normalizedPolydiskFamily_iff.mp hg with ⟨f, hf, rfl⟩
  have h := corollary39_normalizedMap_holomorphic_and_biholomorphic hn hsmall hf
  exact ⟨h.1, h.2.1⟩

/-! ### 2. Two-Sided Norm Distortion of Normalized PDE Solutions -/

private lemma radial_mem_polydisk_of_ioo {n : ℕ} {ζ : Fin n → ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : (t : ℂ) • ζ ∈ polydisk n := by
  rw [polydisk_def, mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one]
  exact abs_lt.mpr ht

private lemma hasDerivAt_comp_radial_polydisk {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (polydisk n)) {ζ : Fin n → ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) • ζ))
      (∑ i, ζ i * cPartial i g ((t : ℂ) • ζ)) t := by
  have hg_at : DifferentiableAt ℂ g ((t : ℂ) • ζ) :=
    hg.differentiableAt ((isOpen_polydisk n).mem_nhds (radial_mem_polydisk_of_ioo hζ ht))
  have hsc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • ζ) ζ t := by
    simpa using hsc.smul_const ζ
  have hcomp : HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) • ζ)) (fderiv ℂ g ((t : ℂ) • ζ) ζ) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using
      (hg_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
  refine hcomp.congr_deriv ?_
  rw [fderiv_apply_eq_sum_cPartial]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]

private lemma log_normSq_radial_bounds {n : ℕ} (hn : 2 ≤ n)
    {S : SchwarzianPDE n} {α : ℝ} (hS : polydiskPDEBounded S α)
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {u : (Fin n → ℂ) → ℂ} (hu : S.IsSolution (polydisk n) u)
    (hu0 : u 0 = 1) (hgrad0 : cGrad u 0 = 0)
    {ζ : Fin n → ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    u ((r : ℂ) • ζ) ≠ 0 ∧
      Real.sqrt n * Real.log (1 - r ^ 2) ≤ Real.log (Complex.normSq (u ((r : ℂ) • ζ))) ∧
      Real.log (Complex.normSq (u ((r : ℂ) • ζ))) ≤ -Real.sqrt n * Real.log (1 - r ^ 2) := by
  let v : ℝ → ℂ := fun t ↦ u ((t : ℂ) • ζ)
  let v' : ℝ → ℂ := fun t ↦ ∑ i, ζ i * cPartial i u ((t : ℂ) • ζ)
  let L : ℝ → ℝ := fun t ↦ Real.log (Complex.normSq (v t))
  let L' : ℝ → ℝ := fun t ↦
    (2 * (v t).re * (v' t).re + 2 * (v t).im * (v' t).im) / Complex.normSq (v t)
  let B : ℝ → ℝ := fun t ↦ -Real.sqrt n * Real.log (1 - t ^ 2)
  let B' : ℝ → ℝ := fun t ↦ 2 * Real.sqrt n * (t / (1 - t ^ 2))
  have hsub_ioo : Icc 0 r ⊆ Ioo (-1 : ℝ) 1 :=
    fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans_lt hr1⟩
  have h38 : ∀ t ∈ Icc 0 r,
      v t ≠ 0 ∧ euclidNorm ((v t)⁻¹ • cGrad u ((t : ℂ) • ζ)) ≤ t / (1 - t ^ 2) := by
    intro t ht
    have hw : (t : ℂ) • ζ ∈ polydisk n := radial_mem_polydisk_of_ioo hζ (hsub_ioo ht)
    have hnorm : ‖(t : ℂ) • ζ‖ = t := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hζ, mul_one]
    simpa only [v, hnorm] using
      theorem38_pde_solution_ne_zero_and_log_grad_le hn hS hsmall hu hu0 hgrad0 hw
  have hL_deriv : ∀ t ∈ Icc 0 r, HasDerivAt L (L' t) t := by
    intro t ht
    have ht_ioo := hsub_ioo ht
    have hv_d := hasDerivAt_comp_radial_polydisk hu.1 hζ ht_ioo
    have hd_re : HasDerivAt (fun s ↦ (v s).re) (v' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hv_d
    have hd_im : HasDerivAt (fun s ↦ (v s).im) (v' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hv_d
    have hd_nsq : HasDerivAt (fun s ↦ Complex.normSq (v s))
        (2 * (v t).re * (v' t).re + 2 * (v t).im * (v' t).im) t := by
      refine (((hd_re.pow 2).add (hd_im.pow 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [Complex.normSq_apply, sq])).congr_deriv ?_
      ring
    exact hd_nsq.log (Complex.normSq_pos.mpr (h38 t ht).1).ne'
  have hB_deriv : ∀ t ∈ Icc 0 r, HasDerivAt B (B' t) t := by
    intro t ht
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2.trans_lt hr1]
    have hquad : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).congr_deriv ?_
      dsimp only [id]; ring
    exact ((hquad.log h1t2.ne').const_mul (-Real.sqrt n)).congr_deriv (by dsimp [B']; ring)
  have hL'_abs : ∀ t ∈ Icc 0 r, |L' t| ≤ B' t := by
    intro t ht
    have hvt_ne : v t ≠ 0 := (h38 t ht).1
    have hvt_pos : 0 < ‖v t‖ := norm_pos_iff.mpr hvt_ne
    let φ : Fin n → ℂ := (v t)⁻¹ • cGrad u ((t : ℂ) • ζ)
    have hv'_eq : v' t = v t * ∑ i, ζ i * φ i := by
      dsimp only [v', φ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, cGrad_apply, smul_eq_mul]
      field_simp [hvt_ne]
    have hdot_le : ‖∑ i, ζ i * φ i‖ ≤ Real.sqrt n * (t / (1 - t ^ 2)) := by
      have hcs := norm_dotProduct_le_euclidNorm ζ φ
      have hζ_euc : euclidNorm ζ ≤ Real.sqrt n := by
        simpa [hζ] using euclidNorm_le_sqrt_mul_norm ζ
      calc ‖∑ i, ζ i * φ i‖
          ≤ euclidNorm ζ * euclidNorm φ := hcs
        _ ≤ Real.sqrt n * euclidNorm φ :=
            mul_le_mul_of_nonneg_right hζ_euc (euclidNorm_nonneg φ)
        _ ≤ Real.sqrt n * (t / (1 - t ^ 2)) :=
            mul_le_mul_of_nonneg_left (h38 t ht).2 (Real.sqrt_nonneg n)
    have hre_eq : (v t).re * (v' t).re + (v t).im * (v' t).im =
        (starRingEnd ℂ (v t) * v' t).re := by simp [Complex.mul_re]
    have hre_le : |(starRingEnd ℂ (v t) * v' t).re| ≤ ‖v t‖ ^ 2 * ‖∑ i, ζ i * φ i‖ := by
      calc |(starRingEnd ℂ (v t) * v' t).re|
          ≤ ‖starRingEnd ℂ (v t) * v' t‖ := Complex.abs_re_le_norm _
        _ = ‖v t‖ * ‖v' t‖ := by rw [norm_mul, Complex.norm_conj]
        _ = ‖v t‖ ^ 2 * ‖∑ i, ζ i * φ i‖ := by rw [hv'_eq, norm_mul]; ring
    dsimp only [L', B']
    rw [show 2 * (v t).re * (v' t).re + 2 * (v t).im * (v' t).im =
        2 * ((v t).re * (v' t).re + (v t).im * (v' t).im) by ring,
      hre_eq, abs_div, abs_mul, abs_of_pos zero_lt_two,
      abs_of_pos (Complex.normSq_pos.mpr hvt_ne), Complex.normSq_eq_norm_sq]
    calc 2 * |(starRingEnd ℂ (v t) * v' t).re| / ‖v t‖ ^ 2
        ≤ 2 * (‖v t‖ ^ 2 * ‖∑ i, ζ i * φ i‖) / ‖v t‖ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hre_le zero_le_two) (sq_nonneg _)
      _ = 2 * ‖∑ i, ζ i * φ i‖ := by field_simp [hvt_pos.ne']
      _ ≤ 2 * (Real.sqrt n * (t / (1 - t ^ 2))) := mul_le_mul_of_nonneg_left hdot_le zero_le_two
      _ = 2 * Real.sqrt n * (t / (1 - t ^ 2)) := by ring
  have hL0 : L 0 = 0 := by simp [L, v, hu0]
  have hB0 : B 0 = 0 := by simp [B]
  let Φ₁ : ℝ → ℝ := fun t ↦ L t - B t
  have hΦ₁_d : ∀ t ∈ Icc 0 r, HasDerivAt Φ₁ (L' t - B' t) t :=
    fun t ht ↦ (hL_deriv t ht).sub (hB_deriv t ht)
  have h_upper : Φ₁ r ≤ Φ₁ 0 :=
    image_le_of_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hΦ₁_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hΦ₁_d t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (B := fun _ ↦ Φ₁ 0) (B' := fun _ ↦ 0) le_rfl continuousOn_const
      (fun _ _ ↦ (hasDerivAt_const _ (Φ₁ 0)).hasDerivWithinAt)
      (fun t ht ↦ by linarith [(abs_le.mp (hL'_abs t (Ico_subset_Icc_self ht))).2])
      (right_mem_Icc.mpr hr0)
  let Φ₂ : ℝ → ℝ := fun t ↦ -B t - L t
  have hΦ₂_d : ∀ t ∈ Icc 0 r, HasDerivAt Φ₂ (-B' t - L' t) t :=
    fun t ht ↦ (hB_deriv t ht).neg.sub (hL_deriv t ht)
  have h_lower : Φ₂ r ≤ Φ₂ 0 :=
    image_le_of_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hΦ₂_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hΦ₂_d t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (B := fun _ ↦ Φ₂ 0) (B' := fun _ ↦ 0) le_rfl continuousOn_const
      (fun _ _ ↦ (hasDerivAt_const _ (Φ₂ 0)).hasDerivWithinAt)
      (fun t ht ↦ by linarith [(abs_le.mp (hL'_abs t (Ico_subset_Icc_self ht))).1])
      (right_mem_Icc.mpr hr0)
  refine ⟨(h38 r ⟨hr0, le_rfl⟩).1, ?_, ?_⟩
  · dsimp only [Φ₂, L, B, v] at h_lower hL0 hB0
    linarith
  · dsimp only [Φ₁, L, B, v] at h_upper hL0 hB0
    linarith

/-- If `2 ≤ n`, `S` is a completely integrable canonical Schwarzian PDE system on `polydisk n`
with `‖P‖ ≤ α` and `n √n α ≤ 1 / 6.1`, and `u` solves `S` on `polydisk n` with `u(0) = 1` and
`∇u(0) = 0`, then at every `z ∈ polydisk n`,
`(1 - ‖z‖^2)^(√n / 2) ≤ ‖u z‖ ≤ 1 / (1 - ‖z‖^2)^(√n / 2)`. -/
theorem theorem310_pde_solution_norm_bounds {n : ℕ} (hn : 2 ≤ n)
    {S : SchwarzianPDE n} {α : ℝ} (hS : polydiskPDEBounded S α)
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {u : (Fin n → ℂ) → ℂ} (hu : S.IsSolution (polydisk n) u)
    (hu0 : u 0 = 1) (hgrad0 : cGrad u 0 = 0)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    (1 - ‖z‖ ^ 2) ^ (Real.sqrt n / 2) ≤ ‖u z‖ ∧
      ‖u z‖ ≤ 1 / (1 - ‖z‖ ^ 2) ^ (Real.sqrt n / 2) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [hu0]
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr_lt : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
    have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [hr_pos, hr_lt]
    let r : ℝ := ‖z‖
    let ζ : Fin n → ℂ := ((r⁻¹ : ℝ) : ℂ) • z
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        inv_mul_cancel₀ hr_pos.ne']
    have hrz_eq : (r : ℂ) • ζ = z := by
      dsimp only [ζ]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one,
        one_smul]
    obtain ⟨huz_ne, hlow, hhigh⟩ :=
      log_normSq_radial_bounds hn hS hsmall hu hu0 hgrad0 hζ_norm hr_pos.le hr_lt
    rw [hrz_eq] at huz_ne hlow hhigh
    have huz_pos : 0 < ‖u z‖ := norm_pos_iff.mpr huz_ne
    have hlog_nsq : Real.log (Complex.normSq (u z)) = 2 * Real.log ‖u z‖ := by
      rw [Complex.normSq_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]
    rw [hlog_nsq] at hlow hhigh
    have hlog_ge : Real.log (1 - ‖z‖ ^ 2) * (Real.sqrt n / 2) ≤ Real.log ‖u z‖ := by
      linarith [show Real.sqrt n * Real.log (1 - r ^ 2) =
        2 * (Real.log (1 - ‖z‖ ^ 2) * (Real.sqrt n / 2)) by dsimp [r]; ring]
    have hlog_le : Real.log ‖u z‖ ≤ -(Real.log (1 - ‖z‖ ^ 2) * (Real.sqrt n / 2)) := by
      linarith [show -Real.sqrt n * Real.log (1 - r ^ 2) =
        2 * (-(Real.log (1 - ‖z‖ ^ 2) * (Real.sqrt n / 2))) by dsimp [r]; ring]
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_def_of_pos h1z2, ← Real.exp_log huz_pos]
      exact Real.exp_le_exp.mpr hlog_ge
    · rw [Real.rpow_def_of_pos h1z2, one_div, ← Real.exp_neg, ← Real.exp_log huz_pos]
      exact Real.exp_le_exp.mpr hlog_le

/-- Two-sided norm bounds for the normalized PDE solution `normalizedPDESol f u₀` associated to
`f ∈ polydiskFamily n α` when `2 ≤ n` and `n √n α ≤ 1 / 6.1`. -/
theorem theorem310_normalizedPDESol_norm_bounds {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α)
    {u₀ : (Fin n → ℂ) → ℂ} (hu₀ : DifferentiableOn ℂ u₀ (polydisk n)) (hu₀0 : u₀ 0 = 1)
    (hpow : ∀ w ∈ polydisk n, u₀ w ^ (n + 1) * complexJacobian f w = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    (1 - ‖z‖ ^ 2) ^ (Real.sqrt n / 2) ≤ ‖normalizedPDESol f u₀ z‖ ∧
      ‖normalizedPDESol f u₀ z‖ ≤ 1 / (1 - ‖z‖ ^ 2) ^ (Real.sqrt n / 2) := by
  have hf' := mem_polydiskFamily_iff.mp hf
  have hbd : HasBoundedSchwarzian f α := by
    rw [hasBoundedSchwarzian_def]; exact ⟨hf'.2.2.2.1, hf'.2.2.2.2⟩
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf'.1 hbd
  have hspec := normalizedPDESol_spec hf'.1 hf'.2.1 hf'.2.2.1 hu₀ hu₀0 hpow
  exact theorem310_pde_solution_norm_bounds hn hS hsmall hspec.1 hspec.2.1 hspec.2.2.1 hz

/-! ### 3. Two-Sided Jacobian Distortion for Normalized Mappings -/

/-- Two-sided Jacobian determinant bounds for `normalizedMap f` on `polydisk n` when `2 ≤ n`,
`n √n α ≤ 1 / 6.1`, and `f ∈ polydiskFamily n α`. -/
theorem corollary311_normalizedMap_jacobian_bounds {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    (1 - ‖z‖ ^ 2) ^ (Real.sqrt n * ((n : ℝ) + 1) / 2) ≤
        ‖complexJacobian (normalizedMap f) z‖ ∧
      ‖complexJacobian (normalizedMap f) z‖ ≤
        1 / (1 - ‖z‖ ^ 2) ^ (Real.sqrt n * ((n : ℝ) + 1) / 2) := by
  have hf' := mem_polydiskFamily_iff.mp hf
  obtain ⟨u₀, _, hu₀_diff, hu₀_0, hpow, rfl, _, _, _, _, hJ_pow, _, _, _⟩ :=
    exists_normalizedPDESol hf'.1 hf'.2.1 hf'.2.2.1
  have huz_ne :=
    (theorem38_normalizedPDESol_ne_zero_and_log_grad_le hn hsmall hf hu₀_diff hu₀_0 hpow hz).1
  obtain ⟨hu_low, hu_high⟩ :=
    theorem310_normalizedPDESol_norm_bounds hn hsmall hf hu₀_diff hu₀_0 hpow hz
  have hz_lt : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz_lt]
  let q : ℝ := (1 - ‖z‖ ^ 2) ^ (Real.sqrt n / 2)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos h1z2 _
  have hu_pos : 0 < ‖normalizedPDESol f u₀ z‖ := norm_pos_iff.mpr huz_ne
  have hprod_norm :
      ‖normalizedPDESol f u₀ z‖ ^ (n + 1) * ‖complexJacobian (normalizedMap f) z‖ = 1 := by
    have h := congrArg norm (hJ_pow z hz huz_ne)
    simpa only [norm_mul, norm_pow, norm_one] using h
  have hJ_eq : ‖complexJacobian (normalizedMap f) z‖ =
      1 / ‖normalizedPDESol f u₀ z‖ ^ (n + 1) := by
    have hup_ne : ‖normalizedPDESol f u₀ z‖ ^ (n + 1) ≠ 0 := pow_ne_zero _ hu_pos.ne'
    field_simp [hup_ne]
    linarith [hprod_norm]
  have hq_pow : q ^ (n + 1) = (1 - ‖z‖ ^ 2) ^ (Real.sqrt n * ((n : ℝ) + 1) / 2) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1z2.le, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  rw [hJ_eq, ← hq_pow]
  have hpow_low : q ^ (n + 1) ≤ ‖normalizedPDESol f u₀ z‖ ^ (n + 1) :=
    pow_le_pow_left₀ hq_pos.le hu_low (n + 1)
  have hpow_high : ‖normalizedPDESol f u₀ z‖ ^ (n + 1) ≤ (1 / q) ^ (n + 1) :=
    pow_le_pow_left₀ hu_pos.le hu_high (n + 1)
  have hq_pow_pos : 0 < q ^ (n + 1) := pow_pos hq_pos (n + 1)
  have hu_pow_pos : 0 < ‖normalizedPDESol f u₀ z‖ ^ (n + 1) := pow_pos hu_pos (n + 1)
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hu_pow_pos]
    have hmul := mul_le_mul_of_nonneg_left hpow_high hq_pow_pos.le
    calc q ^ (n + 1) * ‖normalizedPDESol f u₀ z‖ ^ (n + 1)
        ≤ q ^ (n + 1) * (1 / q) ^ (n + 1) := hmul
      _ = 1 := by rw [one_div, inv_pow, mul_inv_cancel₀ hq_pow_pos.ne']
  · exact div_le_div_of_nonneg_left zero_le_one hq_pow_pos hpow_low

/-- When `2 ≤ n` and `n √n α ≤ 1 / 6.1`, every mapping `f ∈ normalizedPolydiskFamily n α`
satisfies `(1 - ‖z‖^2)^(√n (n + 1) / 2) ≤ ‖J_f z‖ ≤ 1 / (1 - ‖z‖^2)^(√n (n + 1) / 2)` for all
`z ∈ polydisk n`. -/
theorem corollary311_normalizedPolydiskFamily_jacobian_bounds {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ normalizedPolydiskFamily n α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    (1 - ‖z‖ ^ 2) ^ (Real.sqrt n * ((n : ℝ) + 1) / 2) ≤ ‖complexJacobian f z‖ ∧
      ‖complexJacobian f z‖ ≤ 1 / (1 - ‖z‖ ^ 2) ^ (Real.sqrt n * ((n : ℝ) + 1) / 2) := by
  rcases mem_normalizedPolydiskFamily_iff.mp hf with ⟨f₀, hf₀, rfl⟩
  exact corollary311_normalizedMap_jacobian_bounds hn hsmall hf₀ hz

/-! ### 4. Minimum Unit-Sphere Jacobian Norm and Pointwise Covering / Log-Jacobian Gradient -/

/-- Minimum Euclidean distortion `η(z) = min_{|v| = 1} |Df(z) v|` of the complex Jacobian matrix
`jacMatrix f z` over the Euclidean unit sphere `{v : Fin n → ℂ | euclidNorm v = 1}`. -/
def minUnitJacNorm {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) : ℝ :=
  sInf ((fun v : Fin n → ℂ ↦ euclidNorm (jacMatrix f z *ᵥ v)) ''
    {v : Fin n → ℂ | euclidNorm v = 1})

/-- Definitional unfolding of `minUnitJacNorm`. -/
lemma minUnitJacNorm_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) :
    minUnitJacNorm f z =
      sInf ((fun v : Fin n → ℂ ↦ euclidNorm (jacMatrix f z *ᵥ v)) ''
        {v : Fin n → ℂ | euclidNorm v = 1}) := by rfl

private lemma continuous_euclidNorm {n : ℕ} : Continuous (euclidNorm (n := n)) := by
  have heq : (euclidNorm (n := n)) = fun v : Fin n → ℂ ↦ Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    ext v; exact euclidNorm_def v
  rw [heq]
  fun_prop

private lemma isCompact_unitEuclidSphere (n : ℕ) :
    IsCompact {v : Fin n → ℂ | euclidNorm v = 1} := by
  have hclosed : IsClosed {v : Fin n → ℂ | euclidNorm v = 1} :=
    isClosed_singleton.preimage continuous_euclidNorm
  have hsub : {v : Fin n → ℂ | euclidNorm v = 1} ⊆ Metric.closedBall (0 : Fin n → ℂ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_euclidNorm v).trans hv.le
  exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin n → ℂ) 1) hclosed hsub

/-- When `1 ≤ n`, the Euclidean unit sphere in `Fin n → ℂ` is nonempty and compact, so
`minUnitJacNorm f z` is attained at some unit vector `v`. -/
theorem exists_euclidNorm_eq_one_minUnitJacNorm {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) :
    ∃ v : Fin n → ℂ, euclidNorm v = 1 ∧
      euclidNorm (jacMatrix f z *ᵥ v) = minUnitJacNorm f z := by
  let S : Set (Fin n → ℂ) := {v : Fin n → ℂ | euclidNorm v = 1}
  let φ : (Fin n → ℂ) → ℝ := fun v ↦ euclidNorm (jacMatrix f z *ᵥ v)
  have hne : S.Nonempty := ⟨Pi.single ⟨0, by omega⟩ 1, by simp [S]⟩
  have hmul_cont : Continuous (fun v : Fin n → ℂ ↦ jacMatrix f z *ᵥ v) := by
    rw [continuous_pi_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hφ_cont : Continuous φ := continuous_euclidNorm.comp hmul_cont
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_unitEuclidSphere n).exists_isMinOn hne hφ_cont.continuousOn
  have hbdd : BddBelow (φ '' S) := ⟨φ v₀, by rintro _ ⟨v, hv, rfl⟩; exact hv₀_min hv⟩
  refine ⟨v₀, hv₀_mem, le_antisymm ?_ ?_⟩
  · rw [minUnitJacNorm_def]
    exact le_csInf (hne.image φ) (by rintro _ ⟨v, hv, rfl⟩; exact hv₀_min hv)
  · rw [minUnitJacNorm_def]
    exact csInf_le hbdd ⟨v₀, hv₀_mem, rfl⟩

/-- When `1 ≤ n` and `complexJacobian f z` is a unit, the minimum unit-sphere Jacobian norm
`minUnitJacNorm f z` is strictly positive. -/
theorem minUnitJacNorm_pos {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {z : Fin n → ℂ} (hJ : IsUnit (complexJacobian f z)) :
    0 < minUnitJacNorm f z := by
  obtain ⟨v, hv1, hv_eq⟩ := exists_euclidNorm_eq_one_minUnitJacNorm hn f z
  rw [← hv_eq]
  refine lt_of_le_of_ne (euclidNorm_nonneg _) (Ne.symm fun h0 ↦ ?_)
  have hmv : jacMatrix f z *ᵥ v = 0 := euclidNorm_eq_zero.mp h0
  rw [complexJacobian_def] at hJ
  have hv_zero : v = 0 := by
    have h := congrArg ((jacMatrix f z)⁻¹ *ᵥ ·) hmv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ] using h
  rw [hv_zero, euclidNorm_zero] at hv1
  exact zero_ne_one hv1

/-- Homogeneous lower distortion bound `minUnitJacNorm f z * |v| ≤ |Df(z) v|` for every
`v : Fin n → ℂ`. -/
theorem minUnitJacNorm_mul_euclidNorm_le {n : ℕ}
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (z v : Fin n → ℂ) :
    minUnitJacNorm f z * euclidNorm v ≤ euclidNorm (jacMatrix f z *ᵥ v) := by
  by_cases hv0 : v = 0
  · subst hv0
    simp
  · have hr_pos : 0 < euclidNorm v :=
      lt_of_le_of_ne (euclidNorm_nonneg v) (Ne.symm (euclidNorm_eq_zero.not.mpr hv0))
    let u : Fin n → ℂ := ((euclidNorm v)⁻¹ : ℝ) • v
    have hu_eq : u = (((euclidNorm v)⁻¹ : ℝ) : ℂ) • v := by ext i; simp [u]
    have hu1 : euclidNorm u = 1 := by
      rw [hu_eq, euclidNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    have hbdd : BddBelow ((fun w : Fin n → ℂ ↦ euclidNorm (jacMatrix f z *ᵥ w)) ''
        {w : Fin n → ℂ | euclidNorm w = 1}) :=
      ⟨0, by rintro _ ⟨w, _, rfl⟩; exact euclidNorm_nonneg _⟩
    have hle : minUnitJacNorm f z ≤ euclidNorm (jacMatrix f z *ᵥ u) := by
      rw [minUnitJacNorm_def]
      exact csInf_le hbdd ⟨u, hu1, rfl⟩
    have hscale : euclidNorm (jacMatrix f z *ᵥ u) =
        (euclidNorm v)⁻¹ * euclidNorm (jacMatrix f z *ᵥ v) := by
      rw [hu_eq, Matrix.mulVec_smul, euclidNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr_pos)]
    rw [hscale] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hr_pos.le
    have hrhs : (euclidNorm v)⁻¹ * euclidNorm (jacMatrix f z *ᵥ v) * euclidNorm v =
        euclidNorm (jacMatrix f z *ᵥ v) := by field_simp [hr_pos.ne']
    rwa [hrhs] at hmul

private lemma euclidNorm_mulVec_jacMatrix_polydiscMoebius_zero_ge {n : ℕ}
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) (u : Fin n → ℂ) :
    (1 - ‖z‖ ^ 2) * euclidNorm u ≤
      euclidNorm (jacMatrix (Complex.polydiscMoebius (-z)) 0 *ᵥ u) := by
  have ha : -z ∈ polydisk n := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  have hz_lt : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz_lt]
  rw [euclidNorm_def, euclidNorm_def, ← Real.sqrt_sq h1z2, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hzi : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
  have h1zi : 1 - ‖z‖ ^ 2 ≤ 1 - ‖z i‖ ^ 2 := by nlinarith [norm_nonneg (z i)]
  have hmv : (jacMatrix (Complex.polydiscMoebius (-z)) 0 *ᵥ u) i =
      ((1 - ‖z i‖ ^ 2 : ℝ) : ℂ) * u i := by
    rw [jacMatrix_polydiscMoebius ha (zero_mem_polydisk n), Matrix.mulVec_diagonal]
    simp only [Pi.zero_apply, mul_zero, sub_zero, one_pow, div_one, Pi.neg_apply, map_neg, neg_mul,
      mul_neg, neg_neg]
    congr 1
    rw [Complex.conj_mul']
    push_cast
    ring
  rw [hmv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h1z2.trans h1zi), mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1z2 h1zi 2) (sq_nonneg _)

private lemma cPartial_complexJacobian_polydiscMoebius_zero_div {n : ℕ}
    {a : Fin n → ℂ} (ha : a ∈ polydisk n) (k : Fin n) :
    cPartial k (complexJacobian (Complex.polydiscMoebius a)) 0 /
        complexJacobian (Complex.polydiscMoebius a) 0 =
      2 * starRingEnd ℂ (a k) := by
  let ψ := Complex.polydiscMoebius a
  have hψ_bih := isLocallyBiholomorphicOn_polydiscMoebius ha
  have hJ0_ne : complexJacobian ψ 0 ≠ 0 :=
    (isLocallyBiholomorphicOn_iff _ _).mp hψ_bih |>.2 0 (zero_mem_polydisk n)
  have hJ_at0 : DifferentiableAt ℂ (complexJacobian ψ) 0 :=
    (differentiableOn_complexJacobian (isOpen_polydisk n) hψ_bih.1).differentiableAt
      ((isOpen_polydisk n).mem_nhds (zero_mem_polydisk n))
  have hJ0_prod : complexJacobian ψ 0 = ∏ j : Fin n, (1 - starRingEnd ℂ (a j) * a j) := by
    rw [complexJacobian_def, jacMatrix_polydiscMoebius ha (zero_mem_polydisk n),
      Matrix.det_diagonal]
    simp
  have hev : (fun s : ℂ ↦ complexJacobian ψ (update (0 : Fin n → ℂ) k s)) =ᶠ[𝓝 0]
      fun s : ℂ ↦ complexJacobian ψ 0 * ((1 - starRingEnd ℂ (a k) * s) ^ 2)⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with s hs
    have hupd_mem : update (0 : Fin n → ℂ) k s ∈ polydisk n := by
      rw [mem_polydisk_iff]
      intro j
      by_cases hjk : j = k
      · subst hjk; simpa [mem_ball_zero_iff] using hs
      · simp [hjk]
    rw [complexJacobian_def, jacMatrix_polydiscMoebius ha hupd_mem, Matrix.det_diagonal, hJ0_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have herase : ∏ j ∈ Finset.univ.erase k,
        (1 - starRingEnd ℂ (a j) * a j) /
          (1 - starRingEnd ℂ (a j) * update (0 : Fin n → ℂ) k s j) ^ 2 =
        ∏ j ∈ Finset.univ.erase k, (1 - starRingEnd ℂ (a j) * a j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      simp [hjk]
    rw [herase, Function.update_self, div_eq_mul_inv]
    ring
  have hden_d : HasDerivAt (fun s : ℂ ↦ 1 - starRingEnd ℂ (a k) * s)
      (-starRingEnd ℂ (a k)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ (a k))).const_sub 1
  have hsq_d : HasDerivAt (fun s : ℂ ↦ (1 - starRingEnd ℂ (a k) * s) ^ 2)
      (-2 * starRingEnd ℂ (a k)) 0 := by
    refine (hden_d.pow 2).congr_deriv ?_
    ring
  have hinv_d : HasDerivAt (fun s : ℂ ↦ ((1 - starRingEnd ℂ (a k) * s) ^ 2)⁻¹)
      (2 * starRingEnd ℂ (a k)) 0 := by
    refine (hsq_d.inv (by norm_num)).congr_deriv ?_
    ring
  have hslice_d : HasDerivAt (fun s : ℂ ↦ complexJacobian ψ (update (0 : Fin n → ℂ) k s))
      (complexJacobian ψ 0 * (2 * starRingEnd ℂ (a k))) 0 :=
    (hinv_d.const_mul (complexJacobian ψ 0)).congr_of_eventuallyEq hev
  rw [cPartial_eq_deriv_update hJ_at0 k, Pi.zero_apply, hslice_d.deriv]
  exact mul_div_cancel_left₀ _ hJ0_ne

private lemma recenterMap_mem_polydiskFamily {n : ℕ} {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    let ψ := Complex.polydiscMoebius (-z)
    let M := (jacMatrix ψ 0)⁻¹ * (jacMatrix f z)⁻¹
    let g : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ M *ᵥ f (ψ w) + -(M *ᵥ f z)
    g ∈ polydiskFamily n (α + 2 * Real.sqrt 2 * ‖z‖) ∧
      (∀ w ∈ polydisk n,
        complexJacobian g w = M.det * (complexJacobian f (ψ w) * complexJacobian ψ w)) ∧
      M.det * (complexJacobian f z * complexJacobian ψ 0) = 1 := by
  intro ψ M g
  have hf' := mem_polydiskFamily_iff.mp hf
  have hf_bih : IsLocallyBiholomorphicOn f (polydisk n) := hf'.1
  have hf_bd : HasBoundedSchwarzian f α := by
    rw [hasBoundedSchwarzian_def]; exact ⟨hf'.2.2.2.1, hf'.2.2.2.2⟩
  have ha : -z ∈ polydisk n := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  have hψ0 : ψ 0 = z := by
    ext i
    simp [ψ, Complex.polydiscMoebius_apply]
  have hψ_bih := isLocallyBiholomorphicOn_polydiscMoebius ha
  have hDψ0_unit : IsUnit (jacMatrix ψ 0).det := hψ_bih.2 0 (zero_mem_polydisk n)
  have hDfz_unit : IsUnit (jacMatrix f z).det := hf_bih.2 z hz
  have hM_unit : IsUnit M.det := by
    dsimp only [M]
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hDψ0_unit).mul
      (Matrix.isUnit_nonsing_inv_det _ hDfz_unit)
  let b : Fin n → ℂ := -(M *ᵥ f z)
  let AL : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    { toLinearMap := M.mulVecLin
      cont := LinearMap.continuous_of_finiteDimensional _ }
  let T : (Fin n → ℂ) → (Fin n → ℂ) := fun y ↦ M *ᵥ y + b
  have hT_diff : Differentiable ℂ T := AL.differentiable.add (differentiable_const b)
  have hT_jac : ∀ y, jacMatrix T y = M := fun y ↦ by
    ext l m
    have hfd : HasFDerivAt T AL y := AL.hasFDerivAt.add_const b
    rw [jacMatrix_apply, cPartial_apply_coord (hT_diff y) l m, hfd.fderiv]
    simp [AL, Matrix.mulVec_single]
  let h : (Fin n → ℂ) → (Fin n → ℂ) := f ∘ ψ
  have hh_bih : IsLocallyBiholomorphicOn h (polydisk n) :=
    isLocallyBiholomorphicOn_comp (isOpen_polydisk n) (isOpen_polydisk n) hf_bih hψ_bih
      (mapsTo_polydisk_polydiscMoebius ha)
  have hg_diff : DifferentiableOn ℂ g (polydisk n) :=
    hT_diff.differentiableOn.comp hh_bih.1 (mapsTo_univ _ _)
  have hg_jac : ∀ w ∈ polydisk n, jacMatrix g w = M * (jacMatrix f (ψ w) * jacMatrix ψ w) := by
    intro w hw
    have hψ_at : DifferentiableAt ℂ ψ w :=
      hψ_bih.1.differentiableAt ((isOpen_polydisk n).mem_nhds hw)
    have hf_at : DifferentiableAt ℂ f (ψ w) :=
      hf_bih.1.differentiableAt ((isOpen_polydisk n).mem_nhds
        (mapsTo_polydisk_polydiscMoebius ha hw))
    have hh_at : DifferentiableAt ℂ h w := hf_at.comp w hψ_at
    have h1 : jacMatrix (T ∘ h) w = jacMatrix T (h w) * jacMatrix h w :=
      jacMatrix_comp (hT_diff (h w)) hh_at
    have h2 : jacMatrix h w = jacMatrix f (ψ w) * jacMatrix ψ w :=
      jacMatrix_comp hf_at hψ_at
    rw [hT_jac (h w), h2] at h1
    exact h1
  have hg_J : ∀ w ∈ polydisk n,
      complexJacobian g w = M.det * (complexJacobian f (ψ w) * complexJacobian ψ w) := by
    intro w hw
    rw [complexJacobian_def, hg_jac w hw, Matrix.det_mul M, Matrix.det_mul (jacMatrix f (ψ w)),
      ← complexJacobian_def, ← complexJacobian_def]
  have hg_jac0 : jacMatrix g 0 = 1 := by
    rw [hg_jac 0 (zero_mem_polydisk n), hψ0]
    dsimp only [M]
    calc (jacMatrix ψ 0)⁻¹ * (jacMatrix f z)⁻¹ * (jacMatrix f z * jacMatrix ψ 0)
        = (jacMatrix ψ 0)⁻¹ * ((jacMatrix f z)⁻¹ * jacMatrix f z) * jacMatrix ψ 0 := by
            simp only [Matrix.mul_assoc]
      _ = (jacMatrix ψ 0)⁻¹ * jacMatrix ψ 0 := by
            rw [Matrix.nonsing_inv_mul _ hDfz_unit, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hDψ0_unit
  have hM_det_inv : M.det * (complexJacobian f z * complexJacobian ψ 0) = 1 := by
    have h0 := hg_J 0 (zero_mem_polydisk n)
    rw [hψ0, complexJacobian_def g 0, hg_jac0, Matrix.det_one] at h0
    exact h0.symm
  have hg_bih : IsLocallyBiholomorphicOn g (polydisk n) := by
    rw [isLocallyBiholomorphicOn_iff]
    refine ⟨hg_diff, fun w hw ↦ ?_⟩
    rw [hg_J w hw]
    exact mul_ne_zero hM_unit.ne_zero (mul_ne_zero
      ((isLocallyBiholomorphicOn_iff _ _).mp hf_bih |>.2 (ψ w)
        (mapsTo_polydisk_polydiscMoebius ha hw))
      ((isLocallyBiholomorphicOn_iff _ _).mp hψ_bih |>.2 w hw))
  have hh_op := schwarzianOpNorm_comp_polydiscMoebius_le hf_bih hf_bd ha
  rw [norm_neg] at hh_op
  have hh_qbd := (hasSchwarzianBound_iff h (α + 2 * Real.sqrt 2 * ‖z‖)).mp hh_op
  have hg_mem : g ∈ polydiskFamily n (α + 2 * Real.sqrt 2 * ‖z‖) := by
    rw [mem_polydiskFamily_iff_bound]
    refine ⟨hg_bih, by simp [g, hψ0], hg_jac0, hh_qbd.1, fun w hw v ↦ ?_⟩
    have hquad_eq : schwarzianQuad g w v = schwarzianQuad h w v := by
      ext k
      rw [schwarzianQuad_apply_eq_sum, schwarzianQuad_apply_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hlin := schwarzianCoeff_linear_comp (isOpen_polydisk n) hh_bih hM_unit b hw k i j
      simpa only [g, b, h, Function.comp_apply] using congrArg (v i * v j * ·) hlin
    rw [hquad_eq]
    exact hh_qbd.2 w hw v
  exact ⟨hg_mem, hg_J, hM_det_inv⟩

private lemma norm_cGrad_complexJacobian_le_of_mem_polydiskFamily {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    let β : ℝ := α + 2 * Real.sqrt 2 * ‖z‖
    ‖cGrad (complexJacobian f) z‖ ≤
      (familyOrder n β + 2 * ‖z‖) / (1 - ‖z‖ ^ 2) * ‖complexJacobian f z‖ := by
  intro β
  have hf_bih : IsLocallyBiholomorphicOn f (polydisk n) := (mem_polydiskFamily_iff.mp hf).1
  have hα : 0 ≤ α := (mem_polydiskFamily_iff_bound.mp hf).2.2.2.1
  have hz_lt : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz_lt]
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  have ha : -z ∈ polydisk n := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  let ψ := Complex.polydiscMoebius (-z)
  have hψ0 : ψ 0 = z := by ext i; simp [ψ, Complex.polydiscMoebius_apply]
  have hψ_bih := isLocallyBiholomorphicOn_polydiscMoebius ha
  have hDψ0_unit : IsUnit (jacMatrix ψ 0).det := hψ_bih.2 0 (zero_mem_polydisk n)
  have hDfz_unit : IsUnit (jacMatrix f z).det := hf_bih.2 z hz
  let M := (jacMatrix ψ 0)⁻¹ * (jacMatrix f z)⁻¹
  let g : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ M *ᵥ f (ψ w) + -(M *ᵥ f z)
  obtain ⟨hg_mem, hg_J, hM_det_inv⟩ := recenterMap_mem_polydiskFamily hf hz
  have h36 := theorem36_finite_order_and_covering hn hβ_nn
  have hrhs_nn : 0 ≤ (familyOrder n β + 2 * ‖z‖) / (1 - ‖z‖ ^ 2) * ‖complexJacobian f z‖ :=
    mul_nonneg (div_nonneg (add_nonneg (familyOrder_nonneg n β) (by positivity)) h1z2_pos.le)
      (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun k ↦ ?_
  have hJfz_ne : complexJacobian f z ≠ 0 := by rw [complexJacobian_def]; exact hDfz_unit.ne_zero
  have hJψ0_ne : complexJacobian ψ 0 ≠ 0 := by rw [complexJacobian_def]; exact hDψ0_unit.ne_zero
  have hψ_at0 : DifferentiableAt ℂ ψ 0 :=
    hψ_bih.1.differentiableAt ((isOpen_polydisk n).mem_nhds (zero_mem_polydisk n))
  have hJf_atz : DifferentiableAt ℂ (complexJacobian f) z :=
    (differentiableOn_complexJacobian (isOpen_polydisk n) hf_bih.1).differentiableAt
      ((isOpen_polydisk n).mem_nhds hz)
  have hJψ_at0 : DifferentiableAt ℂ (complexJacobian ψ) 0 :=
    (differentiableOn_complexJacobian (isOpen_polydisk n) hψ_bih.1).differentiableAt
      ((isOpen_polydisk n).mem_nhds (zero_mem_polydisk n))
  have hev : complexJacobian g =ᶠ[𝓝 (0 : Fin n → ℂ)]
      fun w ↦ M.det * ((complexJacobian f ∘ ψ) w * complexJacobian ψ w) := by
    filter_upwards [(isOpen_polydisk n).mem_nhds (zero_mem_polydisk n)] with w hw
    exact hg_J w hw
  have hJf_ψ0 : DifferentiableAt ℂ (complexJacobian f) (ψ 0) := by rwa [hψ0]
  have hcomp_k : cPartial k (complexJacobian f ∘ ψ) 0 =
      ((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) * cPartial k (complexJacobian f) z := by
    rw [cPartial_comp hJf_ψ0 hψ_at0 k, hψ0]
    calc ∑ l : Fin n, cPartial k (fun w ↦ ψ w l) 0 • cPartial l (complexJacobian f) z
        = ∑ l : Fin n, jacMatrix ψ 0 l k * cPartial l (complexJacobian f) z := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← jacMatrix_apply, smul_eq_mul]
      _ = ∑ l : Fin n, (if l = k then (1 - starRingEnd ℂ ((-z) l) * (-z) l) else 0) *
            cPartial l (complexJacobian f) z := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [jacMatrix_polydiscMoebius ha (zero_mem_polydisk n), Matrix.diagonal_apply]
            by_cases hlk : l = k <;> simp [hlk]
      _ = (1 - starRingEnd ℂ (z k) * z k) * cPartial k (complexJacobian f) z := by simp
      _ = ((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) * cPartial k (complexJacobian f) z := by
            rw [Complex.conj_mul']; push_cast; ring
  have hdJg_eq : cPartial k (complexJacobian g) 0 =
      ((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) * (cPartial k (complexJacobian f) z / complexJacobian f z) +
        cPartial k (complexJacobian ψ) 0 / complexJacobian ψ 0 := by
    rw [cPartial_def, hev.fderiv_eq, ← cPartial_def, cPartial_const_mul,
      cPartial_mul (hJf_ψ0.comp 0 hψ_at0) hJψ_at0 k, Function.comp_apply, hψ0, hcomp_k]
    field_simp [hJfz_ne, hJψ0_ne]
    linear_combination
      (((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) * cPartial k (complexJacobian f) z * complexJacobian ψ 0 +
        complexJacobian f z * cPartial k (complexJacobian ψ) 0) * hM_det_inv
  rw [cPartial_complexJacobian_polydiscMoebius_zero_div ha k] at hdJg_eq
  have hzk_le : ‖z k‖ ≤ ‖z‖ := norm_le_pi_norm z k
  have h1zk_ge : 1 - ‖z‖ ^ 2 ≤ 1 - ‖z k‖ ^ 2 := by nlinarith [norm_nonneg (z k)]
  have hJg_k_le : ‖cPartial k (complexJacobian g) 0‖ ≤ familyOrder n β := by
    rw [← cGrad_apply]
    exact (norm_apply_le_euclidNorm (cGrad (complexJacobian g) 0) k).trans
      (euclidNorm_cGrad_complexJacobian_le_familyOrder hg_mem h36.1.1)
  have h2ak_le : ‖2 * starRingEnd ℂ ((-z) k)‖ ≤ 2 * ‖z‖ := by
    rw [norm_mul, Pi.neg_apply, map_neg, norm_neg, Complex.norm_conj, Complex.norm_ofNat]
    linarith
  have hdiff_eq : ((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) *
      (cPartial k (complexJacobian f) z / complexJacobian f z) =
      cPartial k (complexJacobian g) 0 - 2 * starRingEnd ℂ ((-z) k) := by
    linear_combination -hdJg_eq
  have hnorm_lhs : (1 - ‖z‖ ^ 2) * (‖cPartial k (complexJacobian f) z‖ /
      ‖complexJacobian f z‖) ≤ familyOrder n β + 2 * ‖z‖ := by
    calc (1 - ‖z‖ ^ 2) * (‖cPartial k (complexJacobian f) z‖ / ‖complexJacobian f z‖)
        ≤ (1 - ‖z k‖ ^ 2) * (‖cPartial k (complexJacobian f) z‖ / ‖complexJacobian f z‖) :=
          mul_le_mul_of_nonneg_right h1zk_ge (div_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) *
            (cPartial k (complexJacobian f) z / complexJacobian f z)‖ := by
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (h1z2_pos.le.trans h1zk_ge)]
      _ = ‖cPartial k (complexJacobian g) 0 - 2 * starRingEnd ℂ ((-z) k)‖ := by rw [hdiff_eq]
      _ ≤ ‖cPartial k (complexJacobian g) 0‖ + ‖2 * starRingEnd ℂ ((-z) k)‖ :=
          norm_sub_le _ _
      _ ≤ familyOrder n β + 2 * ‖z‖ := add_le_add hJg_k_le h2ak_le
  rw [cGrad_apply]
  have hJfz_pos : 0 < ‖complexJacobian f z‖ := norm_pos_iff.mpr hJfz_ne
  have hmul := mul_le_mul_of_nonneg_right hnorm_lhs hJfz_pos.le
  have hcancel : (1 - ‖z‖ ^ 2) * (‖cPartial k (complexJacobian f) z‖ / ‖complexJacobian f z‖) *
      ‖complexJacobian f z‖ = (1 - ‖z‖ ^ 2) * ‖cPartial k (complexJacobian f) z‖ := by
    field_simp [hJfz_pos.ne']
  rw [hcancel] at hmul
  rw [div_mul_eq_mul_div, le_div_iff₀ h1z2_pos]
  linarith [hmul]

/-- For `2 ≤ n`, any mapping `f ∈ polydiskFamily n α`, and any `z ∈ polydisk n`, setting
`β = α + 2 √2 ‖z‖`:
(1) `f '' polydisk n` contains the Euclidean ball around `f z` of radius
`(1 / 2) * (1 - ‖z‖) * minUnitJacNorm f z * coveringRadius n β` (and in fact the larger radius
`(1 / 2) * (1 - ‖z‖ ^ 2) * minUnitJacNorm f z * coveringRadius n β`), and
(2) the `ℓ^∞` norm of the Jacobian gradient satisfies
`‖cGrad (complexJacobian f) z‖ ≤
  (familyOrder n β + 2 * ‖z‖) / (1 - ‖z‖ ^ 2) * ‖complexJacobian f z‖`. -/
theorem theorem312_covering_and_log_jacobian_grad {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    let β : ℝ := α + 2 * Real.sqrt 2 * ‖z‖
    {w : Fin n → ℂ |
        euclidNorm (w - f z) <
          (1 / 2) * (1 - ‖z‖) * minUnitJacNorm f z * coveringRadius n β} ⊆
      f '' polydisk n ∧
    {w : Fin n → ℂ |
        euclidNorm (w - f z) <
          (1 / 2) * (1 - ‖z‖ ^ 2) * minUnitJacNorm f z * coveringRadius n β} ⊆
      f '' polydisk n ∧
    ‖cGrad (complexJacobian f) z‖ ≤
      (familyOrder n β + 2 * ‖z‖) / (1 - ‖z‖ ^ 2) * ‖complexJacobian f z‖ := by
  intro β
  have hn1 : 1 ≤ n := by omega
  have hf_bih : IsLocallyBiholomorphicOn f (polydisk n) := (mem_polydiskFamily_iff.mp hf).1
  have hα : 0 ≤ α := (mem_polydiskFamily_iff_bound.mp hf).2.2.2.1
  have hz_lt : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz_lt]
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  have ha : -z ∈ polydisk n := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  let ψ := Complex.polydiscMoebius (-z)
  have hψ_bih := isLocallyBiholomorphicOn_polydiscMoebius ha
  let Dψ0 := jacMatrix ψ 0
  let Dfz := jacMatrix f z
  have hDψ0_unit : IsUnit Dψ0.det := hψ_bih.2 0 (zero_mem_polydisk n)
  have hDfz_unit : IsUnit Dfz.det := hf_bih.2 z hz
  have hη_pos : 0 < minUnitJacNorm f z := by
    refine minUnitJacNorm_pos hn1 ?_
    rw [complexJacobian_def]; exact hDfz_unit
  let M := Dψ0⁻¹ * Dfz⁻¹
  have hinv_mul : Dfz * Dψ0 * M = 1 := by
    dsimp only [M]
    calc Dfz * Dψ0 * (Dψ0⁻¹ * Dfz⁻¹)
        = Dfz * (Dψ0 * Dψ0⁻¹) * Dfz⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Dfz * Dfz⁻¹ := by rw [Matrix.mul_nonsing_inv _ hDψ0_unit, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hDfz_unit
  let g : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ M *ᵥ f (ψ w) + -(M *ᵥ f z)
  obtain ⟨hg_mem, _, _⟩ := recenterMap_mem_polydiskFamily hf hz
  have h36 := theorem36_finite_order_and_covering hn hβ_nn
  have hcov_sq : {w : Fin n → ℂ |
      euclidNorm (w - f z) <
        (1 / 2) * (1 - ‖z‖ ^ 2) * minUnitJacNorm f z * coveringRadius n β} ⊆
      f '' polydisk n := by
    intro w hw
    let u : Fin n → ℂ := M *ᵥ (w - f z)
    have hrec_u : Dfz *ᵥ (Dψ0 *ᵥ u) = w - f z := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
    have hlow1 : minUnitJacNorm f z * euclidNorm (Dψ0 *ᵥ u) ≤ euclidNorm (w - f z) := by
      simpa only [Dfz, hrec_u] using minUnitJacNorm_mul_euclidNorm_le f z (Dψ0 *ᵥ u)
    have hlow2 : (1 - ‖z‖ ^ 2) * euclidNorm u ≤ euclidNorm (Dψ0 *ᵥ u) :=
      euclidNorm_mulVec_jacMatrix_polydiscMoebius_zero_ge hz u
    have hprod_pos : 0 < (1 - ‖z‖ ^ 2) * minUnitJacNorm f z := mul_pos h1z2_pos hη_pos
    have hu_lt : euclidNorm u < coveringRadius n β / 2 := by
      have hle : ((1 - ‖z‖ ^ 2) * minUnitJacNorm f z) * euclidNorm u ≤ euclidNorm (w - f z) := by
        calc ((1 - ‖z‖ ^ 2) * minUnitJacNorm f z) * euclidNorm u
            = minUnitJacNorm f z * ((1 - ‖z‖ ^ 2) * euclidNorm u) := by ring
          _ ≤ minUnitJacNorm f z * euclidNorm (Dψ0 *ᵥ u) :=
              mul_le_mul_of_nonneg_left hlow2 hη_pos.le
          _ ≤ euclidNorm (w - f z) := hlow1
      have hw' : euclidNorm (w - f z) <
          ((1 - ‖z‖ ^ 2) * minUnitJacNorm f z) * (coveringRadius n β / 2) := by
        have hmem : euclidNorm (w - f z) <
            (1 / 2) * (1 - ‖z‖ ^ 2) * minUnitJacNorm f z * coveringRadius n β := hw
        linarith
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hw') hprod_pos.le
    obtain ⟨ξ, hξ, hgξ⟩ := h36.2.2 g hg_mem hu_lt
    have hgξ_sub : M *ᵥ (f (ψ ξ) - f z) = u := by
      rw [Matrix.mulVec_sub, sub_eq_add_neg]
      exact hgξ
    have hfw : f (ψ ξ) = w := by
      have h1 := congrArg (fun v ↦ Dfz *ᵥ (Dψ0 *ᵥ v)) hgξ_sub
      have hlhs : Dfz *ᵥ (Dψ0 *ᵥ (M *ᵥ (f (ψ ξ) - f z))) = f (ψ ξ) - f z := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
      rw [hlhs, hrec_u] at h1
      exact sub_left_injective h1
    exact ⟨ψ ξ, mapsTo_polydisk_polydiscMoebius ha hξ, hfw⟩
  have hcov_lin : {w : Fin n → ℂ |
      euclidNorm (w - f z) <
        (1 / 2) * (1 - ‖z‖) * minUnitJacNorm f z * coveringRadius n β} ⊆
      f '' polydisk n := by
    intro w hw
    have hw' : euclidNorm (w - f z) <
        (1 / 2) * (1 - ‖z‖) * minUnitJacNorm f z * coveringRadius n β := hw
    have h1z_le : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, h1z_pos]
    have hs0_nn : 0 ≤ coveringRadius n β := (coveringRadius_pos hβ_nn).le
    have hrad_le : (1 / 2) * (1 - ‖z‖) * minUnitJacNorm f z * coveringRadius n β ≤
        (1 / 2) * (1 - ‖z‖ ^ 2) * minUnitJacNorm f z * coveringRadius n β :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1z_le (by positivity)) hη_pos.le)
        hs0_nn
    exact hcov_sq (show w ∈ {v | euclidNorm (v - f z) <
      (1 / 2) * (1 - ‖z‖ ^ 2) * minUnitJacNorm f z * coveringRadius n β} from
      lt_of_lt_of_le hw' hrad_le)
  exact ⟨hcov_lin, hcov_sq, norm_cGrad_complexJacobian_le_of_mem_polydiskFamily hn hf hz⟩

end Papers.arxiv_2208_06934

end
