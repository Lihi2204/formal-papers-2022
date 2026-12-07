module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ebraheem Aldahham, Lehel Banjai, "A
   modified convolution quadrature combined with the method of fundamental solutions and
   Galerkin BEM for acoustic scattering", arXiv:2203.00996, https://arxiv.org/abs/2203.00996.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00996.ModifiedSystem

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Contour Integrals, Parallel FFT Implementation, Conjugate Symmetry, and Decoupled Feasibility

Formalizes the second half of Section 6 ("Fully discrete system and algorithmic implementation") of
Aldahham and Banjai (`arXiv:2203.00996v1`, lines 439–487) under standard Lean axioms, building on
`Papers/arxiv_2203_00996/ModifiedSystem.lean`.

## Main declarations

- Cauchy circle and periodic integrals & trapezoidal $\mathcal{O}(\lambda^{N+1})$ weight bounds:
  `modSystemWeightInt`, `modSystemWeightInt_apply_eq_integrals`, `primRootOfUnity`,
  `sum_primRootOfUnity_zpow`, `approxModSystemWeight`,
  `norm_approxModSystemWeight_sub_le_of_closedBall`, `norm_approxModSystemWeight_sub_le_of_ball`,
  `isBigO_approxModSystemWeight_sub`.
- Scaled DFT/IDFT & decoupled parallel FFT algorithm: `scaledDFT`, `scaledIDFT`,
  `scaledIDFT_scaledDFT`, `scaledDFT_scaledIDFT`, `approxModSystemConv`,
  `approxModSystemConv_eq_scaledIDFT`, `SolvesDecoupledFreqSystem`,
  `SolvesDecoupledFreqLeastSquares`, `approxModSystemConv_eq_iff_solvesDecoupledFreqSystem`,
  `approxModSystemConv_scaledIDFT_eq_of_decoupled`, `exists_solvesDecoupledFreqLeastSquares`,
  `sum_norm_sq_scaledDFT`, `solvesDecoupledFreqLeastSquares_iff_weighted_time_min`.
- Conjugate symmetry of the decoupled linear systems: `conj_bdf2Symbol`, `conj_trapezoidalSymbol`,
  `conj_besselK`, `conj_laplaceWaveKernel3D`, `conj_laplaceWaveKernel2D`, `conj_mfsMatrix3D_apply`,
  `conj_mfsMatrix2D_apply`, `conj_galerkinMatrix3D_apply`, `conj_galerkinMatrix2D_apply`,
  `scaledFreqPoint_sub_eq_conj`, `modSystemGenMatrix_sub_eq_map_conj`, `scaledDFT_sub_eq_conj`,
  `decoupledFreqSystem_conj_symm`, `conjugateFreqExtend`,
  `solvesDecoupledFreqSystem_conjugateFreqExtend`,
  `solvesDecoupledFreqLeastSquares_conjugateFreqExtend`.
- Small-$\Delta t$ decoupled feasibility witness & operator error bounds:
  `existsUnique_solvesDecoupledFreqSystem_of_isUnit`, `isUnit_modSystemGenMatrix_mfs3D_fin_one`,
  `isUnit_decoupledMatrix_unitSphereOriginMFSConfig_bdf2`,
  `isUnit_decoupledMatrix_unitSphereOriginMFSConfig_trapezoidal`,
  `decoupledFeasibility_unitSphereOriginMFSConfig`, `approxModSystemWeight_eq_exact_of_support`,
  `norm_approxModSystemConv_sub_modSystemConv_le`.

## Source correspondence

- Section 6 (`arXiv:2203.00996v1`, Eq. (6.6), lines 439–456): Cauchy circle and
  $[0, 1]$ periodic integral representations of $\widetilde{\omega}_j$, composite trapezoidal /
  inverse-DFT weight approximation, and $\mathcal{O}(\lambda^{N+1})$ error bounds.
- Section 6 (`arXiv:2203.00996v1`, Eq. (6.7), lines 457–478): zero-extended negative
  indices $j \in [-N, -1]$, scaled DFT/IDFT diagonalization into $N + 1$ decoupled linear systems,
  and conjugate symmetry between modes $k$ and $N + 1 - k$ for $1 \le k \le N$.
- Remark 6.1 (`arXiv:2203.00996v1`, line 485): invertibility and unique solvability of the
  decoupled frequency-domain systems even when $\Delta t < \min_{i, j} r_{i, j}$ causes MOT
  time-stepping to degenerate ($\widetilde{\omega}_0 = 0$).

## Formalization Notes

None in the contour-integral and parallel FFT statements formalized in this module; see
`Papers/arxiv_2203_00996/ModifiedSystem.lean` for the Remark 6.1 (line 482) subscript erratum.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_00996

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Asymptotics ComplexOrder ContDiff Matrix Real

/-! ### Cauchy Circle Integral, Periodic Integral, and Trapezoidal FFT Weight Approximation -/

/-- Zero-extended integer-indexed modified matrix CQ weights $\widetilde{\omega}_j$ ($j \in
\mathbb{Z}$), equal to $0$ for $j < 0$ and `modSystemWeight V δ dt r j.toNat` for $j \ge 0$. -/
@[expose]
def modSystemWeightInt {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (j : ℤ) : Matrix (Fin M) (Fin K) ℂ :=
  if j < 0 then 0 else modSystemWeight V δ dt r j.toNat

/-- Definitional unfolding of `modSystemWeightInt`. -/
theorem modSystemWeightInt_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (j : ℤ) :
    modSystemWeightInt V δ dt r j = if j < 0 then 0 else modSystemWeight V δ dt r j.toNat := rfl

/-- Causal vanishing of `modSystemWeightInt` for $j < 0$. -/
@[simp, grind =]
theorem modSystemWeightInt_of_neg {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) {j : ℤ} (hj : j < 0) : modSystemWeightInt V δ dt r j = 0 := by
  rw [modSystemWeightInt_def]; split_ifs; rfl

/-- Nonnegative-index evaluation of `modSystemWeightInt`. -/
@[simp, grind =]
theorem modSystemWeightInt_of_nonneg {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) {j : ℤ} (hj : 0 ≤ j) :
    modSystemWeightInt V δ dt r j = modSystemWeight V δ dt r j.toNat := by
  rw [modSystemWeightInt_def]; split_ifs with h
  · linarith
  · rfl

/-- Natural-number index specialization of `modSystemWeightInt`. -/
@[grind =]
theorem modSystemWeightInt_natCast {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (n : ℕ) :
    modSystemWeightInt V δ dt r (n : ℤ) = modSystemWeight V δ dt r n := by
  rw [modSystemWeightInt_of_nonneg V δ dt r (Int.natCast_nonneg n), Int.toNat_natCast]

private lemma circleIntegral_eq_periodic_intervalIntegral (F : ℂ → ℂ) {lam : ℝ} (hlam : 0 < lam)
    (j : ℤ) : (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, lam), F ζ * ζ ^ (-j - 1) =
      (lam : ℂ) ^ (-j) * ∫ θ in (0 : ℝ)..1,
        F ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (θ : ℂ)) := by
  let H : ℝ → ℂ := fun φ ↦
    F ((lam : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
      Complex.exp (-((j : ℂ) * (φ : ℂ) * Complex.I))
  have hcomp : (∫ θ in (0 : ℝ)..1,
      F ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (θ : ℂ))) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), H φ := by
    have hrew : (fun θ : ℝ ↦ F ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (θ : ℂ))) =
        fun θ ↦ H (2 * Real.pi * θ) := by
      ext θ; dsimp [H]
      have ha : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
          ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hb : -2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (θ : ℂ) =
          -((j : ℂ) * ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [ha, hb]
    rw [hrew, intervalIntegral.integral_comp_mul_left H Real.two_pi_pos.ne',
      mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv]
  rw [hcomp, ← mul_assoc, ← intervalIntegral.integral_const_mul, circleIntegral,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  simp only [deriv_circleMap, circleMap_zero, smul_eq_mul, H]
  set ζ : ℂ := (lam : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hζ_ne : ζ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') (Complex.exp_ne_zero _)
  have hpow1 : ζ * ζ ^ (-j - 1) = ζ ^ (-j) := by
    rw [← zpow_one_add₀ hζ_ne]; congr 1; omega
  have hpow2 : ζ ^ (-j) = (lam : ℂ) ^ (-j) * Complex.exp (-((j : ℂ) * (φ : ℂ) * Complex.I)) := by
    dsimp [ζ]; rw [mul_zpow, ← Complex.exp_int_mul]; congr 2; push_cast; ring
  have hI : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (ζ * Complex.I * (F ζ * ζ ^ (-j - 1))) =
      (2 * (Real.pi : ℂ))⁻¹ * F ζ * (ζ * ζ ^ (-j - 1)) := by
    rw [mul_inv_rev, inv_I]; ring_nf; rw [Complex.I_sq]; ring
  rw [hI, hpow1, hpow2]; push_cast; ring

/-- **Cauchy circle and periodic integral representations of `modSystemWeightInt` for all
$j \in \mathbb{Z}$** (including $j < 0$, where both integrals vanish). -/
theorem modSystemWeightInt_apply_eq_integrals {M K : ℕ} {V : ℂ → Matrix (Fin M) (Fin K) ℂ}
    {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin K → ℝ} {i : Fin M} {k : Fin K}
    (hdiff : DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i k) (Metric.ball 0 1))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (j : ℤ) :
    modSystemWeightInt V δ dt r j i k = (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, lam), modSystemGenMatrix V δ dt r ζ i k * ζ ^ (-j - 1) ∧
      modSystemWeightInt V δ dt r j i k = (lam : ℂ) ^ (-j) * ∫ θ in (0 : ℝ)..1,
        modSystemGenMatrix V δ dt r
            ((lam : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) i k *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (θ : ℂ)) := by
  let F : ℂ → ℂ := fun ζ ↦ modSystemGenMatrix V δ dt r ζ i k
  have hcauchy : modSystemWeightInt V δ dt r j i k =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, lam), F ζ * ζ ^ (-j - 1) := by
    rcases lt_or_ge j 0 with hj | hj
    · rw [modSystemWeightInt_of_neg V δ dt r hj, Matrix.zero_apply]
      let m : ℕ := (-j - 1).toNat
      have hm : (m : ℤ) = -j - 1 := Int.toNat_of_nonneg (by omega)
      have hG : DifferentiableOn ℂ (fun ζ ↦ F ζ * ζ ^ m) (Metric.ball 0 1) :=
        hdiff.mul (differentiable_pow m).differentiableOn
      have hcongr : (∮ ζ in C(0, lam), F ζ * ζ ^ (-j - 1)) = ∮ ζ in C(0, lam), F ζ * ζ ^ m :=
        circleIntegral.integral_congr hlam0.le fun ζ _ ↦ by rw [← hm, zpow_natCast]
      have hzero : (∮ ζ in C(0, lam), F ζ * ζ ^ m) = 0 :=
        Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hlam0.le
          Set.countable_empty (hG.continuousOn.mono (Metric.closedBall_subset_ball hlam1))
          fun z hz ↦ hG.differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hlam1.le hz.1))
      rw [hcongr, hzero, mul_zero]
    · rw [modSystemWeightInt_of_nonneg V δ dt r hj, modSystemWeight_apply_eq_iteratedDeriv]
      set n : ℕ := j.toNat
      have hn : (n : ℤ) = j := Int.toNat_of_nonneg hj
      have hc := (hdiff.mono
        (Metric.closedBall_subset_ball hlam1)).circleIntegral_one_div_sub_center_pow_smul hlam0 n
      simp only [sub_zero, smul_eq_mul] at hc
      have hcongr : (∮ ζ in C(0, lam), F ζ * ζ ^ (-j - 1)) =
          ∮ ζ in C(0, lam), 1 / ζ ^ (n + 1) * F ζ :=
        circleIntegral.integral_congr hlam0.le fun ζ _ ↦ by
          have hexp : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [← hn, hexp, zpow_neg, zpow_natCast, one_div, mul_comm]
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      dsimp only [F] at hcongr ⊢
      rw [hcongr, hc]; field_simp [hpi, Nat.factorial_ne_zero n]
  exact ⟨hcauchy, hcauchy.trans (circleIntegral_eq_periodic_intervalIntegral F hlam0 j)⟩

/-- Primitive $(N + 1)$-st complex root of unity
$\zeta_{N + 1} = \exp\left(\frac{2\pi i}{N + 1}\right)$. -/
@[expose]
def primRootOfUnity (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N + 1 : ℂ))

/-- Definitional unfolding of `primRootOfUnity`. -/
theorem primRootOfUnity_def (N : ℕ) :
    primRootOfUnity N = Complex.exp (2 * Real.pi * Complex.I / (N + 1 : ℂ)) := rfl

/-- Nonvanishing of `primRootOfUnity N`. -/
@[simp]
theorem primRootOfUnity_ne_zero (N : ℕ) : primRootOfUnity N ≠ 0 := Complex.exp_ne_zero _

/-- Unit modulus `‖primRootOfUnity N‖ = 1`. -/
@[simp, grind =]
theorem norm_primRootOfUnity (N : ℕ) : ‖primRootOfUnity N‖ = 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I / (N + 1 : ℂ) =
      (((2 * Real.pi / (N + 1 : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [primRootOfUnity_def, harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Periodicity `primRootOfUnity N ^ (N + 1) = 1`. -/
@[simp, grind =]
theorem primRootOfUnity_pow_succ (N : ℕ) : primRootOfUnity N ^ (N + 1) = 1 := by
  have hN : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have harg : ((N + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((N : ℂ) + 1)) =
      2 * (Real.pi : ℂ) * Complex.I := by push_cast; field_simp [hN]
  rw [primRootOfUnity_def, ← Complex.exp_nat_mul, harg, Complex.exp_two_pi_mul_I]

/-- Integer-power formula for `primRootOfUnity N`. -/
theorem primRootOfUnity_zpow (N : ℕ) (m : ℤ) :
    primRootOfUnity N ^ m = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N + 1 : ℂ)) := by
  rw [primRootOfUnity_def, ← Complex.exp_int_mul]; congr 1; ring

/-- **Discrete root-of-unity orthogonality**:
$\sum_{\ell = 0}^N (\zeta_{N+1}^m)^\ell = N + 1$ if $(N + 1) \mid m$, and $0$ otherwise. -/
theorem sum_primRootOfUnity_zpow (N : ℕ) (m : ℤ) :
    ∑ l ∈ Finset.range (N + 1), (primRootOfUnity N ^ m) ^ l =
      if ((N + 1 : ℤ) ∣ m) then (N + 1 : ℂ) else 0 := by
  split_ifs with hdvd
  · obtain ⟨d, rfl⟩ := hdvd
    have hcast : ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) := by push_cast; rfl
    have h1 : primRootOfUnity N ^ (((N : ℤ) + 1) * d) = 1 := by
      rw [zpow_mul, hcast, zpow_natCast, primRootOfUnity_pow_succ, one_zpow]
    simp [h1]
  · set q : ℂ := primRootOfUnity N ^ m
    have hq1 : q ≠ 1 := fun hq ↦ by
      dsimp [q] at hq
      obtain ⟨d, hd⟩ := Complex.exp_eq_one_iff.mp (primRootOfUnity_zpow N m ▸ hq)
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hN : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      have hmC : (m : ℂ) = ((N : ℂ) + 1) * (d : ℂ) :=
        mul_left_cancel₀ h2pi (by linear_combination (div_eq_iff hN).mp hd)
      exact hdvd ⟨d, by exact_mod_cast hmC⟩
    have hqN : q ^ (N + 1) = 1 := by
      dsimp [q]
      rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast,
        primRootOfUnity_pow_succ, one_zpow]
    rw [geom_sum_eq hq1, hqN, sub_self, zero_div]

/-- Composite trapezoidal / inverse-DFT approximation of the modified CQ weight matrix:
$\widetilde{\omega}_j^{\lambda, N} = \frac{\lambda^{-j}}{N + 1} \sum_{\ell = 0}^N
\widetilde{V}(\lambda \zeta_{N + 1}^{-\ell}) \zeta_{N + 1}^{\ell j}$. -/
@[expose]
def approxModSystemWeight {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (lam : ℝ) (N : ℕ) (j : ℤ) : Matrix (Fin M) (Fin K) ℂ :=
  ((lam : ℂ) ^ (-j) / (N + 1 : ℂ)) • ∑ l ∈ Finset.range (N + 1),
    (primRootOfUnity N ^ ((l : ℤ) * j)) •
      modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ)))

/-- Definitional unfolding of `approxModSystemWeight`. -/
theorem approxModSystemWeight_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (lam : ℝ) (N : ℕ) (j : ℤ) :
    approxModSystemWeight V δ dt r lam N j = ((lam : ℂ) ^ (-j) / (N + 1 : ℂ)) •
      ∑ l ∈ Finset.range (N + 1), (primRootOfUnity N ^ ((l : ℤ) * j)) •
        modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) := rfl

/-- Entrywise scalar formula for `approxModSystemWeight`. -/
@[simp, grind =]
theorem approxModSystemWeight_apply {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (lam : ℝ) (N : ℕ) (j : ℤ) (i : Fin M) (k : Fin K) :
    approxModSystemWeight V δ dt r lam N j i k = ((lam : ℂ) ^ (-j) / (N + 1 : ℂ)) *
      ∑ l ∈ Finset.range (N + 1),
        modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) i k *
          primRootOfUnity N ^ ((l : ℤ) * j) := by
  simp [approxModSystemWeight_def, Matrix.sum_apply, mul_comm]

private lemma hasSum_approxModSystemWeight_sub {M K : ℕ} {V : ℂ → Matrix (Fin M) (Fin K) ℂ}
    {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin K → ℝ} {i : Fin M} {k : Fin K}
    (hdiff : DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i k) (Metric.ball 0 1))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N : ℕ} {j : ℤ}
    (hj : j ∈ Icc (-(N : ℤ)) (N : ℤ)) :
    HasSum (fun m : ℕ ↦ modSystemWeight V δ dt r (j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ)).toNat i k *
        (lam : ℂ) ^ ((m + 1) * (N + 1)))
      (approxModSystemWeight V δ dt r lam N j i k - modSystemWeightInt V δ dt r j i k) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam0.ne'
  have hN1 : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  let term : ℕ → ℂ := fun n ↦ if ((N + 1 : ℤ) ∣ (j - (n : ℤ))) then
    modSystemWeight V δ dt r n i k * (lam : ℂ) ^ ((n : ℤ) - j) else 0
  have hsum_all : HasSum term (approxModSystemWeight V δ dt r lam N j i k) := by
    have hl : ∀ l ∈ Finset.range (N + 1),
        HasSum (fun n : ℕ ↦ ((lam : ℂ) ^ (-j) / (N + 1 : ℂ)) * (modSystemWeight V δ dt r n i k *
          ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) ^ n * primRootOfUnity N ^ ((l : ℤ) * j)))
        (((lam : ℂ) ^ (-j) / (N + 1 : ℂ)) * (modSystemGenMatrix V δ dt r
          ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) i k * primRootOfUnity N ^ ((l : ℤ) * j))) :=
      fun l _ ↦ ((hasSum_modSystemWeight_of_differentiableOn hdiff (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le, norm_zpow,
          norm_primRootOfUnity, one_zpow, mul_one]; exact hlam1)).mul_right _).mul_left _
    have htot := hasSum_sum hl
    rw [← Finset.mul_sum, ← approxModSystemWeight_apply] at htot
    refine htot.congr_fun fun n ↦ ?_
    have hlp : (lam : ℂ) ^ (-j) * (lam : ℂ) ^ n = (lam : ℂ) ^ ((n : ℤ) - j) := by
      rw [← zpow_natCast (lam : ℂ) n, ← zpow_add₀ hlamC]; congr 1; omega
    have hrew : (∑ l ∈ Finset.range (N + 1), ((lam : ℂ) ^ (-j) / (N + 1 : ℂ)) *
          (modSystemWeight V δ dt r n i k * ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) ^ n *
            primRootOfUnity N ^ ((l : ℤ) * j))) =
        modSystemWeight V δ dt r n i k * (lam : ℂ) ^ ((n : ℤ) - j) * ((N + 1 : ℂ)⁻¹ *
          ∑ l ∈ Finset.range (N + 1), (primRootOfUnity N ^ (j - (n : ℤ))) ^ l) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hrt : (primRootOfUnity N ^ (-(l : ℤ))) ^ n * primRootOfUnity N ^ ((l : ℤ) * j) =
          (primRootOfUnity N ^ (j - (n : ℤ))) ^ l := by
        rw [← zpow_natCast (primRootOfUnity N ^ _), ← zpow_natCast (primRootOfUnity N ^ _),
          ← zpow_mul, ← zpow_mul, ← zpow_add₀ (primRootOfUnity_ne_zero N)]; congr 1; ring
      rw [mul_pow, div_eq_mul_inv, ← hlp, ← hrt]; ring
    rw [hrew, sum_primRootOfUnity_zpow]
    split_ifs with hdvd
    · rw [inv_mul_cancel₀ hN1, mul_one]; simp [term, hdvd]
    · simp [term, hdvd]
  let ι : ℕ → ℕ := fun m ↦ (j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ)).toNat
  have hι_cast : ∀ m : ℕ, (ι m : ℤ) = j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ) := fun m ↦
    Int.toNat_of_nonneg (by
      have h1 : (1 : ℤ) * (N + 1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos m) (by omega)
      linarith [hj.1])
  have hι_eval : ∀ m : ℕ, term (ι m) =
      modSystemWeight V δ dt r (ι m) i k * (lam : ℂ) ^ ((m + 1) * (N + 1)) := fun m ↦ by
    have hdvd : (N + 1 : ℤ) ∣ (j - (ι m : ℤ)) := ⟨-((m + 1 : ℕ) : ℤ), by rw [hι_cast m]; ring⟩
    have hexp : (ι m : ℤ) - j = (((m + 1) * (N + 1) : ℕ) : ℤ) := by
      rw [hι_cast m]; push_cast; ring
    dsimp [term]; split_ifs
    rw [hexp, zpow_natCast]
  rcases lt_or_ge j 0 with hj_neg | hj_nn
  · rw [modSystemWeightInt_of_neg V δ dt r hj_neg, Matrix.zero_apply, sub_zero]
    have hinj : Function.Injective ι := fun m₁ m₂ heq ↦ by
      have hZ : (ι m₁ : ℤ) = (ι m₂ : ℤ) := congrArg Nat.cast heq
      rw [hι_cast, hι_cast] at hZ
      have : ((m₁ + 1 : ℕ) : ℤ) = ((m₂ + 1 : ℕ) : ℤ) :=
        mul_right_cancel₀ (by omega : (N + 1 : ℤ) ≠ 0) (by linarith)
      omega
    have hcompl : ∀ n ∉ Set.range ι, term n = 0 := fun n hn ↦ by
      dsimp [term]; split_ifs with hdvd
      · rcases hdvd with ⟨d, hd⟩
        have hdp : 0 < (-d) * (N + 1 : ℤ) := by linarith
        have hd1 : 1 ≤ -d := by nlinarith
        let m : ℕ := (-d - 1).toNat
        have hm : ((m + 1 : ℕ) : ℤ) = -d := by
          have : (m : ℤ) = -d - 1 := Int.toNat_of_nonneg (by omega); push_cast; omega
        exact False.elim (hn ⟨m, (Nat.cast_inj.mp (by rw [hι_cast m, hm]; linarith)).symm⟩)
      · rfl
    exact ((hinj.hasSum_iff hcompl).mpr hsum_all).congr_fun fun m ↦ (hι_eval m).symm
  · rw [modSystemWeightInt_of_nonneg V δ dt r hj_nn]
    let ι₀ : ℕ → ℕ := fun m ↦ j.toNat + m * (N + 1)
    have hinj₀ : Function.Injective ι₀ := fun m₁ m₂ heq ↦
      Nat.eq_of_mul_eq_mul_right (Nat.succ_pos N) (Nat.add_left_cancel heq)
    have hcompl₀ : ∀ n ∉ Set.range ι₀, term n = 0 := fun n hn ↦ by
      dsimp [term]; split_ifs with hdvd
      · rcases hdvd with ⟨d, hd⟩
        have hgt : -(N + 1 : ℤ) < (-d) * (N + 1 : ℤ) := by linarith [hj.2]
        have hd0 : 0 ≤ -d := by nlinarith
        let m : ℕ := (-d).toNat
        have hn_eq : n = ι₀ m := (Nat.cast_inj (R := ℤ)).mp (by
          dsimp [ι₀]; rw [Int.toNat_of_nonneg hj_nn, Int.toNat_of_nonneg hd0]; linarith)
        exact False.elim (hn ⟨m, hn_eq.symm⟩)
      · rfl
    have hshift := (hasSum_nat_add_iff' 1).mpr ((hinj₀.hasSum_iff hcompl₀).mpr hsum_all)
    simp only [Finset.sum_range_one, Function.comp_apply] at hshift
    have hterm0 : term (ι₀ 0) = modSystemWeight V δ dt r j.toNat i k := by
      dsimp [ι₀, term]; simp [Int.toNat_of_nonneg hj_nn]
    rw [hterm0] at hshift
    refine hshift.congr_fun fun m ↦ ?_
    have heq_idx : ι₀ (m + 1) = ι m := (Nat.cast_inj (R := ℤ)).mp (by
      rw [hι_cast m]; dsimp [ι₀]; rw [Int.toNat_of_nonneg hj_nn])
    rw [heq_idx, hι_eval m]

/-- **Quantitative $\mathcal{O}(\lambda^{N + 1})$ aliasing error bound on `closedBall 0 R`** across
**all** $j \in [-N, N] \cap \mathbb{Z}$ ($0 < \lambda < R < 1$):
$$\|(\widetilde{\omega}_j^{\lambda, N})_{ik} - (\widetilde{\omega}_j)_{ik}\|
  \le B R^{-j - (N + 1)} \frac{\lambda^{N + 1}}{1 - (\lambda / R)^{N + 1}}.$$ -/
theorem norm_approxModSystemWeight_sub_le_of_closedBall {M K : ℕ}
    {V : ℂ → Matrix (Fin M) (Fin K) ℂ} {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin K → ℝ}
    {i : Fin M} {k : Fin K}
    (hdiff : DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i k) (Metric.ball 0 1))
    {lam R B : ℝ} (hlam0 : 0 < lam) (hlamR : lam < R) (hR1 : R < 1)
    (hB : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ‖modSystemGenMatrix V δ dt r ζ i k‖ ≤ B)
    {N : ℕ} {j : ℤ} (hj : j ∈ Icc (-(N : ℤ)) (N : ℤ)) :
    ‖approxModSystemWeight V δ dt r lam N j i k - modSystemWeightInt V δ dt r j i k‖ ≤
      B * R ^ (-j - (N + 1 : ℤ)) * (lam ^ (N + 1) / (1 - (lam / R) ^ (N + 1))) := by
  have hR0 : 0 < R := hlam0.trans hlamR
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self hR0.le))
  have hcauchy_n : ∀ n : ℕ, ‖modSystemWeight V δ dt r n i k‖ ≤ B / R ^ n := fun n ↦ by
    have heq := (modSystemWeightInt_apply_eq_integrals hdiff hR0 hR1 (n : ℤ)).1
    rw [modSystemWeightInt_natCast] at heq
    rw [heq, norm_mul, norm_inv]
    have hpi : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
      simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hb : ‖∮ ζ in C(0, R), modSystemGenMatrix V δ dt r ζ i k * ζ ^ (-(n : ℤ) - 1)‖ ≤
        2 * Real.pi * R * (B / R ^ (n + 1)) :=
      circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun ζ hζ ↦ by
        have hexp : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
        have hnormR : ‖ζ‖ = R := by simpa using hζ
        rw [norm_mul, hexp, zpow_neg, zpow_natCast, norm_inv, norm_pow, hnormR, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hB ζ (Metric.sphere_subset_closedBall hζ)) (by positivity)
    calc ‖(2 : ℂ) * Real.pi * Complex.I‖⁻¹ * ‖_‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (B / R ^ (n + 1))) := by
          rw [hpi]; exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = B / R ^ n := by rw [pow_succ']; field_simp [Real.pi_ne_zero, hR0.ne']
  have hhs := hasSum_approxModSystemWeight_sub hdiff hlam0 (hlamR.trans hR1) hj
  let q : ℝ := (lam / R) ^ (N + 1)
  have hq1 : q < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hR0).mpr hlamR) (Nat.succ_ne_zero N)
  have hterm_le : ∀ m : ℕ, ‖modSystemWeight V δ dt r (j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ)).toNat
        i k * (lam : ℂ) ^ ((m + 1) * (N + 1))‖ ≤
        (B * R ^ (-j - (N + 1 : ℤ)) * lam ^ (N + 1)) * q ^ m := fun m ↦ by
    set nm : ℕ := (j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ)).toNat
    have hnmZ : (nm : ℤ) = j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ) := Int.toNat_of_nonneg (by
      have h1 : (1 : ℤ) * (N + 1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos m) (by omega)
      linarith [hj.1])
    have hR_split : R ^ (-(nm : ℤ)) = R ^ (-j - (N + 1 : ℤ)) * (R ^ (N + 1))⁻¹ ^ m := by
      have hexp : -(j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ)) =
          (-j - (N + 1 : ℤ)) + -((m : ℤ) * ((N + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [hnmZ, hexp, zpow_add₀ hR0.ne', zpow_neg, mul_comm (m : ℤ), zpow_mul, zpow_natCast,
        zpow_natCast, inv_pow]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    have hmul_idx : (m + 1) * (N + 1) = (N + 1) + (N + 1) * m := by ring
    calc ‖modSystemWeight V δ dt r nm i k‖ * lam ^ ((m + 1) * (N + 1))
        ≤ (B / R ^ nm) * lam ^ ((m + 1) * (N + 1)) :=
          mul_le_mul_of_nonneg_right (hcauchy_n nm) (by positivity)
      _ = B * R ^ (-(nm : ℤ)) * (lam ^ (N + 1) * (lam ^ (N + 1)) ^ m) := by
          rw [div_eq_mul_inv, ← zpow_natCast R nm, ← zpow_neg, hmul_idx, pow_add, pow_mul]
      _ = (B * R ^ (-j - (N + 1 : ℤ)) * lam ^ (N + 1)) * q ^ m := by
          rw [hR_split]; dsimp [q]; rw [div_eq_mul_inv, mul_pow, inv_pow]; ring
  have hgeom : HasSum (fun m : ℕ ↦ (B * R ^ (-j - (N + 1 : ℤ)) * lam ^ (N + 1)) * q ^ m)
      ((B * R ^ (-j - (N + 1 : ℤ)) * lam ^ (N + 1)) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hq1).mul_left _
  rw [← hhs.tsum_eq]
  calc ‖∑' m : ℕ, _‖ ≤ ∑' m : ℕ, ‖modSystemWeight V δ dt r (j + ((m + 1 : ℕ) : ℤ) *
          (N + 1 : ℤ)).toNat i k * (lam : ℂ) ^ ((m + 1) * (N + 1))‖ :=
        norm_tsum_le_tsum_norm hhs.summable.norm
    _ ≤ ∑' m : ℕ, (B * R ^ (-j - (N + 1 : ℤ)) * lam ^ (N + 1)) * q ^ m :=
        hhs.summable.norm.tsum_le_tsum hterm_le hgeom.summable
    _ = B * R ^ (-j - (N + 1 : ℤ)) * (lam ^ (N + 1) / (1 - q)) := by
        rw [hgeom.tsum_eq, div_eq_mul_inv, mul_assoc]

/-- **Uniform $\mathcal{O}(\lambda^{N + 1})$ aliasing error bound under boundedness on
`Metric.ball 0 1`** across all $j \in [-N, N] \cap \mathbb{Z}$ and $0 < \lambda < 1$. -/
theorem norm_approxModSystemWeight_sub_le_of_ball {M K : ℕ}
    {V : ℂ → Matrix (Fin M) (Fin K) ℂ} {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin K → ℝ}
    {i : Fin M} {k : Fin K}
    (hdiff : DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i k) (Metric.ball 0 1))
    {lam B : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hB : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖modSystemGenMatrix V δ dt r ζ i k‖ ≤ B)
    {N : ℕ} {j : ℤ} (hj : j ∈ Icc (-(N : ℤ)) (N : ℤ)) :
    ‖approxModSystemWeight V δ dt r lam N j i k - modSystemWeightInt V δ dt r j i k‖ ≤
      B * lam ^ (N + 1) / (1 - lam ^ (N + 1)) := by
  have hden : 1 - (lam / (1 : ℝ)) ^ (N + 1) ≠ 0 := by
    rw [div_one]; exact sub_ne_zero.mpr (pow_lt_one₀ hlam0.le hlam1 (Nat.succ_ne_zero N)).ne'
  have hcont : ContinuousAt
      (fun R : ℝ ↦ B * R ^ (-j - (N + 1 : ℤ)) * (lam ^ (N + 1) / (1 - (lam / R) ^ (N + 1)))) 1 :=
    (continuousAt_const.mul (continuousAt_id.zpow₀ _ (Or.inl one_ne_zero))).mul
      (continuousAt_const.div (continuousAt_const.sub
        ((continuousAt_const.div continuousAt_id one_ne_zero).pow (N + 1))) hden)
  have htend : Tendsto
      (fun R : ℝ ↦ B * R ^ (-j - (N + 1 : ℤ)) * (lam ^ (N + 1) / (1 - (lam / R) ^ (N + 1))))
      (𝓝[<] 1) (𝓝 (B * lam ^ (N + 1) / (1 - lam ^ (N + 1)))) := by
    simpa [one_zpow, div_one, mul_div_assoc] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
  filter_upwards [Ioo_mem_nhdsLT hlam1] with R ⟨hlamR, hR1⟩
  exact norm_approxModSystemWeight_sub_le_of_closedBall hdiff hlam0 hlamR hR1
    (fun ζ hζ ↦ hB ζ (Metric.closedBall_subset_ball hR1 hζ)) hj

/-- **Asymptotic $\mathcal{O}(\lambda^{N + 1})$ trapezoidal weight accuracy** as $\lambda \to 0^+$
across all $j \in [-N, N] \cap \mathbb{Z}$, requiring only holomorphy on `Metric.ball 0 1`. -/
theorem isBigO_approxModSystemWeight_sub {M K : ℕ}
    {V : ℂ → Matrix (Fin M) (Fin K) ℂ} {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin K → ℝ}
    {i : Fin M} {k : Fin K}
    (hdiff : DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i k) (Metric.ball 0 1))
    {N : ℕ} {j : ℤ} (hj : j ∈ Icc (-(N : ℤ)) (N : ℤ)) :
    (fun lam : ℝ ↦ approxModSystemWeight V δ dt r lam N j i k - modSystemWeightInt V δ dt r j i k)
      =O[𝓝[>] 0] (fun lam : ℝ ↦ lam ^ (N + 1)) := by
  obtain ⟨ζ₀, -, hmax⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    ((hdiff.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))).norm)
  let B : ℝ := ‖modSystemGenMatrix V δ dt r ζ₀ i k‖
  refine Asymptotics.IsBigO.of_bound (2 * B * (1 / 2 : ℝ) ^ (-j - (N + 1 : ℤ))) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with lam ⟨hlam0, hlam4⟩
  rw [Real.norm_of_nonneg (by positivity)]
  have hb := norm_approxModSystemWeight_sub_le_of_closedBall hdiff hlam0
    (by linarith : lam < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (fun ζ hζ ↦ hmax hζ) hj
  have hratio : (lam / (1 / 2 : ℝ)) ^ (N + 1) ≤ 1 / 2 :=
    (pow_le_pow_left₀ (by positivity) (by linarith : lam / (1 / 2 : ℝ) ≤ 1 / 2) (N + 1)).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos N)).trans_eq (pow_one _))
  have hdiv : lam ^ (N + 1) / (1 - (lam / (1 / 2 : ℝ)) ^ (N + 1)) ≤ 2 * lam ^ (N + 1) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hlam0.le (N + 1)]
  exact hb.trans ((mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring))

/-! ### Decoupled Frequency-Domain Parallel FFT Algorithm -/

/-- Scaled DFT of `x : ℕ → Fin D → ℂ`:
$\widehat{x}_\ell = \sum_{j = 0}^N \lambda^j x_j \zeta_{N + 1}^{-\ell j}$. -/
@[expose]
def scaledDFT {D : ℕ} (lam : ℝ) (N : ℕ) (x : ℕ → Fin D → ℂ) (l : ℕ) : Fin D → ℂ :=
  ∑ j ∈ Finset.range (N + 1), ((lam : ℂ) ^ j * primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ)))) • x j

/-- Definitional unfolding of `scaledDFT`. -/
theorem scaledDFT_def {D : ℕ} (lam : ℝ) (N : ℕ) (x : ℕ → Fin D → ℂ) (l : ℕ) :
    scaledDFT lam N x l = ∑ j ∈ Finset.range (N + 1),
      ((lam : ℂ) ^ j * primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ)))) • x j := rfl

/-- Scaled inverse DFT of `xh : ℕ → Fin D → ℂ`:
$x_j = \frac{\lambda^{-j}}{N + 1} \sum_{\ell = 0}^N \widehat{x}_\ell \zeta_{N + 1}^{\ell j}$. -/
@[expose]
def scaledIDFT {D : ℕ} (lam : ℝ) (N : ℕ) (xh : ℕ → Fin D → ℂ) (j : ℕ) : Fin D → ℂ :=
  ((lam : ℂ) ^ (-(j : ℤ)) / (N + 1 : ℂ)) •
    ∑ l ∈ Finset.range (N + 1), (primRootOfUnity N ^ ((l : ℤ) * (j : ℤ))) • xh l

/-- Definitional unfolding of `scaledIDFT`. -/
theorem scaledIDFT_def {D : ℕ} (lam : ℝ) (N : ℕ) (xh : ℕ → Fin D → ℂ) (j : ℕ) :
    scaledIDFT lam N xh j = ((lam : ℂ) ^ (-(j : ℤ)) / (N + 1 : ℂ)) •
      ∑ l ∈ Finset.range (N + 1), (primRootOfUnity N ^ ((l : ℤ) * (j : ℤ))) • xh l := rfl

private lemma dvd_succ_sub_iff_eq {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    ((N + 1 : ℤ) ∣ ((a : ℤ) - (b : ℤ))) ↔ b = a := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 : -((N : ℤ) + 1) < (a : ℤ) - (b : ℤ) := by omega
  have h2 : (a : ℤ) - (b : ℤ) < (N : ℤ) + 1 := by omega
  have hd0 : d = 0 := by nlinarith
  subst hd0; omega

private lemma root_mul_neg_eq_pow (N l a b : ℕ) :
    primRootOfUnity N ^ ((l : ℤ) * (a : ℤ)) * primRootOfUnity N ^ (-((l : ℤ) * (b : ℤ))) =
      (primRootOfUnity N ^ ((a : ℤ) - (b : ℤ))) ^ l := by
  rw [← zpow_add₀ (primRootOfUnity_ne_zero N), ← zpow_natCast (primRootOfUnity N ^ _), ← zpow_mul]
  congr 1; ring

/-- **Exact scaled DFT inversion** on $0 \le n \le N$ for $\lambda \neq 0$. -/
theorem scaledIDFT_scaledDFT {D : ℕ} {lam : ℝ} (hlam : lam ≠ 0) {N : ℕ}
    (x : ℕ → Fin D → ℂ) {n : ℕ} (hn : n ≤ N) :
    scaledIDFT lam N (scaledDFT lam N x) n = x n := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hN1 : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  ext d
  simp only [scaledIDFT_def, scaledDFT_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      (∑ l ∈ Finset.range (N + 1), (lam : ℂ) ^ (-(n : ℤ)) / (N + 1 : ℂ) *
          (primRootOfUnity N ^ ((l : ℤ) * (n : ℤ)) *
            ((lam : ℂ) ^ j * primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ))) * x j d))) =
      if j = n then x n d else 0 := fun j hj ↦ by
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpull : (∑ l ∈ Finset.range (N + 1), (lam : ℂ) ^ (-(n : ℤ)) / (N + 1 : ℂ) *
          (primRootOfUnity N ^ ((l : ℤ) * (n : ℤ)) *
            ((lam : ℂ) ^ j * primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ))) * x j d))) =
        ((lam : ℂ) ^ (-(n : ℤ)) * (lam : ℂ) ^ j * x j d) * ((N + 1 : ℂ)⁻¹ *
          ∑ l ∈ Finset.range (N + 1), (primRootOfUnity N ^ ((n : ℤ) - (j : ℤ))) ^ l) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← root_mul_neg_eq_pow, div_eq_mul_inv]; ring
    rw [hpull, sum_primRootOfUnity_zpow]
    simp only [dvd_succ_sub_iff_eq hn hjN]
    split_ifs with hjn
    · subst hjn
      rw [← zpow_natCast (lam : ℂ) j, ← zpow_add₀ hlamC, neg_add_cancel, zpow_zero, one_mul,
        inv_mul_cancel₀ hN1, mul_one]
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (N + 1)) n]
  simp [Nat.lt_succ_of_le hn]

/-- **Exact scaled IDFT-then-DFT inversion** on $0 \le l \le N$ for $\lambda \neq 0$. -/
theorem scaledDFT_scaledIDFT {D : ℕ} {lam : ℝ} (hlam : lam ≠ 0) {N : ℕ}
    (xh : ℕ → Fin D → ℂ) {l : ℕ} (hl : l ≤ N) :
    scaledDFT lam N (scaledIDFT lam N xh) l = xh l := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hN1 : (N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  ext d
  simp only [scaledDFT_def, scaledIDFT_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ Finset.range (N + 1),
      (∑ j ∈ Finset.range (N + 1), (lam : ℂ) ^ j * primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ))) *
          ((lam : ℂ) ^ (-(j : ℤ)) / (N + 1 : ℂ) *
            (primRootOfUnity N ^ ((m : ℤ) * (j : ℤ)) * xh m d))) =
      if m = l then xh l d else 0 := fun m hm ↦ by
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpull : (∑ j ∈ Finset.range (N + 1),
          (lam : ℂ) ^ j * primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ))) *
          ((lam : ℂ) ^ (-(j : ℤ)) / (N + 1 : ℂ) *
            (primRootOfUnity N ^ ((m : ℤ) * (j : ℤ)) * xh m d))) =
        xh m d * ((N + 1 : ℂ)⁻¹ *
          ∑ j ∈ Finset.range (N + 1), (primRootOfUnity N ^ ((m : ℤ) - (l : ℤ))) ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlc : (lam : ℂ) ^ j * (lam : ℂ) ^ (-(j : ℤ)) = 1 := by
        rw [← zpow_natCast (lam : ℂ) j, ← zpow_add₀ hlamC, add_neg_cancel, zpow_zero]
      have hrt : primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ))) *
          primRootOfUnity N ^ ((m : ℤ) * (j : ℤ)) =
          (primRootOfUnity N ^ ((m : ℤ) - (l : ℤ))) ^ j := by
        rw [mul_comm, mul_comm (m : ℤ), mul_comm (l : ℤ), root_mul_neg_eq_pow]
      rw [div_eq_mul_inv, ← hrt]
      linear_combination (N + 1 : ℂ)⁻¹ * xh m d * primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ))) *
        primRootOfUnity N ^ ((m : ℤ) * (j : ℤ)) * hlc
    rw [hpull, sum_primRootOfUnity_zpow]
    simp only [dvd_succ_sub_iff_eq hmN hl, eq_comm]
    split_ifs with hml
    · subst hml; rw [inv_mul_cancel₀ hN1, mul_one]
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (N + 1)) l]
  simp [Nat.lt_succ_of_le hl]

/-- Full-range $(N + 1)$-step discrete convolution built from `approxModSystemWeight`:
$(\widetilde{A}^{\lambda, N} \varphi)_n =
\sum_{j = 0}^N \widetilde{\omega}_{n - j}^{\lambda, N} \varphi_j$. -/
@[expose]
def approxModSystemConv {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (lam : ℝ) (N : ℕ) (φ : ℕ → Fin K → ℂ) (n : ℕ) : Fin M → ℂ :=
  ∑ j ∈ Finset.range (N + 1), approxModSystemWeight V δ dt r lam N ((n : ℤ) - (j : ℤ)) *ᵥ φ j

/-- Definitional unfolding of `approxModSystemConv`. -/
theorem approxModSystemConv_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (lam : ℝ) (N : ℕ) (φ : ℕ → Fin K → ℂ) (n : ℕ) :
    approxModSystemConv V δ dt r lam N φ n = ∑ j ∈ Finset.range (N + 1),
      approxModSystemWeight V δ dt r lam N ((n : ℤ) - (j : ℤ)) *ᵥ φ j := rfl

/-- **Exact FFT diagonalization of `approxModSystemConv`** for $\lambda \neq 0$. -/
theorem approxModSystemConv_eq_scaledIDFT {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (N : ℕ)
    (φ : ℕ → Fin K → ℂ) (n : ℕ) :
    approxModSystemConv V δ dt r lam N φ n = scaledIDFT lam N (fun l ↦
      modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) *ᵥ
        scaledDFT lam N φ l) n := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  ext i
  simp only [approxModSystemConv_def, scaledIDFT_def, scaledDFT_def, Pi.smul_apply,
    Finset.sum_apply, Matrix.mulVec, dotProduct, approxModSystemWeight_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  have hswap : ∀ j ∈ Finset.range (N + 1),
      (∑ k : Fin K, ∑ l ∈ Finset.range (N + 1),
        (lam : ℂ) ^ (-((n : ℤ) - (j : ℤ))) / (N + 1 : ℂ) *
          (modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) i k *
            primRootOfUnity N ^ ((l : ℤ) * ((n : ℤ) - (j : ℤ)))) * φ j k) =
      ∑ l ∈ Finset.range (N + 1), ∑ k : Fin K, (lam : ℂ) ^ (-(n : ℤ)) / (N + 1 : ℂ) *
        (primRootOfUnity N ^ ((l : ℤ) * (n : ℤ)) *
          (modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) i k *
            ((lam : ℂ) ^ j * primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ))) * φ j k))) := fun j _ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hlp : (lam : ℂ) ^ (-((n : ℤ) - (j : ℤ))) = (lam : ℂ) ^ (-(n : ℤ)) * (lam : ℂ) ^ j := by
      rw [← zpow_natCast (lam : ℂ) j, ← zpow_add₀ hlamC]; congr 1; omega
    have hrt : primRootOfUnity N ^ ((l : ℤ) * ((n : ℤ) - (j : ℤ))) =
        primRootOfUnity N ^ ((l : ℤ) * (n : ℤ)) * primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ))) := by
      rw [← zpow_add₀ (primRootOfUnity_ne_zero N)]; congr 1; ring
    rw [hlp, hrt]; ring
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm

/-- Decoupled exact frequency-domain system
$\widetilde{V}(\lambda \zeta_{N + 1}^{-\ell}) \widehat{\varphi}_\ell = \widehat{g}_\ell$ for
$\ell = 0, \dots, N$. -/
@[expose]
def SolvesDecoupledFreqSystem {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (lam : ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ)
    (φh : ℕ → Fin K → ℂ) : Prop :=
  ∀ l ≤ N, modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) *ᵥ φh l =
    scaledDFT lam N g l

/-- Definitional unfolding of `SolvesDecoupledFreqSystem`. -/
theorem solvesDecoupledFreqSystem_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (lam : ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ)
    (φh : ℕ → Fin K → ℂ) :
    SolvesDecoupledFreqSystem V δ dt r lam N g φh ↔
      ∀ l ≤ N, modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) *ᵥ φh l =
        scaledDFT lam N g l := Iff.rfl

/-- Decoupled Euclidean least-squares frequency-domain system (for MFS with $M \ge K$). -/
@[expose]
def SolvesDecoupledFreqLeastSquares {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (lam : ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ)
    (φh : ℕ → Fin K → ℂ) : Prop :=
  ∀ l ≤ N,
    (modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ)))).IsLeastSquaresSol
      (WithLp.toLp 2 (scaledDFT lam N g l)) (WithLp.toLp 2 (φh l))

/-- Definitional unfolding of `SolvesDecoupledFreqLeastSquares`. -/
theorem solvesDecoupledFreqLeastSquares_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ) (lam : ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ)
    (φh : ℕ → Fin K → ℂ) :
    SolvesDecoupledFreqLeastSquares V δ dt r lam N g φh ↔
      ∀ l ≤ N,
        (modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ)))).IsLeastSquaresSol
          (WithLp.toLp 2 (scaledDFT lam N g l)) (WithLp.toLp 2 (φh l)) := Iff.rfl

/-- **Exact equivalence between the approximated time-domain system and the $N + 1$ decoupled
frequency-domain linear systems** (for $\lambda \neq 0$). -/
theorem approxModSystemConv_eq_iff_solvesDecoupledFreqSystem {M K : ℕ}
    (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (N : ℕ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) :
    (∀ n ≤ N, approxModSystemConv V δ dt r lam N φ n = g n) ↔
      SolvesDecoupledFreqSystem V δ dt r lam N g (scaledDFT lam N φ) := by
  have hfn : approxModSystemConv V δ dt r lam N φ = scaledIDFT lam N (fun m ↦
      modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(m : ℤ))) *ᵥ
        scaledDFT lam N φ m) := funext fun n ↦ approxModSystemConv_eq_scaledIDFT V δ dt r hlam N φ n
  refine ⟨fun h l hl ↦ ?_, fun h n hn ↦ ?_⟩
  · have hcongr : scaledDFT lam N (approxModSystemConv V δ dt r lam N φ) l = scaledDFT lam N g l :=
      Finset.sum_congr rfl fun j hj ↦ by rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [hfn, scaledDFT_scaledIDFT hlam _ hl] at hcongr; exact hcongr
  · rw [approxModSystemConv_eq_scaledIDFT V δ dt r hlam N φ n]
    have hcongr : scaledIDFT lam N (fun l ↦
          modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) *ᵥ
            scaledDFT lam N φ l) n = scaledIDFT lam N (scaledDFT lam N g) n := by
      rw [scaledIDFT_def, scaledIDFT_def]; congr 1
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [h l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
    exact hcongr.trans (scaledIDFT_scaledDFT hlam g hn)

/-- **Forward/inverse FFT algorithm theorem**: transforming any `SolvesDecoupledFreqSystem`
solution by `scaledIDFT` solves $\widetilde{A}^{\lambda, N} \varphi_n = g_n$ for all $n \le N$. -/
theorem approxModSystemConv_scaledIDFT_eq_of_decoupled {M K : ℕ}
    (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (N : ℕ) (g : ℕ → Fin M → ℂ) (φh : ℕ → Fin K → ℂ)
    (h : SolvesDecoupledFreqSystem V δ dt r lam N g φh) :
    ∀ n ≤ N, approxModSystemConv V δ dt r lam N (scaledIDFT lam N φh) n = g n :=
  (approxModSystemConv_eq_iff_solvesDecoupledFreqSystem V δ dt r hlam N g _).mpr fun l hl ↦ by
    rw [scaledDFT_scaledIDFT hlam φh hl]; exact h l hl

/-- **Unconditional existence of a decoupled frequency-domain least-squares solution** via
Moore–Penrose pseudoinverses `Matrix.pinv`. -/
theorem exists_solvesDecoupledFreqLeastSquares {M K : ℕ}
    (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ)
    (lam : ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ) :
    ∃ φh : ℕ → Fin K → ℂ, SolvesDecoupledFreqLeastSquares V δ dt r lam N g φh :=
  ⟨fun l ↦ (Matrix.toEuclideanLin
      (modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ)))).pinv
      (WithLp.toLp 2 (scaledDFT lam N g l))).ofLp,
    fun l _ ↦ by
      simpa only [WithLp.toLp_ofLp] using Matrix.isLeastSquaresSol_pinv
        (modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))))
        (WithLp.toLp 2 (scaledDFT lam N g l))⟩

/-- **Weighted Plancherel / Parseval identity for `scaledDFT`**:
$\sum_{\ell = 0}^N \|(\mathrm{scaledDFT}_{\lambda, N} x)_\ell\|_2^2 =
(N + 1) \sum_{j = 0}^N \lambda^{2 j} \|x_j\|_2^2$. -/
theorem sum_norm_sq_scaledDFT {D : ℕ} {lam : ℝ} (N : ℕ) (x : ℕ → Fin D → ℂ) :
    ∑ l ∈ Finset.range (N + 1), ‖WithLp.toLp 2 (scaledDFT lam N x l)‖ ^ 2 =
      (N + 1 : ℝ) * ∑ j ∈ Finset.range (N + 1), lam ^ (2 * j) * ‖WithLp.toLp 2 (x j)‖ ^ 2 := by
  have hnsq : ∀ v : Fin D → ℂ, ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) =
      ∑ d : Fin D, v d * starRingEnd ℂ (v d) := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; push_cast
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hconj : ∀ l j : ℕ, starRingEnd ℂ (primRootOfUnity N ^ (-((l : ℤ) * (j : ℤ)))) =
      primRootOfUnity N ^ ((l : ℤ) * (j : ℤ)) := fun l j ↦ by
    rw [primRootOfUnity_zpow, primRootOfUnity_zpow, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_ofReal, map_ofNat]
  refine Complex.ofReal_injective ?_
  simp only [Complex.ofReal_sum, hnsq]
  have hlhs : (∑ l ∈ Finset.range (N + 1), ∑ d : Fin D,
      scaledDFT lam N x l d * starRingEnd ℂ (scaledDFT lam N x l d)) =
      ∑ d : Fin D, ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ((lam : ℂ) ^ j * (lam : ℂ) ^ k * x j d * starRingEnd ℂ (x k d)) *
          ∑ l ∈ Finset.range (N + 1), (primRootOfUnity N ^ ((k : ℤ) - (j : ℤ))) ^ l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hexp : ∀ l ∈ Finset.range (N + 1),
        scaledDFT lam N x l d * starRingEnd ℂ (scaledDFT lam N x l d) =
          ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            ((lam : ℂ) ^ j * (lam : ℂ) ^ k * x j d * starRingEnd ℂ (x k d)) *
              (primRootOfUnity N ^ ((k : ℤ) - (j : ℤ))) ^ l := fun l _ ↦ by
      simp only [scaledDFT_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        map_pow, Complex.conj_ofReal, hconj, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← root_mul_neg_eq_pow]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
  have hdiag : ∀ d : Fin D,
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ((lam : ℂ) ^ j * (lam : ℂ) ^ k * x j d * starRingEnd ℂ (x k d)) *
          ∑ l ∈ Finset.range (N + 1), (primRootOfUnity N ^ ((k : ℤ) - (j : ℤ))) ^ l) =
      (N + 1 : ℂ) * ∑ j ∈ Finset.range (N + 1),
        (lam : ℂ) ^ (2 * j) * (x j d * starRingEnd ℂ (x j d)) := fun d ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk : ∀ k ∈ Finset.range (N + 1),
        ((lam : ℂ) ^ j * (lam : ℂ) ^ k * x j d * starRingEnd ℂ (x k d)) *
          ∑ l ∈ Finset.range (N + 1), (primRootOfUnity N ^ ((k : ℤ) - (j : ℤ))) ^ l =
        if k = j then (N + 1 : ℂ) * ((lam : ℂ) ^ (2 * j) * (x j d * starRingEnd ℂ (x j d)))
        else 0 := fun k hk ↦ by
      rw [sum_primRootOfUnity_zpow]
      simp only [dvd_succ_sub_iff_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hjN, eq_comm]
      split_ifs with hkj
      · subst hkj; rw [two_mul, pow_add]; ring
      · simp
    rw [Finset.sum_congr rfl hk, Finset.sum_ite_eq' (Finset.range (N + 1)) j]
    simp [Nat.lt_succ_of_le hjN]
  rw [hlhs, Finset.sum_congr rfl fun d _ ↦ hdiag d, ← Finset.mul_sum, Finset.sum_comm]
  push_cast; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, ← hnsq (x j)]; push_cast; rfl

/-- **Weighted least-squares equivalence** between `SolvesDecoupledFreqLeastSquares` and minimizing
the global $\lambda$-weighted time-domain residual
$\sum_{n = 0}^N \lambda^{2 n} \|(\widetilde{A}^{\lambda, N} \psi)_n - g_n\|_2^2$ ($\lambda > 0$). -/
theorem solvesDecoupledFreqLeastSquares_iff_weighted_time_min {M K : ℕ}
    (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) (g : ℕ → Fin M → ℂ) (φh : ℕ → Fin K → ℂ) :
    SolvesDecoupledFreqLeastSquares V δ dt r lam N g φh ↔
      ∀ ψ : ℕ → Fin K → ℂ,
        ∑ n ∈ Finset.range (N + 1), lam ^ (2 * n) *
          ‖WithLp.toLp 2 (approxModSystemConv V δ dt r lam N (scaledIDFT lam N φh) n - g n)‖ ^ 2 ≤
        ∑ n ∈ Finset.range (N + 1), lam ^ (2 * n) *
          ‖WithLp.toLp 2 (approxModSystemConv V δ dt r lam N ψ n - g n)‖ ^ 2 := by
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  let Vl : ℕ → Matrix (Fin M) (Fin K) ℂ :=
    fun l ↦ modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ)))
  have hfreq_id : ∀ ψ : ℕ → Fin K → ℂ,
      (N + 1 : ℝ) * ∑ n ∈ Finset.range (N + 1), lam ^ (2 * n) *
          ‖WithLp.toLp 2 (approxModSystemConv V δ dt r lam N ψ n - g n)‖ ^ 2 =
        ∑ l ∈ Finset.range (N + 1),
          ‖(Vl l).toEuclideanLin (WithLp.toLp 2 (scaledDFT lam N ψ l)) -
            WithLp.toLp 2 (scaledDFT lam N g l)‖ ^ 2 := fun ψ ↦ by
    rw [← sum_norm_sq_scaledDFT N (fun n ↦ approxModSystemConv V δ dt r lam N ψ n - g n)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    congr 2; ext i
    have hlin : scaledDFT lam N (fun n ↦ approxModSystemConv V δ dt r lam N ψ n - g n) l =
        scaledDFT lam N (approxModSystemConv V δ dt r lam N ψ) l - scaledDFT lam N g l := by
      ext j; simp [scaledDFT_def, Finset.sum_sub_distrib, smul_sub]
    have hfn : approxModSystemConv V δ dt r lam N ψ =
        scaledIDFT lam N (fun m ↦ Vl m *ᵥ scaledDFT lam N ψ m) :=
      funext fun n ↦ approxModSystemConv_eq_scaledIDFT V δ dt r hlam.ne' N ψ n
    rw [hlin, hfn, scaledDFT_scaledIDFT hlam.ne' _ hlN]; simp [Matrix.toLpLin_apply]
  refine ⟨fun h ψ ↦ le_of_mul_le_mul_left ?_ hN1_pos, fun hmin l hl y ↦ ?_⟩
  · rw [hfreq_id (scaledIDFT lam N φh), hfreq_id ψ]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [scaledDFT_scaledIDFT hlam.ne' φh hlN]
    have hls := h l hlN (WithLp.toLp 2 (scaledDFT lam N ψ l))
    nlinarith [norm_nonneg ((Vl l).toEuclideanLin (WithLp.toLp 2 (φh l)) -
        WithLp.toLp 2 (scaledDFT lam N g l)),
      norm_nonneg ((Vl l).toEuclideanLin (WithLp.toLp 2 (scaledDFT lam N ψ l)) -
        WithLp.toLp 2 (scaledDFT lam N g l))]
  · let ψh : ℕ → Fin K → ℂ := Function.update φh l y.ofLp
    have hle := mul_le_mul_of_nonneg_left (hmin (scaledIDFT lam N ψh)) hN1_pos.le
    rw [hfreq_id (scaledIDFT lam N φh), hfreq_id (scaledIDFT lam N ψh)] at hle
    have hmem : l ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hle
    have herase : ∑ m ∈ (Finset.range (N + 1)).erase l,
        ‖(Vl m).toEuclideanLin (WithLp.toLp 2 (scaledDFT lam N (scaledIDFT lam N φh) m)) -
          WithLp.toLp 2 (scaledDFT lam N g m)‖ ^ 2 =
        ∑ m ∈ (Finset.range (N + 1)).erase l,
        ‖(Vl m).toEuclideanLin (WithLp.toLp 2 (scaledDFT lam N (scaledIDFT lam N ψh) m)) -
          WithLp.toLp 2 (scaledDFT lam N g m)‖ ^ 2 := Finset.sum_congr rfl fun m hm ↦ by
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
      rw [scaledDFT_scaledIDFT hlam.ne' φh hmN, scaledDFT_scaledIDFT hlam.ne' ψh hmN]
      dsimp [ψh]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    have hψh_self : ψh l = y.ofLp := Function.update_self l _ φh
    rw [herase, add_le_add_iff_right, scaledDFT_scaledIDFT hlam.ne' φh hl,
      scaledDFT_scaledIDFT hlam.ne' ψh hl, hψh_self, WithLp.toLp_ofLp] at hle
    change ‖(Vl l).toEuclideanLin (WithLp.toLp 2 (φh l)) - WithLp.toLp 2 (scaledDFT lam N g l)‖ ≤
      ‖(Vl l).toEuclideanLin y - WithLp.toLp 2 (scaledDFT lam N g l)‖
    nlinarith [norm_nonneg ((Vl l).toEuclideanLin (WithLp.toLp 2 (φh l)) -
        WithLp.toLp 2 (scaledDFT lam N g l)),
      norm_nonneg ((Vl l).toEuclideanLin y - WithLp.toLp 2 (scaledDFT lam N g l))]

/-! ### Conjugate Symmetry of the Decoupled Frequency-Domain Linear Systems -/

/-- Conjugate equivariance of `bdf2Symbol`:
$\overline{\delta_{\mathrm{BDF2}}(\zeta)} = \delta_{\mathrm{BDF2}}(\overline{\zeta})$. -/
@[simp, grind =]
theorem conj_bdf2Symbol (ζ : ℂ) :
    starRingEnd ℂ (bdf2Symbol ζ) = bdf2Symbol (starRingEnd ℂ ζ) := by
  simp only [bdf2Symbol_def, map_add, map_sub, map_one, map_mul, map_div₀, map_ofNat, map_pow]

/-- Conjugate equivariance of `trapezoidalSymbol`:
$\overline{\delta_{\mathrm{trap}}(\zeta)} = \delta_{\mathrm{trap}}(\overline{\zeta})$. -/
@[simp, grind =]
theorem conj_trapezoidalSymbol (ζ : ℂ) :
    starRingEnd ℂ (trapezoidalSymbol ζ) = trapezoidalSymbol (starRingEnd ℂ ζ) := by
  simp only [trapezoidalSymbol_def, map_div₀, map_mul, map_ofNat, map_sub, map_add, map_one]

/-- Conjugate equivariance of Macdonald's modified Bessel function `Complex.besselK`:
$\overline{K_\nu(z)} = K_\nu(\overline{z})$, proved by commuting `starRingEnd ℂ` with Schläfli's
Bochner integral via `integral_conj`. -/
@[simp, grind =]
theorem conj_besselK (ν : ℝ) (z : ℂ) :
    starRingEnd ℂ (Complex.besselK ν z) = Complex.besselK ν (starRingEnd ℂ z) := by
  rw [Complex.besselK_def, Complex.besselK_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, map_neg, Complex.conj_ofReal]

/-- Conjugate equivariance of the 3D Laplace-domain wave fundamental solution:
$\overline{K_{3\mathrm{D}}(s, r)} = K_{3\mathrm{D}}(\overline{s}, r)$. -/
@[simp, grind =]
theorem conj_laplaceWaveKernel3D (s : ℂ) (r : ℝ) :
    starRingEnd ℂ (laplaceWaveKernel3D s r) = laplaceWaveKernel3D (starRingEnd ℂ s) r := by
  rw [laplaceWaveKernel3D_def, laplaceWaveKernel3D_def, map_div₀, ← Complex.exp_conj]
  simp [Complex.conj_ofReal, map_ofNat]

/-- Conjugate equivariance of the 2D Laplace-domain wave fundamental solution:
$\overline{K_{2\mathrm{D}}(s, r)} = K_{2\mathrm{D}}(\overline{s}, r)$ (valid in particular for all
$0 < \mathrm{Re}\,s$ and $0 < r$). -/
@[simp, grind =]
theorem conj_laplaceWaveKernel2D (s : ℂ) (r : ℝ) :
    starRingEnd ℂ (laplaceWaveKernel2D s r) = laplaceWaveKernel2D (starRingEnd ℂ s) r := by
  rw [laplaceWaveKernel2D_def, laplaceWaveKernel2D_def, map_mul, map_inv₀, map_mul, map_ofNat,
    Complex.conj_ofReal, conj_besselK, map_mul, Complex.conj_ofReal]

/-- Entrywise conjugate equivariance of `mfsMatrix3D`. -/
@[grind =]
theorem conj_mfsMatrix3D_apply {M K : ℕ} (cfg : MFSConfig 3 M K) (s : ℂ) (i : Fin M) (j : Fin K) :
    starRingEnd ℂ (mfsMatrix3D cfg s i j) = mfsMatrix3D cfg (starRingEnd ℂ s) i j := by
  simp [mfsMatrix3D_apply]

/-- Entrywise conjugate equivariance of `mfsMatrix2D`. -/
@[grind =]
theorem conj_mfsMatrix2D_apply {M K : ℕ} (cfg : MFSConfig 2 M K) (s : ℂ) (i : Fin M) (j : Fin K) :
    starRingEnd ℂ (mfsMatrix2D cfg s i j) = mfsMatrix2D cfg (starRingEnd ℂ s) i j := by
  simp [mfsMatrix2D_apply]

/-- Entrywise conjugate equivariance of `galerkinMatrix` for any radial kernel commuting with
complex conjugation in the Laplace parameter. -/
theorem conj_galerkinMatrix_apply {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) {K : ℂ → ℝ → ℂ} {s : ℂ}
    (hK : ∀ r : ℝ, 0 ≤ r → starRingEnd ℂ (K s r) = K (starRingEnd ℂ s) r) (i j : Fin M) :
    starRingEnd ℂ (galerkinMatrix P K s i j) = galerkinMatrix P K (starRingEnd ℂ s) i j := by
  rw [galerkinMatrix_apply_eq_panel_integral, galerkinMatrix_apply_eq_panel_integral,
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ hK ‖x - y‖ (norm_nonneg _))

/-- Entrywise conjugate equivariance of `galerkinMatrix3D`. -/
@[simp, grind =]
theorem conj_galerkinMatrix3D_apply {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    (P : BoundaryPanelPartition 3 M Γ) (s : ℂ) (i j : Fin M) :
    starRingEnd ℂ (galerkinMatrix3D P s i j) = galerkinMatrix3D P (starRingEnd ℂ s) i j := by
  rw [galerkinMatrix3D_def, galerkinMatrix3D_def]
  exact conj_galerkinMatrix_apply P (fun r _ ↦ conj_laplaceWaveKernel3D s r) i j

/-- Entrywise conjugate equivariance of `galerkinMatrix2D`. -/
@[simp, grind =]
theorem conj_galerkinMatrix2D_apply {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (P : BoundaryPanelPartition 2 M Γ) (s : ℂ) (i j : Fin M) :
    starRingEnd ℂ (galerkinMatrix2D P s i j) = galerkinMatrix2D P (starRingEnd ℂ s) i j := by
  rw [galerkinMatrix2D_def, galerkinMatrix2D_def]
  exact conj_galerkinMatrix_apply P (fun r _ ↦ conj_laplaceWaveKernel2D s r) i j

/-- **Conjugate evaluation point on the scaled root-of-unity circle**: for $k \le N$ with
conjugate mode $k' = N + 1 - k$,
$\lambda \zeta_{N + 1}^{-k'} = \overline{\lambda \zeta_{N + 1}^{-k}}$. -/
theorem scaledFreqPoint_sub_eq_conj (lam : ℝ) {N k : ℕ} (hk : k ≤ N) :
    (lam : ℂ) * primRootOfUnity N ^ (-((N + 1 - k : ℕ) : ℤ)) =
      starRingEnd ℂ ((lam : ℂ) * primRootOfUnity N ^ (-(k : ℤ))) := by
  have hexp : -((N + 1 - k : ℕ) : ℤ) = (k : ℤ) - ((N + 1 : ℕ) : ℤ) := by omega
  have hconj_rt : starRingEnd ℂ (primRootOfUnity N ^ (-(k : ℤ))) =
      primRootOfUnity N ^ (k : ℤ) := by
    rw [primRootOfUnity_zpow, primRootOfUnity_zpow, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_ofReal, map_ofNat]
  rw [map_mul, Complex.conj_ofReal, hconj_rt, hexp, zpow_sub₀ (primRootOfUnity_ne_zero N),
    zpow_natCast (primRootOfUnity N) (N + 1), primRootOfUnity_pow_succ, div_one]

private lemma modSystemGenMatrix_conj_eq_map_conj {M K : ℕ} {V : ℂ → Matrix (Fin M) (Fin K) ℂ}
    {δ : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt) (r : Fin M → Fin K → ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    (hδ_re : ∀ w : ℂ, ‖w‖ < 1 → 0 < (δ w).re)
    (hδ_conj : ∀ w : ℂ, ‖w‖ < 1 → starRingEnd ℂ (δ w) = δ (starRingEnd ℂ w))
    (hV_conj : ∀ s : ℂ, 0 < s.re → ∀ i j, starRingEnd ℂ (V s i j) = V (starRingEnd ℂ s) i j) :
    modSystemGenMatrix V δ dt r (starRingEnd ℂ ζ) =
      (modSystemGenMatrix V δ dt r ζ).map (starRingEnd ℂ) := by
  have hs_re : 0 < (δ ζ / (dt : ℂ)).re := by
    rw [Complex.div_ofReal_re]; exact div_pos (hδ_re ζ hζ) hdt
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply, modSystemGenMatrix_apply_eq, modSystemGenMatrix_apply_eq, map_mul, map_mul,
    map_pow, ← Complex.exp_conj, map_mul, Complex.conj_natCast, hδ_conj ζ hζ,
    hV_conj (δ ζ / (dt : ℂ)) hs_re i j, map_div₀, Complex.conj_ofReal, hδ_conj ζ hζ]

/-- **Conjugate symmetry of the decoupled generating matrix**: for $0 < \Delta t$, $0 < \lambda <
1$, A-stable $\delta$ commuting with conjugation on the open unit disk, and $V$ commuting entrywise
with conjugation on $\{\mathrm{Re}\,s > 0\}$, the mode-$(N + 1 - k)$ matrix equals the entrywise
complex conjugate of the mode-$k$ matrix ($k \le N$). -/
theorem modSystemGenMatrix_sub_eq_map_conj {M K : ℕ} {V : ℂ → Matrix (Fin M) (Fin K) ℂ}
    {δ : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt) (r : Fin M → Fin K → ℝ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {N k : ℕ} (hk : k ≤ N)
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hδ_conj : ∀ ζ : ℂ, ‖ζ‖ < 1 → starRingEnd ℂ (δ ζ) = δ (starRingEnd ℂ ζ))
    (hV_conj : ∀ s : ℂ, 0 < s.re → ∀ i j, starRingEnd ℂ (V s i j) = V (starRingEnd ℂ s) i j) :
    modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-((N + 1 - k : ℕ) : ℤ))) =
      (modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(k : ℤ)))).map
        (starRingEnd ℂ) := by
  rw [scaledFreqPoint_sub_eq_conj lam hk]
  refine modSystemGenMatrix_conj_eq_map_conj hdt r ?_ hδ_re hδ_conj hV_conj
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le, norm_zpow, norm_primRootOfUnity,
    one_zpow, mul_one]
  exact hlam1

/-- **Conjugate symmetry of `scaledDFT` on real boundary data**: if $g_n \in \mathbb{R}^M$ (i.e.,
$\overline{g_{n, i}} = g_{n, i}$) for all $n \le N$, then for every $k \le N$ and $k' = N + 1 - k$,
$(\mathrm{scaledDFT}_{\lambda, N} g)_{k'} = \overline{(\mathrm{scaledDFT}_{\lambda, N} g)_k}$. -/
theorem scaledDFT_sub_eq_conj {M : ℕ} (lam : ℝ) {N k : ℕ} (hk : k ≤ N)
    {g : ℕ → Fin M → ℂ} (hg : ∀ n ≤ N, ∀ i : Fin M, starRingEnd ℂ (g n i) = g n i) :
    scaledDFT lam N g (N + 1 - k) = fun i ↦ starRingEnd ℂ (scaledDFT lam N g k i) := by
  have hrt_sub := scaledFreqPoint_sub_eq_conj 1 hk
  simp only [Complex.ofReal_one, one_mul] at hrt_sub
  ext i
  simp only [scaledDFT_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hpow : ∀ m : ℕ, primRootOfUnity N ^ (-((m : ℤ) * (n : ℤ))) =
      (primRootOfUnity N ^ (-(m : ℤ))) ^ n := fun m ↦ by
    rw [← zpow_natCast (primRootOfUnity N ^ _), ← zpow_mul]; congr 1; ring
  rw [hpow (N + 1 - k), hpow k, hrt_sub, map_mul, map_mul, map_pow, map_pow, Complex.conj_ofReal,
    hg n hnN i]

/-- Entrywise conjugation of matrix-vector products:
$\overline{A} \overline{v} = \overline{A v}$. -/
theorem map_conj_mulVec {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ) (v : Fin K → ℂ) :
    A.map (starRingEnd ℂ) *ᵥ (fun j ↦ starRingEnd ℂ (v j)) =
      fun i ↦ starRingEnd ℂ ((A *ᵥ v) i) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma norm_toLp_conj {D : ℕ} (w : Fin D → ℂ) :
    ‖WithLp.toLp 2 (fun d ↦ starRingEnd ℂ (w d))‖ = ‖WithLp.toLp 2 w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun d _ ↦ by simp

private lemma norm_map_conj_toEuclideanLin_sub {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ)
    (b : Fin M → ℂ) (y : Fin K → ℂ) :
    ‖(A.map (starRingEnd ℂ)).toEuclideanLin (WithLp.toLp 2 fun j ↦ starRingEnd ℂ (y j)) -
        WithLp.toLp 2 (fun i ↦ starRingEnd ℂ (b i))‖ =
      ‖A.toEuclideanLin (WithLp.toLp 2 y) - WithLp.toLp 2 b‖ := by
  have hlhs : (A.map (starRingEnd ℂ)).toEuclideanLin (WithLp.toLp 2 fun j ↦ starRingEnd ℂ (y j)) -
      WithLp.toLp 2 (fun i ↦ starRingEnd ℂ (b i)) =
      WithLp.toLp 2 (fun i ↦ starRingEnd ℂ ((A *ᵥ y - b) i)) := by
    ext i
    simpa [Matrix.toLpLin_apply, map_sub] using congrFun (map_conj_mulVec A y) i
  have hrhs : A.toEuclideanLin (WithLp.toLp 2 y) - WithLp.toLp 2 b = WithLp.toLp 2 (A *ᵥ y - b) :=
    by ext i; simp [Matrix.toLpLin_apply]
  rw [hlhs, hrhs, norm_toLp_conj]

/-- Entrywise complex conjugation preserves Euclidean least-squares minimizers:
`WithLp.toLp 2 v` solves `A.IsLeastSquaresSol (WithLp.toLp 2 b)` iff `WithLp.toLp 2 (conj v)`
solves `(A.map conj).IsLeastSquaresSol (WithLp.toLp 2 (conj b))`. -/
theorem isLeastSquaresSol_map_conj_iff {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ)
    (b : Fin M → ℂ) (v : Fin K → ℂ) :
    A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 v) ↔
      (A.map (starRingEnd ℂ)).IsLeastSquaresSol
        (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (b i))
        (WithLp.toLp 2 fun j ↦ starRingEnd ℂ (v j)) := by
  have hf : ∀ {B : Matrix (Fin M) (Fin K) ℂ} {c : Fin M → ℂ} {w : Fin K → ℂ},
      B.IsLeastSquaresSol (WithLp.toLp 2 c) (WithLp.toLp 2 w) →
      (B.map (starRingEnd ℂ)).IsLeastSquaresSol
        (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (c i))
        (WithLp.toLp 2 fun j ↦ starRingEnd ℂ (w j)) := fun {B c w} h y' ↦ by
    let y : Fin K → ℂ := fun j ↦ starRingEnd ℂ (y'.ofLp j)
    have hy' : y' = WithLp.toLp 2 (fun j ↦ starRingEnd ℂ (y j)) := by
      ext j; simp [y]
    rw [norm_map_conj_toEuclideanLin_sub, hy', norm_map_conj_toEuclideanLin_sub]
    exact h (WithLp.toLp 2 y)
  refine ⟨hf, fun h ↦ ?_⟩
  have h2 := hf h
  have hA : (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by ext i j; simp
  have hb : (fun i ↦ starRingEnd ℂ (starRingEnd ℂ (b i))) = b := by ext i; simp
  have hv : (fun j ↦ starRingEnd ℂ (starRingEnd ℂ (v j))) = v := by ext j; simp
  simpa only [hA, hb, hv] using h2

/-- **Conjugate symmetry of the decoupled linear systems across paired frequency modes**:
for $0 < \Delta t$, $0 < \lambda < 1$, conjugation-equivariant A-stable $\delta$, right-half-plane
conjugation-equivariant $V$, real boundary data $g_n$ ($n \le N$), and $1 \le k \le N$ with
conjugate mode $k' = N + 1 - k$: $1 \le k' \le N$, $\lambda \zeta_{N + 1}^{-k'} =
\overline{\lambda \zeta_{N + 1}^{-k}}$, $\widetilde{V}(\lambda \zeta_{N + 1}^{-k'}) =
\overline{\widetilde{V}(\lambda \zeta_{N + 1}^{-k})}$, $\widehat{g}_{k'} =
\overline{\widehat{g}_k}$, and $v \in \mathbb{C}^K$ solves the mode-$k$ exact or least-squares
decoupled equation iff $\overline{v}$ solves the mode-$k'$ exact or least-squares decoupled
equation. -/
theorem decoupledFreqSystem_conj_symm {M K : ℕ} {V : ℂ → Matrix (Fin M) (Fin K) ℂ}
    {δ : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt) (r : Fin M → Fin K → ℝ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hδ_conj : ∀ ζ : ℂ, ‖ζ‖ < 1 → starRingEnd ℂ (δ ζ) = δ (starRingEnd ℂ ζ))
    (hV_conj : ∀ s : ℂ, 0 < s.re → ∀ i j, starRingEnd ℂ (V s i j) = V (starRingEnd ℂ s) i j)
    {g : ℕ → Fin M → ℂ} (hg : ∀ n ≤ N, ∀ i : Fin M, starRingEnd ℂ (g n i) = g n i) :
    let k' := N + 1 - k
    (1 ≤ k' ∧ k' ≤ N) ∧
      (lam : ℂ) * primRootOfUnity N ^ (-(k' : ℤ)) =
        starRingEnd ℂ ((lam : ℂ) * primRootOfUnity N ^ (-(k : ℤ))) ∧
      modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(k' : ℤ))) =
        (modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(k : ℤ)))).map
          (starRingEnd ℂ) ∧
      scaledDFT lam N g k' = (fun i ↦ starRingEnd ℂ (scaledDFT lam N g k i)) ∧
      ∀ v : Fin K → ℂ,
        (modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(k : ℤ))) *ᵥ v =
            scaledDFT lam N g k ↔
          modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(k' : ℤ))) *ᵥ
              (fun j ↦ starRingEnd ℂ (v j)) = scaledDFT lam N g k') ∧
        ((modSystemGenMatrix V δ dt r
            ((lam : ℂ) * primRootOfUnity N ^ (-(k : ℤ)))).IsLeastSquaresSol
            (WithLp.toLp 2 (scaledDFT lam N g k)) (WithLp.toLp 2 v) ↔
          (modSystemGenMatrix V δ dt r
            ((lam : ℂ) * primRootOfUnity N ^ (-(k' : ℤ)))).IsLeastSquaresSol
            (WithLp.toLp 2 (scaledDFT lam N g k'))
            (WithLp.toLp 2 fun j ↦ starRingEnd ℂ (v j))) := by
  intro k'
  have hmat := modSystemGenMatrix_sub_eq_map_conj hdt r hlam0 hlam1 hkN hδ_re hδ_conj hV_conj
  have hdft := scaledDFT_sub_eq_conj lam hkN hg
  refine ⟨⟨by omega, by omega⟩, scaledFreqPoint_sub_eq_conj lam hkN, hmat, hdft, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [hmat, hdft, map_conj_mulVec]
    exact ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by
      simpa using (congrArg (starRingEnd ℂ) (congrFun h i))⟩
  · rw [hmat, hdft]; exact isLeastSquaresSol_map_conj_iff _ _ v

/-- Half-spectrum conjugate extension reconstructing all frequency modes $\ell \in \{0, \dots, N\}$
from modes $0 \le \ell \le \lfloor (N + 1) / 2 \rfloor$ via
$\widehat{\varphi}_\ell = \overline{\widehat{\varphi}_{N + 1 - \ell}}$ on the upper half. -/
@[expose]
def conjugateFreqExtend {K : ℕ} (N : ℕ) (φh : ℕ → Fin K → ℂ) (l : ℕ) : Fin K → ℂ :=
  if (N + 1) / 2 < l ∧ l ≤ N then fun j ↦ starRingEnd ℂ (φh (N + 1 - l) j) else φh l

/-- Definitional unfolding of `conjugateFreqExtend`. -/
theorem conjugateFreqExtend_def {K : ℕ} (N : ℕ) (φh : ℕ → Fin K → ℂ) (l : ℕ) :
    conjugateFreqExtend N φh l =
      if (N + 1) / 2 < l ∧ l ≤ N then fun j ↦ starRingEnd ℂ (φh (N + 1 - l) j) else φh l := rfl

/-- **Half-spectrum parallel reduction for exact decoupled systems**: solving only
$0 \le \ell \le \lfloor (N + 1) / 2 \rfloor$ and extending via `conjugateFreqExtend` satisfies
`SolvesDecoupledFreqSystem` across all $0 \le \ell \le N$. -/
theorem solvesDecoupledFreqSystem_conjugateFreqExtend {M K : ℕ}
    {V : ℂ → Matrix (Fin M) (Fin K) ℂ} {δ : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt)
    (r : Fin M → Fin K → ℝ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N : ℕ}
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hδ_conj : ∀ ζ : ℂ, ‖ζ‖ < 1 → starRingEnd ℂ (δ ζ) = δ (starRingEnd ℂ ζ))
    (hV_conj : ∀ s : ℂ, 0 < s.re → ∀ i j, starRingEnd ℂ (V s i j) = V (starRingEnd ℂ s) i j)
    {g : ℕ → Fin M → ℂ} (hg : ∀ n ≤ N, ∀ i : Fin M, starRingEnd ℂ (g n i) = g n i)
    {φh : ℕ → Fin K → ℂ} (hhalf : ∀ l ≤ (N + 1) / 2,
      modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) *ᵥ φh l =
        scaledDFT lam N g l) :
    SolvesDecoupledFreqSystem V δ dt r lam N g (conjugateFreqExtend N φh) := fun l hl ↦ by
  rw [conjugateFreqExtend_def]
  split_ifs with hupper
  · set k := N + 1 - l
    have hl_eq : N + 1 - k = l := by omega
    have hsym := (decoupledFreqSystem_conj_symm hdt r hlam0 hlam1 (by omega : 1 ≤ k)
      (by omega : k ≤ N) hδ_re hδ_conj hV_conj hg).2.2.2.2 (φh k)
    simpa only [hl_eq] using hsym.1.mp (hhalf k (by omega))
  · exact hhalf l (by omega)

/-- **Half-spectrum parallel reduction for least-squares decoupled systems**: solving only
$0 \le \ell \le \lfloor (N + 1) / 2 \rfloor$ in the Euclidean least-squares sense and extending via
`conjugateFreqExtend` satisfies `SolvesDecoupledFreqLeastSquares` across all $0 \le \ell \le N$. -/
theorem solvesDecoupledFreqLeastSquares_conjugateFreqExtend {M K : ℕ}
    {V : ℂ → Matrix (Fin M) (Fin K) ℂ} {δ : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt)
    (r : Fin M → Fin K → ℝ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N : ℕ}
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re)
    (hδ_conj : ∀ ζ : ℂ, ‖ζ‖ < 1 → starRingEnd ℂ (δ ζ) = δ (starRingEnd ℂ ζ))
    (hV_conj : ∀ s : ℂ, 0 < s.re → ∀ i j, starRingEnd ℂ (V s i j) = V (starRingEnd ℂ s) i j)
    {g : ℕ → Fin M → ℂ} (hg : ∀ n ≤ N, ∀ i : Fin M, starRingEnd ℂ (g n i) = g n i)
    {φh : ℕ → Fin K → ℂ} (hhalf : ∀ l ≤ (N + 1) / 2,
      (modSystemGenMatrix V δ dt r
        ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ)))).IsLeastSquaresSol
        (WithLp.toLp 2 (scaledDFT lam N g l)) (WithLp.toLp 2 (φh l))) :
    SolvesDecoupledFreqLeastSquares V δ dt r lam N g (conjugateFreqExtend N φh) := fun l hl ↦ by
  rw [conjugateFreqExtend_def]
  split_ifs with hupper
  · set k := N + 1 - l
    have hl_eq : N + 1 - k = l := by omega
    have hsym := (decoupledFreqSystem_conj_symm hdt r hlam0 hlam1 (by omega : 1 ≤ k)
      (by omega : k ≤ N) hδ_re hδ_conj hV_conj hg).2.2.2.2 (φh k)
    simpa only [hl_eq] using hsym.2.mp (hhalf k (by omega))
  · exact hhalf l (by omega)

/-! ### Small-Time-Step Decoupled Feasibility Witness -/

/-- When every frequency-domain matrix
$\widetilde{V}(\lambda \zeta_{N + 1}^{-\ell})$ ($\ell \le N$) is `IsUnit`, each decoupled mode
equation admits a unique exact solution and `SolvesDecoupledFreqSystem` is uniquely solvable across
$0 \le \ell \le N$ for every right-hand side $g$. -/
theorem existsUnique_solvesDecoupledFreqSystem_of_isUnit {M : ℕ}
    {V : ℂ → Matrix (Fin M) (Fin M) ℂ} {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin M → ℝ}
    {lam : ℝ} {N : ℕ} (hu : ∀ l ≤ N,
      IsUnit (modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ)))))
    (g : ℕ → Fin M → ℂ) :
    (∀ l ≤ N, ∃! v : Fin M → ℂ,
      modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ))) *ᵥ v =
        scaledDFT lam N g l) ∧
      ∃ φh : ℕ → Fin M → ℂ, SolvesDecoupledFreqSystem V δ dt r lam N g φh ∧
        ∀ ψh : ℕ → Fin M → ℂ, SolvesDecoupledFreqSystem V δ dt r lam N g ψh →
          ∀ l ≤ N, ψh l = φh l := by
  let A : ℕ → Matrix (Fin M) (Fin M) ℂ :=
    fun l ↦ modSystemGenMatrix V δ dt r ((lam : ℂ) * primRootOfUnity N ^ (-(l : ℤ)))
  let φh : ℕ → Fin M → ℂ := fun l ↦ (A l)⁻¹ *ᵥ scaledDFT lam N g l
  have hsol : ∀ l ≤ N, A l *ᵥ φh l = scaledDFT lam N g l := fun l hl ↦ by
    have hdet : IsUnit (A l).det := (Matrix.isUnit_iff_isUnit_det _).mp (hu l hl)
    dsimp only [φh]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have huniq : ∀ l ≤ N, ∀ w : Fin M → ℂ, A l *ᵥ w = scaledDFT lam N g l → w = φh l :=
    fun l hl w hw ↦ by
      have hdet : IsUnit (A l).det := (Matrix.isUnit_iff_isUnit_det _).mp (hu l hl)
      dsimp only [φh]; rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec]
  exact ⟨fun l hl ↦ ⟨φh l, hsol l hl, huniq l hl⟩,
    ⟨φh, hsol, fun ψh hψ l hl ↦ huniq l hl (ψh l) (hψ l hl)⟩⟩

/-- For any $1 \times 1$ 3D MFS configuration `cfg`, generating symbol $\delta$, time step $\Delta
t$, and nonzero complex parameter $\zeta \neq 0$, the modified generating matrix
`modSystemGenMatrix (mfsMatrix3D cfg) δ dt (mfsDist cfg) ζ` is invertible (`IsUnit`). -/
theorem isUnit_modSystemGenMatrix_mfs3D_fin_one (cfg : MFSConfig 3 1 1) (δ : ℂ → ℂ) (dt : ℝ)
    {ζ : ℂ} (hζ : ζ ≠ 0) :
    IsUnit (modSystemGenMatrix (mfsMatrix3D cfg) δ dt (mfsDist cfg) ζ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
  refine Ne.isUnit ?_
  rw [modSystemGenMatrix_apply_eq, mfsMatrix3D_apply, laplaceWaveKernel3D_def]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hζ) (Complex.exp_ne_zero _))
    (div_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr (mfsDist_pos cfg 0 0).ne')))

/-- Closed-form $(0, 0)$ entry of `modSystemGenMatrix` on `unitSphereOriginMFSConfig` at
$\Delta t = 1/2$ for an arbitrary generating symbol $\delta$:
$\widetilde{V}(\zeta)_{00} = \zeta^2 / (4 \pi)$. -/
theorem modSystemGenMatrix_unitSphereOriginMFSConfig_half_apply (δ : ℂ → ℂ) (ζ : ℂ) :
    modSystemGenMatrix (mfsMatrix3D unitSphereOriginMFSConfig) δ (1 / 2)
      (mfsDist unitSphereOriginMFSConfig) ζ 0 0 = ζ ^ 2 / (4 * Real.pi) := by
  have hm : delayStep (1 / 2) (mfsDist unitSphereOriginMFSConfig 0 0) = 2 := by
    have hdiv : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [delayStep_def, mfsDist_unitSphereOriginMFSConfig, hdiv]; norm_num
  rw [modSystemGenMatrix_apply_eq, hm, mfsMatrix3D_apply, mfsDist_unitSphereOriginMFSConfig,
    laplaceWaveKernel3D_def]
  push_cast; simp only [mul_one]
  have hexp : Complex.exp (2 * δ ζ) * Complex.exp (-(δ ζ / (1 / 2))) = 1 := by
    have hsum : 2 * δ ζ + -(δ ζ / (1 / 2)) = 0 := by ring
    rw [← Complex.exp_add, hsum, Complex.exp_zero]
  linear_combination (ζ ^ 2 / (4 * (Real.pi : ℂ))) * hexp

/-- Invertibility (`IsUnit`) of the `bdf2Symbol` decoupled frequency matrix on
`unitSphereOriginMFSConfig` at $\Delta t = 1/2 < 1$ for every $\lambda \neq 0$, $N \in \mathbb{N}$,
and frequency mode $k \in \mathbb{N}$. -/
theorem isUnit_decoupledMatrix_unitSphereOriginMFSConfig_bdf2 {lam : ℝ} (hlam : lam ≠ 0)
    (N k : ℕ) :
    IsUnit (modSystemGenMatrix (mfsMatrix3D unitSphereOriginMFSConfig) bdf2Symbol (1 / 2)
      (mfsDist unitSphereOriginMFSConfig) ((lam : ℂ) * primRootOfUnity N ^ (-(k : ℤ)))) :=
  isUnit_modSystemGenMatrix_mfs3D_fin_one unitSphereOriginMFSConfig bdf2Symbol (1 / 2)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam) (zpow_ne_zero _ (primRootOfUnity_ne_zero N)))

/-- Invertibility (`IsUnit`) of the `trapezoidalSymbol` decoupled frequency matrix on
`unitSphereOriginMFSConfig` at $\Delta t = 1/2 < 1$ for every $\lambda \neq 0$, $N \in \mathbb{N}$,
and frequency mode $k \in \mathbb{N}$. -/
theorem isUnit_decoupledMatrix_unitSphereOriginMFSConfig_trapezoidal {lam : ℝ} (hlam : lam ≠ 0)
    (N k : ℕ) :
    IsUnit (modSystemGenMatrix (mfsMatrix3D unitSphereOriginMFSConfig) trapezoidalSymbol (1 / 2)
      (mfsDist unitSphereOriginMFSConfig) ((lam : ℂ) * primRootOfUnity N ^ (-(k : ℤ)))) :=
  isUnit_modSystemGenMatrix_mfs3D_fin_one unitSphereOriginMFSConfig trapezoidalSymbol (1 / 2)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam) (zpow_ne_zero _ (primRootOfUnity_ne_zero N)))

/-- **Small-$\Delta t$ decoupled FFT feasibility vs. MOT failure on `unitSphereOriginMFSConfig`**:
at $\Delta t = 1/2 < r_{00} = 1$, `modSystemWeight ... 0 = 0` so MOT fails (`mulVec` is not
injective), yet for every $0 < \lambda < 1$ and $N \in \mathbb{N}$, all decoupled frequency matrices
for both `bdf2Symbol` and `trapezoidalSymbol` are `IsUnit`, every right-hand side $g$ admits a
unique exact `SolvesDecoupledFreqSystem` solution across $0 \le k \le N$, and the trapezoidal weight
error satisfies $\|\widetilde{\omega}_j^{\lambda, N} - \widetilde{\omega}_j\| \le
(4\pi)^{-1} \lambda^{N + 1} / (1 - \lambda^{N + 1})$ for all $j \in [-N, N] \cap \mathbb{Z}$. -/
theorem decoupledFeasibility_unitSphereOriginMFSConfig {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (N : ℕ) :
    let cfg := unitSphereOriginMFSConfig
    let r := mfsDist cfg
    (1 / 2 : ℝ) < r 0 0 ∧
      modSystemWeight (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r 0 = 0 ∧
      modSystemWeight (mfsMatrix3D cfg) trapezoidalSymbol (1 / 2) r 0 = 0 ∧
      ¬ Function.Injective (modSystemWeight (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r 0).mulVec ∧
      (∀ k : ℕ,
        IsUnit (modSystemGenMatrix (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r
          ((lam : ℂ) * primRootOfUnity N ^ (-(k : ℤ)))) ∧
        IsUnit (modSystemGenMatrix (mfsMatrix3D cfg) trapezoidalSymbol (1 / 2) r
          ((lam : ℂ) * primRootOfUnity N ^ (-(k : ℤ))))) ∧
      (∀ g : ℕ → Fin 1 → ℂ,
        (∃ φh : ℕ → Fin 1 → ℂ,
          SolvesDecoupledFreqSystem (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r lam N g φh ∧
          ∀ ψh, SolvesDecoupledFreqSystem (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r lam N g ψh →
            ∀ k ≤ N, ψh k = φh k) ∧
        (∃ φh : ℕ → Fin 1 → ℂ,
          SolvesDecoupledFreqSystem (mfsMatrix3D cfg) trapezoidalSymbol (1 / 2) r lam N g φh ∧
          ∀ ψh, SolvesDecoupledFreqSystem (mfsMatrix3D cfg) trapezoidalSymbol (1 / 2) r lam N g
            ψh → ∀ k ≤ N, ψh k = φh k)) ∧
      (∀ j ∈ Icc (-(N : ℤ)) (N : ℤ),
        ‖approxModSystemWeight (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r lam N j 0 0 -
          modSystemWeightInt (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r j 0 0‖ ≤
          (4 * Real.pi)⁻¹ * lam ^ (N + 1) / (1 - lam ^ (N + 1))) := by
  intro cfg r
  have hr_eq : r 0 0 = 1 := mfsDist_unitSphereOriginMFSConfig
  have hlt : ∀ i j : Fin 1, (1 / 2 : ℝ) < r i j := fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hr_eq]; norm_num
  have hle : ∀ i j : Fin 1, (1 / 2 : ℝ) ≤ r i j := fun i j ↦ (hlt i j).le
  have hw_bdf := (modSystemGenMatrix_and_weight_zero_eq_zero_of_lt (mfsMatrix3D cfg) bdf2Symbol
    (by norm_num : (0 : ℝ) < 1 / 2) hlt).2
  have hw_trap := (modSystemGenMatrix_and_weight_zero_eq_zero_of_lt (mfsMatrix3D cfg)
    trapezoidalSymbol (by norm_num : (0 : ℝ) < 1 / 2) hlt).2
  have hnot_inj := (not_injective_modSystemWeight_zero_of_le Nat.one_pos (mfsMatrix3D cfg)
    bdf2Symbol (by norm_num : (0 : ℝ) < 1 / 2) hle).1
  refine ⟨hlt 0 0, hw_bdf, hw_trap, hnot_inj,
    fun k ↦ ⟨isUnit_decoupledMatrix_unitSphereOriginMFSConfig_bdf2 hlam0.ne' N k,
      isUnit_decoupledMatrix_unitSphereOriginMFSConfig_trapezoidal hlam0.ne' N k⟩,
    fun g ↦ ⟨(existsUnique_solvesDecoupledFreqSystem_of_isUnit
        (fun k _ ↦ isUnit_decoupledMatrix_unitSphereOriginMFSConfig_bdf2 hlam0.ne' N k) g).2,
      (existsUnique_solvesDecoupledFreqSystem_of_isUnit
        (fun k _ ↦ isUnit_decoupledMatrix_unitSphereOriginMFSConfig_trapezoidal hlam0.ne' N k)
        g).2⟩,
    fun j hj ↦ ?_⟩
  refine norm_approxModSystemWeight_sub_le_of_ball
    (differentiableOn_modSystemGenMatrix_mfs3D cfg (by norm_num : (0 : ℝ) < 1 / 2)
      differentiable_bdf2Symbol.differentiableOn (fun _ hζ ↦ re_bdf2Symbol_pos_of_norm_lt_one hζ)
      0 0)
    hlam0 hlam1 (fun ζ hζ ↦ ?_) hj
  have hζ1 : ‖ζ‖ ≤ 1 := (mem_ball_zero_iff.mp hζ).le
  rw [modSystemGenMatrix_unitSphereOriginMFSConfig_half_apply, norm_div, norm_pow, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, ← one_div]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg ζ) hζ1) (by positivity)

/-! ### Exactness on Polynomials and End-to-End Convolution Operator Error Bound -/

/-- **Exactness of `approxModSystemWeight` for bounded-degree polynomials**: if
$\widetilde{\omega}_n = 0$ for all $n > N$, then `approxModSystemWeight` equals
`modSystemWeightInt` identically for all $j \in [0, N] \cap \mathbb{Z}$ and $0 < \lambda < 1$. -/
theorem approxModSystemWeight_eq_exact_of_support {M K : ℕ}
    {V : ℂ → Matrix (Fin M) (Fin K) ℂ} {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin K → ℝ}
    {i : Fin M} {k : Fin K}
    (hdiff : DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i k) (Metric.ball 0 1))
    {N : ℕ} (hsupp : ∀ n > N, modSystemWeight V δ dt r n i k = 0)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {j : ℤ} (hj : j ∈ Icc (0 : ℤ) (N : ℤ)) :
    approxModSystemWeight V δ dt r lam N j i k = modSystemWeightInt V δ dt r j i k := by
  have hhs := hasSum_approxModSystemWeight_sub hdiff hlam0 hlam1 ⟨by linarith [hj.1], hj.2⟩
  have hzero : (fun m : ℕ ↦ modSystemWeight V δ dt r
      (j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ)).toNat i k * (lam : ℂ) ^ ((m + 1) * (N + 1))) = 0 := by
    funext m
    have h1 : (1 : ℤ) * (N + 1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ) :=
      Int.mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos m) (by omega)
    have hZ : ((j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ)).toNat : ℤ) =
        j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ) := Int.toNat_of_nonneg (by linarith [hj.1])
    have hgtZ : (N : ℤ) < j + ((m + 1 : ℕ) : ℤ) * (N + 1 : ℤ) := by linarith [hj.1]
    rw [hsupp _ (by omega), zero_mul]; rfl
  rw [hzero] at hhs; exact sub_eq_zero.mp (hhs.unique hasSum_zero)

/-- **End-to-end operator error bound between `approxModSystemConv` and `modSystemConv`**:
under entrywise uniform boundedness $\|\widetilde{V}(\zeta)_{ik}\| \le B$ on `Metric.ball 0 1`,
for every $0 < \lambda < 1$, every $n \le N$, and every $\varphi$,
$$\|(\widetilde{A}^{\lambda, N} \varphi)_n i - (V(\widetilde{\partial}_t^{\Delta t}) \varphi)_n i\|
  \le \frac{B \lambda^{N + 1}}{1 - \lambda^{N + 1}}
      \sum_{j = 0}^N \sum_{k = 1}^K \|\varphi_j k\|.$$ -/
theorem norm_approxModSystemConv_sub_modSystemConv_le {M K : ℕ}
    {V : ℂ → Matrix (Fin M) (Fin K) ℂ} {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin K → ℝ} {i : Fin M}
    (hdiff : ∀ k : Fin K,
      DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i k) (Metric.ball 0 1))
    {lam B : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hB : ∀ (k : Fin K) (ζ : ℂ), ζ ∈ Metric.ball (0 : ℂ) 1 →
      ‖modSystemGenMatrix V δ dt r ζ i k‖ ≤ B)
    {N : ℕ} (φ : ℕ → Fin K → ℂ) {n : ℕ} (hn : n ≤ N) :
    ‖approxModSystemConv V δ dt r lam N φ n i - modSystemConv V δ dt r φ n i‖ ≤
      (B * lam ^ (N + 1) / (1 - lam ^ (N + 1))) *
        ∑ j ∈ Finset.range (N + 1), ∑ k : Fin K, ‖φ j k‖ := by
  have hexact : modSystemConv V δ dt r φ n i = ∑ j ∈ Finset.range (N + 1), ∑ k : Fin K,
      modSystemWeightInt V δ dt r ((n : ℤ) - (j : ℤ)) i k * φ j k := by
    rw [modSystemConv_def, Finset.sum_apply,
      ← Finset.union_sdiff_of_subset (Finset.range_mono (Nat.succ_le_succ hn)),
      Finset.sum_union Finset.disjoint_sdiff]
    have htail : ∑ j ∈ Finset.range (N + 1) \ Finset.range (n + 1),
        ∑ k : Fin K, modSystemWeightInt V δ dt r ((n : ℤ) - (j : ℤ)) i k * φ j k = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot : ¬ j < n + 1 := by simpa using (Finset.mem_sdiff.mp hj).2
        simp [modSystemWeightInt_of_neg V δ dt r (by omega : (n : ℤ) - (j : ℤ) < 0)]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have htoNat : ((n : ℤ) - (j : ℤ)).toNat = n - j := by omega
    simp only [Matrix.mulVec, dotProduct,
      modSystemWeightInt_of_nonneg V δ dt r (by omega : 0 ≤ (n : ℤ) - (j : ℤ)), htoNat]
  rw [approxModSystemConv_def, Finset.sum_apply, hexact, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_approxModSystemWeight_sub_le_of_ball (hdiff k) hlam0 hlam1
    (hB k) ⟨by omega, by omega⟩) (norm_nonneg _)

end Papers.arxiv_2203_00996

end
