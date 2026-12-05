module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.CoulombChargeDefs
public import Papers.arxiv_2206_07374.CoulombAsymptotics

import Papers.arxiv_2206_07374.AdiabaticDiagonalization
import Papers.arxiv_2206_07374.Stage1Asymptotics
import Papers.arxiv_2206_07374.ThreeBodyWitness
import PaperLib.Analysis.SpecialFunctions.CoulombWave.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concrete Three-Body Coulomb Non-Vacuity Witness and Stage-1 Discrepancy Counterexample

Formalization under standard Lean axioms of:
1. Unconditional three-body Coulomb non-vacuity witness on six-dimensional Jacobi configuration
   space with complete hyperspherical harmonics and pair charges `![1, 0, 0]`:
   - `exists_threeBody_coulomb_noncommuting_asymptotics`: simultaneously witnesses
     $[\mathbb{C}, \mathbb{L}] \ne 0$, strictly simple eigenvalues of $\mathbb{C}$, smooth unitary
     adiabatic diagonalization, $O(R^{-3})$ coupled-channel residual decay, and $O(R^{-1})$
     Stage-1 asymptotic equivalence.
2. Shared asymptotic lower-bound and diagonal Coulomb wave norm lemmas:
   - `ne_zero_and_not_isLittleO_neg_two_of_lower_bound`, `rpow_neg_three_isLittleO_neg_two`,
     `partialWavePrefactor_norm_pos`, `diagCoulombWaveMinus_eventually_norm_ge`,
     `diagCoulombWavePlus_eventually_norm_ge`.
3. Compiling counterexample and sharpness theorems on both abstract finite-channel systems and the
   concrete non-commuting three-body Coulomb witness for the Stage-1 shifted-argument radial
   equation discrepancy (`Eq. E0`, `3B-Coulomb-en.tex:313`) documented in
   `Papers/arxiv_2206_07374/README.md` (`## Formalization Notes`):
   - `stage1ShiftedScattering_leadingResidual_not_isLittleO`,
     `threeBody_stage1ShiftedScattering_leadingResidual_nonzero`.
-/

public section

noncomputable section

open Asymptotics Filter
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2206_07374

/-! ### 1. Unconditional three-body Coulomb non-vacuity and asymptotic witness -/

/-- Unconditional end-to-end three-body Coulomb scattering asymptotic theorem: there exist two
concrete hyperspherical modes $K_0 \ne K_1$ (of degrees $0$ and $2$) for the three-body Coulomb
interaction `![1, 0, 0]` in `canonicalJacobiFrame` such that $[\mathbb{C}, \mathbb{L}] \ne 0$,
$\mathbb{C}$ has strictly distinct eigenvalues, $\mathbb{C} + R^{-1}\mathbb{L}$ admits a smooth
unitary adiabatic diagonalization $(\mathbb{W}(R), \mathbb{D}(R))$, and for every continuum
$S$-matrix $\hat{\mathbb{S}}_c$ and every momentum $P > 0$, `coulombScatteringAsymp` solves the
coupled-channel radial Schrödinger system to $O(R^{-3})$ while matching `stage1ShiftedScattering`
to $O(R^{-1})$. -/
theorem exists_threeBody_coulomb_noncommuting_asymptotics :
    ∃ (K₀ K₁ : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℝ)
      (W : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (D : ℝ → Fin 2 → ℝ),
      let modes : Fin 2 → ℕ := ![K₀, K₁]
      let deg : Fin 2 → ℕ := fun i ↦ completeHypersphericalHarmonics.deg (modes i)
      let C := coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics
        ![1, 0, 0] modes
      let L := centrifugalMatrix deg
      completeHypersphericalHarmonics.deg K₀ = 0 ∧
      completeHypersphericalHarmonics.deg K₁ = 2 ∧
      K₀ ≠ K₁ ∧
      C.IsHermitian ∧
      C * L ≠ L * C ∧
      d 0 ≠ d 1 ∧
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      Vᴴ * C * V = Matrix.diagonal (fun K ↦ (d K : ℂ)) ∧
      IsAdiabaticDiagonalization C L V d W D ∧
      ∀ (S_hat : Matrix (Fin 2) (Fin 2) ℂ) {P : ℝ}, 0 < P →
        coulombMatrixResidual C L P
            (coulombScatteringAsymp deg V W (adiabaticConnection V L d) d
              (firstOrderEigenvalue V L)
              (phaseMatchedZ0Minus deg (firstOrderEigenvalue V L))
              (phaseMatchedZ0Plus deg (firstOrderEigenvalue V L)) S_hat P)
          =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) ∧
        (fun R : ℝ ↦
          coulombScatteringAsymp deg V W (adiabaticConnection V L d) d
              (firstOrderEigenvalue V L)
              (phaseMatchedZ0Minus deg (firstOrderEigenvalue V L))
              (phaseMatchedZ0Plus deg (firstOrderEigenvalue V L)) S_hat P R -
            stage1ShiftedScattering deg V d S_hat P R)
          =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  obtain ⟨K₀, K₁, hdeg₀, hdeg₁, hK_ne, hrest⟩ := exists_noncommuting_threeBody_coulomb_twoChannel
  dsimp only at hrest
  rcases hrest with ⟨hC, hCL_ne, heig_ne⟩
  let modes : Fin 2 → ℕ := ![K₀, K₁]
  let deg : Fin 2 → ℕ := fun i ↦ completeHypersphericalHarmonics.deg (modes i)
  let C := coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics
    ![1, 0, 0] modes
  let V : Matrix (Fin 2) (Fin 2) ℂ := (hC.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  let d : Fin 2 → ℝ := hC.eigenvalues
  have hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := hC.eigenvectorUnitary.2
  have hdiag : Vᴴ * C * V = Matrix.diagonal (fun K ↦ (d K : ℂ)) := by
    have hspec := hC.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, Matrix.star_eq_conjTranspose]
      at hspec
    simpa [V, d, Function.comp_def, RCLike.ofReal_real_eq_id] using hspec
  have hd_ne : d 0 ≠ d 1 := heig_ne
  have hsim : ∀ i j : Fin 2, i ≠ j → d i ≠ d j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd_ne
    · exact hd_ne.symm
    · exact (hij rfl).elim
  obtain ⟨W, D, hadiab⟩ :=
    exists_adiabaticDiagonalization hC (centrifugalMatrix_isHermitian deg) hV hdiag hsim
  refine ⟨K₀, K₁, V, d, W, D, hdeg₀, hdeg₁, hK_ne, hC, hCL_ne, hd_ne, hV, hdiag, hadiab, ?_⟩
  intro S_hat P hP
  exact ⟨coulombScatteringAsymp_centrifugal_matrixResidual_isBigO deg hadiab _ _ S_hat hP,
    coulombScatteringAsymp_equiv_stage1Shifted deg hadiab (centrifugalMatrix_posSemidef deg)
      S_hat hP⟩

/-! ### 2. Shared lower-bound and wave-norm helpers -/

/-- If `c₀ * R ^ (-2 : ℝ) ≤ ‖f R‖` eventually as `R → ∞` with `c₀ > 0`, then `f R` is eventually
nonzero and `f` is not $o(R^{-2})$ as `R → ∞`. -/
theorem ne_zero_and_not_isLittleO_neg_two_of_lower_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ᶠ R : ℝ in atTop, c₀ * R ^ (-2 : ℝ) ≤ ‖f R‖) :
    (∀ᶠ R : ℝ in atTop, f R ≠ 0) ∧ ¬ (f =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ))) := by
  have hev_ne : ∀ᶠ R : ℝ in atTop, f R ≠ 0 := by
    refine ((eventually_gt_atTop (0 : ℝ)).and hlow).mono fun R ⟨hR, hb⟩ h0 ↦ ?_
    have hpos : 0 < c₀ * R ^ (-2 : ℝ) := mul_pos hc₀ (Real.rpow_pos_of_pos hR (-2 : ℝ))
    rw [h0, norm_zero] at hb
    linarith
  refine ⟨hev_ne, fun ho ↦ ?_⟩
  have hup := ho.bound (half_pos hc₀)
  obtain ⟨R, ⟨hR, hb⟩, hu⟩ :=
    (((eventually_gt_atTop (0 : ℝ)).and hlow).and hup).exists
  have hrpos : 0 < R ^ (-2 : ℝ) := Real.rpow_pos_of_pos hR (-2 : ℝ)
  rw [Real.norm_of_nonneg hrpos.le] at hu
  have hle : c₀ * R ^ (-2 : ℝ) ≤ (c₀ / 2) * R ^ (-2 : ℝ) := hb.trans hu
  have hcle : c₀ ≤ c₀ / 2 := le_of_mul_le_mul_right hle hrpos
  linarith

/-- The power function `R ↦ R ^ (-3 : ℝ)` is $o(R^{-2})$ as `R → ∞`. -/
theorem rpow_neg_three_isLittleO_neg_two :
    (fun R : ℝ ↦ R ^ (-3 : ℝ)) =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  refine (eventually_gt_atTop (max 1 c⁻¹)).mono fun R hR ↦ ?_
  have hR1 : 1 < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hRpos : 0 < R := lt_trans zero_lt_one hR1
  have hRc : c⁻¹ < R := lt_of_le_of_lt (le_max_right _ _) hR
  have hinv_le : R⁻¹ ≤ c := by
    have hcR : 1 < R * c := (inv_lt_iff_one_lt_mul₀ hc).mp hRc
    exact ((inv_lt_iff_one_lt_mul₀ hRpos).mpr (by linarith)).le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _)]
  have hsplit : R ^ (-3 : ℝ) = R⁻¹ * R ^ (-2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hRpos]
    norm_num
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hRpos.le _)

/-- The partial-wave normalization prefactor `partialWavePrefactor k` has strictly positive norm
for every hyperspherical degree `k`. -/
theorem partialWavePrefactor_norm_pos (k : ℕ) : 0 < ‖partialWavePrefactor k‖ := by
  rw [norm_pos_iff, partialWavePrefactor_def]
  refine div_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma eventually_norm_ge_half_of_sub_exp_tendsto_zero {u : ℝ → ℂ} {φ : ℝ → ℝ}
    {c : ℂ} (htend : Tendsto (fun R : ℝ ↦ u R - c * Complex.exp ((φ R : ℂ) * Complex.I))
      atTop (𝓝 0)) :
    ∀ᶠ R : ℝ in atTop, ‖c‖ / 2 ≤ ‖u R‖ := by
  by_cases hc : c = 0
  · subst hc
    simp only [norm_zero, zero_div]
    exact Eventually.of_forall fun R ↦ norm_nonneg _
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hmem : ∀ᶠ R : ℝ in atTop,
        dist (u R - c * Complex.exp ((φ R : ℂ) * Complex.I)) 0 < ‖c‖ / 2 :=
      htend (Metric.ball_mem_nhds 0 (half_pos hc_pos))
    refine hmem.mono fun R hR ↦ ?_
    rw [dist_zero_right] at hR
    have hmain : ‖c * Complex.exp ((φ R : ℂ) * Complex.I)‖ = ‖c‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have htri : ‖c * Complex.exp ((φ R : ℂ) * Complex.I)‖ ≤
        ‖u R - c * Complex.exp ((φ R : ℂ) * Complex.I)‖ + ‖u R‖ := by
      calc ‖c * Complex.exp ((φ R : ℂ) * Complex.I)‖
          = ‖c * Complex.exp ((φ R : ℂ) * Complex.I) - u R + u R‖ := by rw [sub_add_cancel]
        _ ≤ ‖c * Complex.exp ((φ R : ℂ) * Complex.I) - u R‖ + ‖u R‖ := norm_add_le _ _
        _ = ‖u R - c * Complex.exp ((φ R : ℂ) * Complex.I)‖ + ‖u R‖ := by rw [norm_sub_rev]
    linarith

/-- The diagonal incoming Stage-2 Coulomb wave `diagCoulombWaveMinus deg d d1 P R K K` has norm
eventually bounded below by `‖partialWavePrefactor (deg K)‖ / 2` as `R → ∞`. -/
theorem diagCoulombWaveMinus_eventually_norm_ge {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (K : ι) (hd1 : 0 ≤ d1 K) (hP : 0 < P) :
    ∀ᶠ R : ℝ in atTop,
      ‖partialWavePrefactor (deg K)‖ / 2 ≤ ‖diagCoulombWaveMinus deg d d1 P R K K‖ := by
  have hasymp := diagCoulombWaveMinus_asymptotic deg d d1 K hd1 hP
  have htend := hasymp.trans_tendsto tendsto_inv_atTop_zero
  let φ : ℝ → ℝ := fun R ↦
    -(P * R - sommerfeldParam (d K) P * Real.log (2 * P * R) -
      effectiveOrbitalL (d1 K) * Real.pi / 2)
  have htend' : Tendsto (fun R : ℝ ↦ diagCoulombWaveMinus deg d d1 P R K K -
      partialWavePrefactor (deg K) * Complex.exp ((φ R : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine htend.congr fun R ↦ ?_
    dsimp only [φ]
    congr 1; congr 1; congr 1
    push_cast
    ring
  exact eventually_norm_ge_half_of_sub_exp_tendsto_zero htend'

/-- The diagonal outgoing Stage-2 Coulomb wave `diagCoulombWavePlus deg d d1 P R K K` has norm
eventually bounded below by `‖partialWavePrefactor (deg K)‖ / 2` as `R → ∞`. -/
theorem diagCoulombWavePlus_eventually_norm_ge {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P : ℝ} (K : ι) (hd1 : 0 ≤ d1 K) (hP : 0 < P) :
    ∀ᶠ R : ℝ in atTop,
      ‖partialWavePrefactor (deg K)‖ / 2 ≤ ‖diagCoulombWavePlus deg d d1 P R K K‖ := by
  have hasymp := diagCoulombWavePlus_asymptotic deg d d1 K hd1 hP
  have htend := hasymp.trans_tendsto tendsto_inv_atTop_zero
  let φ : ℝ → ℝ := fun R ↦
    P * R - sommerfeldParam (d K) P * Real.log (2 * P * R) -
      effectiveOrbitalL (d1 K) * Real.pi / 2
  have htend' : Tendsto (fun R : ℝ ↦ diagCoulombWavePlus deg d d1 P R K K -
      partialWavePrefactor (deg K) * Complex.exp ((φ R : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine htend.congr fun R ↦ ?_
    dsimp only [φ]
    congr 1; congr 1; congr 1
    push_cast
    ring
  exact eventually_norm_ge_half_of_sub_exp_tendsto_zero htend'

/-! ### 3. Discrepancy 1: Stage-1 shifted radial argument (`Eq. E0` vs `Eq. CCE-Matr-0`) -/

private lemma mul_diag_mul_entry_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (w : ι → ℂ) (i j : ι) :
    (A * Matrix.diagonal w * B) i j = ∑ K : ι, A i K * B K j * w K := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun K _ ↦ by ring

private lemma deriv_diag_mul_const_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ → ℂ) (A B : Matrix ι ι ℂ) {r : ℝ}
    (hu : ∀ K : ι, DifferentiableAt ℝ (u K) r) :
    DifferentiableAt ℝ (fun t ↦ A * Matrix.diagonal (fun K ↦ u K t) * B) r ∧
    deriv (fun t ↦ A * Matrix.diagonal (fun K ↦ u K t) * B) r =
      A * Matrix.diagonal (fun K ↦ deriv (u K) r) * B := by
  have hd : HasDerivAt (fun t ↦ A * Matrix.diagonal (fun K ↦ u K t) * B)
      (A * Matrix.diagonal (fun K ↦ deriv (u K) r) * B) r := by
    rw [hasDerivAt_matrix_iff]
    intro i j
    have hfun : (fun t ↦ (A * Matrix.diagonal (fun K ↦ u K t) * B) i j) =
        fun t ↦ ∑ K : ι, A i K * B K j * u K t := funext fun t ↦ mul_diag_mul_entry_aux A B _ i j
    rw [hfun, mul_diag_mul_entry_aux A B (fun K ↦ deriv (u K) r) i j]
    exact HasDerivAt.fun_sum fun K _ ↦ (hu K).hasDerivAt.const_mul (A i K * B K j)
  exact ⟨hd.differentiableAt, hd.deriv⟩

private lemma shifted_coulombWaveMinus_ode_residual (c : ℂ) (d P θ R : ℝ)
    (hP : 0 < P) (hPR : 0 < P * R - θ) :
    let u : ℝ → ℂ := fun t ↦ c * Complex.coulombWaveMinus 0 (sommerfeldParam d P) (P * t - θ)
    (∀ᶠ r in 𝓝 R, DifferentiableAt ℝ u r) ∧
    DifferentiableAt ℝ (deriv u) R ∧
    -deriv (deriv u) R - (P : ℂ) ^ 2 * u R + ((d : ℂ) / (R : ℂ)) * u R =
      (((d : ℂ) / (R : ℂ)) - ((d : ℂ) / ((R : ℂ) - (θ : ℂ) / (P : ℂ)))) * u R := by
  dsimp only
  rw [sommerfeldParam_def]
  set f : ℝ → ℂ := Complex.coulombWaveMinus 0 (d / (2 * P))
  have hmem : ∀ᶠ r in 𝓝 R, 0 < P * r - θ :=
    (continuous_const.mul continuous_id |>.sub continuous_const).isOpen_preimage _ isOpen_Ioi
      |>.mem_nhds hPR
  have haff : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ P * t - θ) P r := fun r ↦ by
    simpa using ((hasDerivAt_id r).const_mul P).sub_const θ
  have hd1 : ∀ᶠ r in 𝓝 R, DifferentiableAt ℝ (fun t ↦ f (P * t - θ)) r :=
    hmem.mono fun r hr ↦ by
      obtain ⟨w, hw⟩ := Complex.hasDerivAt_coulombWaveMinus le_rfl (d / (2 * P)) hr
      change DifferentiableAt ℝ (f ∘ fun t : ℝ ↦ P * t - θ) r
      exact (hw.scomp r (haff r)).differentiableAt
  have hev1 : deriv (fun t ↦ f (P * t - θ)) =ᶠ[𝓝 R]
      fun r : ℝ ↦ (P : ℂ) * deriv f (P * r - θ) := by
    filter_upwards [hmem] with r hr
    obtain ⟨w, hw⟩ := Complex.hasDerivAt_coulombWaveMinus le_rfl (d / (2 * P)) hr
    have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ P * t - θ) (P • w) r := hw.scomp r (haff r)
    change deriv (f ∘ fun t : ℝ ↦ P * t - θ) r = _
    rw [hcomp.deriv, hw.deriv, Complex.real_smul, mul_comm]
  obtain ⟨w2, hw2⟩ := Complex.hasDerivAt_deriv_coulombWaveMinus le_rfl (d / (2 * P)) hPR
  have hcomp2 : HasDerivAt (fun r ↦ (P : ℂ) * deriv f (P * r - θ)) ((P : ℂ) * (P • w2)) R := by
    have hs : HasDerivAt (deriv f ∘ fun t : ℝ ↦ P * t - θ) (P • w2) R := hw2.scomp R (haff R)
    exact hs.const_mul (P : ℂ)
  have hd2 := hcomp2.differentiableAt.congr_of_eventuallyEq hev1
  have hconst_eq : deriv (fun t ↦ c * f (P * t - θ)) =ᶠ[𝓝 R]
      fun r ↦ c * deriv (fun s ↦ f (P * s - θ)) r := hd1.mono fun r hr ↦ deriv_const_mul c hr
  have hode := Complex.coulombWaveMinus_ode le_rfl (d / (2 * P)) hPR
  simp only [Complex.ofReal_zero, zero_add, zero_mul, zero_div, add_zero] at hode
  change -deriv (deriv f) (P * R - θ) +
    (2 * ((d / (2 * P) : ℝ) : ℂ) / ((P * R - θ : ℝ) : ℂ) - 1) * f (P * R - θ) = 0 at hode
  have hPR_ne : ((P * R - θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPR.ne'
  have hP_ne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have _hsh_ne : (R : ℂ) - (θ : ℂ) / (P : ℂ) ≠ 0 := fun h ↦ hPR_ne <| by
    calc ((P * R - θ : ℝ) : ℂ) = (P : ℂ) * ((R : ℂ) - (θ : ℂ) / (P : ℂ)) := by
          push_cast; field_simp
      _ = 0 := by rw [h, mul_zero]
  have harg : (2 * ((d / (2 * P) : ℝ) : ℂ) / ((P * R - θ : ℝ) : ℂ) - 1) * (P : ℂ) ^ 2 =
      (d : ℂ) / ((R : ℂ) - (θ : ℂ) / (P : ℂ)) - (P : ℂ) ^ 2 := by push_cast; field_simp
  refine ⟨hd1.mono fun r hr ↦ hr.const_mul c,
    (hd2.const_mul c).congr_of_eventuallyEq hconst_eq, ?_⟩
  rw [hconst_eq.deriv_eq, deriv_const_mul c hd2, hev1.deriv_eq, hcomp2.deriv,
    Complex.real_smul, ← hw2.deriv]
  have hshift0 : -(c * ((P : ℂ) * ((P : ℂ) * deriv (deriv f) (P * R - θ)))) +
        ((d : ℂ) / ((R : ℂ) - (θ : ℂ) / (P : ℂ)) - (P : ℂ) ^ 2) * (c * f (P * R - θ)) = 0 := by
    calc -(c * ((P : ℂ) * ((P : ℂ) * deriv (deriv f) (P * R - θ)))) +
          ((d : ℂ) / ((R : ℂ) - (θ : ℂ) / (P : ℂ)) - (P : ℂ) ^ 2) * (c * f (P * R - θ))
        = c * (P : ℂ) ^ 2 * (-deriv (deriv f) (P * R - θ) +
            (2 * ((d / (2 * P) : ℝ) : ℂ) / ((P * R - θ : ℝ) : ℂ) - 1) * f (P * R - θ)) := by
          rw [← harg]; ring
      _ = 0 := by rw [hode, mul_zero]
  linear_combination hshift0

/-- Sharpness and counterexample for Eq. (`E0`) (`3B-Coulomb-en.tex:313`): whenever at least one
eigencharge $d_K$ of $\mathbb{C}$ is nonzero, the Stage-1 shifted-argument wave matrix
`stage1ShiftedScattering` with $\hat{\mathbb{S}}_c = 0$ has eventually nonzero residual in the
leading Coulomb equation (`Eq. CCE-Matr-0`) and is not $o(R^{-2})$. -/
theorem stage1ShiftedScattering_leadingResidual_not_isLittleO
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (deg : ι → ℕ) (V : Matrix ι ι ℂ) (d : ι → ℝ) {P : ℝ} (hP : 0 < P)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hdiag : Vᴴ * C * V = Matrix.diagonal fun K ↦ (d K : ℂ))
    (hd : ∃ K : ι, d K ≠ 0) :
    (∀ᶠ R : ℝ in atTop,
      coulombLeadingResidual C P (stage1ShiftedScattering deg V d 0 P) R ≠ 0) ∧
    ¬ (coulombLeadingResidual C P (stage1ShiftedScattering deg V d 0 P)
      =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ))) := by
  obtain ⟨K₀, hd₀⟩ := hd
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hC_eq : C = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ := by
    calc C = (V * Vᴴ) * C * (V * Vᴴ) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * C * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ := by rw [hdiag]
  let θ : ι → ℝ := fun K ↦ hyperEll (deg K) * Real.pi / 2
  let cK : ι → ℂ := fun K ↦ partialWavePrefactor (deg K)
  let um : ι → ℝ → ℂ := fun K r ↦
    cK K * Complex.coulombWaveMinus 0 (sommerfeldParam (d K) P) (P * r - θ K)
  have hsc_eq : stage1ShiftedScattering deg V d 0 P =
      fun r ↦ V * Matrix.diagonal (fun K ↦ um K r) * Vᴴ := by
    ext r i j
    simp [stage1ShiftedScattering_def, stage1ShiftedWaveMinus_def, um, cK, θ]
  have hbig : ∀ᶠ R : ℝ in atTop, ∀ K : ι, 0 < P * R - θ K := eventually_all.mpr fun K ↦
    ((tendsto_const_nhds.pos_mul_atTop hP tendsto_id).atTop_add
      tendsto_const_nhds).eventually_gt_atTop 0
  have hconj_eq : ∀ᶠ R : ℝ in atTop,
      (Vᴴ * coulombLeadingResidual C P (stage1ShiftedScattering deg V d 0 P) R * V) K₀ K₀ =
        (((d K₀ : ℂ) / (R : ℂ)) - ((d K₀ : ℂ) / ((R : ℂ) - (θ K₀ : ℂ) / (P : ℂ)))) *
          um K₀ R := by
    filter_upwards [hbig, eventually_gt_atTop (0 : ℝ)] with R hPR _
    have hm_all := fun K ↦ shifted_coulombWaveMinus_ode_residual (cK K) (d K) P (θ K) R hP (hPR K)
    let Lm : ℝ → Matrix ι ι ℂ := fun r ↦ V * Matrix.diagonal (fun K ↦ um K r) * Vᴴ
    have hm_nhds : ∀ᶠ r in 𝓝 R, DifferentiableAt ℝ Lm r ∧
        deriv Lm r = V * Matrix.diagonal (fun K ↦ deriv (um K) r) * Vᴴ :=
      (eventually_all.mpr fun K ↦ (hm_all K).1).mono fun r hr ↦
        deriv_diag_mul_const_aux um V Vᴴ hr
    have hm2_res := deriv_diag_mul_const_aux (fun K ↦ deriv (um K)) V Vᴴ (fun K ↦ (hm_all K).2.1)
    have hm_eq : deriv Lm =ᶠ[𝓝 R] fun t ↦ V * Matrix.diagonal (fun K ↦ deriv (um K) t) * Vᴴ :=
      hm_nhds.mono fun _ h ↦ h.2
    have hd_eq : deriv (deriv Lm) R =
        deriv (fun t ↦ V * Matrix.diagonal (fun K ↦ deriv (um K) t) * Vᴴ) R := hm_eq.deriv_eq
    have hd2 : deriv (deriv Lm) R = V * Matrix.diagonal (fun K ↦ deriv (deriv (um K)) R) * Vᴴ := by
      rw [hd_eq, hm2_res.2]
    have hres_R : coulombLeadingResidual C P (stage1ShiftedScattering deg V d 0 P) R =
        V * Matrix.diagonal (fun K ↦ -deriv (deriv (um K)) R - (P : ℂ) ^ 2 * um K R +
          ((d K : ℂ) / (R : ℂ)) * um K R) * Vᴴ := by
      rw [coulombLeadingResidual_def, hsc_eq]
      change -deriv (deriv Lm) R - ((P : ℂ) ^ 2) • Lm R + ((R : ℂ)⁻¹ • C) * Lm R = _
      rw [hd2, hC_eq]
      dsimp only [Lm]
      have hC_diag : ((R : ℂ)⁻¹ • (V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ)) *
          (V * Matrix.diagonal (fun K ↦ um K R) * Vᴴ) =
          V * (((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ))) *
            Matrix.diagonal (fun K ↦ um K R)) * Vᴴ := by
        calc ((R : ℂ)⁻¹ • (V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * Vᴴ)) *
              (V * Matrix.diagonal (fun K ↦ um K R) * Vᴴ)
            = (R : ℂ)⁻¹ • (V * Matrix.diagonal (fun K ↦ (d K : ℂ)) * (Vᴴ * V) *
                Matrix.diagonal (fun K ↦ um K R) * Vᴴ) := by
                  simp only [Matrix.smul_mul, Matrix.mul_assoc]
          _ = V * (((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ))) *
                Matrix.diagonal (fun K ↦ um K R)) * Vᴴ := by
                  rw [hVV', Matrix.mul_one]
                  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [hC_diag]
      have hcomb : -Matrix.diagonal (fun K ↦ deriv (deriv (um K)) R) -
          ((P : ℂ) ^ 2) • Matrix.diagonal (fun K ↦ um K R) +
          ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ))) *
            Matrix.diagonal (fun K ↦ um K R) =
          Matrix.diagonal (fun K ↦ -deriv (deriv (um K)) R - (P : ℂ) ^ 2 * um K R +
            ((d K : ℂ) / (R : ℂ)) * um K R) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_mul,
            Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
            div_eq_mul_inv]
          ring
        · simp [hij]
      rw [← hcomb]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    rw [hres_R]
    set D_res : ι → ℂ := fun K ↦
      -deriv (deriv (um K)) R - (P : ℂ) ^ 2 * um K R + ((d K : ℂ) / (R : ℂ)) * um K R
    have hcancel : Vᴴ * (V * Matrix.diagonal D_res * Vᴴ) * V = Matrix.diagonal D_res := by
      calc Vᴴ * (V * Matrix.diagonal D_res * Vᴴ) * V
          = (Vᴴ * V) * Matrix.diagonal D_res * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal D_res := by rw [hVV', Matrix.one_mul, Matrix.mul_one]
    rw [hcancel, Matrix.diagonal_apply_eq]
    exact (hm_all K₀).2.2
  have hθ_pos : 0 < θ K₀ := by
    dsimp only [θ]
    have h1 : 0 < hyperEll (deg K₀) := by rw [hyperEll_def]; positivity
    exact div_pos (mul_pos h1 Real.pi_pos) two_pos
  have hum_norm : ∀ᶠ R : ℝ in atTop, ‖cK K₀‖ / 2 ≤ ‖um K₀ R‖ := by
    have htend_z : Tendsto (fun R : ℝ ↦ P * R - θ K₀) atTop atTop :=
      (Filter.Tendsto.const_mul_atTop hP tendsto_id).atTop_add tendsto_const_nhds
    have hasymp := ((Complex.coulombWaveMinus_asymptotic le_rfl
      (sommerfeldParam (d K₀) P)).comp_tendsto htend_z).const_mul_left (cK K₀)
    have htend0 := hasymp.trans_tendsto (tendsto_inv_atTop_zero.comp htend_z)
    let φ : ℝ → ℝ := fun R ↦
      -(P * R - θ K₀ - sommerfeldParam (d K₀) P * Real.log (2 * (P * R - θ K₀)))
    have htend0' : Tendsto (fun R : ℝ ↦ um K₀ R - cK K₀ * Complex.exp ((φ R : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      refine htend0.congr fun R ↦ ?_
      dsimp only [um, φ, Function.comp_def]
      rw [mul_sub]
      congr 1; congr 1; congr 1
      push_cast
      ring
    exact eventually_norm_ge_half_of_sub_exp_tendsto_zero htend0'
  set g : ℝ → ℂ := fun R ↦
    (Vᴴ * coulombLeadingResidual C P (stage1ShiftedScattering deg V d 0 P) R * V) K₀ K₀
  set α : ℝ := |d K₀ * θ K₀ / P| * (‖cK K₀‖ / 2)
  have hα_pos : 0 < α := by
    refine mul_pos (abs_pos.mpr ?_) (half_pos (partialWavePrefactor_norm_pos (deg K₀)))
    exact div_ne_zero (mul_ne_zero hd₀ hθ_pos.ne') hP.ne'
  have hlow : ∀ᶠ R : ℝ in atTop, α * R ^ (-2 : ℝ) ≤ ‖g R‖ := by
    filter_upwards [hconj_eq, hum_norm, eventually_gt_atTop (max 1 (θ K₀ / P))] with
      R hg_eq hum_ge hR_gt
    have hR0 : 0 < R := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hR_gt)
    have hRsh : 0 < R - θ K₀ / P := sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) hR_gt)
    have hRsh_le : R - θ K₀ / P ≤ R := by linarith [div_pos hθ_pos hP]
    have hdiff_r : d K₀ / R - d K₀ / (R - θ K₀ / P) =
        -(d K₀ * θ K₀ / P) / (R * (R - θ K₀ / P)) := by
      rw [mul_div_assoc]
      set s : ℝ := θ K₀ / P
      have hR_ne : R ≠ 0 := hR0.ne'
      have hs_ne : R - s ≠ 0 := hRsh.ne'
      field_simp [hR_ne, hs_ne]
      ring
    have hdiff_c : ((d K₀ : ℂ) / (R : ℂ)) - ((d K₀ : ℂ) / ((R : ℂ) - (θ K₀ : ℂ) / (P : ℂ))) =
        -((d K₀ * θ K₀ / P : ℝ) : ℂ) / ((R : ℂ) * (((R - θ K₀ / P : ℝ) : ℂ))) := by
      calc ((d K₀ : ℂ) / (R : ℂ)) - ((d K₀ : ℂ) / ((R : ℂ) - (θ K₀ : ℂ) / (P : ℂ)))
          = ((d K₀ / R - d K₀ / (R - θ K₀ / P) : ℝ) : ℂ) := by push_cast; rfl
        _ = ((-(d K₀ * θ K₀ / P) / (R * (R - θ K₀ / P)) : ℝ) : ℂ) :=
            congrArg Complex.ofReal hdiff_r
        _ = -((d K₀ * θ K₀ / P : ℝ) : ℂ) / ((R : ℂ) * (((R - θ K₀ / P : ℝ) : ℂ))) := by
            rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul]
    dsimp only [g]
    rw [hg_eq, hdiff_c, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, Complex.norm_real,
      Real.norm_of_nonneg hRsh.le]
    have hdenom_le : R * (R - θ K₀ / P) ≤ R ^ 2 := by nlinarith
    have hfrac_ge : |d K₀ * θ K₀ / P| * R ^ (-2 : ℝ) ≤
        |d K₀ * θ K₀ / P| / (R * (R - θ K₀ / P)) := by
      rw [Real.rpow_neg hR0.le, Real.rpow_two, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hR0 hRsh) hdenom_le
    exact (mul_le_mul hfrac_ge hum_ge (by positivity) (by positivity)).trans_eq'
      (by dsimp only [α]; ring)
  obtain ⟨hg_ne, hg_not_o⟩ := ne_zero_and_not_isLittleO_neg_two_of_lower_bound hα_pos hlow
  refine ⟨hg_ne.mono fun R hne h0 ↦ hne (by simp [g, h0]), fun ho ↦ hg_not_o ?_⟩
  have h1 : (fun R ↦ Vᴴ * coulombLeadingResidual C P (stage1ShiftedScattering deg V d 0 P) R)
      =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    simpa only [one_mul] using (isBigO_const_const Vᴴ one_ne_zero atTop).mul_isLittleO ho
  have h2 : (fun R ↦ Vᴴ * coulombLeadingResidual C P (stage1ShiftedScattering deg V d 0 P) R * V)
      =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    simpa only [mul_one] using h1.mul_isBigO (isBigO_const_const V one_ne_zero atTop)
  exact (matrix_isLittleO_iff_entry.mp h2) K₀ K₀

/-- Concrete three-body Coulomb instance of Discrepancy 1 (`Eq. E0`, `3B-Coulomb-en.tex:313`):
on the non-commuting two-channel three-body Coulomb system, `stage1ShiftedScattering` has an
eventually nonzero $\Theta(R^{-2})$ residual in `coulombLeadingResidual`, whereas
`stage1ExactScattering` solves `coulombLeadingResidual = 0` identically on $(0, \infty)$. -/
theorem threeBody_stage1ShiftedScattering_leadingResidual_nonzero :
    ∃ (K₀ K₁ : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℝ),
      let modes : Fin 2 → ℕ := ![K₀, K₁]
      let deg : Fin 2 → ℕ := fun i ↦ completeHypersphericalHarmonics.deg (modes i)
      let C := coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics
        ![1, 0, 0] modes
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      Vᴴ * C * V = Matrix.diagonal (fun K ↦ (d K : ℂ)) ∧
      ∀ {P : ℝ}, 0 < P →
        (∀ᶠ R : ℝ in atTop,
          coulombLeadingResidual C P (stage1ShiftedScattering deg V d 0 P) R ≠ 0) ∧
        ¬ (coulombLeadingResidual C P (stage1ShiftedScattering deg V d 0 P)
          =o[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ))) ∧
        (∀ {R : ℝ}, 0 < R →
          coulombLeadingResidual C P (stage1ExactScattering deg V d 0 P) R = 0) := by
  obtain ⟨K₀, K₁, V, d, _, _, _, _, _, _, _, hd_ne, hV, hdiag, _, _⟩ :=
    exists_threeBody_coulomb_noncommuting_asymptotics
  refine ⟨K₀, K₁, V, d, hV, hdiag, fun {P} hP ↦ ?_⟩
  have hd_ex : ∃ K : Fin 2, d K ≠ 0 := by
    by_cases h0 : d 0 = 0
    · exact ⟨1, fun h1 ↦ hd_ne (h0.trans h1.symm)⟩
    · exact ⟨0, h0⟩
  obtain ⟨hne, hno⟩ :=
    stage1ShiftedScattering_leadingResidual_not_isLittleO _ V d hP hV hdiag hd_ex
  exact ⟨hne, hno, fun {R} hR ↦
    stage1ExactScattering_leadingResidual_eq_zero _ V d 0 hP hR hV hdiag⟩

end Papers.arxiv_2206_07374
