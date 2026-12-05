module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Yuan, Zhiqiang Wei, Shuangyang Li,
   Robert Schober, Giuseppe Caire, "Orthogonal Time Frequency Space Modulation -- Part III: ISAC
   and Potential Applications", arXiv:2209.05015 (v1), https://arxiv.org/abs/2209.05015.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Basic

/-!
# ULA Steering, Asymptotic Orthogonality, Channel Models, and Delay-Doppler BCCB Representation

Formalization of the antenna array, communication/sensing channel models, and delay-Doppler (DD)
circular convolution matrix representation from Sections II-A and II-B of Weijie Yuan, Zhiqiang Wei,
Shuangyang Li, Robert Schober, and Giuseppe Caire, *Orthogonal Time Frequency Space Modulation --
Part III: ISAC and Potential Applications* (`arXiv:2209.05015v1`).

## Main declarations

* `ulaSteering`, `txBeamVector`, `beamformingMatrix`, `multiBeamSignal`,
  `multiBeamSignal_beamformingMatrix`: Uniform linear array (ULA) steering vectors, transmit
  beamforming vectors, multi-beam matrix, and aligned array gain.
* `dotProduct_star_ulaSteering_eq_geom`, `norm_inv_mul_dotProduct_star_ulaSteering_le`,
  `tendsto_norm_inv_mul_dotProduct_star_ulaSteering`,
  `norm_inv_mul_dotProduct_star_ulaSteering_endfire`: exact geometric-series formula, norm decay
  bound, asymptotic orthogonality of massive-MIMO steering vectors on `(-π / 2, π / 2)`, and
  end-fire / mirror-angle sharpness counterexamples.
* `losChannelGain`, `commReceivedTimeSignal`, `commReceivedTimeSignal_beamformingMatrix_aligned`,
  `sensingEchoMulti`, `sensingEchoMulti_eq_multiBeamSignal`, `sensingEchoBeamformed`,
  `dotProduct_star_ulaSteering_sensingEchoMulti`, `tendsto_interTargetInterference_atTop`:
  free-space line-of-sight (LoS) communication channel, multi-target sensing echo, beamformed
  target extraction, and massive-MIMO inter-target interference suppression.
* `ddCircConv`, `colMajorEquiv`, `ddConvMatrix`, `ddCircConv_eq_mulVec`,
  `ddConvMatrix_eq_conjTranspose_mul_diagonal_unitaryDFT2DFlat`,
  `ddConvMatrix_eq_conjTranspose_mul_diagonal_colMajorDFT2D`, `isUnit_ddConvMatrix_iff`:
  2D DD circular convolution, column-major matrix vectorization, unitary 2D-DFT spectral
  diagonalization, and invertibility criterion.
* `erratum_eq12_index_not_injective_sim`, `erratum_eq12_index_out_of_bounds`: explicit
  counterexamples demonstrating the `(N * k' + l')` indexing typo in Eq. (12).

## Source correspondence

`OTFS_tutorial.tex` (`arXiv:2209.05015v1`):
* Section II-A, Eq. (2)–(3): `ulaSteering`, `txBeamVector`, `beamformingMatrix`,
  `multiBeamSignal`, `multiBeamSignal_beamformingMatrix`,
  `dotProduct_star_ulaSteering_txBeamVector`.
* Section II-A & II-B (massive-MIMO steering orthogonality): `dotProduct_star_ulaSteering_eq_geom`,
  `norm_inv_mul_dotProduct_star_ulaSteering_le`,
  `tendsto_norm_inv_mul_dotProduct_star_ulaSteering`,
  `norm_inv_mul_dotProduct_star_ulaSteering_endfire`,
  `norm_inv_mul_dotProduct_star_ulaSteering_mirror`.
* Section II-A, Eq. (4)–(5): `losChannelGain`, `losChannelGain_pos`, `losChannelGain_eq_div`,
  `commReceivedTimeSignal`, `commReceivedTimeSignal_aligned`,
  `commReceivedTimeSignal_beamformingMatrix_aligned`.
* Section II-B, Eq. (7)–(10): `sensingEchoMulti`, `sensingEchoMulti_eq_multiBeamSignal`,
  `sensingEchoBeamformed`, `dotProduct_star_ulaSteering_sensingEchoMulti`,
  `norm_interTargetInterference_le`, `tendsto_interTargetInterference_atTop`.
* Section II-B, Eq. (11)–(12): `ddCircConv`, `ddCircConv_comm`, `colMajorEquiv`, `ddConvMatrix`,
  `ddCircConv_eq_mulVec`, `ddConvMatrix_eq_conjTranspose_mul_diagonal_unitaryDFT2DFlat`,
  `ddConvMatrix_eq_conjTranspose_mul_diagonal_colMajorDFT2D`, `isUnit_ddConvMatrix_iff`.

## Formalization Notes

* Section II-B, Eq. (12) (line 325 of `OTFS_tutorial.tex` in `arXiv:2209.05015v1`): the paper
  states that the `(N k' + l')`-th element of $\mathbf{h}^i_{\mathrm{DD}}$ is
  $H^i_{\mathrm{DD}}[l', k']$ for $l' \in \{0, \ldots, M-1\}$ and $k' \in \{0, \ldots, N-1\}$.
  In fact, column-major stacking of an $M \times N$ grid places $(l', k')$ at index $M k' + l'$
  (see `colMajorEquiv`). The formula $N k' + l'$ is neither injective when $M > N$ (including the
  paper's simulation parameters $(M, N) = (128, 20)$, proven in
  `erratum_eq12_index_not_injective_sim`) nor within range $\{0, \ldots, MN - 1\}$ when $M < N$
  (proven in `erratum_eq12_index_out_of_bounds`).
-/

public section

open scoped BigOperators Matrix Real

namespace Papers.arxiv_2209_05015

/-! ### ULA Steering Vectors and Transmit Beamforming -/

section SteeringAndBeamforming

/-- Uniform linear array (ULA) steering vector of length `N` at angle `θ`:
the `n`-th entry is $\exp(j \pi n \sin \theta)$. -/
noncomputable def ulaSteering (N : ℕ) (θ : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (Real.pi * Complex.I * (n.val : ℂ) * (Real.sin θ : ℂ))

theorem ulaSteering_def (N : ℕ) (θ : ℝ) :
    ulaSteering N θ =
      fun n ↦ Complex.exp (Real.pi * Complex.I * (n.val : ℂ) * (Real.sin θ : ℂ)) := by
  rfl

@[simp, grind =]
theorem ulaSteering_apply (N : ℕ) (θ : ℝ) (n : Fin N) :
    ulaSteering N θ n =
      Complex.exp (Real.pi * Complex.I * (n.val : ℂ) * (Real.sin θ : ℂ)) := by
  rfl

/-- Every entry of a ULA steering vector has unit modulus. -/
theorem norm_ulaSteering_apply (N : ℕ) (θ : ℝ) (n : Fin N) :
    ‖ulaSteering N θ n‖ = 1 := by
  rw [ulaSteering_apply,
    show Real.pi * Complex.I * (n.val : ℂ) * (Real.sin θ : ℂ) =
      (((Real.pi * (n.val : ℝ) * Real.sin θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Squared Euclidean norm of the ULA steering vector equals the array size `N`. -/
theorem sum_norm_sq_ulaSteering (N : ℕ) (θ : ℝ) :
    ∑ n : Fin N, ‖ulaSteering N θ n‖ ^ 2 = (N : ℝ) := by
  simp_rw [norm_ulaSteering_apply]
  simp

/-- Hermitian inner product of a ULA steering vector with itself equals `N`. -/
@[simp]
theorem dotProduct_star_ulaSteering_self (N : ℕ) (θ : ℝ) :
    star (ulaSteering N θ) ⬝ᵥ ulaSteering N θ = (N : ℂ) := by
  have hterm : ∀ n : Fin N, star (ulaSteering N θ n) * ulaSteering N θ n = 1 := fun n ↦ by
    rw [ulaSteering_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have harg : star (Real.pi * Complex.I * (n.val : ℂ) * (Real.sin θ : ℂ)) +
        Real.pi * Complex.I * (n.val : ℂ) * (Real.sin θ : ℂ) = 0 := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [← Complex.star_def, harg, Complex.exp_zero]
  simp only [dotProduct, Pi.star_apply, hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Transmit beamforming vector for `N_t` antennas, allocated power `p`, and steering angle
`θ_tilde`, given by $\sqrt{p / N_t}\, \mathbf{a}_{N_t}(\tilde{\theta})$. -/
noncomputable def txBeamVector (N_t : ℕ) (p θ_tilde : ℝ) : Fin N_t → ℂ :=
  ((Real.sqrt (p / N_t) : ℝ) : ℂ) • ulaSteering N_t θ_tilde

theorem txBeamVector_def (N_t : ℕ) (p θ_tilde : ℝ) :
    txBeamVector N_t p θ_tilde = ((Real.sqrt (p / N_t) : ℝ) : ℂ) • ulaSteering N_t θ_tilde := by
  rfl

@[simp, grind =]
theorem txBeamVector_apply (N_t : ℕ) (p θ_tilde : ℝ) (n : Fin N_t) :
    txBeamVector N_t p θ_tilde n = ((Real.sqrt (p / N_t) : ℝ) : ℂ) * ulaSteering N_t θ_tilde n := by
  rfl

/-- Total squared norm (radiated power) of `txBeamVector` equals `p` whenever `N_t ≥ 1` and
`p ≥ 0`. -/
theorem sum_norm_sq_txBeamVector {N_t : ℕ} (hNt : 1 ≤ N_t) {p : ℝ} (hp : 0 ≤ p) (θ_tilde : ℝ) :
    ∑ n : Fin N_t, ‖txBeamVector N_t p θ_tilde n‖ ^ 2 = p := by
  have hNt_pos : (0 : ℝ) < (N_t : ℝ) := Nat.cast_pos.mpr hNt
  have hterm : ∀ n : Fin N_t, ‖txBeamVector N_t p θ_tilde n‖ ^ 2 = p / N_t := fun n ↦ by
    rw [txBeamVector_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_ulaSteering_apply, mul_one, sq_abs, Real.sq_sqrt (div_nonneg hp hNt_pos.le)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNt_pos.ne']

/-- Multi-beam transmit precoding matrix `F ∈ ℂ^{N_t × P}` whose `i`-th column is
`txBeamVector N_t (p i) (θ_tilde i)`. -/
noncomputable def beamformingMatrix (N_t P : ℕ) (p θ_tilde : Fin P → ℝ) :
    Matrix (Fin N_t) (Fin P) ℂ :=
  Matrix.of fun n i ↦ txBeamVector N_t (p i) (θ_tilde i) n

theorem beamformingMatrix_def (N_t P : ℕ) (p θ_tilde : Fin P → ℝ) :
    beamformingMatrix N_t P p θ_tilde =
      Matrix.of fun n i ↦ txBeamVector N_t (p i) (θ_tilde i) n := by
  rfl

@[simp, grind =]
theorem beamformingMatrix_apply (N_t P : ℕ) (p θ_tilde : Fin P → ℝ) (n : Fin N_t) (i : Fin P) :
    beamformingMatrix N_t P p θ_tilde n i = txBeamVector N_t (p i) (θ_tilde i) n := by
  rfl

/-- Each column `i` of `beamformingMatrix N_t P p θ_tilde` equals the single-target transmit
beamforming vector `txBeamVector N_t (p i) (θ_tilde i)`. -/
theorem beamformingMatrix_col (N_t P : ℕ) (p θ_tilde : Fin P → ℝ) (i : Fin P) :
    (fun n ↦ beamformingMatrix N_t P p θ_tilde n i) = txBeamVector N_t (p i) (θ_tilde i) := by
  rfl

/-- Multi-beam transmitted signal vector $\tilde{\mathbf{s}}(t) = \mathbf{F} \mathbf{s}(t)$. -/
def multiBeamSignal {N_t P : ℕ} (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ)
    (t : ℝ) : Fin N_t → ℂ :=
  F *ᵥ fun i ↦ s i t

theorem multiBeamSignal_def {N_t P : ℕ} (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ)
    (t : ℝ) : multiBeamSignal F s t = F *ᵥ fun i ↦ s i t := by
  rfl

@[simp, grind =]
theorem multiBeamSignal_apply {N_t P : ℕ} (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ)
    (t : ℝ) (n : Fin N_t) :
    multiBeamSignal F s t n = ∑ i : Fin P, F n i * s i t := by
  rfl

/-- Expansion of `multiBeamSignal (beamformingMatrix N_t P p θ_tilde) s t` as a superposition of
per-target transmit steering beams. -/
theorem multiBeamSignal_beamformingMatrix {N_t P : ℕ} (p θ_tilde : Fin P → ℝ)
    (s : Fin P → ℝ → ℂ) (t : ℝ) :
    multiBeamSignal (beamformingMatrix N_t P p θ_tilde) s t =
      ∑ i : Fin P, s i t • txBeamVector N_t (p i) (θ_tilde i) := by
  ext n
  simp only [multiBeamSignal_apply, beamformingMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Aligned beamforming gain: when the beamformer is steered to the true angle `θ`, the inner
product $\mathbf{a}_{N_t}^{\mathrm{H}}(\theta)\mathbf{f}(\theta)$ equals $\sqrt{p N_t}$. -/
theorem dotProduct_star_ulaSteering_txBeamVector {N_t : ℕ} (hNt : 1 ≤ N_t) {p : ℝ} (hp : 0 ≤ p)
    (θ : ℝ) :
    star (ulaSteering N_t θ) ⬝ᵥ txBeamVector N_t p θ = ((Real.sqrt (p * N_t) : ℝ) : ℂ) := by
  have hNt_pos : (0 : ℝ) < (N_t : ℝ) := Nat.cast_pos.mpr hNt
  have hdiv : (N_t : ℝ) / Real.sqrt N_t = Real.sqrt N_t := by
    calc (N_t : ℝ) / Real.sqrt N_t
        = (Real.sqrt N_t * Real.sqrt N_t) / Real.sqrt N_t := by
          rw [Real.mul_self_sqrt hNt_pos.le]
      _ = Real.sqrt N_t := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hNt_pos).ne'
  rw [txBeamVector_def, dotProduct_smul, dotProduct_star_ulaSteering_self, smul_eq_mul]
  have hreal : Real.sqrt (p / N_t) * (N_t : ℝ) = Real.sqrt (p * N_t) := by
    rw [Real.sqrt_div hp, div_mul_eq_mul_div, mul_div_assoc, hdiv, ← Real.sqrt_mul hp]
  exact_mod_cast hreal

end SteeringAndBeamforming

/-! ### Asymptotic Orthogonality of Massive MIMO Steering Vectors -/

section AsymptoticOrthogonality

private lemma star_ulaSteering_mul_ulaSteering (N : ℕ) (θ₁ θ₂ : ℝ) (n : Fin N) :
    star (ulaSteering N θ₁ n) * ulaSteering N θ₂ n =
      (Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ))) ^ n.val := by
  rw [ulaSteering_apply, ulaSteering_apply, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, Complex.ofReal_sub]
  ring

/-- Exact geometric-series closed form for the inner product of two ULA steering vectors whenever
$\exp(j \pi (\sin \theta_2 - \sin \theta_1)) \neq 1$. -/
theorem dotProduct_star_ulaSteering_eq_geom {N : ℕ} (θ₁ θ₂ : ℝ)
    (h : Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ)) ≠ 1) :
    star (ulaSteering N θ₁) ⬝ᵥ ulaSteering N θ₂ =
      (1 - Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ)) ^ N) /
        (1 - Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ))) := by
  set w : ℂ := Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ))
  have hsum : star (ulaSteering N θ₁) ⬝ᵥ ulaSteering N θ₂ = ∑ n ∈ Finset.range N, w ^ n := by
    rw [dotProduct, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simpa only [Pi.star_apply] using star_ulaSteering_mul_ulaSteering N θ₁ θ₂ n
  rw [hsum, geom_sum_eq h]
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr h
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp [hw1, h1w]
  ring

/-- Exact $O(1/N)$ norm upper bound for the normalized inner product of two non-collinear ULA
steering vectors. -/
theorem norm_inv_mul_dotProduct_star_ulaSteering_le {N : ℕ} (hN : 1 ≤ N) {θ₁ θ₂ : ℝ}
    (h : Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ)) ≠ 1) :
    ‖((N : ℂ)⁻¹) * (star (ulaSteering N θ₁) ⬝ᵥ ulaSteering N θ₂)‖ ≤
      2 / ((N : ℝ) *
        ‖1 - Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ))‖) := by
  set w : ℂ := Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ))
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [show Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ) =
      (((Real.pi * (Real.sin θ₂ - Real.sin θ₁) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnum : ‖1 - w ^ N‖ ≤ 2 := by
    calc ‖1 - w ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖w ^ N‖ := norm_sub_le 1 (w ^ N)
      _ = 1 + ‖w‖ ^ N := by rw [norm_one, norm_pow]
      _ = 2 := by rw [hw_norm, one_pow]; norm_num
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [dotProduct_star_ulaSteering_eq_geom θ₁ θ₂ h, norm_mul, norm_inv, Complex.norm_natCast,
    norm_div]
  calc (N : ℝ)⁻¹ * (‖1 - w ^ N‖ / ‖1 - w‖)
      ≤ (N : ℝ)⁻¹ * (2 / ‖1 - w‖) := by
        gcongr
    _ = 2 / ((N : ℝ) * ‖1 - w‖) := by ring

private lemma exp_pi_I_sin_sub_eq_one_iff (θ₁ θ₂ : ℝ) :
    Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ)) = 1 ↔
      ∃ k : ℤ, Real.sin θ₂ - Real.sin θ₁ = 2 * k := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : Complex.I * ((Real.pi : ℂ) * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ)) =
        Complex.I * ((k : ℂ) * (2 * (Real.pi : ℂ))) := by
      linear_combination hk
    have hmul := mul_left_cancel₀ Complex.I_ne_zero hk'
    have hre : Real.pi * (Real.sin θ₂ - Real.sin θ₁) = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast hmul
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ) = 2 * (k : ℂ) := by exact_mod_cast hk
    rw [hk']
    ring

private lemma sin_sub_ne_two_mul_int_of_mem_Ioo {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (h₂ : θ₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hne : θ₁ ≠ θ₂) (k : ℤ) :
    Real.sin θ₂ - Real.sin θ₁ ≠ 2 * k := by
  have hneg : Real.sin (-(Real.pi / 2)) = -1 := by rw [Real.sin_neg, Real.sin_pi_div_two]
  have h1_lt : -1 < Real.sin θ₁ := by
    rw [← hneg]
    exact Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨by linarith [h₁.1], h₁.2.le⟩ (by linarith [h₁.1])
  have h1_gt : Real.sin θ₁ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [h₁.1], h₁.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ h₁.2
  have h2_lt : -1 < Real.sin θ₂ := by
    rw [← hneg]
    exact Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨by linarith [h₂.1], h₂.2.le⟩ (by linarith [h₂.1])
  have h2_gt : Real.sin θ₂ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [h₂.1], h₂.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ h₂.2
  have hsin_ne : Real.sin θ₂ ≠ Real.sin θ₁ := fun hsin ↦ hne <|
    Real.strictMonoOn_sin.injOn ⟨by linarith [h₁.1], h₁.2.le⟩ ⟨by linarith [h₂.1], h₂.2.le⟩
      hsin.symm
  intro hk
  rcases le_or_gt k (-1) with hk_neg | hk_pos
  · have hk_real : (k : ℝ) ≤ -1 := by exact_mod_cast hk_neg
    linarith
  · have hk0 : 0 ≤ k := by omega
    rcases eq_or_lt_of_le hk0 with rfl | hk1
    · simp only [Int.cast_zero, mul_zero, sub_eq_zero] at hk
      exact hsin_ne hk
    · have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      linarith

/-- **Asymptotic orthogonality of massive-MIMO steering vectors** (general condition): whenever
$\sin \theta_2 - \sin \theta_1 \notin 2\mathbb{Z}$, the normalized inner product
$\frac{1}{N}\mathbf{a}_N^{\mathrm{H}}(\theta_1)\mathbf{a}_N(\theta_2) \to 0$ as $N \to \infty$. -/
theorem tendsto_norm_inv_mul_dotProduct_star_ulaSteering_of_forall {θ₁ θ₂ : ℝ}
    (h : ∀ k : ℤ, Real.sin θ₂ - Real.sin θ₁ ≠ 2 * k) :
    Filter.Tendsto
      (fun N : ℕ ↦ ‖((N : ℂ)⁻¹) * (star (ulaSteering N θ₁) ⬝ᵥ ulaSteering N θ₂)‖)
      Filter.atTop (nhds 0) := by
  have hexp : Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ)) ≠ 1 := by
    rw [ne_eq, exp_pi_I_sin_sub_eq_one_iff]
    rintro ⟨k, hk⟩
    exact h k hk
  set C : ℝ :=
    2 / ‖1 - Complex.exp (Real.pi * Complex.I * ((Real.sin θ₂ - Real.sin θ₁ : ℝ) : ℂ))‖
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      ‖((N : ℂ)⁻¹) * (star (ulaSteering N θ₁) ⬝ᵥ ulaSteering N θ₂)‖ ≤ C / (N : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    simpa only [C, div_div, mul_comm (N : ℝ)] using
      norm_inv_mul_dotProduct_star_ulaSteering_le hN hexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat C)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

/-- **Asymptotic orthogonality of massive-MIMO steering vectors** on `(-π / 2, π / 2)`:
for distinct angles $\theta_1 \neq \theta_2$ in $(-\pi / 2, \pi / 2)$, the normalized inner product
converges to `0` as $N \to \infty$. -/
theorem tendsto_norm_inv_mul_dotProduct_star_ulaSteering {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (h₂ : θ₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hne : θ₁ ≠ θ₂) :
    Filter.Tendsto
      (fun N : ℕ ↦ ‖((N : ℂ)⁻¹) * (star (ulaSteering N θ₁) ⬝ᵥ ulaSteering N θ₂)‖)
      Filter.atTop (nhds 0) :=
  tendsto_norm_inv_mul_dotProduct_star_ulaSteering_of_forall
    (sin_sub_ne_two_mul_int_of_mem_Ioo h₁ h₂ hne)

/-- **End-fire sharpness counterexample**: at the boundary endpoints $\theta_1 = -\pi/2$ and
$\theta_2 = \pi/2$, the steering vectors are colinear up to alternating signs and satisfy
$\left|\frac{1}{N}\mathbf{a}_N^{\mathrm{H}}(-\pi/2)\mathbf{a}_N(\pi/2)\right| = 1$ for all
$N \ge 1$. -/
theorem norm_inv_mul_dotProduct_star_ulaSteering_endfire {N : ℕ} (hN : 1 ≤ N) :
    ‖((N : ℂ)⁻¹) * (star (ulaSteering N (-Real.pi / 2)) ⬝ᵥ ulaSteering N (Real.pi / 2))‖ = 1 := by
  have hterm : ∀ n : Fin N,
      star (ulaSteering N (-Real.pi / 2) n) * ulaSteering N (Real.pi / 2) n = 1 := fun n ↦ by
    rw [star_ulaSteering_mul_ulaSteering, neg_div, Real.sin_neg, Real.sin_pi_div_two,
      sub_neg_eq_add, show ((1 + 1 : ℝ) : ℂ) = 2 by norm_num,
      show Real.pi * Complex.I * 2 = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, one_pow]
  have hdot : star (ulaSteering N (-Real.pi / 2)) ⬝ᵥ ulaSteering N (Real.pi / 2) = (N : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hterm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hdot, inv_mul_cancel₀ hN_ne, norm_one]

/-- **Front-back ambiguity counterexample**: for any angle $\theta$, the mirror angle
$\pi - \theta$ yields the identical steering vector and normalized inner product `1`. -/
theorem norm_inv_mul_dotProduct_star_ulaSteering_mirror {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    ‖((N : ℂ)⁻¹) * (star (ulaSteering N θ) ⬝ᵥ ulaSteering N (Real.pi - θ))‖ = 1 := by
  have hsteer : ulaSteering N (Real.pi - θ) = ulaSteering N θ := by
    ext n; simp [ulaSteering_apply, Real.sin_pi_sub]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsteer, dotProduct_star_ulaSteering_self, inv_mul_cancel₀ hN_ne, norm_one]

end AsymptoticOrthogonality

/-! ### LoS Communication Channel and Multi-Target Sensing Models -/

section ChannelAndSensingModels

/-- Free-space LoS path gain $h = \sqrt{c / (4\pi f_c d^2)}$ for propagation speed `c`,
carrier frequency `f_c`, and range `d`. -/
noncomputable def losChannelGain (c f_c d : ℝ) : ℝ :=
  Real.sqrt (c / (4 * Real.pi * f_c * d ^ 2))

theorem losChannelGain_def (c f_c d : ℝ) :
    losChannelGain c f_c d = Real.sqrt (c / (4 * Real.pi * f_c * d ^ 2)) := by
  rfl

/-- Strict positivity of the free-space LoS path gain for `c, f_c, d > 0`. -/
theorem losChannelGain_pos {c f_c d : ℝ} (hc : 0 < c) (hf : 0 < f_c) (hd : 0 < d) :
    0 < losChannelGain c f_c d := by
  rw [losChannelGain_def]
  exact Real.sqrt_pos.mpr (div_pos hc (by positivity))

/-- Range-scaling identity $h = \sqrt{c / (4 \pi f_c)} / d$ for `c, f_c, d > 0`. -/
theorem losChannelGain_eq_div {c f_c d : ℝ} (hc : 0 < c) (hf : 0 < f_c) (hd : 0 < d) :
    losChannelGain c f_c d = Real.sqrt (c / (4 * Real.pi * f_c)) / d := by
  rw [losChannelGain_def,
    show c / (4 * Real.pi * f_c * d ^ 2) = (c / (4 * Real.pi * f_c)) / d ^ 2 by ring,
    Real.sqrt_div (div_nonneg hc.le (by positivity)), Real.sqrt_sq hd.le]

/-- Received time-domain communication signal at a single target with complex channel gain `h`,
receive beamformer `u`, transmit beamformer `f`, angle `θ`, delay `τ`, Doppler `ν`, transmitted
signal `s`, and additive noise `z`. -/
noncomputable def commReceivedTimeSignal {N_u N_t : ℕ} (h : ℂ) (u : Fin N_u → ℂ)
    (f : Fin N_t → ℂ) (θ τ ν : ℝ) (s z : ℝ → ℂ) (t : ℝ) : ℂ :=
  h * (star u ⬝ᵥ ulaSteering N_u θ) * (star (ulaSteering N_t θ) ⬝ᵥ f) * s (t - τ) *
    Complex.exp (2 * Real.pi * Complex.I * ν * (t - τ)) + z t

theorem commReceivedTimeSignal_def {N_u N_t : ℕ} (h : ℂ) (u : Fin N_u → ℂ)
    (f : Fin N_t → ℂ) (θ τ ν : ℝ) (s z : ℝ → ℂ) (t : ℝ) :
    commReceivedTimeSignal h u f θ τ ν s z t =
      h * (star u ⬝ᵥ ulaSteering N_u θ) * (star (ulaSteering N_t θ) ⬝ᵥ f) * s (t - τ) *
        Complex.exp (2 * Real.pi * Complex.I * ν * (t - τ)) + z t := by
  rfl

@[simp, grind =]
theorem commReceivedTimeSignal_apply {N_u N_t : ℕ} (h : ℂ) (u : Fin N_u → ℂ)
    (f : Fin N_t → ℂ) (θ τ ν : ℝ) (s z : ℝ → ℂ) (t : ℝ) :
    commReceivedTimeSignal h u f θ τ ν s z t =
      h * (star u ⬝ᵥ ulaSteering N_u θ) * (star (ulaSteering N_t θ) ⬝ᵥ f) * s (t - τ) *
        Complex.exp (2 * Real.pi * Complex.I * ν * (t - τ)) + z t := by
  rfl

/-- Simplified received communication signal under aligned transmit and receive steering. -/
theorem commReceivedTimeSignal_aligned {N_u N_t : ℕ} (hNt : 1 ≤ N_t) (h : ℂ) {p : ℝ}
    (hp : 0 ≤ p) (θ τ ν : ℝ) (s z : ℝ → ℂ) (t : ℝ) :
    commReceivedTimeSignal h (ulaSteering N_u θ) (txBeamVector N_t p θ) θ τ ν s z t =
      h * (N_u : ℂ) * ((Real.sqrt (p * N_t) : ℝ) : ℂ) * s (t - τ) *
        Complex.exp (2 * Real.pi * Complex.I * ν * (t - τ)) + z t := by
  rw [commReceivedTimeSignal_apply, dotProduct_star_ulaSteering_self,
    dotProduct_star_ulaSteering_txBeamVector hNt hp θ]

/-- Received communication signal when transmitting along the `i₀`-th column of
`beamformingMatrix N_t P p θ` aligned to target angle `θ i₀`. -/
theorem commReceivedTimeSignal_beamformingMatrix_aligned {N_u N_t P : ℕ} (hNt : 1 ≤ N_t)
    (h : ℂ) {p : Fin P → ℝ} (θ : Fin P → ℝ) (i₀ : Fin P) (hp : 0 ≤ p i₀)
    (τ ν : ℝ) (s z : ℝ → ℂ) (t : ℝ) :
    commReceivedTimeSignal h (ulaSteering N_u (θ i₀))
        (fun n ↦ beamformingMatrix N_t P p θ n i₀) (θ i₀) τ ν s z t =
      h * (N_u : ℂ) * ((Real.sqrt (p i₀ * N_t) : ℝ) : ℂ) * s (t - τ) *
        Complex.exp (2 * Real.pi * Complex.I * ν * (t - τ)) + z t := by
  rw [beamformingMatrix_col]
  exact commReceivedTimeSignal_aligned hNt h hp (θ i₀) τ ν s z t

/-- Multi-target sensing echo vector received at the base station's `N_r`-element ULA. -/
noncomputable def sensingEchoMulti {N_r N_t P K : ℕ} (γ : Fin K → ℂ) (θ η υ : Fin K → ℝ)
    (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ) (w : ℝ → Fin N_r → ℂ) (t : ℝ) :
    Fin N_r → ℂ :=
  ∑ i : Fin K,
    (γ i * (star (ulaSteering N_t (θ i)) ⬝ᵥ (F *ᵥ fun j ↦ s j (t - η i))) *
      Complex.exp (2 * Real.pi * Complex.I * υ i * t)) • ulaSteering N_r (θ i) + w t

theorem sensingEchoMulti_def {N_r N_t P K : ℕ} (γ : Fin K → ℂ) (θ η υ : Fin K → ℝ)
    (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ) (w : ℝ → Fin N_r → ℂ) (t : ℝ) :
    sensingEchoMulti γ θ η υ F s w t =
      ∑ i : Fin K,
        (γ i * (star (ulaSteering N_t (θ i)) ⬝ᵥ (F *ᵥ fun j ↦ s j (t - η i))) *
          Complex.exp (2 * Real.pi * Complex.I * υ i * t)) • ulaSteering N_r (θ i) + w t := by
  rfl

@[simp, grind =]
theorem sensingEchoMulti_apply {N_r N_t P K : ℕ} (γ : Fin K → ℂ) (θ η υ : Fin K → ℝ)
    (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ) (w : ℝ → Fin N_r → ℂ) (t : ℝ) :
    sensingEchoMulti γ θ η υ F s w t =
      ∑ i : Fin K,
        (γ i * (star (ulaSteering N_t (θ i)) ⬝ᵥ (F *ᵥ fun j ↦ s j (t - η i))) *
          Complex.exp (2 * Real.pi * Complex.I * υ i * t)) • ulaSteering N_r (θ i) + w t := by
  rfl

/-- Expression of the multi-target sensing echo `sensingEchoMulti` in terms of the multi-beam
transmitted signal `multiBeamSignal F s`. -/
theorem sensingEchoMulti_eq_multiBeamSignal {N_r N_t P K : ℕ} (γ : Fin K → ℂ)
    (θ η υ : Fin K → ℝ) (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ)
    (w : ℝ → Fin N_r → ℂ) (t : ℝ) :
    sensingEchoMulti γ θ η υ F s w t =
      ∑ i : Fin K,
        (γ i * (star (ulaSteering N_t (θ i)) ⬝ᵥ multiBeamSignal F s (t - η i)) *
          Complex.exp (2 * Real.pi * Complex.I * υ i * t)) • ulaSteering N_r (θ i) + w t := by
  rfl

/-- Single-target sensing echo extracted via receive beamformer `b` and transmit beamformer `f`. -/
noncomputable def sensingEchoBeamformed {N_r N_t : ℕ} (γ : ℂ) (b : Fin N_r → ℂ)
    (f : Fin N_t → ℂ) (θ η υ : ℝ) (s w : ℝ → ℂ) (t : ℝ) : ℂ :=
  γ * (star b ⬝ᵥ ulaSteering N_r θ) * (star (ulaSteering N_t θ) ⬝ᵥ f) * s (t - η) *
    Complex.exp (2 * Real.pi * Complex.I * υ * t) + w t

theorem sensingEchoBeamformed_def {N_r N_t : ℕ} (γ : ℂ) (b : Fin N_r → ℂ) (f : Fin N_t → ℂ)
    (θ η υ : ℝ) (s w : ℝ → ℂ) (t : ℝ) :
    sensingEchoBeamformed γ b f θ η υ s w t =
      γ * (star b ⬝ᵥ ulaSteering N_r θ) * (star (ulaSteering N_t θ) ⬝ᵥ f) * s (t - η) *
        Complex.exp (2 * Real.pi * Complex.I * υ * t) + w t := by
  rfl

@[simp, grind =]
theorem sensingEchoBeamformed_apply {N_r N_t : ℕ} (γ : ℂ) (b : Fin N_r → ℂ) (f : Fin N_t → ℂ)
    (θ η υ : ℝ) (s w : ℝ → ℂ) (t : ℝ) :
    sensingEchoBeamformed γ b f θ η υ s w t =
      γ * (star b ⬝ᵥ ulaSteering N_r θ) * (star (ulaSteering N_t θ) ⬝ᵥ f) * s (t - η) *
        Complex.exp (2 * Real.pi * Complex.I * υ * t) + w t := by
  rfl

/-- Composite-gain form of the single-target sensing echo. -/
theorem sensingEchoBeamformed_eq_compositeGain {N_r N_t : ℕ} (γ : ℂ) (b : Fin N_r → ℂ)
    (f : Fin N_t → ℂ) (θ η υ : ℝ) (s w : ℝ → ℂ) (t : ℝ) :
    let G_a : ℂ := γ * (star b ⬝ᵥ ulaSteering N_r θ) * (star (ulaSteering N_t θ) ⬝ᵥ f)
    sensingEchoBeamformed γ b f θ η υ s w t =
      G_a * s (t - η) * Complex.exp (2 * Real.pi * Complex.I * υ * t) + w t := by
  rfl

/-- Normalized inter-target interference experienced when steering the `N_r`-element receive ULA
toward target `i₀` in the presence of all `K` targets. -/
noncomputable def interTargetInterference {N_r N_t P K : ℕ} (γ : Fin K → ℂ) (θ η υ : Fin K → ℝ)
    (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ) (i₀ : Fin K) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.univ.erase i₀,
    (γ j * (star (ulaSteering N_t (θ j)) ⬝ᵥ (F *ᵥ fun k ↦ s k (t - η j))) *
      Complex.exp (2 * Real.pi * Complex.I * υ j * t)) *
      ((N_r : ℂ)⁻¹ * (star (ulaSteering N_r (θ i₀)) ⬝ᵥ ulaSteering N_r (θ j)))

theorem interTargetInterference_def {N_r N_t P K : ℕ} (γ : Fin K → ℂ) (θ η υ : Fin K → ℝ)
    (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ) (i₀ : Fin K) (t : ℝ) :
    interTargetInterference (N_r := N_r) γ θ η υ F s i₀ t =
      ∑ j ∈ Finset.univ.erase i₀,
        (γ j * (star (ulaSteering N_t (θ j)) ⬝ᵥ (F *ᵥ fun k ↦ s k (t - η j))) *
          Complex.exp (2 * Real.pi * Complex.I * υ j * t)) *
          ((N_r : ℂ)⁻¹ * (star (ulaSteering N_r (θ i₀)) ⬝ᵥ ulaSteering N_r (θ j))) := by
  rfl

@[simp, grind =]
theorem interTargetInterference_apply {N_r N_t P K : ℕ} (γ : Fin K → ℂ) (θ η υ : Fin K → ℝ)
    (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ) (i₀ : Fin K) (t : ℝ) :
    interTargetInterference (N_r := N_r) γ θ η υ F s i₀ t =
      ∑ j ∈ Finset.univ.erase i₀,
        (γ j * (star (ulaSteering N_t (θ j)) ⬝ᵥ (F *ᵥ fun k ↦ s k (t - η j))) *
          Complex.exp (2 * Real.pi * Complex.I * υ j * t)) *
          ((N_r : ℂ)⁻¹ * (star (ulaSteering N_r (θ i₀)) ⬝ᵥ ulaSteering N_r (θ j))) := by
  rfl

/-- Exact decomposition of the receive-beamformed multi-target sensing echo
`(N_r)⁻¹ a(θ_{i₀})ᴴ r(t)` into the desired target `i₀` signal, inter-target interference, and
scaled noise. -/
theorem dotProduct_star_ulaSteering_sensingEchoMulti {N_r N_t P K : ℕ} (hNr : 1 ≤ N_r)
    (γ : Fin K → ℂ) (θ η υ : Fin K → ℝ) (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ)
    (w : ℝ → Fin N_r → ℂ) (i₀ : Fin K) (t : ℝ) :
    (N_r : ℂ)⁻¹ * (star (ulaSteering N_r (θ i₀)) ⬝ᵥ sensingEchoMulti γ θ η υ F s w t) =
      γ i₀ * (star (ulaSteering N_t (θ i₀)) ⬝ᵥ (F *ᵥ fun j ↦ s j (t - η i₀))) *
        Complex.exp (2 * Real.pi * Complex.I * υ i₀ * t) +
      interTargetInterference (N_r := N_r) γ θ η υ F s i₀ t +
      (N_r : ℂ)⁻¹ * (star (ulaSteering N_r (θ i₀)) ⬝ᵥ w t) := by
  have hNr_ne : (N_r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sensingEchoMulti_def, dotProduct_add, dotProduct_sum, mul_add, Finset.mul_sum]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin K ↦ (N_r : ℂ)⁻¹ *
      (star (ulaSteering N_r (θ i₀)) ⬝ᵥ
        ((γ i * (star (ulaSteering N_t (θ i)) ⬝ᵥ (F *ᵥ fun j ↦ s j (t - η i))) *
          Complex.exp (2 * Real.pi * Complex.I * υ i * t)) • ulaSteering N_r (θ i))))
    (Finset.mem_univ i₀)
  rw [← hsplit]
  have hmain : (N_r : ℂ)⁻¹ * (star (ulaSteering N_r (θ i₀)) ⬝ᵥ
      ((γ i₀ * (star (ulaSteering N_t (θ i₀)) ⬝ᵥ (F *ᵥ fun j ↦ s j (t - η i₀))) *
        Complex.exp (2 * Real.pi * Complex.I * υ i₀ * t)) • ulaSteering N_r (θ i₀))) =
      γ i₀ * (star (ulaSteering N_t (θ i₀)) ⬝ᵥ (F *ᵥ fun j ↦ s j (t - η i₀))) *
        Complex.exp (2 * Real.pi * Complex.I * υ i₀ * t) := by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_star_ulaSteering_self]
    field_simp [hNr_ne]
  have hinterf :
      ∑ j ∈ Finset.univ.erase i₀, (N_r : ℂ)⁻¹ * (star (ulaSteering N_r (θ i₀)) ⬝ᵥ
        ((γ j * (star (ulaSteering N_t (θ j)) ⬝ᵥ (F *ᵥ fun k ↦ s k (t - η j))) *
          Complex.exp (2 * Real.pi * Complex.I * υ j * t)) • ulaSteering N_r (θ j))) =
        interTargetInterference (N_r := N_r) γ θ η υ F s i₀ t := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
    ring
  rw [hmain, hinterf]

/-- Norm bound on the normalized inter-target interference in terms of pairwise steering inner
products. -/
theorem norm_interTargetInterference_le {N_r N_t P K : ℕ} (γ : Fin K → ℂ) (θ η υ : Fin K → ℝ)
    (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ) (i₀ : Fin K) (t : ℝ) :
    ‖interTargetInterference (N_r := N_r) γ θ η υ F s i₀ t‖ ≤
      ∑ j ∈ Finset.univ.erase i₀,
        ‖γ j * (star (ulaSteering N_t (θ j)) ⬝ᵥ (F *ᵥ fun k ↦ s k (t - η j)))‖ *
          ‖(N_r : ℂ)⁻¹ * (star (ulaSteering N_r (θ i₀)) ⬝ᵥ ulaSteering N_r (θ j))‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ↑(υ j) * ↑t)‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * (υ j : ℂ) * (t : ℂ) =
      (((2 * Real.pi * υ j * t : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, hexp_norm, mul_one]

/-- **Massive-MIMO inter-target interference suppression**: when target angles lie in
`(-π / 2, π / 2)` and are pairwise distinct, the normalized inter-target interference vanishes as
the receive array size $N_r \to \infty$. -/
theorem tendsto_interTargetInterference_atTop {N_t P K : ℕ} (γ : Fin K → ℂ) (θ η υ : Fin K → ℝ)
    (F : Matrix (Fin N_t) (Fin P) ℂ) (s : Fin P → ℝ → ℂ) (i₀ : Fin K) (t : ℝ)
    (hθ_range : ∀ i : Fin K, θ i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hθ_inj : Function.Injective θ) :
    Filter.Tendsto
      (fun N_r : ℕ ↦ ‖interTargetInterference (N_r := N_r) γ θ η υ F s i₀ t‖)
      Filter.atTop (nhds 0) := by
  let U : ℕ → ℝ := fun N_r ↦ ∑ j ∈ Finset.univ.erase i₀,
    ‖γ j * (star (ulaSteering N_t (θ j)) ⬝ᵥ (F *ᵥ fun k ↦ s k (t - η j)))‖ *
      ‖(N_r : ℂ)⁻¹ * (star (ulaSteering N_r (θ i₀)) ⬝ᵥ ulaSteering N_r (θ j))‖
  have hU : Filter.Tendsto U Filter.atTop (nhds 0) := by
    have hsum_zero : (0 : ℝ) = ∑ _j ∈ Finset.univ.erase i₀, (0 : ℝ) := by simp
    rw [hsum_zero]
    refine tendsto_finsetSum (Finset.univ.erase i₀) fun j hj ↦ ?_
    have hne : θ i₀ ≠ θ j := fun heq ↦ Finset.ne_of_mem_erase hj (hθ_inj heq.symm)
    have ht := tendsto_norm_inv_mul_dotProduct_star_ulaSteering (hθ_range i₀) (hθ_range j) hne
    simpa only [mul_zero] using (tendsto_const_nhds (x :=
      ‖γ j * (star (ulaSteering N_t (θ j)) ⬝ᵥ (F *ᵥ fun k ↦ s k (t - η j)))‖)).mul ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun N_r ↦
      norm_interTargetInterference_le (N_r := N_r) γ θ η υ F s i₀ t)

end ChannelAndSensingModels

/-! ### 2D Delay-Doppler Circular Convolution, Column-Major BCCB Matrix, and Erratum -/

section DelayDopplerBCCB

/-- 2D delay-Doppler circular convolution input-output relation:
$R_{\mathrm{DD}}[l, k] = G_a \sum_{k', l'} H_{\mathrm{DD}}[l', k'] X_{\mathrm{DD}}[(l - l')_M,
(k - k')_N] + W_{\mathrm{DD}}[l, k]$. -/
def ddCircConv {M N : ℕ} (G_a : ℂ) (H_DD X_DD W_DD : Fin M × Fin N → ℂ) :
    Fin M × Fin N → ℂ :=
  fun p ↦ G_a * Matrix.circConv2D H_DD X_DD p + W_DD p

theorem ddCircConv_def {M N : ℕ} (G_a : ℂ) (H_DD X_DD W_DD : Fin M × Fin N → ℂ) :
    ddCircConv G_a H_DD X_DD W_DD =
      fun p ↦ G_a * Matrix.circConv2D H_DD X_DD p + W_DD p := by
  rfl

@[simp, grind =]
theorem ddCircConv_apply {M N : ℕ} (G_a : ℂ) (H_DD X_DD W_DD : Fin M × Fin N → ℂ)
    (p : Fin M × Fin N) :
    ddCircConv G_a H_DD X_DD W_DD p = G_a * Matrix.circConv2D H_DD X_DD p + W_DD p := by
  rfl

/-- Symmetry of the delay-Doppler channel and data grid in 2D circular convolution. -/
theorem ddCircConv_comm {M N : ℕ} (G_a : ℂ) (H_DD X_DD W_DD : Fin M × Fin N → ℂ) :
    ddCircConv G_a H_DD X_DD W_DD = ddCircConv G_a X_DD H_DD W_DD := by
  simp only [ddCircConv_def, Matrix.circConv2D_comm H_DD X_DD]

/-- Column-major bijection `Fin M × Fin N ≃ Fin (M * N)` mapping `(l', k')` to `M * k' + l'`. -/
def colMajorEquiv (M N : ℕ) : Fin M × Fin N ≃ Fin (M * N) :=
  ((Equiv.prodComm (Fin M) (Fin N)).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm N M))

@[simp]
theorem colMajorEquiv_apply_val (M N : ℕ) (p : Fin M × Fin N) :
    (colMajorEquiv M N p).val = M * p.2.val + p.1.val := by
  simp [colMajorEquiv, finProdFinEquiv, Nat.add_comm]

/-- Column-major BCCB matrix representation of the transmitted DD symbol grid `X_DD`. -/
def ddConvMatrix {M N : ℕ} (X_DD : Fin M × Fin N → ℂ) :
    Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
  Matrix.reindex (colMajorEquiv M N) (colMajorEquiv M N) (Matrix.bccb2D X_DD)

theorem ddConvMatrix_def {M N : ℕ} (X_DD : Fin M × Fin N → ℂ) :
    ddConvMatrix X_DD =
      Matrix.reindex (colMajorEquiv M N) (colMajorEquiv M N) (Matrix.bccb2D X_DD) := by
  rfl

@[simp, grind =]
theorem ddConvMatrix_apply {M N : ℕ} (X_DD : Fin M × Fin N → ℂ) (i j : Fin (M * N)) :
    ddConvMatrix X_DD i j =
      Matrix.bccb2D X_DD ((colMajorEquiv M N).symm i) ((colMajorEquiv M N).symm j) := by
  rfl

/-- **Equivalence between 2D circular convolution and column-major matrix-vector form**:
flattening `ddCircConv G_a H_DD X_DD W_DD` along `colMajorEquiv M N` equals
$G_a \mathbf{X}_{\mathrm{DD}} \mathbf{h}_{\mathrm{DD}} + \mathbf{w}_{\mathrm{DD}}$. -/
theorem ddCircConv_eq_mulVec {M N : ℕ} (G_a : ℂ) (H_DD X_DD W_DD : Fin M × Fin N → ℂ) :
    ddCircConv G_a H_DD X_DD W_DD ∘ (colMajorEquiv M N).symm =
      G_a • (ddConvMatrix X_DD *ᵥ (H_DD ∘ (colMajorEquiv M N).symm)) +
        (W_DD ∘ (colMajorEquiv M N).symm) := by
  ext idx
  have hmul : (ddConvMatrix X_DD *ᵥ (H_DD ∘ (colMajorEquiv M N).symm)) idx =
      (Matrix.bccb2D X_DD *ᵥ H_DD) ((colMajorEquiv M N).symm idx) := by
    simp only [Matrix.mulVec, dotProduct, ddConvMatrix_apply, Function.comp_apply]
    exact (colMajorEquiv M N).symm.sum_comp fun p ↦
      Matrix.bccb2D X_DD ((colMajorEquiv M N).symm idx) p * H_DD p
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ddCircConv_apply,
    hmul, Matrix.bccb2D_mulVec, Matrix.circConv2D_comm H_DD X_DD]

/-- Column-major flattened 2D unitary DFT matrix on `Fin (M * N)`. -/
noncomputable def colMajorDFT2D (M N : ℕ) : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
  Matrix.reindex (colMajorEquiv M N) (colMajorEquiv M N) (Matrix.unitaryDFT2D M N)

theorem colMajorDFT2D_def (M N : ℕ) :
    colMajorDFT2D M N =
      Matrix.reindex (colMajorEquiv M N) (colMajorEquiv M N) (Matrix.unitaryDFT2D M N) := by
  rfl

@[simp, grind =]
theorem colMajorDFT2D_apply (M N : ℕ) (i j : Fin (M * N)) :
    colMajorDFT2D M N i j =
      Matrix.unitaryDFT2D M N ((colMajorEquiv M N).symm i) ((colMajorEquiv M N).symm j) := by
  rfl

@[simp]
theorem colMajorDFT2D_mul_conjTranspose (M N : ℕ) [NeZero M] [NeZero N] :
    colMajorDFT2D M N * (colMajorDFT2D M N)ᴴ = 1 := by
  rw [colMajorDFT2D_def, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.unitaryDFT2D_mul_conjTranspose, Matrix.submatrix_one_equiv]

@[simp]
theorem conjTranspose_mul_colMajorDFT2D (M N : ℕ) [NeZero M] [NeZero N] :
    (colMajorDFT2D M N)ᴴ * colMajorDFT2D M N = 1 := by
  rw [colMajorDFT2D_def, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_mul_unitaryDFT2D, Matrix.submatrix_one_equiv]

private lemma isBCCB2D_reindex_prodComm {M N : ℕ} (A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (hA : Matrix.IsBCCB2D A) :
    Matrix.IsBCCB2D (Matrix.reindex (Equiv.prodComm (Fin M) (Fin N))
      (Equiv.prodComm (Fin M) (Fin N)) A) := by
  rw [Matrix.isBCCB2D_iff]
  intro p₁ p₂ s
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk] using
    (Matrix.isBCCB2D_iff A).mp hA p₁.swap p₂.swap s.swap

/-- **BCCB spectral diagonalization via `Matrix.unitaryDFT2DFlat`** (after transposing row-major
order `Fin (N * M)` to column-major order `Fin (M * N)`). -/
theorem ddConvMatrix_eq_conjTranspose_mul_diagonal_unitaryDFT2DFlat {M N : ℕ} [NeZero M] [NeZero N]
    (X_DD : Fin M × Fin N → ℂ) :
    let eSwap : Fin (M * N) ≃ Fin (N * M) := finCongr (Nat.mul_comm M N)
    let M' : Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
      Matrix.reindex eSwap eSwap (ddConvMatrix X_DD)
    ddConvMatrix X_DD =
      Matrix.reindex eSwap.symm eSwap.symm
        ((Matrix.unitaryDFT2DFlat N M)ᴴ *
          Matrix.diagonal (fun k ↦ Real.sqrt ((N * M : ℕ) : ℝ) •
            (Matrix.unitaryDFT2D N M *ᵥ (fun p ↦ M' (finProdFinEquiv p) (finProdFinEquiv (0, 0))))
              (finProdFinEquiv.symm k)) *
          Matrix.unitaryDFT2DFlat N M) := by
  intro eSwap M'
  have hreidx : Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm M' =
      Matrix.reindex (Equiv.prodComm (Fin M) (Fin N)) (Equiv.prodComm (Fin M) (Fin N))
        (Matrix.bccb2D X_DD) := by
    ext p q
    simp [M', eSwap, ddConvMatrix_def, colMajorEquiv]
  have hbccb : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm M') := by
    rw [hreidx]
    exact isBCCB2D_reindex_prodComm (Matrix.bccb2D X_DD) (Matrix.isBCCB2D_bccb2D X_DD)
  have hdiag := Matrix.IsBCCB2D.eq_conjTranspose_mul_diagonal_unitaryDFT2DFlat hbccb
  rw [← hdiag]
  ext i j
  simp [M']

/-- **Column-major unitary 2D-DFT diagonalization of `ddConvMatrix X_DD`**:
$\mathbf{X}_{\mathrm{DD}} = \mathbf{F}_{\mathrm{col}}^{\mathrm{H}} \mathrm{diag}(\lambda)
\mathbf{F}_{\mathrm{col}}$ where
$\lambda = \sqrt{M N}\, \mathbf{F}_{M, N} \mathbf{x}_{\mathrm{DD}}$. -/
theorem ddConvMatrix_eq_conjTranspose_mul_diagonal_colMajorDFT2D {M N : ℕ} [NeZero M] [NeZero N]
    (X_DD : Fin M × Fin N → ℂ) :
    ddConvMatrix X_DD =
      (colMajorDFT2D M N)ᴴ *
        Matrix.diagonal (fun idx ↦ Real.sqrt ((M * N : ℕ) : ℝ) •
          (Matrix.unitaryDFT2D M N *ᵥ X_DD) ((colMajorEquiv M N).symm idx)) *
        colMajorDFT2D M N := by
  have h2d := Matrix.bccb2D_eq_conjTranspose_mul_diagonal_mul_unitaryDFT2D (nr := M) (nc := N) X_DD
  have hdiag : Matrix.reindex (colMajorEquiv M N) (colMajorEquiv M N)
      (Matrix.diagonal (fun ξ ↦ Real.sqrt ((M * N : ℕ) : ℝ) •
        (Matrix.unitaryDFT2D M N *ᵥ X_DD) ξ)) =
      Matrix.diagonal (fun idx ↦ Real.sqrt ((M * N : ℕ) : ℝ) •
        (Matrix.unitaryDFT2D M N *ᵥ X_DD) ((colMajorEquiv M N).symm idx)) := by
    ext i j
    simp [Matrix.diagonal_apply, (colMajorEquiv M N).symm.injective.eq_iff]
  calc ddConvMatrix X_DD
      = Matrix.reindex (colMajorEquiv M N) (colMajorEquiv M N)
          ((Matrix.unitaryDFT2D M N)ᴴ *
            Matrix.diagonal (fun ξ ↦ Real.sqrt ((M * N : ℕ) : ℝ) •
              (Matrix.unitaryDFT2D M N *ᵥ X_DD) ξ) *
            Matrix.unitaryDFT2D M N) := by
        rw [ddConvMatrix_def, h2d]
    _ = (colMajorDFT2D M N)ᴴ *
          Matrix.diagonal (fun idx ↦ Real.sqrt ((M * N : ℕ) : ℝ) •
            (Matrix.unitaryDFT2D M N *ᵥ X_DD) ((colMajorEquiv M N).symm idx)) *
          colMajorDFT2D M N := by
        rw [colMajorDFT2D_def, Matrix.conjTranspose_reindex, ← hdiag]
        simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- **Invertibility criterion for the DD convolution matrix**: `ddConvMatrix X_DD` is a unit
(invertible) iff all 2D unitary DFT coefficients of `X_DD` are nonzero. -/
theorem isUnit_ddConvMatrix_iff {M N : ℕ} [NeZero M] [NeZero N] (X_DD : Fin M × Fin N → ℂ) :
    IsUnit (ddConvMatrix X_DD) ↔ ∀ ξ : Fin M × Fin N, (Matrix.unitaryDFT2D M N *ᵥ X_DD) ξ ≠ 0 := by
  let lam : Fin (M * N) → ℂ := fun idx ↦
    Real.sqrt ((M * N : ℕ) : ℝ) •
      (Matrix.unitaryDFT2D M N *ᵥ X_DD) ((colMajorEquiv M N).symm idx)
  have hdiag : ddConvMatrix X_DD =
      (colMajorDFT2D M N)ᴴ * Matrix.diagonal lam * colMajorDFT2D M N :=
    ddConvMatrix_eq_conjTranspose_mul_diagonal_colMajorDFT2D X_DD
  have hU1 : colMajorDFT2D M N * (colMajorDFT2D M N)ᴴ = 1 :=
    colMajorDFT2D_mul_conjTranspose M N
  have hU2 : (colMajorDFT2D M N)ᴴ * colMajorDFT2D M N = 1 :=
    conjTranspose_mul_colMajorDFT2D M N
  have hconj : IsUnit ((colMajorDFT2D M N)ᴴ * Matrix.diagonal lam * colMajorDFT2D M N) ↔
      IsUnit (Matrix.diagonal lam) := by
    let U := colMajorDFT2D M N
    let UH := (colMajorDFT2D M N)ᴴ
    constructor
    · rintro ⟨⟨v, vinv, hvv, hvv'⟩, hv⟩
      change v = UH * Matrix.diagonal lam * U at hv
      refine ⟨⟨Matrix.diagonal lam, U * vinv * UH, ?_, ?_⟩, rfl⟩
      · calc Matrix.diagonal lam * (U * vinv * UH)
            = (U * UH) * Matrix.diagonal lam * (U * vinv * UH) := by rw [hU1, Matrix.one_mul]
          _ = U * ((UH * Matrix.diagonal lam * U) * vinv) * UH := by simp only [Matrix.mul_assoc]
          _ = U * (v * vinv) * UH := by rw [← hv]
          _ = 1 := by rw [hvv, Matrix.mul_one, hU1]
      · calc (U * vinv * UH) * Matrix.diagonal lam
            = (U * vinv * UH) * Matrix.diagonal lam * (U * UH) := by rw [hU1, Matrix.mul_one]
          _ = U * (vinv * (UH * Matrix.diagonal lam * U)) * UH := by simp only [Matrix.mul_assoc]
          _ = U * (vinv * v) * UH := by rw [← hv]
          _ = 1 := by rw [hvv', Matrix.mul_one, hU1]
    · rintro ⟨⟨d, dinv, hdd, hdd'⟩, hd⟩
      change d = Matrix.diagonal lam at hd
      refine ⟨⟨UH * Matrix.diagonal lam * U, UH * dinv * U, ?_, ?_⟩, rfl⟩
      · calc (UH * Matrix.diagonal lam * U) * (UH * dinv * U)
            = UH * Matrix.diagonal lam * (U * UH) * dinv * U := by simp only [Matrix.mul_assoc]
          _ = UH * (Matrix.diagonal lam * dinv) * U := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [← hd, hdd, Matrix.mul_one, hU2]
      · calc (UH * dinv * U) * (UH * Matrix.diagonal lam * U)
            = UH * dinv * (U * UH) * Matrix.diagonal lam * U := by simp only [Matrix.mul_assoc]
          _ = UH * (dinv * Matrix.diagonal lam) * U := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [← hd, hdd', Matrix.mul_one, hU2]
  rw [hdiag, hconj, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  have hsqrt : (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos M) (NeZero.pos N)))).ne'
  simp only [isUnit_iff_ne_zero, lam, Complex.real_smul, mul_ne_zero_iff]
  refine ⟨fun h ξ ↦ ?_, fun h idx ↦ ⟨hsqrt, h _⟩⟩
  have hξ := (h (colMajorEquiv M N ξ)).2
  rwa [Equiv.symm_apply_apply] at hξ

/-- Row-major-stride index formula `N * k' + l'` on an `M × N` delay-Doppler grid. -/
def paperEq12Index (N l' k' : ℕ) : ℕ := N * k' + l'

theorem paperEq12Index_def (N l' k' : ℕ) : paperEq12Index N l' k' = N * k' + l' := by
  rfl

@[simp, grind =]
theorem paperEq12Index_apply (N l' k' : ℕ) : paperEq12Index N l' k' = N * k' + l' := by
  rfl

/-- **Erratum counterexample (non-injectivity)**: for the paper's simulation grid size
`(M, N) = (128, 20)`, the distinct DD indices `(20, 0)` and `(0, 1)` collide under
`paperEq12Index 20`. -/
theorem erratum_eq12_index_not_injective_sim :
    let p₁ : Fin 128 × Fin 20 := (⟨20, by decide⟩, ⟨0, by decide⟩)
    let p₂ : Fin 128 × Fin 20 := (⟨0, by decide⟩, ⟨1, by decide⟩)
    p₁ ≠ p₂ ∧ paperEq12Index 20 p₁.1.val p₁.2.val = paperEq12Index 20 p₂.1.val p₂.2.val := by
  refine ⟨by decide, ?_⟩
  simp only [paperEq12Index_apply]

/-- **Erratum counterexample (out of bounds)**: for `(M, N) = (2, 3)`, the valid grid index
`(1, 2) : Fin 2 × Fin 3` maps to `7 ≥ 2 * 3` under `paperEq12Index 3`. -/
theorem erratum_eq12_index_out_of_bounds :
    let p : Fin 2 × Fin 3 := (⟨1, by decide⟩, ⟨2, by decide⟩)
    2 * 3 ≤ paperEq12Index 3 p.1.val p.2.val := by
  simp only [paperEq12Index_apply]
  norm_num

end DelayDopplerBCCB

end Papers.arxiv_2209_05015
