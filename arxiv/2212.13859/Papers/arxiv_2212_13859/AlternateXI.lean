module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Jolly, Giuseppe Di Molfetta,
   "Twisted quantum walks, generalised Dirac equation and Fermion doubling", arXiv:2212.13859,
   https://arxiv.org/abs/2212.13859, DOI: https://doi.org/10.1140/epjd/s10053-023-00659-9.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2212_13859.HomogeneousYY
public import Papers.arxiv_2212_13859.Model
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternate `X-I` Twist and Fermion Doubling Regularization

Formalization of Section 4 (`sec:app2`, `main.tex:319-384`) of Nicolas Jolly and
Giuseppe Di Molfetta, *Twisted quantum walks, generalised Dirac equation and Fermion doubling*
(`arXiv:2212.13859`).

## Main definitions

- `Papers.arxiv_2212_13859.walkGXI1`, `walkGXI2`, `walkXI`: alternate twist evolution operator
  `U_{XI} = M W_{β2} W_α W_{β1} W_α` with `T₁ = R_x(θ)` and `T₂ = I₂` (Eq. 327).
- `Papers.arxiv_2212_13859.d0XI`: exact trace half `tr(U_{XI}) / 2` in the massless case
  (Eq. 336).
- `Papers.arxiv_2212_13859.walkXIScaled`, `hamiltonianXI`: `ε`-scaled alternate walk operator
  and continuous-limit Dirac Hamiltonian `H_c = -(m/2) σ_z - k β σ_y` with `β = 2 α₁ + θ₁ / 2`
  (Eq. 360, 375).

## Main results

- `trace_half_walkXI_eq`: exact trace identity matching Eq. 334-340 (`eq:d0_XZ`).
- `d0XI_add_pi`, `d0XI_neg`: Brillouin-zone `π`-periodicity and universal `k`-symmetry.
- `d0XI_zero`, `d0XI_pi_div_two`, `effectiveSpectrum_walkXI_pi_div_two`,
  `effectiveSpectrum_walkXI_pi_div_two_pos`, `effectiveSpectrum_walkXI_edge_literal_false`:
  gapless mode at `k = 0`, twist-controlled Wilson-like gap at the Brillouin zone edge `k = ±π/2`
  eliminating Fermion doubling, and formalization note on the `1 / (2 √ε)` factor at line 341.
- `tendsto_one_sub_d0XI_div_sq`, `tendsto_effectiveSpectrum_walkXI`,
  `tendsto_continuousHamiltonian_walkXI`: rigorous `ε → 0⁺` continuous limits (Eq. 358-375).
- `hasDerivAt_continuousEvolutionXI`: exact solution of the massive `(1+1)`D Dirac equation
  `i ∂_t Ψ = H_c^{XI} Ψ` (Eq. 380).
-/

public section

namespace Papers.arxiv_2212_13859

open Complex Filter Matrix Topology

private theorem cos_two_mul_xi (x : ℝ) : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  linarith [Real.cos_two_mul' x, Real.cos_sq_add_sin_sq x]

/-- First twisted half-period `G₁ = W_{β1} W_α` with `T₁ = R_x(θ)` (Section 4, Eq. 324-327). -/
noncomputable def walkGXI1 (α θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twistedWalkG (rotX θ) (coinAlphaYY α) (coinBetaYY α) k

/-- Second untwisted half-period `G₂ = W_{β2} W_α` with `T₂ = I₂` (Section 4, Eq. 324-327). -/
noncomputable def walkGXI2 (α k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twistedWalkG 1 (coinAlphaYY α) (coinBetaYY α) k

/-- Full alternate-twist evolution operator `U_{XI} = M(μ) W_{β2} W_α W_{β1} W_α`
(Section 4, Eq. 327). -/
noncomputable def walkXI (μ α θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  massOp μ * (walkGXI2 α k * walkGXI1 α θ k)

/-- `walkGXI2` coincides with `walkGY` at twist angle `θ = 0`. -/
theorem walkGXI2_eq_walkGY_zero (α k : ℝ) : walkGXI2 α k = walkGY α 0 k := by
  rw [walkGXI2, walkGY_eq, rotY_zero]

/-- `walkXI μ α θ k ∈ U(2)`. -/
theorem walkXI_mem_unitaryGroup (μ α θ k : ℝ) :
    walkXI μ α θ k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h1 : walkGXI1 α θ k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    twistedWalkG_mem_unitaryGroup (rotX_mem_unitaryGroup θ) (coinAlphaYY_mem_unitaryGroup α)
      (coinBetaYY_mem_unitaryGroup α) k
  have h2 : walkGXI2 α k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    twistedWalkG_mem_unitaryGroup (Submonoid.one_mem _) (coinAlphaYY_mem_unitaryGroup α)
      (coinBetaYY_mem_unitaryGroup α) k
  exact Submonoid.mul_mem _ (massOp_mem_unitaryGroup μ) (Submonoid.mul_mem _ h2 h1)

/-- `det(U_{XI}) = 1`. -/
@[simp] theorem det_walkXI (μ α θ k : ℝ) : (walkXI μ α θ k).det = 1 := by
  have hd1 : (walkGXI1 α θ k).det = -1 := by
    rw [walkGXI1, det_twistedWalkG (rotX_mem_unitaryGroup θ) k, det_coinAlphaYY, det_coinBetaYY]
    ring
  have hd2 : (walkGXI2 α k).det = -1 := by
    rw [walkGXI2_eq_walkGY_zero, det_walkGY]
  simp [walkXI, Matrix.det_mul, hd1, hd2]

/-- Exact formula for `d_0^{XI} = tr(U_{XI}) / 2` in the massless case (Section 4, Eq. 336):
`d_0 = (A(A + sin θ)/4)(cos(4k) - 1) + ((1 - cos θ)/2) cos(2k) + (1 + cos θ)/2`
with `A = sin(2α)`. -/
noncomputable def d0XI (α θ k : ℝ) : ℝ :=
  let A := Real.sin (2 * α)
  A * (A + Real.sin θ) / 4 * (Real.cos (4 * k) - 1) +
    (1 - Real.cos θ) / 2 * Real.cos (2 * k) + (1 + Real.cos θ) / 2

/-- Factored form `1 - d_0^{XI} = 2 sin²k (sin²(θ/2) + sin(2α)(sin(2α) + sin θ) cos²k)`. -/
theorem one_sub_d0XI_eq (α θ k : ℝ) :
    1 - d0XI α θ k =
      2 * Real.sin k ^ 2 *
        (Real.sin (θ / 2) ^ 2 + Real.sin (2 * α) * (Real.sin (2 * α) + Real.sin θ) *
          Real.cos k ^ 2) := by
  dsimp only [d0XI]
  have hcth : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := cos_two_mul_xi (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  have hc2k : Real.cos (2 * k) = 1 - 2 * Real.sin k ^ 2 := cos_two_mul_xi k
  have hc4k : Real.cos (4 * k) - 1 = -8 * Real.sin k ^ 2 * Real.cos k ^ 2 := by
    have h4 : Real.cos (4 * k) = 1 - 2 * Real.sin (2 * k) ^ 2 := by
      rw [show (4 : ℝ) * k = 2 * (2 * k) by ring, cos_two_mul_xi]
    rw [h4, Real.sin_two_mul]
    ring
  rw [hc4k, hc2k]
  linear_combination Real.sin k ^ 2 * hcth

/-- Exact difference between the twisted and untwisted half-periods:
`G₁ - G₂ = i sin k ((cos θ - 1) σ_z + sin θ σ_y) C_β S_x(k) C_α`. -/
theorem walkGXI1_sub_walkGXI2 (α θ k : ℝ) :
    walkGXI1 α θ k - walkGXI2 α k =
      ((I * (Real.sin k : ℂ)) •
        (((Real.cos θ - 1 : ℝ) : ℂ) • sigmaZ + (Real.sin θ : ℂ) • sigmaY)) *
        coinBetaYY α * (shiftOp k * coinAlphaYY α) := by
  have hshift := shiftOp_eq_cos_add_sin k
  have hrot : (rotX θ)ᴴ * shiftOp k * rotX θ - shiftOp k =
      (I * (Real.sin k : ℂ)) •
        (((Real.cos θ - 1 : ℝ) : ℂ) • sigmaZ + (Real.sin θ : ℂ) • sigmaY) := by
    rw [rotX_conjTranspose, hshift, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, rotX_mul, neg_add_cancel, rotX_zero,
      rotX_neg_mul_sigmaZ_mul_rotX]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [walkGXI1, walkGXI2, twistedWalkG_eq_mul, twistedWalkG_eq_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [← sub_mul, ← sub_mul, hrot]

/-- Exact trace identity for the massless alternate `X-I` walk (Section 4, Eq. 334-340 `eq:d0_XZ`):
`tr(U_{XI}) / 2 = d0XI α θ k`. -/
theorem trace_half_walkXI_eq (α θ k : ℝ) :
    (walkXI 0 α θ k).trace / 2 = (d0XI α θ k : ℂ) := by
  have hshift := shiftOp_eq_cos_add_sin k
  have hrot : (rotX θ)ᴴ * shiftOp k * rotX θ =
      (Real.cos k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (I * (Real.sin k : ℂ)) • ((Real.cos θ : ℂ) • sigmaZ + (Real.sin θ : ℂ) • sigmaY) := by
    rw [rotX_conjTranspose, hshift, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, rotX_mul, neg_add_cancel, rotX_zero, rotX_neg_mul_sigmaZ_mul_rotX]
  have hsplit : walkXI 0 α θ k =
      walkYY 0 α 0 k + walkGXI2 α k * (walkGXI1 α θ k - walkGXI2 α k) := by
    rw [walkXI, walkYY_eq, massOp_zero, one_mul, one_mul, ← walkGXI2_eq_walkGY_zero, sq,
      mul_sub, add_sub_cancel]
  rw [hsplit, Matrix.trace_add, add_div, trace_half_walkYY_eq]
  have hdiff_tr : (walkGXI2 α k * (walkGXI1 α θ k - walkGXI2 α k)).trace / 2 =
      ((Real.sin k ^ 2 * (Real.cos θ - 1) -
        2 * Real.sin k ^ 2 * Real.cos k ^ 2 * Real.sin (2 * α) * Real.sin θ : ℝ) : ℂ) := by
    rw [walkGXI1_sub_walkGXI2, walkGXI2, twistedWalkG_eq_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, hshift, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      sigmaZ_entries, sigmaY_entries, coinAlphaYY_entries, coinBetaYY_entries, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
    apply Complex.ext
    · have hca2 : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.cos_sq_add_sin_sq α]
      have hck2 : Real.cos k ^ 2 = 1 - Real.sin k ^ 2 := by linarith [Real.cos_sq_add_sin_sq k]
      have hca3 : Real.cos α ^ 3 = Real.cos α * (1 - Real.sin α ^ 2) := by
        calc Real.cos α ^ 3 = Real.cos α * Real.cos α ^ 2 := by ring
          _ = Real.cos α * (1 - Real.sin α ^ 2) := by rw [hca2]
      have hca4 : Real.cos α ^ 4 = (1 - Real.sin α ^ 2) ^ 2 := by
        calc Real.cos α ^ 4 = (Real.cos α ^ 2) ^ 2 := by ring
          _ = (1 - Real.sin α ^ 2) ^ 2 := by rw [hca2]
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re,
        Complex.neg_re, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.neg_im,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, one_mul, mul_one,
        Real.sin_two_mul]
      ring_nf
      rw [hca4, hca3, hca2, hck2]
      ring
    · simp [-Complex.ofReal_pow, -Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
  rw [hdiff_tr, ← Complex.ofReal_add]
  congr 1
  have h1 := one_sub_d0YY_eq α 0 k
  have h2 := one_sub_d0XI_eq α θ k
  have hcth : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := cos_two_mul_xi (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  simp only [Real.sin_zero, mul_zero, zero_mul, sub_zero] at h1
  nlinarith

/-! ### Brillouin zone, `k`-symmetry, and Fermion doubling gap (Section 4, lines 331, 341-342) -/

/-- Brillouin zone `π`-periodicity of `d0XI` (Section 4, line 341):
`d0XI α θ (k + π) = d0XI α θ k`. -/
theorem d0XI_add_pi (α θ k : ℝ) : d0XI α θ (k + Real.pi) = d0XI α θ k := by
  dsimp only [d0XI]
  have h2 : Real.cos (2 * (k + Real.pi)) = Real.cos (2 * k) := by
    rw [show 2 * (k + Real.pi) = 2 * k + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have h4 : Real.cos (4 * (k + Real.pi)) = Real.cos (4 * k) := by
    rw [show 4 * (k + Real.pi) = 4 * k + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  rw [h2, h4]

/-- Universal `k`-symmetry of `d0XI` for all parameters `α, θ` (Section 4, line 341):
`d0XI α θ (-k) = d0XI α θ k`. -/
theorem d0XI_neg (α θ k : ℝ) : d0XI α θ (-k) = d0XI α θ k := by
  dsimp only [d0XI]
  rw [show 2 * -k = -(2 * k) by ring, show 4 * -k = -(4 * k) by ring,
    Real.cos_neg, Real.cos_neg]

/-- At the origin `k = 0`, `d0XI α θ 0 = 1` (gapless physical Dirac mode). -/
@[simp] theorem d0XI_zero (α θ : ℝ) : d0XI α θ 0 = 1 := by
  dsimp only [d0XI]
  simp
  ring

/-- The effective spectrum is gapless at `k = 0`: `λ_eff(U_{XI}(0), Δt) = 0`. -/
theorem effectiveSpectrum_walkXI_zero (α θ Δt : ℝ) :
    effectiveSpectrum (walkXI 0 α θ 0) Δt = 0 := by
  rw [effectiveSpectrum_eq, trace_half_walkXI_eq, Complex.ofReal_re, d0XI_zero, Real.arccos_one,
    zero_div]

/-- At the Brillouin zone edges `k = ±π/2`, `d0XI α θ (±π/2) = cos θ` (Section 4, line 341). -/
theorem d0XI_pi_div_two (α θ : ℝ) : d0XI α θ (Real.pi / 2) = Real.cos θ := by
  dsimp only [d0XI]
  have h4 : Real.cos (4 * (Real.pi / 2)) = 1 := by
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_two_pi]
  have h2 : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  rw [h4, h2]
  ring

/-- At `k = -π/2`, `d0XI α θ (-π/2) = cos θ`. -/
theorem d0XI_neg_pi_div_two (α θ : ℝ) : d0XI α θ (-(Real.pi / 2)) = Real.cos θ := by
  rw [d0XI_neg, d0XI_pi_div_two]

/-- Exact effective quasi-energy at the Brillouin zone edge `k = ±π/2` for `|θ| ≤ π`:
`λ_eff(U_{XI}(±π/2), Δt) = |θ| / (2 Δt)` (Wilson-mass regularization of the Fermion doubler). -/
theorem effectiveSpectrum_walkXI_pi_div_two (α : ℝ) {θ Δt : ℝ}
    (hθ : |θ| ≤ Real.pi) :
    effectiveSpectrum (walkXI 0 α θ (Real.pi / 2)) Δt = |θ| / (2 * Δt) := by
  rw [effectiveSpectrum_eq, trace_half_walkXI_eq, Complex.ofReal_re, d0XI_pi_div_two]
  have hcos : Real.cos θ = Real.cos |θ| := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cos_neg]
  rw [hcos, Real.arccos_cos (abs_nonneg θ) hθ]

/-- Fermion-doubling elimination (Section 4, lines 331, 341-342): whenever `0 < |θ| ≤ π` and
`Δt > 0`, the Brillouin zone edge `k = ±π/2` acquires a strictly positive spectral gap
`2 λ_eff = |θ| / Δt > 0` while `k = 0` stays gapless. -/
theorem effectiveSpectrum_walkXI_pi_div_two_pos (α : ℝ) {θ Δt : ℝ}
    (hθ0 : θ ≠ 0) (hθ : |θ| ≤ Real.pi) (hΔt : 0 < Δt) :
    0 < effectiveSpectrum (walkXI 0 α θ (Real.pi / 2)) Δt := by
  rw [effectiveSpectrum_walkXI_pi_div_two α hθ]
  exact div_pos (abs_pos.mpr hθ0) (by linarith)

/-- Formalization note witness for Section 4, lines 341-342: under Eq. 212
`λ_eff = arccos(d_0) / (2 Δt)` with `Δt = ε = 1` and `θ = √ε θ₁ = 1`, the edge quasi-energy is
`1/2 ≠ 1` (and for general `ε > 0` scales as `|θ₁| / (2 √ε)` rather than `θ₁`). -/
theorem effectiveSpectrum_walkXI_edge_literal_false :
    effectiveSpectrum (walkXI 0 (Real.pi / 4) 1 (Real.pi / 2)) 1 ≠ 1 := by
  have h1 : |(1 : ℝ)| ≤ Real.pi := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1)]
    linarith [Real.two_le_pi]
  rw [effectiveSpectrum_walkXI_pi_div_two (Real.pi / 4) h1]
  norm_num

/-! ### Continuous limit `ε → 0⁺` (Section 4, Eq. 355-382) -/

/-- `ε`-scaled alternate `X-I` walk operator (Section 4, Eq. 324, 355):
`α = √ε α₁`, `θ = √ε θ₁`, `k_disc = √ε k`, `μ = m ε`. -/
noncomputable def walkXIScaled (m α₁ θ₁ k ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  walkXI (m * ε) (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k)

/-- Continuous-limit massive `(1+1)`D Dirac Hamiltonian of the alternate `X-I` walk
(Section 4, Eq. 360, 375):
`H_c = -(m/2) σ_z - k β σ_y` with `β = 2 α₁ + θ₁ / 2`. -/
noncomputable def hamiltonianXI (m α₁ θ₁ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(m / 2 : ℝ) : ℂ) • sigmaZ - ((k * (2 * α₁ + θ₁ / 2) : ℝ) : ℂ) • sigmaY

/-- Expansion of `hamiltonianXI m α₁ θ₁ k`. -/
theorem hamiltonianXI_eq (m α₁ θ₁ k : ℝ) :
    hamiltonianXI m α₁ θ₁ k =
      (-(m / 2 : ℝ) : ℂ) • sigmaZ - ((k * (2 * α₁ + θ₁ / 2) : ℝ) : ℂ) • sigmaY := by rfl

/-- `hamiltonianXI` is Hermitian. -/
theorem isHermitian_hamiltonianXI (m α₁ θ₁ k : ℝ) :
    (hamiltonianXI m α₁ θ₁ k).IsHermitian := by
  have h : hamiltonianXI m α₁ θ₁ k =
      TauCeti.pauli ![0, -(k * (2 * α₁ + θ₁ / 2)), -(m / 2)] := by
    rw [pauli_eq_linear_comb]
    simp only [hamiltonianXI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero, zero_smul, zero_add,
      Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
    abel
  rw [h]
  exact TauCeti.isHermitian_pauli _

/-- Squared relativistic Dirac dispersion relation of `hamiltonianXI`:
`H_c² = ((m/2)² + k² (2 α₁ + θ₁ / 2)²) I₂` (Section 4, Eq. 360, 383). -/
theorem hamiltonianXI_sq (m α₁ θ₁ k : ℝ) :
    (hamiltonianXI m α₁ θ₁ k) ^ 2 =
      ((((m / 2) ^ 2 + (k * (2 * α₁ + θ₁ / 2)) ^ 2 : ℝ) : ℂ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : hamiltonianXI m α₁ θ₁ k =
      TauCeti.pauli ![0, -(k * (2 * α₁ + θ₁ / 2)), -(m / 2)] := by
    rw [pauli_eq_linear_comb]
    simp only [hamiltonianXI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero, zero_smul, zero_add,
      Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
    abel
  rw [sq, h, TauCeti.pauli_mul_self]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  push_cast
  ring

/-- Exact leading-order Taylor expansion of `1 - d_0^{XI}` as `ε → 0⁺` (Section 4, Eq. 358):
`(1 - d_0^{XI}(√ε α₁, √ε θ₁, √ε k)) / ε² → (1/2) k² (4 α₁ + θ₁)²`. -/
theorem tendsto_one_sub_d0XI_div_sq (α₁ θ₁ k : ℝ) :
    Tendsto (fun ε : ℝ ↦
        (1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k)) / ε ^ 2)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * k ^ 2 * (4 * α₁ + θ₁) ^ 2)) := by
  have hsk := tendsto_sin_mul_sqrt_div_sqrt k
  have hsa := tendsto_sin_mul_sqrt_div_sqrt (2 * α₁)
  have hst := tendsto_sin_mul_sqrt_div_sqrt θ₁
  have hsth := tendsto_sin_mul_sqrt_div_sqrt (θ₁ / 2)
  have hck : Tendsto (fun ε : ℝ ↦ Real.cos (Real.sqrt ε * k)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.cos (Real.sqrt ε * k)) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto (fun ε : ℝ ↦
      2 * (Real.sin (k * Real.sqrt ε) / Real.sqrt ε) ^ 2 *
        ((Real.sin (θ₁ / 2 * Real.sqrt ε) / Real.sqrt ε) ^ 2 +
          (Real.sin (2 * α₁ * Real.sqrt ε) / Real.sqrt ε) *
            (Real.sin (2 * α₁ * Real.sqrt ε) / Real.sqrt ε +
              Real.sin (θ₁ * Real.sqrt ε) / Real.sqrt ε) *
            Real.cos (Real.sqrt ε * k) ^ 2))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * k ^ 2 * (4 * α₁ + θ₁) ^ 2)) := by
    have h1 := ((hsth.pow 2).add (((hsa.mul (hsa.add hst)).mul (hck.pow 2))))
    have h2 := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hsk.pow 2)).mul h1
    have hval : 2 * k ^ 2 * ((θ₁ / 2) ^ 2 + 2 * α₁ * (2 * α₁ + θ₁) * 1 ^ 2) =
        (1 / 2 : ℝ) * k ^ 2 * (4 * α₁ + θ₁) ^ 2 := by ring
    rwa [hval] at h2
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [one_sub_d0XI_eq]
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hs0 : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε)
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
  have hsq4 : Real.sqrt ε ^ 4 = ε ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
  have ha1 : Real.sqrt ε * k = k * Real.sqrt ε := mul_comm _ _
  have ha2 : 2 * (Real.sqrt ε * α₁) = 2 * α₁ * Real.sqrt ε := by ring
  have ha3 : Real.sqrt ε * θ₁ = θ₁ * Real.sqrt ε := mul_comm _ _
  have ha4 : Real.sqrt ε * θ₁ / 2 = θ₁ / 2 * Real.sqrt ε := by ring
  rw [ha1, ha2, ha4, ha3]
  field_simp [hs0, hε0]
  rw [hsq4]
  ring

/-- Continuous-limit Dirac energy spectrum of the massless alternate `X-I` walk
(Section 4, Eq. 360):
`λ_eff(U_{XI}(ε), ε) → |k (2 α₁ + θ₁ / 2)|` as `ε → 0⁺`. -/
theorem tendsto_effectiveSpectrum_walkXI (α₁ θ₁ k : ℝ) :
    Tendsto (fun ε : ℝ ↦ effectiveSpectrum (walkXIScaled 0 α₁ θ₁ k ε) ε)
      (𝓝[>] 0) (𝓝 |k * (2 * α₁ + θ₁ / 2)|) := by
  set L : ℝ := |k * (2 * α₁ + θ₁ / 2)|
  have hrew : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      effectiveSpectrum (walkXIScaled 0 α₁ θ₁ k ε) ε =
        Real.arccos (d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k)) / (2 * ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [effectiveSpectrum_eq, walkXIScaled, zero_mul, trace_half_walkXI_eq, Complex.ofReal_re]
  rw [tendsto_congr' hrew]
  by_cases hL : L = 0
  · have hzero : k * (2 * α₁ + θ₁ / 2) = 0 := abs_eq_zero.mp hL
    have hd := tendsto_one_sub_d0XI_div_sq α₁ θ₁ k
    have hlim0 : (1 / 2 : ℝ) * k ^ 2 * (4 * α₁ + θ₁) ^ 2 = 0 := by
      have : (1 / 2 : ℝ) * k ^ 2 * (4 * α₁ + θ₁) ^ 2 =
          2 * (k * (2 * α₁ + θ₁ / 2)) ^ 2 := by ring
      rw [this, hzero]; ring
    rw [hlim0] at hd
    rw [hL]
    have hsqrt_lim : Tendsto (fun ε : ℝ ↦
        Real.sqrt (2 * ((1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k)) /
          ε ^ 2)) / 2)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).mul hd).sqrt.div_const 2
      simpa using h1
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 ≤ Real.arccos (d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k)) /
          (2 * ε) ∧
        Real.arccos (d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k)) / (2 * ε) ≤
          (Real.pi / 2) *
            (Real.sqrt (2 * ((1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁)
              (Real.sqrt ε * k)) / ε ^ 2)) / 2) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      set d := d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k)
      have hge0 : 0 ≤ Real.arccos d / (2 * ε) :=
        div_nonneg (Real.arccos_nonneg d) (by linarith)
      refine ⟨hge0, ?_⟩
      have hd_mem : d ∈ Set.Icc (-1 : ℝ) 1 := by
        have h := su2_trace_real_and_bound (walkXI_mem_unitaryGroup 0 (Real.sqrt ε * α₁)
          (Real.sqrt ε * θ₁) (Real.sqrt ε * k)) (det_walkXI 0 _ _ _)
        simpa [trace_half_walkXI_eq] using h.2
      have hcos : Real.cos (Real.arccos d) = d := Real.cos_arccos hd_mem.1 hd_mem.2
      have h2u : 2 * (1 - d) = (2 * Real.sin (Real.arccos d / 2)) ^ 2 := by
        have := cos_two_mul_xi (Real.arccos d / 2)
        rw [show 2 * (Real.arccos d / 2) = Real.arccos d by ring, hcos] at this
        linarith
      have hsin_nn : 0 ≤ Real.sin (Real.arccos d / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg d])
          (by linarith [Real.arccos_le_pi d, Real.pi_pos])
      have hsq : Real.sqrt (2 * ((1 - d) / ε ^ 2)) =
          2 * Real.sin (Real.arccos d / 2) / ε := by
        rw [show 2 * ((1 - d) / ε ^ 2) = (2 * Real.sin (Real.arccos d / 2) / ε) ^ 2 by
          rw [div_pow, ← h2u]; ring]
        exact Real.sqrt_sq (div_nonneg (by linarith) (le_of_lt hε_pos))
      rw [hsq]
      have hjordan : Real.arccos d / 2 ≤ (Real.pi / 2) * Real.sin (Real.arccos d / 2) := by
        have hle := Real.mul_le_sin (x := Real.arccos d / 2) (by linarith [Real.arccos_nonneg d])
          (by linarith [Real.arccos_le_pi d])
        have hpi : 0 < Real.pi := Real.pi_pos
        have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
        have hcancel : Real.pi / 2 * (2 / Real.pi * (Real.arccos d / 2)) = Real.arccos d / 2 := by
          field_simp [ne_of_gt hpi]
        linarith
      have hdiv := div_le_div_of_nonneg_right hjordan (le_of_lt hε_pos)
      have hlhs : Real.arccos d / (2 * ε) = Real.arccos d / 2 / ε := by ring
      have hrhs : Real.pi / 2 * (2 * Real.sin (Real.arccos d / 2) / ε / 2) =
          Real.pi / 2 * Real.sin (Real.arccos d / 2) / ε := by ring
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsqrt_lim.const_mul (Real.pi / 2))
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  · have hLpos : 0 < L := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hL)
    have hL2pos : 0 < (1 / 2 : ℝ) * k ^ 2 * (4 * α₁ + θ₁) ^ 2 := by
      have hsqL : L ^ 2 = (k * (2 * α₁ + θ₁ / 2)) ^ 2 := sq_abs _
      have : (1 / 2 : ℝ) * k ^ 2 * (4 * α₁ + θ₁) ^ 2 = 2 * L ^ 2 := by rw [hsqL]; ring
      rw [this]; positivity
    have hd := tendsto_one_sub_d0XI_div_sq α₁ θ₁ k
    have hu_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < 1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k) := by
      have hev := hd.eventually (Ioi_mem_nhds hL2pos)
      filter_upwards [hev, self_mem_nhdsWithin] with ε h1 hε
      exact (div_pos_iff_of_pos_right (sq_pos_of_pos hε)).mp h1
    have hu_zero : Tendsto (fun ε : ℝ ↦
        1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, hu_pos⟩
      have hε2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun ε : ℝ ↦ ε ^ 2) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hprod := hd.mul hε2
      simp only [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hε))
    have hratio := tendsto_arccos_one_sub_div_sqrt.comp hu_zero
    have hsqrt_term : Tendsto (fun ε : ℝ ↦
        Real.sqrt (2 * ((1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k)) /
          ε ^ 2)) / 2)
        (𝓝[>] 0) (𝓝 L) := by
      have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).mul hd).sqrt.div_const 2
      have hval : Real.sqrt (2 * ((1 / 2 : ℝ) * k ^ 2 * (4 * α₁ + θ₁) ^ 2)) / 2 = L := by
        have hsqL : L ^ 2 = (k * (2 * α₁ + θ₁ / 2)) ^ 2 := sq_abs _
        rw [show 2 * ((1 / 2 : ℝ) * k ^ 2 * (4 * α₁ + θ₁) ^ 2) = (2 * L) ^ 2 by
          rw [mul_pow, hsqL]; ring, Real.sqrt_sq (by linarith)]
        ring
      rwa [hval] at h1
    have hprod := hratio.mul hsqrt_term
    simp only [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hu_pos, self_mem_nhdsWithin] with ε hu hε
    simp only [Function.comp_apply, sub_sub_cancel]
    have hsq_pos : 0 < Real.sqrt (2 * (1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁)
        (Real.sqrt ε * k))) := Real.sqrt_pos.mpr (by linarith)
    have hrew_sq :
        Real.sqrt (2 * ((1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁)
          (Real.sqrt ε * k)) / ε ^ 2)) =
        Real.sqrt (2 * (1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁)
          (Real.sqrt ε * k))) / ε := by
      rw [show 2 * ((1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k)) / ε ^ 2) =
          (2 * (1 - d0XI (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k))) / ε ^ 2 by
          ring,
        Real.sqrt_div (by linarith), Real.sqrt_sq (le_of_lt hε)]
    rw [hrew_sq]
    field_simp [ne_of_gt hsq_pos, ne_of_gt hε]

/-- Full matrix continuous limit of the alternate `X-I` walk (Section 4, Eq. 375):
`(i / (2ε)) (U_{XI}(ε) - I₂) → H_c^{XI} = -(m/2) σ_z - k (2 α₁ + θ₁/2) σ_y` as `ε → 0⁺`. -/
theorem tendsto_continuousHamiltonian_walkXI (m α₁ θ₁ k : ℝ) :
    Tendsto (fun ε : ℝ ↦ (I / (2 * (ε : ℂ))) • (walkXIScaled m α₁ θ₁ k ε - 1))
      (𝓝[>] 0) (𝓝 (hamiltonianXI m α₁ θ₁ k)) := by
  have hbase := tendsto_continuousHamiltonian_walkYY m α₁ 0 k
  have hbase_val : hamiltonianYY m α₁ 0 k =
      (-(m / 2 : ℝ) : ℂ) • sigmaZ - ((k * (2 * α₁) : ℝ) : ℂ) • sigmaY := by
    rw [hamiltonianYY_eq, Real.sin_zero, mul_zero, add_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  have hcont_mass : Tendsto (fun ε : ℝ ↦ massOp (m * ε)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ ↦ massOp (m * ε)) := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, massOp_entries, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
    have ht := (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [massOp_zero] using ht
  have hcont_shift : Continuous (fun ε : ℝ ↦ shiftOp (Real.sqrt ε * k)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, shiftOp_entries, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hcont_ca : Continuous (fun ε : ℝ ↦ coinAlphaYY (Real.sqrt ε * α₁)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, coinAlphaYY_entries, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hcont_cb : Continuous (fun ε : ℝ ↦ coinBetaYY (Real.sqrt ε * α₁)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, coinBetaYY_entries, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hG2_lim : Tendsto (fun ε : ℝ ↦ walkGXI2 (Real.sqrt ε * α₁) (Real.sqrt ε * k))
      (𝓝[>] 0) (𝓝 (-sigmaY)) := by
    have hrew : (fun ε : ℝ ↦ walkGXI2 (Real.sqrt ε * α₁) (Real.sqrt ε * k)) =
        fun ε : ℝ ↦ shiftOp (Real.sqrt ε * k) * coinBetaYY (Real.sqrt ε * α₁) *
          (shiftOp (Real.sqrt ε * k) * coinAlphaYY (Real.sqrt ε * α₁)) := by
      ext ε i j
      rw [walkGXI2, twistedWalkG_eq_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hrew]
    have hc : Continuous (fun ε : ℝ ↦ shiftOp (Real.sqrt ε * k) * coinBetaYY (Real.sqrt ε * α₁) *
        (shiftOp (Real.sqrt ε * k) * coinAlphaYY (Real.sqrt ε * α₁))) :=
      (hcont_shift.mul hcont_cb).mul (hcont_shift.mul hcont_ca)
    have ht := (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [Real.sqrt_zero, zero_mul, shiftOp_zero, one_mul,
      coinBetaYY_zero_mul_coinAlphaYY_zero] using ht
  have htail_lim : Tendsto (fun ε : ℝ ↦
      coinBetaYY (Real.sqrt ε * α₁) * (shiftOp (Real.sqrt ε * k) * coinAlphaYY (Real.sqrt ε * α₁)))
      (𝓝[>] 0) (𝓝 (-sigmaY)) := by
    have hc : Continuous (fun ε : ℝ ↦
        coinBetaYY (Real.sqrt ε * α₁) *
          (shiftOp (Real.sqrt ε * k) * coinAlphaYY (Real.sqrt ε * α₁))) :=
      hcont_cb.mul (hcont_shift.mul hcont_ca)
    have ht := (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [Real.sqrt_zero, zero_mul, shiftOp_zero, one_mul,
      coinBetaYY_zero_mul_coinAlphaYY_zero] using ht
  have hcos_div : Tendsto (fun ε : ℝ ↦ (Real.cos (θ₁ * Real.sqrt ε) - 1) / Real.sqrt ε)
      (𝓝[>] 0) (𝓝 0) := by
    have hsth := tendsto_sin_mul_sqrt_div_sqrt (θ₁ / 2)
    have hs0 : Tendsto (fun ε : ℝ ↦ Real.sin (θ₁ / 2 * Real.sqrt ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ Real.sin (θ₁ / 2 * Real.sqrt ε)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := (-2 : ℝ))).mul (hsth.mul hs0)
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h1 := cos_two_mul_xi (θ₁ / 2 * Real.sqrt ε)
    rw [show 2 * (θ₁ / 2 * Real.sqrt ε) = θ₁ * Real.sqrt ε by ring] at h1
    rw [h1]
    ring
  have hmid_lim : Tendsto (fun ε : ℝ ↦
      (I / 2) • (((I * ((Real.sin (k * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ)) •
        ((((Real.cos (θ₁ * Real.sqrt ε) - 1) / Real.sqrt ε : ℝ) : ℂ) • sigmaZ +
          ((Real.sin (θ₁ * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ) • sigmaY))))
      (𝓝[>] 0) (𝓝 (((-(k * θ₁ / 2) : ℝ) : ℂ) • sigmaY)) := by
    have hsk := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_sin_mul_sqrt_div_sqrt k)
    have hst := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_sin_mul_sqrt_div_sqrt θ₁)
    have hct := Complex.continuous_ofReal.continuousAt.tendsto.comp hcos_div
    have h1 := ((hct.smul (tendsto_const_nhds (x := sigmaZ))).add
      (hst.smul (tendsto_const_nhds (x := sigmaY))))
    have h2 := ((tendsto_const_nhds (x := I)).mul hsk).smul h1
    have h3 := (tendsto_const_nhds (x := I / 2)).smul h2
    have hval : (I / 2) • ((I * (k : ℂ)) •
        (((0 : ℝ) : ℂ) • sigmaZ + (θ₁ : ℂ) • sigmaY)) =
        ((-(k * θ₁ / 2) : ℝ) : ℂ) • sigmaY := by
      simp only [Complex.ofReal_zero, zero_smul, zero_add, smul_smul]
      congr 1
      push_cast
      calc I / 2 * (I * (k : ℂ) * (θ₁ : ℂ)) = I ^ 2 * ((k : ℂ) * (θ₁ : ℂ) / 2) := by ring
        _ = -((k : ℂ) * (θ₁ : ℂ) / 2) := by rw [I_sq]; ring
    rw [hval] at h3
    simpa [Function.comp_def] using h3
  have hextra : Tendsto (fun ε : ℝ ↦
      massOp (m * ε) * (walkGXI2 (Real.sqrt ε * α₁) (Real.sqrt ε * k) *
        ((I / (2 * (ε : ℂ))) •
          (walkGXI1 (Real.sqrt ε * α₁) (Real.sqrt ε * θ₁) (Real.sqrt ε * k) -
            walkGXI2 (Real.sqrt ε * α₁) (Real.sqrt ε * k)))))
      (𝓝[>] 0) (𝓝 (-((k * (θ₁ / 2) : ℝ) : ℂ) • sigmaY)) := by
    have hprod := hcont_mass.mul (hG2_lim.mul ((hmid_lim.mul htail_lim)))
    have hval : (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        ((-sigmaY) * ((((-(k * θ₁ / 2) : ℝ) : ℂ) • sigmaY) * (-sigmaY))) =
        -((k * (θ₁ / 2) : ℝ) : ℂ) • sigmaY := by
      simp only [one_mul, neg_mul, mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
        sigmaY_mul_self, mul_one, Complex.ofReal_neg, neg_smul]
      congr 2
      push_cast; ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0
    have hs0 : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε)
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
    have ha1 : Real.sqrt ε * k = k * Real.sqrt ε := mul_comm _ _
    have ha2 : Real.sqrt ε * θ₁ = θ₁ * Real.sqrt ε := mul_comm _ _
    rw [walkGXI1_sub_walkGXI2, ha1, ha2, Matrix.mul_assoc]
    congr 2
    rw [← Matrix.smul_mul]
    congr 1
    simp only [smul_add, smul_smul]
    congr 1
    · congr 1
      have hdiv : ((Real.sin (k * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ) *
          (((Real.cos (θ₁ * Real.sqrt ε) - 1) / Real.sqrt ε : ℝ) : ℂ) =
          ((Real.sin (k * Real.sqrt ε) * (Real.cos (θ₁ * Real.sqrt ε) - 1) : ℝ) : ℂ) / (ε : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
        congr 1; field_simp [hs0, hε0]; rw [hsq]; ring
      calc I / 2 * (I * ((Real.sin (k * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ) *
              (((Real.cos (θ₁ * Real.sqrt ε) - 1) / Real.sqrt ε : ℝ) : ℂ))
          = I / 2 * (I * (((Real.sin (k * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ) *
              (((Real.cos (θ₁ * Real.sqrt ε) - 1) / Real.sqrt ε : ℝ) : ℂ))) := by ring
        _ = I / 2 * (I * (((Real.sin (k * Real.sqrt ε) *
              (Real.cos (θ₁ * Real.sqrt ε) - 1) : ℝ) : ℂ) / (ε : ℂ))) := by rw [hdiv]
        _ = I / (2 * (ε : ℂ)) * (I * (Real.sin (k * Real.sqrt ε) : ℂ) *
              ((Real.cos (θ₁ * Real.sqrt ε) - 1 : ℝ) : ℂ)) := by
            rw [Complex.ofReal_mul]; field_simp [hεc]
    · congr 1
      have hdiv : ((Real.sin (k * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ) *
          ((Real.sin (θ₁ * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ) =
          ((Real.sin (k * Real.sqrt ε) * Real.sin (θ₁ * Real.sqrt ε) : ℝ) : ℂ) / (ε : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
        congr 1; field_simp [hs0, hε0]; rw [hsq]; ring
      calc I / 2 * (I * ((Real.sin (k * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ) *
              ((Real.sin (θ₁ * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ))
          = I / 2 * (I * (((Real.sin (k * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ) *
              ((Real.sin (θ₁ * Real.sqrt ε) / Real.sqrt ε : ℝ) : ℂ))) := by ring
        _ = I / 2 * (I * (((Real.sin (k * Real.sqrt ε) *
              Real.sin (θ₁ * Real.sqrt ε) : ℝ) : ℂ) / (ε : ℂ))) := by rw [hdiv]
        _ = I / (2 * (ε : ℂ)) * (I * (Real.sin (k * Real.sqrt ε) : ℂ) *
              (Real.sin (θ₁ * Real.sqrt ε) : ℂ)) := by
            rw [Complex.ofReal_mul]; field_simp [hεc]
  have htot := hbase.add hextra
  have hlim_eq : hamiltonianYY m α₁ 0 k + -((k * (θ₁ / 2) : ℝ) : ℂ) • sigmaY =
      hamiltonianXI m α₁ θ₁ k := by
    rw [hbase_val, hamiltonianXI]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp only [walkXIScaled, walkXI, walkYYScaled_eq, walkYY_eq, ← walkGXI2_eq_walkGY_zero, sq]
  rw [Matrix.mul_smul, Matrix.mul_smul, ← smul_add]
  congr 1
  rw [mul_sub, mul_sub]
  abel

/-- The continuous-limit evolution of `hamiltonianXI` satisfies the massive `(1+1)`D Dirac equation
`i ∂_t Ψ(t) = H_c^{XI} Ψ(t)` (Section 4, Eq. 380 `eq:master_eq_XZ`). -/
theorem hasDerivAt_continuousEvolutionXI (m α₁ θ₁ k : ℝ) (ψ₀ : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (continuousEvolution (hamiltonianXI m α₁ θ₁ k) τ).mulVec ψ₀)
      ((-I) • ((hamiltonianXI m α₁ θ₁ k).mulVec
        ((continuousEvolution (hamiltonianXI m α₁ θ₁ k) t).mulVec ψ₀))) t :=
  hasDerivAt_continuousEvolution (hamiltonianXI m α₁ θ₁ k) ψ₀ t

end Papers.arxiv_2212_13859
