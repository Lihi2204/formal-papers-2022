module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2212_13969.WarpedPhase
public import TauCeti.Analysis.CStarAlgebra.Action.Gibbs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Applications of Schrödingerisation: Ground States, Gibbs States, and Linear Transport

This module formalizes all three physical applications of Schrödingerisation in Shi Jin, Nana Liu,
and Yue Yu, *"Quantum simulation of partial differential equations via Schrödingerisation"*
(`arXiv:2212.13969`, Sections 3.1, 4, and Appendices C–D):

## Main definitions

* `Papers.arxiv_2212_13969.thermofieldDoubleState`: normalized thermofield double state
  `|Ψ(β)⟩ ∝ exp(-(β/2)(H ⊗ 1)) |maxEntangled⟩` (`main.tex:175`).
* `Papers.arxiv_2212_13969.transportHamiltonian`: discretized Schrödingerised linear transport
  Hamiltonian `H_total = L_{[ξ, k]} ⊗ 1 - 1 ⊗ Σ ⊗ D + 1 ⊗ σ ⊗ D` (`eq:hboltzmann`,
  `main.tex:184, 365`).

## Main results

* `Papers.arxiv_2212_13969.ground_state_norm_sq`,
  `Papers.arxiv_2212_13969.ground_state_fidelity_eq`,
  `Papers.arxiv_2212_13969.ground_state_fidelity_ge`: exact imaginary-time spectral evolution,
  fidelity formula (`eq:fidelitycondition`, `main.tex:301`), norm identity (`eq:psitaunorm`,
  `main.tex:305-307`), and unconditional exponential convergence to `|E_0⟩` with fidelity `≥ 1 - ε`
  for `t ≥ (1 / (2 Δ)) ln((1 - |α_0|²) / (ε |α_0|²))` (Section 3.1, Appendix C).
* `Papers.arxiv_2212_13969.counterexample_ground_state_E0_lt_t`: formalization-notes
  counterexample showing `E_0 < t_final` (`main.tex:313`) still allows exponential norm decay
  `‖u(0)‖ / ‖u(t)‖ ≥ e^{20}` unless `E_0 t_final = O(1)` (or `H` is shifted to `H - E_0 I`).
* `Papers.arxiv_2212_13969.gibbs_state_norm_ratio`,
  `Papers.arxiv_2212_13969.gibbs_state_partialTrace_eq`: exact thermofield-double norm
  `‖u(β/2)‖ = √(Z / D)` (`‖u(0)‖ / ‖u(β/2)‖ = √(D / Z)`), `Cslib.Quantum.IsDensityMatrix`,
  exact partial trace `Cslib.Quantum.partialTraceRight (pureState |Ψ(β)⟩) = Z⁻¹ • exp(-β H)`,
  and agreement with `Matrix.gibbsState` from `TauCeti` (Section 3.1, `main.tex:175`).
* `Papers.arxiv_2212_13969.transportHamiltonian_isHermitian`,
  `Papers.arxiv_2212_13969.matrixSparsity_transportHamiltonian_le`,
  `Papers.arxiv_2212_13969.maxNorm_transportHamiltonian_le`,
  `Papers.arxiv_2212_13969.transport_warped_norm_eq`,
  `Papers.arxiv_2212_13969.wigner_observable_moment_eq_inner`: Hermiticity, sparsity, max-norm,
  unitary double-QFT norm preservation, and semiclassical Wigner moment fidelity identities
  (Section 4, Appendix D, `main.tex:177-189, 317-401`).
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Complex Cslib.Quantum
open scoped Kronecker Real InnerProductSpace ComplexOrder

/-! ### Spectral exponential action on eigenvectors of a Hermitian matrix -/

/-- Helper: `Matrix.toEuclideanCLM` commutes with `NormedSpace.exp`. -/
private theorem toEuclideanCLM_exp_app {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) := by
  let f := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.toAlgEquiv.toRingHom
  have hcont : Continuous f :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  have hmap : f (NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)) =
      NormedSpace.exp (f (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)) := by
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    have hsum := NormedSpace.expSeries_summable' (𝕂 := ℂ)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)
    refine (hsum.hasSum.map f hcont).tsum_eq.symm.trans ?_
    dsimp only [Function.comp_def]
    simp_rw [map_inv_natCast_smul f ℂ ℂ, map_pow]
  have h1 : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
      (NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)) = NormedSpace.exp A := by
    simpa [f] using hmap
  simpa using congrArg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) h1.symm

/-- Helper: the exponential power series on `Matrix ι ι ℂ` sums to `NormedSpace.exp A`. -/
private theorem matrix_expSeries_hasSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (A ^ n)) (NormedSpace.exp A) := by
  let f := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.toAlgEquiv.toRingHom
  have hcont : Continuous f :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  have hsum := (NormedSpace.expSeries_summable' (𝕂 := ℂ)
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)).hasSum
  have hmap := hsum.map f hcont
  have hterm : (fun n : ℕ ↦ f (((n.factorial : ℂ)⁻¹) •
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ^ n))) =
      fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (A ^ n) := by
    ext n i j
    rw [map_inv_natCast_smul f ℂ ℂ, map_pow]
    change (((n.factorial : ℂ)⁻¹) •
      ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)) ^ n) i j = _
    simp
  have hlim : f (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) •
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ^ n)) = NormedSpace.exp A := by
    have hexp : NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) =
        ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ^ n) :=
      congrFun (NormedSpace.exp_eq_tsum ℂ) _
    rw [← hexp, ← toEuclideanCLM_exp_app]
    change (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A)) = _
    simp
  simpa only [Function.comp_def, hterm, hlim] using hmap

/-- `exp(c • H)` acts on each orthonormal eigenvector `hH.eigenvectorBasis j` of a Hermitian matrix
`H` by multiplying by `Complex.exp (c * hH.eigenvalues j)`. -/
theorem toEuclideanCLM_exp_smul_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℂ) (j : ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp (c • H)) (hH.eigenvectorBasis j) =
      Complex.exp (c * (hH.eigenvalues j : ℂ)) • hH.eigenvectorBasis j := by
  have heig1 : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (c • H) (hH.eigenvectorBasis j) =
      (c * (hH.eigenvalues j : ℂ)) • hH.eigenvectorBasis j := by
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply]
    have hlin : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (hH.eigenvectorBasis j) =
        H.toEuclideanLin (hH.eigenvectorBasis j) := rfl
    rw [hlin, hH.toEuclideanLin_eigenvectorBasis, smul_smul]; rfl
  have hpow : ∀ n : ℕ,
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (c • H) ^ n) (hH.eigenvectorBasis j) =
        ((c * (hH.eigenvalues j : ℂ)) ^ n) • hH.eigenvectorBasis j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (c • H)
          ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (c • H) ^ n) (hH.eigenvectorBasis j)) = _
      rw [ih, map_smul, heig1, smul_smul, ← pow_succ]
  rw [toEuclideanCLM_exp_app, NormedSpace.exp_eq_tsum ℂ]
  have hsum := (NormedSpace.expSeries_summable' (𝕂 := ℂ)
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (c • H))).hasSum
  have heval_cont : Continuous (fun T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι ↦
      T (hH.eigenvectorBasis j)) :=
    (ContinuousLinearMap.apply ℂ _ (hH.eigenvectorBasis j)).continuous
  have htsum_eq : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) •
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (c • H) ^ n)) (hH.eigenvectorBasis j) =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) •
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (c • H) ^ n)) (hH.eigenvectorBasis j) :=
    (hsum.map (ContinuousLinearMap.apply ℂ _ (hH.eigenvectorBasis j)) heval_cont).tsum_eq.symm
  rw [htsum_eq]
  have hterm : ∀ n : ℕ,
      (((n.factorial : ℂ)⁻¹) • (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (c • H) ^ n))
        (hH.eigenvectorBasis j) =
      (((n.factorial : ℂ)⁻¹ * (c * (hH.eigenvalues j : ℂ)) ^ n)) • hH.eigenvectorBasis j := by
    intro n
    rw [FunLike.coe_smul, Pi.smul_apply, hpow n, smul_smul]
  simp_rw [hterm]
  have hscalar : HasSum
      (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * (c * (hH.eigenvalues j : ℂ)) ^ n)
      (Complex.exp (c * (hH.eigenvalues j : ℂ))) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    simpa [smul_eq_mul] using
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) (c * (hH.eigenvalues j : ℂ))).hasSum
  have hsmul_cont : Continuous (fun z : ℂ ↦ z • hH.eigenvectorBasis j) :=
    continuous_id.smul continuous_const
  simpa [Function.comp_def] using
    (hscalar.map
      (LinearMap.smulRight (LinearMap.id (R := ℂ) (M := ℂ))
        (hH.eigenvectorBasis j)).toAddMonoidHom
      hsmul_cont).tsum_eq

/-! ### Ground state preparation (Section 3.1, Appendix C, `main.tex:172-174, 280-315`) -/

/-- Exact spectral decomposition of imaginary-time evolution `u(t) = exp(-t H) u₀` in the
orthonormal eigenbasis of `H` (`main.tex:295`). -/
theorem ground_state_spectral_repr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (u₀ : EuclideanSpace ℂ ι) (j : ι) :
    hH.eigenvectorBasis.repr
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-t : ℂ) • H)) u₀) j =
      (Real.exp (-hH.eigenvalues j * t) : ℂ) * hH.eigenvectorBasis.repr u₀ j := by
  have hu : u₀ = ∑ k : ι, hH.eigenvectorBasis.repr u₀ k • hH.eigenvectorBasis k :=
    (hH.eigenvectorBasis.sum_repr u₀).symm
  conv_lhs => rw [hu]
  rw [map_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [map_smul, toEuclideanCLM_exp_smul_eigenvectorBasis, map_smul,
    OrthonormalBasis.repr_self, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · have h1 : (EuclideanSpace.single j (1 : ℂ)).ofLp j = 1 := by
      simp [EuclideanSpace.single]
    rw [h1, mul_one]
    have hexp : Complex.exp ((-t : ℂ) * (hH.eigenvalues j : ℂ)) =
        (Real.exp (-hH.eigenvalues j * t) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      congr 2; ring
    rw [hexp]; ring
  · intro k _ hk
    have h0 : (EuclideanSpace.single k (1 : ℂ)).ofLp j = 0 := by
      simp [EuclideanSpace.single, Ne.symm hk]
    rw [h0, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Exact squared Euclidean norm of `u(t) = exp(-t H) u₀` (`eq:psitaunorm`, `main.tex:305-307`). -/
theorem ground_state_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (u₀ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-t : ℂ) • H)) u₀‖ ^ 2 =
      ∑ j : ι, ‖hH.eigenvectorBasis.repr u₀ j‖ ^ 2 * Real.exp (-2 * hH.eigenvalues j * t) := by
  set ut := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-t : ℂ) • H)) u₀
  have hnorm : ‖ut‖ = ‖hH.eigenvectorBasis.repr ut‖ :=
    (hH.eigenvectorBasis.repr.norm_map ut).symm
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖hH.eigenvectorBasis.repr ut j‖ ^ 2 = _
  rw [ground_state_spectral_repr hH t u₀ j, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have h2 : (2 : ℕ) * (-hH.eigenvalues j * t) = -2 * hH.eigenvalues j * t := by push_cast; ring
  rw [h2, mul_comm]

/-- Exact ground-state fidelity identity (`eq:fidelitycondition`, `main.tex:301`):
`|⟨u(t)/‖u(t)‖ | E_0⟩|² = |α_0|² e^{-2 E_0 t} / ‖u(t)‖²`. -/
theorem ground_state_fidelity_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (u₀ : EuclideanSpace ℂ ι) (i₀ : ι) :
    let ut := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-t : ℂ) • H)) u₀
    ‖inner ℂ (((‖ut‖⁻¹ : ℝ) : ℂ) • ut) (hH.eigenvectorBasis i₀)‖ ^ 2 =
      ‖hH.eigenvectorBasis.repr u₀ i₀‖ ^ 2 * Real.exp (-2 * hH.eigenvalues i₀ * t) /
        ‖ut‖ ^ 2 := by
  intro ut
  rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg ut)), mul_pow, inv_pow, ← div_eq_inv_mul]
  congr 1
  rw [← inner_conj_symm, RCLike.norm_conj]
  have hrepr : inner ℂ (hH.eigenvectorBasis i₀) ut = hH.eigenvectorBasis.repr ut i₀ := by
    rw [OrthonormalBasis.repr_apply_apply]
  rw [hrepr, ground_state_spectral_repr hH t u₀ i₀, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have h2 : (2 : ℕ) * (-hH.eigenvalues i₀ * t) = -2 * hH.eigenvalues i₀ * t := by push_cast; ring
  rw [h2, mul_comm]

/-- **Ground state convergence and norm-ratio bound (Section 3.1, `main.tex:172-174`; Appendix C,
`main.tex:299-313`)**: For a normalized initial state `‖u₀‖ = 1` with nonzero ground-state overlap
`α₀ = ⟨E_{i₀} | u₀⟩ ≠ 0` and spectral gap `Δ > 0` (`E_j ≥ E₀ + Δ` for all `j ≠ i₀`), evolving for
any `t ≥ 0` with `t ≥ (1 / (2 Δ)) ln((1 - |α₀|²) / (ε |α₀|²))` (in particular
`t ≥ (1 / (2 Δ)) ln(1 / (ε |α₀|²))`) yields:
1. `‖u(t)‖ ≥ |α₀| exp(-E₀ t) > 0`, so `‖u₀‖ / ‖u(t)‖ ≤ exp(E₀ t) / |α₀|`;
2. Ground-state fidelity `|⟨u(t)/‖u(t)‖ | E_{i₀}⟩|² ≥ 1 - ε`. -/
theorem ground_state_fidelity_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {i₀ : ι} {Δ t ε : ℝ}
    {u₀ : EuclideanSpace ℂ ι} (hu₀ : ‖u₀‖ = 1)
    (hα₀ : hH.eigenvectorBasis.repr u₀ i₀ ≠ 0)
    (hgap : ∀ j : ι, j ≠ i₀ → hH.eigenvalues i₀ + Δ ≤ hH.eigenvalues j)
    (hε : 0 < ε) (ht0 : 0 ≤ t)
    (ht : (1 - ‖hH.eigenvectorBasis.repr u₀ i₀‖ ^ 2) * Real.exp (-2 * Δ * t) ≤
      ε * ‖hH.eigenvectorBasis.repr u₀ i₀‖ ^ 2) :
    let ut := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-t : ℂ) • H)) u₀
    let E₀ := hH.eigenvalues i₀
    let α₀ := ‖hH.eigenvectorBasis.repr u₀ i₀‖
    α₀ * Real.exp (-E₀ * t) ≤ ‖ut‖ ∧
    0 < ‖ut‖ ∧
    ‖u₀‖ / ‖ut‖ ≤ Real.exp (E₀ * t) / α₀ ∧
    1 - ε ≤ ‖inner ℂ (((‖ut‖⁻¹ : ℝ) : ℂ) • ut) (hH.eigenvectorBasis i₀)‖ ^ 2 := by
  intro ut E₀ α₀
  have hα₀_pos : 0 < α₀ := norm_pos_iff.mpr hα₀
  have hsum_α : ∑ j : ι, ‖hH.eigenvectorBasis.repr u₀ j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hH.eigenvectorBasis.repr.norm_map, hu₀, one_pow]
  have hsplit_ut : ‖ut‖ ^ 2 =
      α₀ ^ 2 * Real.exp (-2 * E₀ * t) +
        ∑ j ∈ Finset.univ.erase i₀,
          ‖hH.eigenvectorBasis.repr u₀ j‖ ^ 2 * Real.exp (-2 * hH.eigenvalues j * t) := by
    rw [ground_state_norm_sq hH t u₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have htail_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀,
      ‖hH.eigenvectorBasis.repr u₀ j‖ ^ 2 * Real.exp (-2 * hH.eigenvalues j * t) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hlb_sq : (α₀ * Real.exp (-E₀ * t)) ^ 2 ≤ ‖ut‖ ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * (-E₀ * t) = -2 * E₀ * t := by push_cast; ring
    rw [h2]
    linarith
  have hlb : α₀ * Real.exp (-E₀ * t) ≤ ‖ut‖ := by
    nlinarith [norm_nonneg ut, mul_nonneg hα₀_pos.le (Real.exp_pos (-E₀ * t)).le]
  have hut_pos : 0 < ‖ut‖ := lt_of_lt_of_le (mul_pos hα₀_pos (Real.exp_pos _)) hlb
  have hratio : ‖u₀‖ / ‖ut‖ ≤ Real.exp (E₀ * t) / α₀ := by
    rw [hu₀, div_le_div_iff₀ hut_pos hα₀_pos, one_mul]
    have h1 := mul_le_mul_of_nonneg_right hlb (Real.exp_pos (E₀ * t)).le
    have hcancel : α₀ * Real.exp (-E₀ * t) * Real.exp (E₀ * t) = α₀ := by
      rw [mul_assoc, ← Real.exp_add]
      have : -E₀ * t + E₀ * t = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    linarith
  have htail_ub : ∑ j ∈ Finset.univ.erase i₀,
        ‖hH.eigenvectorBasis.repr u₀ j‖ ^ 2 * Real.exp (-2 * hH.eigenvalues j * t) ≤
      (1 - α₀ ^ 2) * Real.exp (-2 * (E₀ + Δ) * t) := by
    have hsum_rest : ∑ j ∈ Finset.univ.erase i₀, ‖hH.eigenvectorBasis.repr u₀ j‖ ^ 2 =
        1 - α₀ ^ 2 := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun j : ι ↦ ‖hH.eigenvectorBasis.repr u₀ j‖ ^ 2) (Finset.mem_univ i₀)
      linarith
    calc
      ∑ j ∈ Finset.univ.erase i₀,
          ‖hH.eigenvectorBasis.repr u₀ j‖ ^ 2 * Real.exp (-2 * hH.eigenvalues j * t)
          ≤ ∑ j ∈ Finset.univ.erase i₀,
              ‖hH.eigenvectorBasis.repr u₀ j‖ ^ 2 * Real.exp (-2 * (E₀ + Δ) * t) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
            have hge := hgap j hne
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i₀, ‖hH.eigenvectorBasis.repr u₀ j‖ ^ 2) *
            Real.exp (-2 * (E₀ + Δ) * t) := (Finset.sum_mul _ _ _).symm
      _ = (1 - α₀ ^ 2) * Real.exp (-2 * (E₀ + Δ) * t) := by rw [hsum_rest]
  have hub_sq : ‖ut‖ ^ 2 ≤ (1 + ε) * (α₀ ^ 2 * Real.exp (-2 * E₀ * t)) := by
    have hexp_split : Real.exp (-2 * (E₀ + Δ) * t) =
        Real.exp (-2 * E₀ * t) * Real.exp (-2 * Δ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split] at htail_ub
    have hmul : (1 - α₀ ^ 2) * (Real.exp (-2 * E₀ * t) * Real.exp (-2 * Δ * t)) ≤
        ε * α₀ ^ 2 * Real.exp (-2 * E₀ * t) := by
      have h1 := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-2 * E₀ * t)).le
      linarith
    linarith
  have hfid : 1 - ε ≤ ‖inner ℂ (((‖ut‖⁻¹ : ℝ) : ℂ) • ut) (hH.eigenvectorBasis i₀)‖ ^ 2 := by
    rw [ground_state_fidelity_eq hH t u₀ i₀]
    rw [le_div_iff₀ (pow_pos hut_pos 2)]
    have hprod : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
    have hnum_nn : 0 ≤ α₀ ^ 2 * Real.exp (-2 * E₀ * t) := by positivity
    by_cases h1ε : 0 ≤ 1 - ε
    · calc
        (1 - ε) * ‖ut‖ ^ 2
            ≤ (1 - ε) * ((1 + ε) * (α₀ ^ 2 * Real.exp (-2 * E₀ * t))) :=
              mul_le_mul_of_nonneg_left hub_sq h1ε
        _ = ((1 - ε) * (1 + ε)) * (α₀ ^ 2 * Real.exp (-2 * E₀ * t)) := by ring
        _ ≤ 1 * (α₀ ^ 2 * Real.exp (-2 * E₀ * t)) := mul_le_mul_of_nonneg_right hprod hnum_nn
        _ = α₀ ^ 2 * Real.exp (-2 * E₀ * t) := one_mul _
    · push Not at h1ε
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg h1ε.le (sq_nonneg _)) hnum_nn
  exact ⟨hlb, hut_pos, hratio, hfid⟩

/-- Sufficient logarithmic time threshold for `ground_state_fidelity_ge`:
`t ≥ (1 / (2 Δ)) ln(1 / (ε |α₀|²))` implies `(1 - |α₀|²) e^{-2 Δ t} ≤ ε |α₀|²`. -/
theorem ground_state_time_threshold {Δ t ε α₀ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hα₀ : 0 < α₀) (hα1 : α₀ ≤ 1)
    (ht : (1 / (2 * Δ)) * Real.log (1 / (ε * α₀ ^ 2)) ≤ t) :
    (1 - α₀ ^ 2) * Real.exp (-2 * Δ * t) ≤ ε * α₀ ^ 2 := by
  have h2Δt : Real.log (1 / (ε * α₀ ^ 2)) ≤ 2 * Δ * t := by
    have hmul := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * Δ)
    have hcancel : (2 * Δ) * ((1 / (2 * Δ)) * Real.log (1 / (ε * α₀ ^ 2))) =
        Real.log (1 / (ε * α₀ ^ 2)) := by field_simp [hΔ.ne']
    linarith
  have hexp_le : Real.exp (-2 * Δ * t) ≤ ε * α₀ ^ 2 := by
    calc
      Real.exp (-2 * Δ * t) ≤ Real.exp (-Real.log (1 / (ε * α₀ ^ 2))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (1 / (ε * α₀ ^ 2))))⁻¹ := Real.exp_neg _
      _ = (1 / (ε * α₀ ^ 2))⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = ε * α₀ ^ 2 := by field_simp [hε.ne', hα₀.ne']
  have h1m : 1 - α₀ ^ 2 ≤ 1 := by nlinarith
  have h1m_nn : 0 ≤ 1 - α₀ ^ 2 := by nlinarith
  calc
    (1 - α₀ ^ 2) * Real.exp (-2 * Δ * t) ≤ 1 * Real.exp (-2 * Δ * t) :=
      mul_le_mul_of_nonneg_right h1m (Real.exp_pos _).le
    _ = Real.exp (-2 * Δ * t) := one_mul _
    _ ≤ ε * α₀ ^ 2 := hexp_le

/-- **Counterexample 2 (`main.tex:313`, Appendix C)**: The printed condition `E₀ ≪ t_final`
(interpreted as `E₀ < t_final`) does NOT prevent exponential blowup of the amplitude-amplification
factor `‖u(0)‖ / ‖u(t)‖`: for `H = diag(2, 3)` (`E₀ = 2, Δ = 1`), normalized `u₀ = (1/√2, 1/√2)`
(`|α₀| = 1/√2`), and `t = 10` (`E₀ = 2 < 10 = t`), we have `‖u(0)‖ / ‖u(t)‖ ≥ e^{20}`.
Controlling `‖u(0)‖ / ‖u(t)‖ = O(1 / |α₀|)` requires `E₀ * t_final = O(1)` (or shifting
`H ↦ H - E₀ I`). -/
theorem counterexample_ground_state_E0_lt_t :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), (3 : ℂ)]
    let u₀ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]
    let t : ℝ := 10
    let ut := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (NormedSpace.exp ((-t : ℂ) • H)) u₀
    H.IsHermitian ∧ H.PosSemidef ∧ ‖u₀‖ = 1 ∧ (2 : ℝ) < t ∧ Real.exp 20 ≤ ‖u₀‖ / ‖ut‖ := by
  intro H u₀ t ut
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, conjTranspose_apply]
  have hH_psd : H.PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [u₀, Complex.norm_real]
      norm_num
    nlinarith [norm_nonneg u₀]
  have hexpH : NormedSpace.exp ((-t : ℂ) • H) =
      Matrix.diagonal ![Complex.exp (-20 : ℂ), Complex.exp (-30 : ℂ)] := by
    have hsmul : (-t : ℂ) • H = Matrix.diagonal ![(-20 : ℂ), (-30 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, t] <;> norm_num
    rw [hsmul, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_eq_exp_ℂ]
  have hut_sq : ‖ut‖ ^ 2 ≤ Real.exp (-40) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc0 : ut.ofLp 0 = Complex.exp (-20 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      dsimp only [ut]
      rw [hexpH, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
      simp [u₀]
    have hc1 : ut.ofLp 1 = Complex.exp (-30 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      dsimp only [ut]
      rw [hexpH, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
      simp [u₀]
    rw [hc0, hc1, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [neg_re, re_ofNat]
    have h1 : Real.exp (-20 : ℝ) ^ 2 = Real.exp (-40) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (-30 : ℝ) ^ 2 ≤ Real.exp (-40) := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num)
    rw [h1]
    linarith
  have hut_pos : 0 < ‖ut‖ := by
    by_contra h0
    have hzero : ut = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg ut))
    have hc0 : ut.ofLp 0 = Complex.exp (-20 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      dsimp only [ut]
      rw [hexpH, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
      simp [u₀]
    rw [hzero] at hc0
    have hne : Complex.exp (-20 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _)
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))))
    exact hne hc0.symm
  have hut_le : ‖ut‖ ≤ Real.exp (-20) := by
    have hsq : Real.exp (-20) ^ 2 = Real.exp (-40) := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [norm_nonneg ut, Real.exp_pos (-20)]
  refine ⟨hH, hH_psd, hu₀_norm, by norm_num [t], ?_⟩
  rw [hu₀_norm, le_div_iff₀ hut_pos]
  calc
    Real.exp 20 * ‖ut‖ ≤ Real.exp 20 * Real.exp (-20) :=
      mul_le_mul_of_nonneg_left hut_le (Real.exp_pos 20).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-! ### Gibbs state preparation (Section 3.1, `main.tex:175`; Appendix C, `main.tex:315`) -/

/-- Matrix exponential of `A ⊗ₖ 1` equals `exp(A) ⊗ₖ 1`. -/
theorem exp_kronecker_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix κ κ ℂ)) = NormedSpace.exp A ⊗ₖ (1 : Matrix κ κ ℂ) := by
  let f : Matrix ι ι ℂ →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ :=
    { toFun := fun M ↦ M ⊗ₖ (1 : Matrix κ κ ℂ)
      map_add' := fun M N ↦ Matrix.add_kronecker M N 1
      map_smul' := fun c M ↦ by simp [Matrix.smul_kronecker] }
  have hcont : Continuous f := f.continuous_of_finiteDimensional
  have hpow : ∀ n : ℕ, (A ⊗ₖ (1 : Matrix κ κ ℂ)) ^ n = (A ^ n) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, mul_one, ← pow_succ]
  have hsumA := matrix_expSeries_hasSum A
  have hsumAK := matrix_expSeries_hasSum (A ⊗ₖ (1 : Matrix κ κ ℂ))
  have hmap := hsumA.map f.toAddMonoidHom hcont
  have hterm : (fun n : ℕ ↦ f.toAddMonoidHom (((n.factorial : ℂ)⁻¹) • (A ^ n))) =
      fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • ((A ⊗ₖ (1 : Matrix κ κ ℂ)) ^ n) := by
    ext n p q
    rw [hpow n]
    change ((((n.factorial : ℂ)⁻¹) • (A ^ n)) ⊗ₖ (1 : Matrix κ κ ℂ)) p q =
      (((n.factorial : ℂ)⁻¹) • ((A ^ n) ⊗ₖ (1 : Matrix κ κ ℂ))) p q
    rw [Matrix.smul_kronecker]
  have hmap' : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • ((A ⊗ₖ (1 : Matrix κ κ ℂ)) ^ n))
      (NormedSpace.exp A ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    have hlim : f.toAddMonoidHom (NormedSpace.exp A) = NormedSpace.exp A ⊗ₖ (1 : Matrix κ κ ℂ) :=
      rfl
    simpa only [Function.comp_def, hterm, hlim] using hmap
  exact hsumAK.unique hmap'

/-- Exponential of a real multiple of a Hermitian matrix is Hermitian. -/
theorem exp_real_smul_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ) :
    (NormedSpace.exp ((c : ℂ) • H)).IsHermitian := by
  have hstar : (NormedSpace.exp ((c : ℂ) • H))ᴴ = NormedSpace.exp (((c : ℂ) • H)ᴴ) := by
    have hsum := matrix_expSeries_hasSum ((c : ℂ) • H)
    have hsumH := matrix_expSeries_hasSum (((c : ℂ) • H)ᴴ)
    have hstar_cont : Continuous (Matrix.conjTransposeAddEquiv ι ι ℂ).toAddMonoidHom :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
    have hmap := hsum.map (Matrix.conjTransposeAddEquiv ι ι ℂ).toAddMonoidHom hstar_cont
    have hterm : (fun n : ℕ ↦ (Matrix.conjTransposeAddEquiv ι ι ℂ).toAddMonoidHom
          (((n.factorial : ℂ)⁻¹) • (((c : ℂ) • H) ^ n))) =
        fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • ((((c : ℂ) • H)ᴴ) ^ n) := by
      ext n i j
      change ((((n.factorial : ℂ)⁻¹) • (((c : ℂ) • H) ^ n))ᴴ) i j = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, star_inv₀, star_natCast]
    have hmap' : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • ((((c : ℂ) • H)ᴴ) ^ n))
        (NormedSpace.exp ((c : ℂ) • H))ᴴ := by
      have hlim : (Matrix.conjTransposeAddEquiv ι ι ℂ).toAddMonoidHom
          (NormedSpace.exp ((c : ℂ) • H)) = (NormedSpace.exp ((c : ℂ) • H))ᴴ := rfl
      simpa only [Function.comp_def, hterm, hlim] using hmap
    exact hmap'.unique hsumH
  rw [Matrix.IsHermitian, hstar]
  congr 1
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]

/-- Trace of `exp(-β H)` equals `∑ j, exp(-β E_j)` and is strictly positive real. -/
theorem trace_exp_neg_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (-(β • H))).trace =
      ∑ j : ι, (Real.exp (-(β * hH.eigenvalues j)) : ℂ) := by
  have hsmul : -(β • H) = ((-β : ℝ) : ℂ) • H := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  have htr : ∀ M : Matrix ι ι ℂ, M.trace =
      ∑ j : ι, inner ℂ (hH.eigenvectorBasis j)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (hH.eigenvectorBasis j)) := by
    intro M
    have hinner : ∀ j : ι,
        inner ℂ (hH.eigenvectorBasis j)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M (hH.eigenvectorBasis j)) =
        ∑ i : ι, ∑ k : ι, M i k *
          (star ((hH.eigenvectorBasis j).ofLp i) * (hH.eigenvectorBasis j).ofLp k) := by
      intro j
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, RCLike.inner_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def]; ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    have hdiag : ∀ k : ι,
        ∑ j : ι, M i k *
          (star ((hH.eigenvectorBasis j).ofLp i) * (hH.eigenvectorBasis j).ofLp k) =
        M i k * (if k = i then (1 : ℂ) else 0) := by
      intro k
      rw [← Finset.mul_sum]
      congr 1
      have hparseval := hH.eigenvectorBasis.sum_inner_mul_inner
        (EuclideanSpace.single k (1 : ℂ)) (EuclideanSpace.single i (1 : ℂ))
      have hlhs : ∑ j : ι,
            inner ℂ (EuclideanSpace.single k (1 : ℂ)) (hH.eigenvectorBasis j) *
            inner ℂ (hH.eigenvectorBasis j) (EuclideanSpace.single i (1 : ℂ)) =
          ∑ j : ι, star ((hH.eigenvectorBasis j).ofLp i) * (hH.eigenvectorBasis j).ofLp k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
        simp [mul_comm]
      rw [← hlhs, hparseval, EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single, eq_comm]
    simp_rw [hdiag]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diag_apply]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [htr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hunit : inner ℂ (hH.eigenvectorBasis j) (hH.eigenvectorBasis j) = 1 := by
    have h := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j j
    simp only [↓reduceIte] at h
    exact h
  rw [toEuclideanCLM_exp_smul_eigenvectorBasis hH ((-β : ℝ) : ℂ) j, inner_smul_right,
    hunit, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 2; ring

/-- Unnormalized thermofield-double evolution `u(β/2) = exp(-(β/2)(H ⊗ 1)) |maxEntangled⟩`
(`main.tex:175`). -/
noncomputable def thermofieldDoubleUnnorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (β : ℝ) : EuclideanSpace ℂ (ι × ι) :=
  Matrix.toEuclideanCLM (n := ι × ι) (𝕜 := ℂ)
    (NormedSpace.exp (((-(β / 2) : ℝ) : ℂ) • (H ⊗ₖ (1 : Matrix ι ι ℂ))))
    (Cslib.Quantum.maxEntangled ι)

/-- Normalized thermofield-double state `|Ψ(β)⟩ = u(β/2) / ‖u(β/2)‖` (`main.tex:175`). -/
noncomputable def thermofieldDoubleState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (β : ℝ) : EuclideanSpace ℂ (ι × ι) :=
  (((‖thermofieldDoubleUnnorm H β‖⁻¹ : ℝ) : ℂ)) • thermofieldDoubleUnnorm H β

theorem thermofieldDoubleUnnorm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (β : ℝ) :
    thermofieldDoubleUnnorm H β =
      Matrix.toEuclideanCLM (n := ι × ι) (𝕜 := ℂ)
        (NormedSpace.exp (((-(β / 2) : ℝ) : ℂ) • (H ⊗ₖ (1 : Matrix ι ι ℂ))))
        (Cslib.Quantum.maxEntangled ι) := by rfl

theorem thermofieldDoubleState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (β : ℝ) :
    thermofieldDoubleState H β =
      (((‖thermofieldDoubleUnnorm H β‖⁻¹ : ℝ) : ℂ)) • thermofieldDoubleUnnorm H β := by rfl

/-- **Exact thermofield-double norm and complexity ratio (`main.tex:175`)**:
For any Hermitian `H` on a nonempty finite state space of dimension `D = |ι|` and inverse
temperature `β : ℝ`, let `Z = Tr(exp(-β H)) > 0`. Starting from the unit-norm maximally entangled
state `u(0) = maxEntangled ι` (`‖u(0)‖ = 1`), evolving under `H ⊗ 1` for time `t = β / 2` gives:
`‖u(β/2)‖² = Z / D`, hence `‖u(0)‖ / ‖u(β/2)‖ = √(D / Z)`. -/
theorem gibbs_state_norm_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    let Z : ℝ := (NormedSpace.exp (-(β • H))).trace.re
    0 < Z ∧
    (NormedSpace.exp (-(β • H))).trace = (Z : ℂ) ∧
    ‖Cslib.Quantum.maxEntangled ι‖ = 1 ∧
    ‖thermofieldDoubleUnnorm H β‖ ^ 2 = Z / (Fintype.card ι : ℝ) ∧
    ‖Cslib.Quantum.maxEntangled ι‖ / ‖thermofieldDoubleUnnorm H β‖ =
      Real.sqrt ((Fintype.card ι : ℝ) / Z) := by
  intro Z
  have hZ_eq : (NormedSpace.exp (-(β • H))).trace =
      ∑ j : ι, (Real.exp (-(β * hH.eigenvalues j)) : ℂ) := trace_exp_neg_smul_eq hH β
  have hZ_re : Z = ∑ j : ι, Real.exp (-(β * hH.eigenvalues j)) := by
    dsimp only [Z]; rw [hZ_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _
  have hZ_pos : 0 < Z := by
    rw [hZ_re]
    exact Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ_cast : (NormedSpace.exp (-(β • H))).trace = (Z : ℂ) := by
    rw [hZ_eq, hZ_re, Complex.ofReal_sum]
  set A : Matrix ι ι ℂ := NormedSpace.exp (((-(β / 2) : ℝ) : ℂ) • H)
  have hA_herm : A.IsHermitian := exp_real_smul_isHermitian hH (-(β / 2))
  have hAA : A * Aᴴ = NormedSpace.exp (-(β • H)) := by
    rw [hA_herm.eq]
    dsimp only [A]
    apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
    rw [map_mul]
    change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (NormedSpace.exp (((-(β / 2) : ℝ) : ℂ) • H)) *
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (NormedSpace.exp (((-(β / 2) : ℝ) : ℂ) • H)) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp (-(β • H)))
    rw [toEuclideanCLM_exp_app, toEuclideanCLM_exp_app,
      ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.refl _)
        (by simp [NormedSpace.expSeries_radius_eq_top])
        (by simp [NormedSpace.expSeries_radius_eq_top]),
      ← map_add, ← add_smul]
    congr 2; ext i j; simp [Complex.real_smul]; ring
  have hcoord : ∀ p : ι × ι,
      (thermofieldDoubleUnnorm H β).ofLp p =
        (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * A p.1 p.2 := by
    intro ⟨i, k⟩
    dsimp only [thermofieldDoubleUnnorm]
    rw [← Matrix.smul_kronecker, exp_kronecker_one, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp [A, Matrix.kroneckerMap_apply, Cslib.Quantum.maxEntangled_apply_self, mul_comm]
      · intro k' _ hk'; simp [Matrix.kroneckerMap_apply, Ne.symm hk']
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      by_cases hkk' : k = k'
      · subst hkk'
        simp [Cslib.Quantum.maxEntangled_apply_of_ne hi']
      · simp [Matrix.kroneckerMap_apply, hkk']
    · intro h; exact absurd (Finset.mem_univ k) h
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_sq : ‖thermofieldDoubleUnnorm H β‖ ^ 2 = Z / (Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hterm : ∀ i k : ι,
        ‖(thermofieldDoubleUnnorm H β).ofLp (i, k)‖ ^ 2 =
          (Fintype.card ι : ℝ)⁻¹ * (A i k * Aᴴ k i).re := by
      intro i k
      rw [hcoord (i, k), norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt hcard_pos.le]
      congr 1
      have hconj : Aᴴ k i = star (A i k) := by rw [Matrix.conjTranspose_apply]
      rw [hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [div_eq_inv_mul]
    congr 1
    have htr : ∑ i : ι, ∑ k : ι, (A i k * Aᴴ k i).re = (A * Aᴴ).trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [htr, hAA]
  have hnorm_pos : 0 < ‖thermofieldDoubleUnnorm H β‖ := by
    have hsq_pos : 0 < ‖thermofieldDoubleUnnorm H β‖ ^ 2 := by
      rw [hnorm_sq]; exact div_pos hZ_pos hcard_pos
    nlinarith [norm_nonneg (thermofieldDoubleUnnorm H β)]
  refine ⟨hZ_pos, hZ_cast, Cslib.Quantum.norm_maxEntangled, hnorm_sq, ?_⟩
  rw [Cslib.Quantum.norm_maxEntangled]
  have hsq : (1 / ‖thermofieldDoubleUnnorm H β‖) ^ 2 = (Fintype.card ι : ℝ) / Z := by
    rw [_root_.one_div_pow, hnorm_sq, one_div_div]
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- **Exact Gibbs density matrix recovery (`main.tex:175`)**:
Tracing out the second register of the normalized thermofield double pure state `|Ψ(β)⟩` produces
a valid density matrix (`Cslib.Quantum.IsDensityMatrix`) equal to `Z⁻¹ • exp(-β H)`, whose
expectation values `Tr(ρ_Gibbs * X)` match `Matrix.gibbsState H hH β X` from `TauCeti` identically
for every observable `X`. -/
theorem gibbs_state_partialTrace_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    let ψ := thermofieldDoubleState H β
    let ρ := Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState ψ)
    let Z : ℂ := (NormedSpace.exp (-(β • H))).trace
    ‖ψ‖ = 1 ∧
    Cslib.Quantum.IsDensityMatrix ρ ∧
    ρ = Z⁻¹ • NormedSpace.exp (-(β • H)) ∧
    ∀ X : Matrix ι ι ℂ, (ρ * X).trace = Matrix.gibbsState H hH β X := by
  intro ψ ρ Z
  obtain ⟨hZ_pos, hZ_cast, _, hnorm_sq, _⟩ := gibbs_state_norm_ratio hH β
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_pos : 0 < ‖thermofieldDoubleUnnorm H β‖ := by
    have hsq_pos : 0 < ‖thermofieldDoubleUnnorm H β‖ ^ 2 := by
      rw [hnorm_sq]; exact div_pos hZ_pos hcard_pos
    nlinarith [norm_nonneg (thermofieldDoubleUnnorm H β)]
  have hψ_norm : ‖ψ‖ = 1 := by
    dsimp only [ψ, thermofieldDoubleState]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hρ_dm : Cslib.Quantum.IsDensityMatrix ρ :=
    (Cslib.Quantum.isDensityMatrix_pureState hψ_norm).partialTraceRight
  set A : Matrix ι ι ℂ := NormedSpace.exp (((-(β / 2) : ℝ) : ℂ) • H)
  have hA_herm : A.IsHermitian := exp_real_smul_isHermitian hH (-(β / 2))
  have hAA : A * Aᴴ = NormedSpace.exp (-(β • H)) := by
    rw [hA_herm.eq]
    dsimp only [A]
    apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
    rw [map_mul]
    change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (NormedSpace.exp (((-(β / 2) : ℝ) : ℂ) • H)) *
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (NormedSpace.exp (((-(β / 2) : ℝ) : ℂ) • H)) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp (-(β • H)))
    rw [toEuclideanCLM_exp_app, toEuclideanCLM_exp_app,
      ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.refl _)
        (by simp [NormedSpace.expSeries_radius_eq_top])
        (by simp [NormedSpace.expSeries_radius_eq_top]),
      ← map_add, ← add_smul]
    congr 2; ext i j; simp [Complex.real_smul]; ring
  have hcoord : ∀ p : ι × ι,
      (thermofieldDoubleUnnorm H β).ofLp p =
        (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * A p.1 p.2 := by
    intro ⟨i, k⟩
    dsimp only [thermofieldDoubleUnnorm]
    rw [← Matrix.smul_kronecker, exp_kronecker_one, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp [A, Matrix.kroneckerMap_apply, Cslib.Quantum.maxEntangled_apply_self, mul_comm]
      · intro k' _ hk'; simp [Matrix.kroneckerMap_apply, Ne.symm hk']
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      by_cases hkk' : k = k'
      · subst hkk'; simp [Cslib.Quantum.maxEntangled_apply_of_ne hi']
      · simp [Matrix.kroneckerMap_apply, hkk']
    · intro h; exact absurd (Finset.mem_univ k) h
  have hρ_eq : ρ = Z⁻¹ • NormedSpace.exp (-(β • H)) := by
    ext i j
    have hscale :
        ((((‖thermofieldDoubleUnnorm H β‖⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ)) *
        star ((((‖thermofieldDoubleUnnorm H β‖⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ)))) = Z⁻¹ := by
      dsimp only [Z]
      rw [← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        hZ_cast, ← Complex.ofReal_inv]
      congr 1
      have hreal : (‖thermofieldDoubleUnnorm H β‖⁻¹ * (Real.sqrt (Fintype.card ι : ℝ))⁻¹) *
          (‖thermofieldDoubleUnnorm H β‖⁻¹ * (Real.sqrt (Fintype.card ι : ℝ))⁻¹) =
          (‖thermofieldDoubleUnnorm H β‖ ^ 2 * (Fintype.card ι : ℝ))⁻¹ := by
        have hsq : Real.sqrt (Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) :=
          Real.sq_sqrt hcard_pos.le
        field_simp [hnorm_pos.ne', (Real.sqrt_pos.mpr hcard_pos).ne']
        rw [hsq]
      rw [hreal, hnorm_sq, div_mul_cancel₀ _ hcard_pos.ne']
    dsimp only [ρ]
    rw [Cslib.Quantum.partialTraceRight_apply]
    simp_rw [Cslib.Quantum.pureState_apply]
    dsimp only [ψ, thermofieldDoubleState]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcoord,
      Matrix.smul_apply, ← hAA, Matrix.mul_apply]
    have hterm : ∀ k : ι,
        (((‖thermofieldDoubleUnnorm H β‖⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * A i k)) *
        star (((‖thermofieldDoubleUnnorm H β‖⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * A j k)) =
        Z⁻¹ * (A i k * Aᴴ k j) := by
      intro k
      have hconj : star (A j k) = Aᴴ k j := rfl
      rw [← hscale]
      simp only [star_mul', hconj]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  refine ⟨hψ_norm, hρ_dm, hρ_eq, ?_⟩
  intro X
  rw [Matrix.IsHermitian.gibbsState_apply, hρ_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    inv_mul_eq_div]

/-! ### Linear transport equation & Wigner density in random media (Section 4, Appendix D) -/

/-- Discretized Schrödingerised linear transport Hamiltonian (`eq:hboltzmann`,
`main.tex:184, 365`):
`H_total = L_{[ξ, k]} ⊗ 1 - (1 ⊗ Σ) ⊗ D + (1 ⊗ σ) ⊗ D`. -/
noncomputable def transportHamiltonian {ι κ ν : Type*} [DecidableEq ι] [DecidableEq κ]
    [DecidableEq ν] (L : Matrix (ι × κ) (ι × κ) ℂ) (Sigma_diag : κ → ℝ)
    (σ : Matrix κ κ ℂ) (D : Matrix ν ν ℂ) : Matrix ((ι × κ) × ν) ((ι × κ) × ν) ℂ :=
  L ⊗ₖ (1 : Matrix ν ν ℂ) -
    ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ))) ⊗ₖ D +
    ((1 : Matrix ι ι ℂ) ⊗ₖ σ) ⊗ₖ D

/-- `transportHamiltonian` is an instance of the general Schrödingerised Hamiltonian
`schrodingerisedHamiltonian H Hbar D` with `H = 1 ⊗ (σ - Σ)` and `H̄ = L` (`main.tex:205, 365`). -/
theorem transportHamiltonian_eq_schrodingerised {ι κ ν : Type*} [DecidableEq ι] [DecidableEq κ]
    [DecidableEq ν] (L : Matrix (ι × κ) (ι × κ) ℂ) (Sigma_diag : κ → ℝ)
    (σ : Matrix κ κ ℂ) (D : Matrix ν ν ℂ) :
    transportHamiltonian L Sigma_diag σ D =
      schrodingerisedHamiltonian
        ((1 : Matrix ι ι ℂ) ⊗ₖ (σ - Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)))) L D := by
  ext ⟨⟨i₁, k₁⟩, j₁⟩ ⟨⟨i₂, k₂⟩, j₂⟩
  simp only [transportHamiltonian, schrodingerisedHamiltonian_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.kroneckerMap_apply]
  ring

/-- Hermiticity of `transportHamiltonian` whenever `L`, `σ`, and `D` are Hermitian
(`main.tex:358, 363`). -/
theorem transportHamiltonian_isHermitian {ι κ ν : Type*} [DecidableEq ι] [DecidableEq κ]
    [DecidableEq ν] {L : Matrix (ι × κ) (ι × κ) ℂ} {Sigma_diag : κ → ℝ}
    {σ : Matrix κ κ ℂ} {D : Matrix ν ν ℂ}
    (hL : L.IsHermitian) (hσ : σ.IsHermitian) (hD : D.IsHermitian) :
    (transportHamiltonian L Sigma_diag σ D).IsHermitian := by
  rw [transportHamiltonian_eq_schrodingerised]
  have hSigma : (Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ))).IsHermitian := by
    ext a b; by_cases h : a = b <;> simp [Matrix.conjTranspose_apply, h, Ne.symm]
  have hH : ((1 : Matrix ι ι ℂ) ⊗ₖ (σ -
    Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)))).IsHermitian := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul',
      Matrix.sub_apply, star_sub]
    have h1 : star ((1 : Matrix ι ι ℂ) i₂ i₁) = (1 : Matrix ι ι ℂ) i₁ i₂ := by
      by_cases h : i₁ = i₂ <;> simp [Matrix.one_apply, h, eq_comm]
    have h2 : star (σ k₂ k₁) = σ k₁ k₂ := congrFun (congrFun hσ.eq k₁) k₂
    have h3 : star (Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)) k₂ k₁) =
        Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)) k₁ k₂ := congrFun (congrFun hSigma.eq k₁) k₂
    rw [h1, h2, h3]
  exact schrodingerisedHamiltonian_isHermitian hH hL hD

/-- Row-sparsity bound for the discretized transport Hamiltonian (`main.tex:184, 391`): since
`L_{[ξ, k]}`, `Σ`, and `D` are diagonal, every row of `H_total` has at most `s(σ) + 1` nonzero
entries, and `matrixSparsity H_total ≤ matrixSparsity (1 ⊗ₖ σ) + 1`. -/
theorem matrixSparsity_transportHamiltonian_le {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (l : ι × κ → ℂ) (Sigma_diag : κ → ℝ) (σ : Matrix κ κ ℂ) (d : ν → ℂ) :
    let H_tot := transportHamiltonian (Matrix.diagonal l) Sigma_diag σ (Matrix.diagonal d)
    matrixSparsity H_tot ≤ matrixSparsity ((1 : Matrix ι ι ℂ) ⊗ₖ σ) + 1 ∧
    ∀ p : (ι × κ) × ν,
      (Finset.univ.filter fun q : (ι × κ) × ν ↦ H_tot p q ≠ 0).card ≤
        (Finset.univ.filter fun k' : κ ↦ σ p.1.2 k' ≠ 0).card + 1 := by
  classical
  intro H_tot
  have hsplit : H_tot =
      ((1 : Matrix ι ι ℂ) ⊗ₖ σ) ⊗ₖ Matrix.diagonal d +
        Matrix.diagonal (fun p : (ι × κ) × ν ↦ l p.1 - (Sigma_diag p.1.2 : ℂ) * d p.2) := by
    ext ⟨⟨i₁, k₁⟩, j₁⟩ ⟨⟨i₂, k₂⟩, j₂⟩
    simp only [H_tot, transportHamiltonian, Matrix.add_apply, Matrix.sub_apply,
      Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : k₁ = k₂ <;> by_cases h3 : j₁ = j₂ <;>
      simp [h1, h2, h3]
    ring
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    exact le_trans (matrixSparsity_add_le _ _)
      (Nat.add_le_add (matrixSparsity_kronecker_diagonal_le _ d) (matrixSparsity_diagonal_le _))
  · intro ⟨⟨i, k⟩, j⟩
    have hsub : (Finset.univ.filter fun q : (ι × κ) × ν ↦ H_tot ((i, k), j) q ≠ 0) ⊆
        insert ((i, k), j)
          ((Finset.univ.filter fun k' : κ ↦ σ k k' ≠ 0).image fun k' ↦ ((i, k'), j)) := by
      intro ⟨⟨i', k'⟩, j'⟩ hmem
      have hne : H_tot ((i, k), j) ((i', k'), j') ≠ 0 := (Finset.mem_filter.mp hmem).2
      rw [hsplit] at hne
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
        Matrix.one_apply] at hne
      by_cases heq : ((i', k'), j') = ((i, k), j)
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ?_))
        have hdiag0 : (if ((i, k), j) = ((i', k'), j') then
            l (i, k) - (Sigma_diag k : ℂ) * d j else 0) = 0 := by
          simp [Ne.symm heq]
        rw [hdiag0, add_zero] at hne
        have hi : i = i' := by by_contra h; simp [h] at hne
        have hj : j = j' := by by_contra h; simp [h] at hne
        subst hi; subst hj
        have hσne : σ k k' ≠ 0 := by intro h0; simp [h0] at hne
        exact ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσne⟩, rfl⟩
    calc
      (Finset.univ.filter fun q : (ι × κ) × ν ↦ H_tot ((i, k), j) q ≠ 0).card
          ≤ (insert ((i, k), j)
              ((Finset.univ.filter fun k' : κ ↦ σ k k' ≠ 0).image fun k' ↦ ((i, k'), j))).card :=
            Finset.card_le_card hsub
      _ ≤ ((Finset.univ.filter fun k' : κ ↦ σ k k' ≠ 0).image fun k' ↦ ((i, k'), j)).card + 1 :=
            Finset.card_insert_le _ _
      _ ≤ (Finset.univ.filter fun k' : κ ↦ σ k k' ≠ 0).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1

/-- Max-norm bound on `transportHamiltonian` (`main.tex:184, 391`):
`‖H_total‖_max ≤ ‖L‖_max + (‖Σ‖_max + ‖σ‖_max) * ‖D‖_max`. -/
theorem maxNorm_transportHamiltonian_le {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (L : Matrix (ι × κ) (ι × κ) ℂ) (Sigma_diag : κ → ℝ) (σ : Matrix κ κ ℂ) (D : Matrix ν ν ℂ) :
    maxNorm (transportHamiltonian L Sigma_diag σ D) ≤
      maxNorm L + (maxNorm (Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ))) +
        maxNorm σ) * maxNorm D := by
  have hnn : 0 ≤ maxNorm L +
      (maxNorm (Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ))) + maxNorm σ) * maxNorm D := by
    have := maxNorm_nonneg L
    have := maxNorm_nonneg (Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)))
    have := maxNorm_nonneg σ
    have := maxNorm_nonneg D
    positivity
  rw [maxNorm_le_iff hnn]
  intro ⟨⟨i₁, k₁⟩, j₁⟩ ⟨⟨i₂, k₂⟩, j₂⟩
  simp only [transportHamiltonian, Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
  have h1 : ‖L (i₁, k₁) (i₂, k₂) * (1 : Matrix ν ν ℂ) j₁ j₂‖ ≤ maxNorm L := by
    rw [norm_mul, Matrix.one_apply]
    split_ifs
    · simpa using norm_entry_le_maxNorm L (i₁, k₁) (i₂, k₂)
    · simp [maxNorm_nonneg L]
  have h2 : ‖(1 : Matrix ι ι ℂ) i₁ i₂ *
      Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)) k₁ k₂ * D j₁ j₂‖ ≤
      maxNorm (Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ))) * maxNorm D := by
    rw [norm_mul, norm_mul, Matrix.one_apply]
    split_ifs
    · simp only [norm_one, one_mul]
      exact mul_le_mul (norm_entry_le_maxNorm _ k₁ k₂) (norm_entry_le_maxNorm D j₁ j₂)
        (norm_nonneg _) (maxNorm_nonneg _)
    · simp only [norm_zero, zero_mul]
      exact mul_nonneg (maxNorm_nonneg _) (maxNorm_nonneg _)
  have h3 : ‖(1 : Matrix ι ι ℂ) i₁ i₂ * σ k₁ k₂ * D j₁ j₂‖ ≤ maxNorm σ * maxNorm D := by
    rw [norm_mul, norm_mul, Matrix.one_apply]
    split_ifs
    · simp only [norm_one, one_mul]
      exact mul_le_mul (norm_entry_le_maxNorm σ k₁ k₂) (norm_entry_le_maxNorm D j₁ j₂)
        (norm_nonneg _) (maxNorm_nonneg _)
    · simp only [norm_zero, zero_mul]
      exact mul_nonneg (maxNorm_nonneg _) (maxNorm_nonneg _)
  calc
    ‖L (i₁, k₁) (i₂, k₂) * (1 : Matrix ν ν ℂ) j₁ j₂ -
        (1 : Matrix ι ι ℂ) i₁ i₂ * Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)) k₁ k₂ * D j₁ j₂ +
        (1 : Matrix ι ι ℂ) i₁ i₂ * σ k₁ k₂ * D j₁ j₂‖
        ≤ ‖L (i₁, k₁) (i₂, k₂) * (1 : Matrix ν ν ℂ) j₁ j₂ -
            (1 : Matrix ι ι ℂ) i₁ i₂ *
              Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)) k₁ k₂ * D j₁ j₂‖ +
          ‖(1 : Matrix ι ι ℂ) i₁ i₂ * σ k₁ k₂ * D j₁ j₂‖ := norm_add_le _ _
    _ ≤ ‖L (i₁, k₁) (i₂, k₂) * (1 : Matrix ν ν ℂ) j₁ j₂‖ +
          ‖(1 : Matrix ι ι ℂ) i₁ i₂ *
            Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ)) k₁ k₂ * D j₁ j₂‖ +
          ‖(1 : Matrix ι ι ℂ) i₁ i₂ * σ k₁ k₂ * D j₁ j₂‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ maxNorm L + maxNorm (Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ))) * maxNorm D +
          maxNorm σ * maxNorm D := by linarith
    _ = maxNorm L + (maxNorm (Matrix.diagonal (fun k ↦ (Sigma_diag k : ℂ))) + maxNorm σ) *
          maxNorm D := by ring

/-- **Double-QFT unitary norm preservation for the Schrödingerised transport equation**
(`main.tex:370-372`): `‖V(t)‖ = ‖Ṽ(t)‖ = ‖Ṽ(0)‖ = ‖V(0)‖` under `(QFT_x⁻¹ ⊗ 1 ⊗ QFT_p⁻¹)` and
unitary time evolution `exp(-i t H_total)`. -/
theorem transport_warped_norm_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Nx Np : ℕ) [NeZero Nx] [NeZero Np]
    {H_total : Matrix ((ZMod Nx × κ) × ZMod Np) ((ZMod Nx × κ) × ZMod Np) ℂ}
    (hH : H_total.IsHermitian) (t : ℝ)
    (v₀ : EuclideanSpace ℂ ((ZMod Nx × κ) × ZMod Np)) :
    let F : Matrix ((ZMod Nx × κ) × ZMod Np) ((ZMod Nx × κ) × ZMod Np) ℂ :=
      ((Cslib.Quantum.qft Nx : Matrix (ZMod Nx) (ZMod Nx) ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) ⊗ₖ
        (Cslib.Quantum.qft Np : Matrix (ZMod Np) (ZMod Np) ℂ)
    let U : Matrix ((ZMod Nx × κ) × ZMod Np) ((ZMod Nx × κ) × ZMod Np) ℂ :=
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_total)
    ‖Matrix.toEuclideanCLM (n := (ZMod Nx × κ) × ZMod Np) (𝕜 := ℂ) (Fᴴ * U * F) v₀‖ = ‖v₀‖ := by
  intro F U
  have hF : F ∈ Matrix.unitaryGroup ((ZMod Nx × κ) × ZMod Np) ℂ :=
    Matrix.kronecker_mem_unitary
      (Matrix.kronecker_mem_unitary (Cslib.Quantum.qft Nx).2 (one_mem _))
      (Cslib.Quantum.qft Np).2
  have hFH : Fᴴ ∈ Matrix.unitaryGroup ((ZMod Nx × κ) × ZMod Np) ℂ := Unitary.star_mem hF
  have hU : U ∈ Matrix.unitaryGroup ((ZMod Nx × κ) × ZMod Np) ℂ :=
    exp_neg_I_smul_mem_unitaryGroup hH t
  have hprod : Fᴴ * U * F ∈ Matrix.unitaryGroup ((ZMod Nx × κ) × ZMod Np) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hFH hU) hF
  exact norm_toEuclideanCLM_of_mem_unitaryGroup hprod v₀

/-- **Semiclassical Wigner observable moment identity (`main.tex:188`)**:
For discrete real Wigner density amplitudes `W` and real observable weights `g` on phase-space grid
points `ι × κ`, the discrete moment `∑ x, g x * W x` equals `‖g‖ * ‖W‖ * Re ⟨|g⟩, |W⟩⟩` (so its
magnitude squared is `‖g‖² * ‖W‖² * |⟨|g⟩, |W⟩⟩|²`, recoverable from the quantum fidelity
`|⟨|g⟩, |W⟩⟩|²` via a swap test). -/
theorem wigner_observable_moment_eq_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W g : EuclideanSpace ℂ (ι × κ))
    (hW_real : ∀ p, (W.ofLp p).im = 0) (hg_real : ∀ p, (g.ofLp p).im = 0)
    (hW : W ≠ 0) (hg : g ≠ 0) :
    let Wket : EuclideanSpace ℂ (ι × κ) := (((‖W‖⁻¹ : ℝ) : ℂ)) • W
    let gket : EuclideanSpace ℂ (ι × κ) := (((‖g‖⁻¹ : ℝ) : ℂ)) • g
    ‖Wket‖ = 1 ∧ ‖gket‖ = 1 ∧
    (∑ p : ι × κ, (g.ofLp p).re * (W.ofLp p).re) =
      ‖g‖ * ‖W‖ * (inner ℂ gket Wket).re ∧
    (∑ p : ι × κ, (g.ofLp p).re * (W.ofLp p).re) ^ 2 =
      ‖g‖ ^ 2 * ‖W‖ ^ 2 * ‖inner ℂ gket Wket‖ ^ 2 := by
  intro Wket gket
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hWket : ‖Wket‖ = 1 := by
    dsimp only [Wket]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le),
      inv_mul_cancel₀ hW_pos.ne']
  have hgket : ‖gket‖ = 1 := by
    dsimp only [gket]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le),
      inv_mul_cancel₀ hg_pos.ne']
  have hinner_raw : inner ℂ g W = ((∑ p : ι × κ, (g.ofLp p).re * (W.ofLp p).re : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hg_eq : g.ofLp p = ((g.ofLp p).re : ℂ) := Complex.ext rfl (by simp [hg_real p])
    have hW_eq : W.ofLp p = ((W.ofLp p).re : ℂ) := Complex.ext rfl (by simp [hW_real p])
    conv_lhs => rw [hg_eq, hW_eq]
    rw [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  have hinner_ket : inner ℂ gket Wket =
      ((‖g‖⁻¹ * ‖W‖⁻¹ * ∑ p : ι × κ, (g.ofLp p).re * (W.ofLp p).re : ℝ) : ℂ) := by
    dsimp only [gket, Wket]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hinner_raw]
    push_cast; ring
  refine ⟨hWket, hgket, ?_, ?_⟩
  · rw [hinner_ket, Complex.ofReal_re]
    field_simp [hg_pos.ne', hW_pos.ne']
  · rw [hinner_ket, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp [hg_pos.ne', hW_pos.ne']

end Papers.arxiv_2212_13969

