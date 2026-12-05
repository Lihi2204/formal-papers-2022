module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea L. Miller, Peter J. Smith, Pawel A.
   Dmochowski, "Optimal Phase Design for RIS Channel Estimation", arXiv:2210.09605 (v1),
   https://arxiv.org/abs/2210.09605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2210_09605.PartitionedGramInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Error Variance Analysis for RIS-Assisted Uplink Channel Estimation

This module formalizes the Stage 1 channel estimation error variance analysis from Chelsea L.
Miller, Peter J. Smith, and Pawel A. Dmochowski, *Optimal Phase Design for RIS Channel Estimation*
(`arXiv:2210.09605v1`), building on the partitioned Gram inverse in `PartitionedGramInverse`
to establish the positive-definite Schur-complement bridge from invertibility of
$\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ and the unknown RIS-BS scattering error
decomposition. All declarations and proofs hold under standard Lean axioms.

## Main declarations

* `phaseSchurMatrix`, `posSemidef_phaseSchurMatrix`,
  `posDef_phaseSchurMatrix_of_isUnit_estObsGram`, `tau1_pos_of_isUnit_estObsGram`,
  `nat_lt_of_isUnit_estObsGram`, `posDef_phaseCorrMatrix_of_isUnit_estObsGram`,
  `posDef_inv_phaseCorrMatrix_of_isUnit_estObsGram`, `quadFormVec_nonneg_of_posSemidef`,
  `schurScalar_pos_of_isUnit_estObsGram`, `inv_estObsGram_eq_smul_noiseInvMatrix`, and
  `matrixExpect_noiseError_eq_smul_noiseInvMatrix`: row-centered Gram factorization of
  $\boldsymbol{\Omega} - \tau_1^{-1} \boldsymbol{\omega} \boldsymbol{\omega}^\dagger$, proof of
  $\boldsymbol{\Omega} \succ 0$, $\tau_1 \ge N + 1$, and $\alpha > 0$ from `IsUnit (Vhatᴴ * Vhat)`,
  and exact BS noise covariance identity $\mathbb{E}[\boldsymbol{\epsilon}_2
  \boldsymbol{\epsilon}_2^\dagger] = \rho^{-1} \mathbf{X}$.
* `scatterBlockAtilde`, `scatterBlockBtilde`, `scatterBlockCtilde`, `scatterBlockDtilde`,
  `conjTranspose_estObsMatrix_mul_errObsMatrix`, `scatterErrorY11`, `scatterErrorY22`,
  `scatterLambdaVec`, `scatterErrorY11_eq_phase_independent`,
  `scatterErrorY11_invariant_of_isUnit_estObsGram`, `scatterErrorY22_eq_closed_form`,
  `scatterErrorY22_eq_zero_of_phaseSumVec_eq_zero`, and
  `scatteringError_lmmse_eq_stacked_Y11_Y22`: cross-Gram blocks of $\rho^{-1}
  \hat{\mathbf{V}}^\dagger \tilde{\mathbf{V}}$, training-phase invariance of $\mathbf{Y}_{11}$,
  closed form of $\mathbf{Y}_{22}$, and exact LMMSE bridge $\boldsymbol{\epsilon}_1 =
  [\mathbf{Y}_{11}^{\mathrm{T}}, \mathbf{Y}_{22}^{\mathrm{T}}]^{\mathrm{T}}$.

## Source correspondence

* Section III-A, Section IV-A, Eqs. (16)–(22) (–
  ), Section V, and Appendix A: `phaseSchurMatrix`,
  `tau1_pos_of_isUnit_estObsGram`, `nat_lt_of_isUnit_estObsGram`,
  `schurScalar_pos_of_isUnit_estObsGram`, `inv_estObsGram_eq_smul_noiseInvMatrix`,
  `matrixExpect_noiseError_eq_smul_noiseInvMatrix` (using `PartitionedGramInverse`).
* Section IV-B, Eqs. (23)–(31) (–):
  `scatterBlockAtilde`, `scatterBlockBtilde`, `scatterBlockCtilde`, `scatterBlockDtilde`,
  `scatterErrorY11`, `scatterErrorY22`, `scatterLambdaVec`,
  `scatterErrorY11_invariant_of_isUnit_estObsGram`, `scatterErrorY22_eq_closed_form`,
  `scatteringError_lmmse_eq_stacked_Y11_Y22`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2210_09605

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

private theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private theorem slot_gram_apply {M N tau1 : ℕ} (H1 H2 : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (t : Fin tau1) (n1 n2 : Fin N) :
    ((trainingPhaseDiag Phi t).conjTranspose * H1.conjTranspose * H2 *
        trainingPhaseDiag Phi t) n1 n2 =
      ∑ m : Fin M,
        star ((H1 * trainingPhaseDiag Phi t) m n1) * (H2 * trainingPhaseDiag Phi t) m n2 := by
  have hassoc :
      (trainingPhaseDiag Phi t).conjTranspose * H1.conjTranspose * H2 * trainingPhaseDiag Phi t =
        (H1 * trainingPhaseDiag Phi t).conjTranspose * (H2 * trainingPhaseDiag Phi t) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]; rfl

/-! ### Row-Centered Phase Schur Matrix and Positive-Definite Gram Bridge -/

/-- Row-centered training phase Schur matrix $\boldsymbol{\Omega} - \tau_1^{-1}
\boldsymbol{\omega} \boldsymbol{\omega}^\dagger \in \mathbb{C}^{N \times N}$ governing the
RIS-block Schur complement of the Stage 1 LoS Gram matrix. -/
noncomputable def phaseSchurMatrix {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  phaseCorrMatrix Phi - (tau1 : ℂ)⁻¹ • Matrix.vecMulVec (phaseSumVec Phi) (star (phaseSumVec Phi))

theorem phaseSchurMatrix_def {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    phaseSchurMatrix Phi = phaseCorrMatrix Phi -
      (tau1 : ℂ)⁻¹ • Matrix.vecMulVec (phaseSumVec Phi) (star (phaseSumVec Phi)) := by rfl
@[simp] theorem phaseSchurMatrix_apply {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (i k : Fin N) :
    phaseSchurMatrix Phi i k =
      phaseCorrMatrix Phi i k -
        (tau1 : ℂ)⁻¹ * (phaseSumVec Phi i * star (phaseSumVec Phi k)) := by
  simp [phaseSchurMatrix_def, Matrix.vecMulVec_apply]

private theorem phaseSchurMatrix_eq_centered_gram {N tau1 : ℕ} (htau1 : tau1 ≠ 0)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    let B : Matrix (Fin tau1) (Fin N) ℂ :=
      Matrix.of fun t k ↦ Phi k t - (tau1 : ℂ)⁻¹ * star (phaseSumVec Phi k)
    phaseSchurMatrix Phi = B.conjTranspose * B := by
  intro B
  have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
  ext i k
  rw [phaseSchurMatrix_apply, Matrix.mul_apply, phaseCorrMatrix_apply]
  have hsum_i : (∑ t : Fin tau1, star (Phi i t)) = phaseSumVec Phi i :=
    (phaseSumVec_apply Phi i).symm
  have hsum_k : (∑ t : Fin tau1, Phi k t) = star (phaseSumVec Phi k) := by
    rw [phaseSumVec_apply, star_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (star_star (Phi k t)).symm
  have hterm : ∀ t : Fin tau1, B.conjTranspose i t * B t k =
      star (Phi i t) * Phi k t - star (Phi i t) * ((tau1 : ℂ)⁻¹ * star (phaseSumVec Phi k)) -
        ((tau1 : ℂ)⁻¹ * phaseSumVec Phi i) * Phi k t +
        (tau1 : ℂ)⁻¹ * (tau1 : ℂ)⁻¹ * (phaseSumVec Phi i * star (phaseSumVec Phi k)) := fun t ↦ by
    simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul', star_inv₀,
      star_natCast, star_star]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hsum_i, hsum_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp; ring

/-- For $\tau_1 \ne 0$, $\boldsymbol{\Omega} - \tau_1^{-1} \boldsymbol{\omega}
\boldsymbol{\omega}^\dagger$ factors as $\mathbf{B}^\dagger \mathbf{B}$ with
$B_{t,k} = \Phi_{k,t} - \tau_1^{-1} \omega_k^*$, and is therefore positive semidefinite. -/
theorem posSemidef_phaseSchurMatrix {N tau1 : ℕ} (htau1 : tau1 ≠ 0)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) : (phaseSchurMatrix Phi).PosSemidef := by
  rw [phaseSchurMatrix_eq_centered_gram htau1 Phi]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem isUnit_of_smul_isUnit {I : Type*} [Fintype I] [DecidableEq I] {c : ℂ}
    (hc : c ≠ 0) {X : Matrix I I ℂ} (h : IsUnit (c • X)) : IsUnit X := by
  have hInv : IsUnit (c⁻¹ • (1 : Matrix I I ℂ)) :=
    ⟨⟨c⁻¹ • 1, c • 1,
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc,
           one_smul],
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc,
           one_smul]⟩, rfl⟩
  have hX : X = (c⁻¹ • (1 : Matrix I I ℂ)) * (c • X) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hX]; exact hInv.mul h

/-- Whenever $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ is invertible, the row-centered matrix
$\boldsymbol{\Omega} - \tau_1^{-1} \boldsymbol{\omega} \boldsymbol{\omega}^\dagger$ is strictly
positive definite. -/
theorem posDef_phaseSchurMatrix_of_isUnit_estObsGram {M N tau1 : ℕ} (hM : M ≠ 0)
    (htau1 : tau1 ≠ 0) {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    (phaseSchurMatrix Phi).PosDef := by
  have hrhoC : (rho : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hrho
  have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
  have hprodC : (M : ℂ) * ↑betaBarBR ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hM) (by exact_mod_cast ne_of_gt hbeta)
  rw [conjTranspose_mul_estObsMatrix (le_of_lt hrho)] at hUnit
  have hBlocks := isUnit_of_smul_isUnit hrhoC hUnit
  let iD : Invertible (gramBlockD M tau1) :=
    ⟨(tau1 : ℂ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ),
      by rw [gramBlockD_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
           inv_mul_cancel₀ htau1C, one_smul],
      by rw [gramBlockD_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
           mul_inv_cancel₀ htau1C, one_smul]⟩
  have hSchurA : IsUnit (gramBlockA (losChannelBR betaBarBR aB aR) Phi -
      (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
        ((tau1 : ℂ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ)) *
        gramBlockC (losChannelBR betaBarBR aB aR) Phi) :=
    (@Matrix.isUnit_fromBlocks_iff_of_invertible₂₂ _ _ _ _ _ _ _ _
      (gramBlockA (losChannelBR betaBarBR aB aR) Phi)
      (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose
      (gramBlockC (losChannelBR betaBarBR aB aR) Phi) (gramBlockD M tau1) iD).mp hBlocks
  rw [schurComplementA_losChannelBR (le_of_lt hbeta) haB, ← phaseSchurMatrix_def] at hSchurA
  have hConj := isUnit_of_smul_isUnit hprodC hSchurA
  have hUnitR : IsUnit (risSteeringDiag aR) :=
    ⟨⟨risSteeringDiag aR, (risSteeringDiag aR).conjTranspose,
      risSteeringDiag_mul_conjTranspose haR, conjTranspose_mul_risSteeringDiag haR⟩, rfl⟩
  have hUnitRConj : IsUnit (risSteeringDiag aR).conjTranspose :=
    ⟨⟨(risSteeringDiag aR).conjTranspose, risSteeringDiag aR,
      conjTranspose_mul_risSteeringDiag haR, risSteeringDiag_mul_conjTranspose haR⟩, rfl⟩
  have hUnwrap : phaseSchurMatrix Phi = (risSteeringDiag aR).conjTranspose *
      (risSteeringDiag aR * phaseSchurMatrix Phi * (risSteeringDiag aR).conjTranspose) *
      risSteeringDiag aR := by
    calc phaseSchurMatrix Phi
      _ = ((risSteeringDiag aR).conjTranspose * risSteeringDiag aR) * phaseSchurMatrix Phi *
            ((risSteeringDiag aR).conjTranspose * risSteeringDiag aR) := by
          rw [conjTranspose_mul_risSteeringDiag haR, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [posSemidef_phaseSchurMatrix htau1 Phi |>.posDef_iff_isUnit, hUnwrap]
  exact (hUnitRConj.mul hConj).mul hUnitR

/-- Whenever $M \ne 0$ and the Stage 1 observation Gram matrix
$\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ is invertible, at least one training slot is required
($\tau_1 > 0$). -/
theorem tau1_pos_of_isUnit_estObsGram {M N tau1 : ℕ} (hM : M ≠ 0) {rho : ℝ}
    {Hbar : Matrix (Fin M) (Fin N) ℂ} {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho Hbar Phi).conjTranspose * estObsMatrix rho Hbar Phi)) :
    0 < tau1 := by
  by_contra h
  have htau0 : tau1 = 0 := Nat.eq_zero_of_not_pos h
  subst htau0
  have hzero :
      (estObsMatrix rho Hbar Phi).conjTranspose * estObsMatrix rho Hbar Phi = 0 := by
    ext i j
    simp [Matrix.mul_apply]
  rcases hUnit with ⟨u, hu⟩
  have h1 : (1 : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ) = 0 := by
    calc
      (1 : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ) = (u : Matrix _ _ ℂ) * ↑u⁻¹ := u.mul_inv.symm
      _ = 0 * ↑u⁻¹ := by rw [hu, hzero]
      _ = 0 := Matrix.zero_mul _
  have h10 := congrArg (fun A ↦ A (Sum.inr ⟨0, Nat.pos_of_ne_zero hM⟩)
    (Sum.inr ⟨0, Nat.pos_of_ne_zero hM⟩)) h1
  simp at h10

/-- Rank necessity (Sections III-A, IV-A, and V): invertibility of the Stage 1 LoS Gram matrix
$\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ requires at least $N + 1$ training slots
($\tau_1 > N$). -/
theorem nat_lt_of_isUnit_estObsGram {M N tau1 : ℕ} (hM : M ≠ 0) {rho betaBarBR : ℝ}
    (hrho : 0 < rho) (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    N < tau1 := by
  have htau1_pos : 0 < tau1 := tau1_pos_of_isUnit_estObsGram hM hUnit
  have htau1 : tau1 ≠ 0 := Nat.ne_of_gt htau1_pos
  have hPD : (phaseSchurMatrix Phi).PosDef :=
    posDef_phaseSchurMatrix_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit
  let B : Matrix (Fin tau1) (Fin N) ℂ :=
    Matrix.of fun t k ↦ Phi k t - (tau1 : ℂ)⁻¹ * star (phaseSumVec Phi k)
  have hgram : phaseSchurMatrix Phi = B.conjTranspose * B :=
    phaseSchurMatrix_eq_centered_gram htau1 Phi
  let sumMap : (Fin tau1 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ ∑ t : Fin tau1, v t
      map_add' := fun u v ↦ Finset.sum_add_distrib
      map_smul' := fun c v ↦ by simp [Finset.mul_sum] }
  have hker : ∀ x : Fin N → ℂ, (Matrix.toLin' B) x ∈ LinearMap.ker sumMap := by
    intro x
    rw [LinearMap.mem_ker]
    change ∑ t : Fin tau1, (B.mulVec x) t = 0
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_mul]
    have hcol : ∑ t : Fin tau1, B t k = 0 := by
      simp only [B, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_k : (∑ t : Fin tau1, Phi k t) = star (phaseSumVec Phi k) := by
        rw [phaseSumVec_apply, star_sum]
        exact Finset.sum_congr rfl fun t _ ↦ (star_star (Phi k t)).symm
      rw [hsum_k, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr htau1), one_mul, sub_self]
    rw [hcol, zero_mul]
  let f : (Fin N → ℂ) →ₗ[ℂ] LinearMap.ker sumMap :=
    (Matrix.toLin' B).codRestrict (LinearMap.ker sumMap) hker
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hBx : B.mulVec x = 0 := by
      have hval := congrArg Subtype.val hx
      simpa [f] using hval
    by_contra hx0
    have hpos := hPD.dotProduct_mulVec_pos hx0
    have h0 : star x ⬝ᵥ (phaseSchurMatrix Phi).mulVec x = 0 := by
      rw [hgram, ← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero, dotProduct_zero]
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  have hsurj : Function.Surjective sumMap := by
    intro c
    refine ⟨Pi.single ⟨0, htau1_pos⟩ c, ?_⟩
    change ∑ t : Fin tau1, Pi.single (⟨0, htau1_pos⟩ : Fin tau1) c t = c
    simp
  have hrange : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn
  have hle : Module.finrank ℂ (Fin N → ℂ) ≤ Module.finrank ℂ (LinearMap.ker sumMap) :=
    LinearMap.finrank_le_finrank_of_injective hfinj
  rw [Module.finrank_pi, Fintype.card_fin] at hle
  omega

/-- Whenever $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ is invertible, the training phase
correlation matrix $\boldsymbol{\Omega}$ is strictly positive definite. -/
theorem posDef_phaseCorrMatrix_of_isUnit_estObsGram {M N tau1 : ℕ} (hM : M ≠ 0)
    (htau1 : tau1 ≠ 0) {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    (phaseCorrMatrix Phi).PosDef := by
  have hSchurPD := posDef_phaseSchurMatrix_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit
  have htau1_nonneg : (0 : ℂ) ≤ (tau1 : ℂ)⁻¹ := by
    have hcast : ((tau1 : ℂ))⁻¹ = (((tau1 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.zero_le_real]; positivity
  have hSplit : phaseCorrMatrix Phi = phaseSchurMatrix Phi +
      (tau1 : ℂ)⁻¹ • Matrix.vecMulVec (phaseSumVec Phi) (star (phaseSumVec Phi)) := by
    rw [phaseSchurMatrix_def, sub_add_cancel]
  rw [hSplit]
  exact hSchurPD.add_posSemidef
    ((Matrix.posSemidef_vecMulVec_self_star (phaseSumVec Phi)).smul htau1_nonneg)

theorem isUnit_phaseCorrMatrix_of_isUnit_estObsGram {M N tau1 : ℕ} (hM : M ≠ 0)
    (htau1 : tau1 ≠ 0) {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    IsUnit (phaseCorrMatrix Phi) :=
  (posDef_phaseCorrMatrix_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit).isUnit

theorem posDef_inv_phaseCorrMatrix_of_isUnit_estObsGram {M N tau1 : ℕ} (hM : M ≠ 0)
    (htau1 : tau1 ≠ 0) {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    (phaseCorrMatrix Phi)⁻¹.PosDef :=
  (posDef_phaseCorrMatrix_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit).inv

/-- For any $\mathbf{P} \succeq 0$ and vector $\mathbf{v}$, $\mathbf{v}^\dagger \mathbf{P}
\mathbf{v}$ is real and nonnegative. -/
theorem quadFormVec_nonneg_of_posSemidef {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.PosSemidef) (v : Fin N → ℂ) :
    0 ≤ (quadFormVec P v).re ∧ (quadFormVec P v).im = 0 := by
  rw [quadFormVec_eq_dotProduct_mulVec]
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg v)
  exact ⟨hre, him.symm⟩

private theorem quadFormVec_pos_of_posDef {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.PosDef) {v : Fin N → ℂ} (hv : v ≠ 0) :
    0 < (quadFormVec P v).re ∧ (quadFormVec P v).im = 0 := by
  rw [quadFormVec_eq_dotProduct_mulVec]
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp (hP.dotProduct_mulVec_pos hv)
  exact ⟨hre, him.symm⟩

theorem quadFormVec_inv_phaseCorrMatrix_nonneg {N tau1 : ℕ} (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    0 ≤ (quadFormVec (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)).re ∧
      (quadFormVec (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)).im = 0 :=
  quadFormVec_nonneg_of_posSemidef (posSemidef_phaseCorrMatrix Phi).inv (phaseSumVec Phi)

theorem quadFormVec_sq_inv_phaseCorrMatrix_nonneg {N tau1 : ℕ}
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    0 ≤ (quadFormVec ((phaseCorrMatrix Phi)⁻¹ * (phaseCorrMatrix Phi)⁻¹) (phaseSumVec Phi)).re ∧
      (quadFormVec ((phaseCorrMatrix Phi)⁻¹ * (phaseCorrMatrix Phi)⁻¹) (phaseSumVec Phi)).im =
        0 := by
  have hpow := ((posSemidef_phaseCorrMatrix Phi).inv).pow 2
  rw [sq] at hpow
  exact quadFormVec_nonneg_of_posSemidef hpow (phaseSumVec Phi)

/-- Whenever $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ is invertible, the Schur scalar
$\alpha = \tau_1 - \boldsymbol{\omega}^\dagger \boldsymbol{\Omega}^{-1} \boldsymbol{\omega}$ is
real and strictly positive. -/
theorem schurScalar_pos_of_isUnit_estObsGram {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ}
    (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    0 < (schurScalar tau1 (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹).re ∧
      (schurScalar tau1 (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹).im = 0 := by
  let Omega := phaseCorrMatrix Phi; let omega := phaseSumVec Phi
  let alpha := schurScalar tau1 omega Omega⁻¹
  have hSchurPD := posDef_phaseSchurMatrix_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit
  have hOmegaInvPD : Omega⁻¹.PosDef :=
    posDef_inv_phaseCorrMatrix_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit
  have hqNonneg : 0 ≤ (quadFormVec Omega⁻¹ omega).re ∧ (quadFormVec Omega⁻¹ omega).im = 0 :=
    quadFormVec_nonneg_of_posSemidef hOmegaInvPD.posSemidef omega
  have hAlphaIm : alpha.im = 0 := by
    dsimp [alpha]; rw [schurScalar_def, Complex.sub_im, Complex.natCast_im, hqNonneg.2, sub_zero]
  refine ⟨?_, hAlphaIm⟩
  by_cases homega : omega = 0
  · have htau1Pos : 0 < (tau1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero htau1)
    simpa [omega, homega, schurScalar_zero_omega] using htau1Pos
  · let v : Fin N → ℂ := Omega⁻¹.mulVec omega
    have hv_ne : v ≠ 0 := fun hv0 ↦
      homega (hOmegaInvPD.mulVec_injective (by simpa [v] using hv0))
    have hOmegaMul : Omega * Omega⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
        (isUnit_phaseCorrMatrix_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit))
    have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
    have hOuterMul : (Matrix.vecMulVec omega (star omega)).mulVec v =
        quadFormVec Omega⁻¹ omega • omega := by
      ext i; dsimp only [v]
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Pi.smul_apply, smul_eq_mul, quadFormVec_eq_dotProduct_mulVec]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hSchurMul : (phaseSchurMatrix Phi).mulVec v = ((tau1 : ℂ)⁻¹ * alpha) • omega := by
      rw [phaseSchurMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, hOuterMul,
        Matrix.mulVec_mulVec, hOmegaMul, Matrix.one_mulVec, smul_smul]
      ext i; dsimp only [alpha, Omega, omega]; rw [schurScalar_def]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp
    have hDotEq : star v ⬝ᵥ omega = quadFormVec Omega⁻¹ omega := by
      have hstarDot : star (star v ⬝ᵥ omega) = quadFormVec Omega⁻¹ omega := by
        rw [quadFormVec_eq_dotProduct_mulVec, dotProduct, dotProduct, star_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [v, mul_comm]
      rw [← star_star (star v ⬝ᵥ omega), hstarDot,
        star_quadFormVec_of_conjTranspose_eq hOmegaInvPD.isHermitian omega]
    have hLHS_pos : 0 < (star v ⬝ᵥ (phaseSchurMatrix Phi).mulVec v).re :=
      (Complex.pos_iff.mp (hSchurPD.dotProduct_mulVec_pos hv_ne)).1
    have hId : star v ⬝ᵥ (phaseSchurMatrix Phi).mulVec v =
        (tau1 : ℂ)⁻¹ * alpha * quadFormVec Omega⁻¹ omega := by
      rw [hSchurMul, dotProduct_smul, smul_eq_mul, hDotEq]
    have htau1Inv : ((tau1 : ℂ)⁻¹).re = (tau1 : ℝ)⁻¹ ∧ ((tau1 : ℂ)⁻¹).im = 0 := by
      have hcast : ((tau1 : ℂ))⁻¹ = (((tau1 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
    have hReProd : (star v ⬝ᵥ (phaseSchurMatrix Phi).mulVec v).re =
        ((tau1 : ℝ)⁻¹ * (quadFormVec Omega⁻¹ omega).re) * alpha.re := by
      rw [hId]
      simp only [Complex.mul_re, Complex.mul_im, htau1Inv.1, htau1Inv.2, hAlphaIm, hqNonneg.2]
      ring
    rw [hReProd] at hLHS_pos
    set c := (tau1 : ℝ)⁻¹ * (quadFormVec Omega⁻¹ omega).re
    have hc_pos : 0 < c :=
      mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero htau1)))
        (quadFormVec_pos_of_posDef hOmegaInvPD homega).1
    nlinarith

theorem schurScalar_ne_zero_of_isUnit_estObsGram {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ}
    (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    schurScalar tau1 (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹ ≠ 0 := by
  have hpos := (schurScalar_pos_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit).1
  intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Whenever $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ is invertible, its matrix inverse equals
$\rho^{-1} \mathbf{X}$ with $\boldsymbol{\Omega}^{-1} = (\mathrm{phaseCorrMatrix}\,
\boldsymbol{\Phi})^{-1}$. -/
theorem inv_estObsGram_eq_smul_noiseInvMatrix {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ}
    (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
        estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)⁻¹ =
      (rho : ℂ)⁻¹ • noiseInvMatrix tau1 betaBarBR aB aR (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹) := by
  have hrhoC : (rho : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hrho
  have hInvPD := posDef_inv_phaseCorrMatrix_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit
  apply Matrix.inv_eq_right_inv
  rw [conjTranspose_mul_estObsMatrix (le_of_lt hrho), Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hrhoC, one_smul]
  exact gramBlocks_mul_noiseInvMatrix hM htau1 hbeta haB haR Phi
    (Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (isUnit_phaseCorrMatrix_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit)))
    hInvPD.isHermitian
    (schurScalar_ne_zero_of_isUnit_estObsGram hM htau1 hrho hbeta haB haR hUnit)

/-- Exact Stage 1 processed-noise covariance identity under $\mathbf{n} \sim
\mathcal{CN}(0, \mathbf{I}_{M\tau_1})$:
$\mathbb{E}[\boldsymbol{\epsilon}_2 \boldsymbol{\epsilon}_2^\dagger] = \rho^{-1} \mathbf{X}$. -/
theorem matrixExpect_noiseError_eq_smul_noiseInvMatrix {M N tau1 : ℕ}
    (hM : M ≠ 0) (htau1 : tau1 ≠ 0) {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    let Vhat := estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi
    Matrix.matrixExpectation (bsNoiseMeasure tau1 M)
        (fun n ↦ Matrix.vecMulVec
          (noiseError (lmmseEstimatorMatrix Vhat (Vhat.conjTranspose * Vhat)⁻¹) n)
          (star (noiseError (lmmseEstimatorMatrix Vhat (Vhat.conjTranspose * Vhat)⁻¹) n))) =
      (rho : ℂ)⁻¹ • noiseInvMatrix tau1 betaBarBR aB aR (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹) := by
  intro Vhat
  rw [matrixExpect_noiseError_lmmse_eq_inv Vhat hUnit,
    inv_estObsGram_eq_smul_noiseInvMatrix hM htau1 hrho hbeta haB haR hUnit]

/-! ### Section IV-B: Unknown-Scattering Cross-Gram Blocks and Error Vector Split -/

/-- Upper-left $N \times N$ cross-Gram block $\tilde{\mathbf{A}} = \sum_{t=1}^{\tau_1}
\boldsymbol{\Psi}_t^\dagger \bar{\mathbf{H}}^{\mathrm{BR}\dagger}
\tilde{\mathbf{H}}^{\mathrm{BR}} \boldsymbol{\Psi}_t$ of $\rho^{-1} \hat{\mathbf{V}}^\dagger
\tilde{\mathbf{V}}$. -/
def scatterBlockAtilde {M N tau1 : ℕ} (HbarBR HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ t : Fin tau1,
    (trainingPhaseDiag Phi t).conjTranspose * HbarBR.conjTranspose * HtildeBR *
      trainingPhaseDiag Phi t

theorem scatterBlockAtilde_def {M N tau1 : ℕ} (HbarBR HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    scatterBlockAtilde HbarBR HtildeBR Phi =
      ∑ t : Fin tau1, (trainingPhaseDiag Phi t).conjTranspose * HbarBR.conjTranspose * HtildeBR *
        trainingPhaseDiag Phi t := by rfl
@[simp] theorem scatterBlockAtilde_apply {M N tau1 : ℕ}
    (HbarBR HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (i k : Fin N) :
    scatterBlockAtilde HbarBR HtildeBR Phi i k =
      ∑ t : Fin tau1, ((trainingPhaseDiag Phi t).conjTranspose * HbarBR.conjTranspose * HtildeBR *
        trainingPhaseDiag Phi t) i k := by
  rw [scatterBlockAtilde_def, Matrix.sum_apply]

/-- Upper-right $N \times M$ cross-Gram block $\tilde{\mathbf{B}} = \mathbf{0}^{N \times M}$ of
$\rho^{-1} \hat{\mathbf{V}}^\dagger \tilde{\mathbf{V}}$. -/
def scatterBlockBtilde (N M : ℕ) : Matrix (Fin N) (Fin M) ℂ := 0

theorem scatterBlockBtilde_def (N M : ℕ) : scatterBlockBtilde N M = 0 := by rfl
@[simp] theorem scatterBlockBtilde_apply (N M : ℕ) (n : Fin N) (m : Fin M) :
    scatterBlockBtilde N M n m = 0 := by rfl

/-- Lower-left $M \times N$ cross-Gram block $\tilde{\mathbf{C}} =
\tilde{\mathbf{H}}^{\mathrm{BR}} \mathrm{diag}(\boldsymbol{\omega}^*)$ of
$\rho^{-1} \hat{\mathbf{V}}^\dagger \tilde{\mathbf{V}}$. -/
def scatterBlockCtilde {M N tau1 : ℕ} (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  HtildeBR * Matrix.diagonal (fun i ↦ star (phaseSumVec Phi i))

theorem scatterBlockCtilde_def {M N tau1 : ℕ} (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    scatterBlockCtilde HtildeBR Phi =
      HtildeBR * Matrix.diagonal (fun i ↦ star (phaseSumVec Phi i)) := by rfl
@[simp] theorem scatterBlockCtilde_apply {M N tau1 : ℕ} (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (m : Fin M) (n : Fin N) :
    scatterBlockCtilde HtildeBR Phi m n = HtildeBR m n * star (phaseSumVec Phi n) := by
  rw [scatterBlockCtilde_def, Matrix.mul_diagonal]

private theorem scatterBlockCtilde_eq_mul_sum {M N tau1 : ℕ} (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    scatterBlockCtilde HtildeBR Phi = HtildeBR * (∑ t : Fin tau1, trainingPhaseDiag Phi t) := by
  rw [scatterBlockCtilde_def, sum_trainingPhaseDiag]

/-- Lower-right $M \times M$ cross-Gram block $\tilde{\mathbf{D}} = \mathbf{0}^{M \times M}$ of
$\rho^{-1} \hat{\mathbf{V}}^\dagger \tilde{\mathbf{V}}$. -/
def scatterBlockDtilde (M : ℕ) : Matrix (Fin M) (Fin M) ℂ := 0

theorem scatterBlockDtilde_def (M : ℕ) : scatterBlockDtilde M = 0 := by rfl
@[simp] theorem scatterBlockDtilde_apply (M : ℕ) (m1 m2 : Fin M) :
    scatterBlockDtilde M m1 m2 = 0 := by rfl

/-- Partitioned $2 \times 2$ block decomposition $\hat{\mathbf{V}}^\dagger \tilde{\mathbf{V}} =
\rho \begin{bmatrix} \tilde{\mathbf{A}} & \tilde{\mathbf{B}} \\ \tilde{\mathbf{C}} &
\tilde{\mathbf{D}} \end{bmatrix}$ for $\rho \ge 0$. -/
theorem conjTranspose_estObsMatrix_mul_errObsMatrix {M N tau1 : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (HbarBR HtildeBR : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    (estObsMatrix rho HbarBR Phi).conjTranspose * errObsMatrix rho HtildeBR Phi =
      (rho : ℂ) • Matrix.fromBlocks (scatterBlockAtilde HbarBR HtildeBR Phi)
        (scatterBlockBtilde N M) (scatterBlockCtilde HtildeBR Phi) (scatterBlockDtilde M) := by
  have hsqrt : (↑(Real.sqrt rho) : ℂ) * ↑(Real.sqrt rho) = (rho : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hrho
  ext i j
  cases i with
  | inl n1 =>
    cases j with
    | inl n2 =>
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, estObsMatrix_apply_inl, errObsMatrix_apply_inl,
        Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, scatterBlockAtilde_apply, smul_eq_mul,
        Finset.mul_sum, star_mul', star_ofReal, slot_gram_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [← hsqrt]; ring
    | inr m2 => simp [Matrix.mul_apply, scatterBlockBtilde_def]
  | inr m1 =>
    cases j with
    | inl n2 =>
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, estObsMatrix_apply_inr, errObsMatrix_apply_inl,
        Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, scatterBlockCtilde_eq_mul_sum,
        Matrix.mul_sum, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, star_mul', star_ofReal]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single m1 (fun _ _ hx ↦ by simp [hx])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [Matrix.one_apply_eq, star_one, ← hsqrt]; ring
    | inr m2 => simp [Matrix.mul_apply, scatterBlockDtilde_def]

/-- RIS-channel component $\mathbf{Y}_{11} = \mathbf{X}_{11} \tilde{\mathbf{A}}
\mathbf{h}^{\mathrm{RU}} + \mathbf{X}_{21}^\dagger \tilde{\mathbf{C}} \mathbf{h}^{\mathrm{RU}}
\in \mathbb{C}^N$ of $\boldsymbol{\epsilon}_1$. -/
def scatterErrorY11 {M N : ℕ} (X11 : Matrix (Fin N) (Fin N) ℂ) (X21 : Matrix (Fin M) (Fin N) ℂ)
    (Atilde : Matrix (Fin N) (Fin N) ℂ) (Ctilde : Matrix (Fin M) (Fin N) ℂ) (hRU : Fin N → ℂ) :
    Fin N → ℂ :=
  (X11 * Atilde).mulVec hRU + (X21.conjTranspose * Ctilde).mulVec hRU

theorem scatterErrorY11_def {M N : ℕ} (X11 : Matrix (Fin N) (Fin N) ℂ)
    (X21 : Matrix (Fin M) (Fin N) ℂ) (Atilde : Matrix (Fin N) (Fin N) ℂ)
    (Ctilde : Matrix (Fin M) (Fin N) ℂ) (hRU : Fin N → ℂ) :
    scatterErrorY11 X11 X21 Atilde Ctilde hRU =
      (X11 * Atilde).mulVec hRU + (X21.conjTranspose * Ctilde).mulVec hRU := by rfl
@[simp] theorem scatterErrorY11_apply {M N : ℕ} (X11 : Matrix (Fin N) (Fin N) ℂ)
    (X21 : Matrix (Fin M) (Fin N) ℂ) (Atilde : Matrix (Fin N) (Fin N) ℂ)
    (Ctilde : Matrix (Fin M) (Fin N) ℂ) (hRU : Fin N → ℂ) (n : Fin N) :
    scatterErrorY11 X11 X21 Atilde Ctilde hRU n =
      (X11 * Atilde).mulVec hRU n + (X21.conjTranspose * Ctilde).mulVec hRU n := by rfl

/-- Direct BS-channel component $\mathbf{Y}_{22} = \mathbf{X}_{21} \tilde{\mathbf{A}}
\mathbf{h}^{\mathrm{RU}} + \mathbf{X}_{22} \tilde{\mathbf{C}} \mathbf{h}^{\mathrm{RU}}
\in \mathbb{C}^M$ of $\boldsymbol{\epsilon}_1$. -/
def scatterErrorY22 {M N : ℕ} (X21 : Matrix (Fin M) (Fin N) ℂ) (X22 : Matrix (Fin M) (Fin M) ℂ)
    (Atilde : Matrix (Fin N) (Fin N) ℂ) (Ctilde : Matrix (Fin M) (Fin N) ℂ) (hRU : Fin N → ℂ) :
    Fin M → ℂ :=
  (X21 * Atilde).mulVec hRU + (X22 * Ctilde).mulVec hRU

theorem scatterErrorY22_def {M N : ℕ} (X21 : Matrix (Fin M) (Fin N) ℂ)
    (X22 : Matrix (Fin M) (Fin M) ℂ) (Atilde : Matrix (Fin N) (Fin N) ℂ)
    (Ctilde : Matrix (Fin M) (Fin N) ℂ) (hRU : Fin N → ℂ) :
    scatterErrorY22 X21 X22 Atilde Ctilde hRU =
      (X21 * Atilde).mulVec hRU + (X22 * Ctilde).mulVec hRU := by rfl
@[simp] theorem scatterErrorY22_apply {M N : ℕ} (X21 : Matrix (Fin M) (Fin N) ℂ)
    (X22 : Matrix (Fin M) (Fin M) ℂ) (Atilde : Matrix (Fin N) (Fin N) ℂ)
    (Ctilde : Matrix (Fin M) (Fin N) ℂ) (hRU : Fin N → ℂ) (m : Fin M) :
    scatterErrorY22 X21 X22 Atilde Ctilde hRU m =
      (X21 * Atilde).mulVec hRU m + (X22 * Ctilde).mulVec hRU m := by rfl

theorem fromBlocks_mul_scatterBlocks_mulVec_stackedChannelVec {M N : ℕ}
    (X11 : Matrix (Fin N) (Fin N) ℂ) (X21 : Matrix (Fin M) (Fin N) ℂ)
    (X22 : Matrix (Fin M) (Fin M) ℂ) (Atilde : Matrix (Fin N) (Fin N) ℂ)
    (Ctilde : Matrix (Fin M) (Fin N) ℂ) (hRU : Fin N → ℂ) (hBU : Fin M → ℂ) :
    (Matrix.fromBlocks X11 X21.conjTranspose X21 X22 *
      Matrix.fromBlocks Atilde (0 : Matrix (Fin N) (Fin M) ℂ)
        Ctilde (0 : Matrix (Fin M) (Fin M) ℂ)).mulVec (stackedChannelVec hRU hBU) =
    stackedChannelVec (scatterErrorY11 X11 X21 Atilde Ctilde hRU)
      (scatterErrorY22 X21 X22 Atilde Ctilde hRU) := by
  rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, add_zero]
  ext i; cases i <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_mul, Finset.sum_add_distrib]

/-! ### Section IV-B: Training-Phase Invariance of $\mathbf{Y}_{11}$ and Closed Form of
$\mathbf{Y}_{22}$ -/

/-- Training-phase-independent scattering vector $\Lambda^{\mathrm{T}} =
[\mathbf{a}^{\mathrm{B}\dagger}(\bar{\phi}^{\mathrm{B}}, \bar{\theta}^{\mathrm{B}})
\tilde{\mathbf{H}}^{\mathrm{BR}} \mathrm{diag}(\mathbf{h}^{\mathrm{RU}})]^{\mathrm{T}} \in
\mathbb{C}^N$. -/
def scatterLambdaVec {M N : ℕ} (aB : Fin M → ℂ) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (hRU : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ (∑ m : Fin M, star (aB m) * HtildeBR m n) * hRU n

theorem scatterLambdaVec_def {M N : ℕ} (aB : Fin M → ℂ)
    (HtildeBR : Matrix (Fin M) (Fin N) ℂ) (hRU : Fin N → ℂ) :
    scatterLambdaVec aB HtildeBR hRU =
      fun n ↦ (∑ m : Fin M, star (aB m) * HtildeBR m n) * hRU n := by rfl
@[simp] theorem scatterLambdaVec_apply {M N : ℕ} (aB : Fin M → ℂ)
    (HtildeBR : Matrix (Fin M) (Fin N) ℂ) (hRU : Fin N → ℂ) (n : Fin N) :
    scatterLambdaVec aB HtildeBR hRU n =
      (∑ m : Fin M, star (aB m) * HtildeBR m n) * hRU n := by rfl

private theorem scatterBlockAtilde_losChannelBR_apply {M N tau1 : ℕ} (betaBarBR : ℝ)
    (aB : Fin M → ℂ) (aR : Fin N → ℂ) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (i k : Fin N) :
    scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi i k =
      ↑(Real.sqrt betaBarBR) * aR i * phaseCorrMatrix Phi i k *
        (∑ m : Fin M, star (aB m) * HtildeBR m k) := by
  rw [scatterBlockAtilde_apply, phaseCorrMatrix_apply]
  set S := ∑ m : Fin M, star (aB m) * HtildeBR m k
  have hcross : ((losChannelBR betaBarBR aB aR).conjTranspose * HtildeBR) i k =
      ↑(Real.sqrt betaBarBR) * aR i * S := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [conjTranspose_losChannelBR_apply]; ring
  rw [Finset.mul_sum (s := Finset.univ (α := Fin tau1)),
    Finset.sum_mul (s := Finset.univ (α := Fin tau1))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mul_assoc (trainingPhaseDiag Phi t).conjTranspose, conjTranspose_trainingPhaseDiag,
    trainingPhaseDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul, trainingPhaseCol_apply,
    hcross]
  ring

theorem conjTranspose_risSteeringDiag_mul_scatterBlockAtilde_mulVec {M N tau1 : ℕ}
    (betaBarBR : ℝ) (aB : Fin M → ℂ) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (HtildeBR : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (hRU : Fin N → ℂ) :
    ((risSteeringDiag aR).conjTranspose *
      scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi).mulVec hRU =
      (↑(Real.sqrt betaBarBR) : ℂ) •
        (phaseCorrMatrix Phi).mulVec (scatterLambdaVec aB HtildeBR hRU) := by
  ext i
  rw [conjTranspose_risSteeringDiag, Matrix.mulVec, dotProduct, Pi.smul_apply,
    Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diagonal_mul, scatterBlockAtilde_losChannelBR_apply, scatterLambdaVec_apply,
    Pi.star_apply]
  have hunit := star_mul_self_of_isUnitModulusVec haR i
  calc star (aR i) * (↑(Real.sqrt betaBarBR) * aR i * phaseCorrMatrix Phi i k *
        (∑ m : Fin M, star (aB m) * HtildeBR m k)) * hRU k
    _ = (star (aR i) * aR i) * ↑(Real.sqrt betaBarBR) * phaseCorrMatrix Phi i k *
        ((∑ m : Fin M, star (aB m) * HtildeBR m k) * hRU k) := by ring
    _ = ↑(Real.sqrt betaBarBR) *
        (phaseCorrMatrix Phi i k * ((∑ m : Fin M, star (aB m) * HtildeBR m k) * hRU k)) := by
      rw [hunit]; ring

/-- Fundamental scattering identity $\boldsymbol{\Omega}^{-1} \mathbf{A}^{\mathrm{R}\dagger}
\tilde{\mathbf{A}} \mathbf{h}^{\mathrm{RU}} = \sqrt{\bar{\beta}^{\mathrm{BR}}}\,
\Lambda^{\mathrm{T}}$. -/
theorem omegaInv_mul_risSteeringDiag_conjTranspose_mul_scatterBlockAtilde_mulVec
    {M N tau1 : ℕ} (betaBarBR : ℝ) (aB : Fin M → ℂ) {aR : Fin N → ℂ}
    (haR : IsUnitModulusVec aR) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (OmegaInv : Matrix (Fin N) (Fin N) ℂ)
    (hOmegaInv : OmegaInv * phaseCorrMatrix Phi = 1) (hRU : Fin N → ℂ) :
    (OmegaInv * (risSteeringDiag aR).conjTranspose *
      scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi).mulVec hRU =
      (↑(Real.sqrt betaBarBR) : ℂ) • scatterLambdaVec aB HtildeBR hRU := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    conjTranspose_risSteeringDiag_mul_scatterBlockAtilde_mulVec betaBarBR aB haR HtildeBR Phi hRU,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hOmegaInv, Matrix.one_mulVec]

private theorem scatterBlockCtilde_mulVec {M N tau1 : ℕ} (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (hRU : Fin N → ℂ) :
    (scatterBlockCtilde HtildeBR Phi).mulVec hRU =
      (HtildeBR * Matrix.diagonal hRU).mulVec (star (phaseSumVec Phi)) := by
  rw [scatterBlockCtilde_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1; ext n; simp [Matrix.mulVec_diagonal, mul_comm]

private theorem vecMulVec_star_mul_scatterBlockCtilde_mulVec {I : Type*} {M N tau1 : ℕ}
    (u : I → ℂ) (aB : Fin M → ℂ) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (hRU : Fin N → ℂ) :
    (Matrix.vecMulVec u (star aB) * scatterBlockCtilde HtildeBR Phi).mulVec hRU =
      (Matrix.vecMulVec u (star (phaseSumVec Phi))).mulVec
        (scatterLambdaVec aB HtildeBR hRU) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, scatterBlockCtilde_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, scatterLambdaVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem vecMulVec_phaseSumVec_mulVec_scatterLambdaVec {I : Type*} {M N tau1 : ℕ}
    (u : I → ℂ) (aB : Fin M → ℂ) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (hRU : Fin N → ℂ) :
    (Matrix.vecMulVec u (star (phaseSumVec Phi))).mulVec (scatterLambdaVec aB HtildeBR hRU) =
      (Matrix.vecMulVec u (scatterLambdaVec aB HtildeBR hRU)).mulVec
        (star (phaseSumVec Phi)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem noiseInvX11_mul_scatterBlockAtilde_mulVec {M N tau1 : ℕ} (hM : M ≠ 0) {betaBarBR : ℝ}
    (hbeta : 0 < betaBarBR) (aB : Fin M → ℂ) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (HtildeBR : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (hOmegaInv : OmegaInv * phaseCorrMatrix Phi = 1)
    {alpha : ℂ} (halpha_ne : alpha ≠ 0) (hRU : Fin N → ℂ) :
    (noiseInvX11 M betaBarBR aR OmegaInv (phaseSumVec Phi) alpha *
      scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi).mulVec hRU =
      ((M : ℂ) * ↑(Real.sqrt betaBarBR))⁻¹ •
        ((risSteeringDiag aR + alpha⁻¹ • (risSteeringDiag aR * OmegaInv *
          Matrix.vecMulVec (phaseSumVec Phi) (star (phaseSumVec Phi)))).mulVec
          (scatterLambdaVec aB HtildeBR hRU)) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hsqrtC : (↑(Real.sqrt betaBarBR) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hbeta)
  have hsqrt : (↑(Real.sqrt betaBarBR) : ℂ) * ↑(Real.sqrt betaBarBR) = ↑betaBarBR := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hbeta)
  have hcoeff : ((M : ℂ) * ↑betaBarBR)⁻¹ * ↑(Real.sqrt betaBarBR) =
      ((M : ℂ) * ↑(Real.sqrt betaBarBR))⁻¹ := by rw [← hsqrt]; field_simp [hMC, hsqrtC]
  set Atilde := scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi
  set omega := phaseSumVec Phi
  have hfactor : noiseInvX11 M betaBarBR aR OmegaInv omega alpha * Atilde =
      ((M : ℂ) * ↑betaBarBR)⁻¹ •
        ((risSteeringDiag aR +
          (alpha / alpha * alpha⁻¹) •
            (risSteeringDiag aR * OmegaInv * Matrix.vecMulVec omega (star omega))) *
          (OmegaInv * (risSteeringDiag aR).conjTranspose * Atilde)) := by
    rw [div_self halpha_ne, one_mul, noiseInvX11_def]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hfactor, div_self halpha_ne, one_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    omegaInv_mul_risSteeringDiag_conjTranspose_mul_scatterBlockAtilde_mulVec
      betaBarBR aB haR HtildeBR Phi OmegaInv hOmegaInv hRU,
    Matrix.mulVec_smul, smul_smul, hcoeff]

theorem conjTranspose_noiseInvX21_mul_scatterBlockCtilde_mulVec {M N tau1 : ℕ}
    (hM : M ≠ 0) {betaBarBR : ℝ} (hbeta : 0 < betaBarBR)
    (aB : Fin M → ℂ) (aR : Fin N → ℂ) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) {OmegaInv : Matrix (Fin N) (Fin N) ℂ}
    (hHerm : OmegaInv.conjTranspose = OmegaInv) {alpha : ℂ} (halpha : star alpha = alpha)
    (halpha_ne : alpha ≠ 0) (hRU : Fin N → ℂ) :
    ((noiseInvX21 betaBarBR aB aR OmegaInv (phaseSumVec Phi) alpha).conjTranspose *
      scatterBlockCtilde HtildeBR Phi).mulVec hRU =
      -((M : ℂ) * ↑(Real.sqrt betaBarBR))⁻¹ •
        (alpha⁻¹ • (risSteeringDiag aR * OmegaInv *
          Matrix.vecMulVec (phaseSumVec Phi) (star (phaseSumVec Phi))).mulVec
          (scatterLambdaVec aB HtildeBR hRU)) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hsqrtC : (↑(Real.sqrt betaBarBR) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hbeta)
  set omega := phaseSumVec Phi
  rw [conjTranspose_noiseInvX21 betaBarBR aB aR hHerm omega halpha, Matrix.smul_mul,
    Matrix.smul_mulVec, Matrix.mul_assoc (risSteeringDiag aR * OmegaInv), ← Matrix.mulVec_mulVec,
    vecMulVec_star_mul_scatterBlockCtilde_mulVec, Matrix.mulVec_mulVec, smul_smul]
  congr 1; field_simp [hMC, hsqrtC, halpha_ne]

/-- Training-phase independence identity $\mathbf{Y}_{11} =
(M \sqrt{\bar{\beta}^{\mathrm{BR}}})^{-1} \mathbf{A}^{\mathrm{R}} \Lambda^{\mathrm{T}}$. -/
theorem scatterErrorY11_eq_phase_independent {M N tau1 : ℕ} (hM : M ≠ 0) {betaBarBR : ℝ}
    (hbeta : 0 < betaBarBR) (aB : Fin M → ℂ) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (HtildeBR : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    {OmegaInv : Matrix (Fin N) (Fin N) ℂ} (hOmegaInv : OmegaInv * phaseCorrMatrix Phi = 1)
    (hHerm : OmegaInv.conjTranspose = OmegaInv) {alpha : ℂ} (halpha : star alpha = alpha)
    (halpha_ne : alpha ≠ 0) (hRU : Fin N → ℂ) :
    scatterErrorY11 (noiseInvX11 M betaBarBR aR OmegaInv (phaseSumVec Phi) alpha)
      (noiseInvX21 betaBarBR aB aR OmegaInv (phaseSumVec Phi) alpha)
      (scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi)
      (scatterBlockCtilde HtildeBR Phi) hRU =
      ((M : ℂ) * ↑(Real.sqrt betaBarBR))⁻¹ •
        (risSteeringDiag aR).mulVec (scatterLambdaVec aB HtildeBR hRU) := by
  rw [scatterErrorY11_def,
    noiseInvX11_mul_scatterBlockAtilde_mulVec hM hbeta aB haR HtildeBR Phi OmegaInv hOmegaInv
      halpha_ne hRU,
    conjTranspose_noiseInvX21_mul_scatterBlockCtilde_mulVec hM hbeta aB aR HtildeBR Phi hHerm
      halpha halpha_ne hRU,
    Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, neg_smul, add_neg_cancel_right]

theorem scatterErrorY11_invariant_of_trainingPhases {M N tau11 tau12 : ℕ}
    (hM : M ≠ 0) {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) (aB : Fin M → ℂ)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi1 : Matrix (Fin N) (Fin tau11) ℂ) (Phi2 : Matrix (Fin N) (Fin tau12) ℂ)
    {OmegaInv1 OmegaInv2 : Matrix (Fin N) (Fin N) ℂ}
    (hOmega1 : OmegaInv1 * phaseCorrMatrix Phi1 = 1)
    (hOmega2 : OmegaInv2 * phaseCorrMatrix Phi2 = 1)
    (hHerm1 : OmegaInv1.conjTranspose = OmegaInv1) (hHerm2 : OmegaInv2.conjTranspose = OmegaInv2)
    (halpha1 : schurScalar tau11 (phaseSumVec Phi1) OmegaInv1 ≠ 0)
    (halpha2 : schurScalar tau12 (phaseSumVec Phi2) OmegaInv2 ≠ 0)
    (hRU : Fin N → ℂ) :
    scatterErrorY11
      (noiseInvX11 M betaBarBR aR OmegaInv1 (phaseSumVec Phi1)
        (schurScalar tau11 (phaseSumVec Phi1) OmegaInv1))
      (noiseInvX21 betaBarBR aB aR OmegaInv1 (phaseSumVec Phi1)
        (schurScalar tau11 (phaseSumVec Phi1) OmegaInv1))
      (scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi1)
      (scatterBlockCtilde HtildeBR Phi1) hRU =
    scatterErrorY11
      (noiseInvX11 M betaBarBR aR OmegaInv2 (phaseSumVec Phi2)
        (schurScalar tau12 (phaseSumVec Phi2) OmegaInv2))
      (noiseInvX21 betaBarBR aB aR OmegaInv2 (phaseSumVec Phi2)
        (schurScalar tau12 (phaseSumVec Phi2) OmegaInv2))
      (scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi2)
      (scatterBlockCtilde HtildeBR Phi2) hRU := by
  rw [scatterErrorY11_eq_phase_independent hM hbeta aB haR HtildeBR Phi1 hOmega1 hHerm1
      (star_schurScalar_of_conjTranspose_eq tau11 (phaseSumVec Phi1) hHerm1) halpha1 hRU,
    scatterErrorY11_eq_phase_independent hM hbeta aB haR HtildeBR Phi2 hOmega2 hHerm2
      (star_schurScalar_of_conjTranspose_eq tau12 (phaseSumVec Phi2) hHerm2) halpha2 hRU]

/-- Any two training phase matrices with invertible Stage 1 LoS Gram matrices produce the exact
same RIS-channel scattering error vector $\mathbf{Y}_{11}$. -/
theorem scatterErrorY11_invariant_of_isUnit_estObsGram {M N tau11 tau12 : ℕ}
    (hM : M ≠ 0) (htau11 : tau11 ≠ 0) (htau12 : tau12 ≠ 0) {rho betaBarBR : ℝ}
    (hrho : 0 < rho) (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    {Phi1 : Matrix (Fin N) (Fin tau11) ℂ} {Phi2 : Matrix (Fin N) (Fin tau12) ℂ}
    (hUnit1 : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi1).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi1))
    (hUnit2 : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi2).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi2))
    (hRU : Fin N → ℂ) :
    scatterErrorY11
      (noiseInvX11 M betaBarBR aR (phaseCorrMatrix Phi1)⁻¹ (phaseSumVec Phi1)
        (schurScalar tau11 (phaseSumVec Phi1) (phaseCorrMatrix Phi1)⁻¹))
      (noiseInvX21 betaBarBR aB aR (phaseCorrMatrix Phi1)⁻¹ (phaseSumVec Phi1)
        (schurScalar tau11 (phaseSumVec Phi1) (phaseCorrMatrix Phi1)⁻¹))
      (scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi1)
      (scatterBlockCtilde HtildeBR Phi1) hRU =
    scatterErrorY11
      (noiseInvX11 M betaBarBR aR (phaseCorrMatrix Phi2)⁻¹ (phaseSumVec Phi2)
        (schurScalar tau12 (phaseSumVec Phi2) (phaseCorrMatrix Phi2)⁻¹))
      (noiseInvX21 betaBarBR aB aR (phaseCorrMatrix Phi2)⁻¹ (phaseSumVec Phi2)
        (schurScalar tau12 (phaseSumVec Phi2) (phaseCorrMatrix Phi2)⁻¹))
      (scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi2)
      (scatterBlockCtilde HtildeBR Phi2) hRU := by
  have ha1 := schurScalar_pos_of_isUnit_estObsGram hM htau11 hrho hbeta haB haR hUnit1
  have ha2 := schurScalar_pos_of_isUnit_estObsGram hM htau12 hrho hbeta haB haR hUnit2
  have ha1_ne : schurScalar tau11 (phaseSumVec Phi1) (phaseCorrMatrix Phi1)⁻¹ ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; rw [Complex.zero_re] at hre; linarith [ha1.1]
  have ha2_ne : schurScalar tau12 (phaseSumVec Phi2) (phaseCorrMatrix Phi2)⁻¹ ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; rw [Complex.zero_re] at hre; linarith [ha2.1]
  exact scatterErrorY11_invariant_of_trainingPhases hM hbeta aB haR HtildeBR Phi1 Phi2
    (Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (isUnit_phaseCorrMatrix_of_isUnit_estObsGram hM htau11 hrho hbeta haB haR hUnit1)))
    (Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (isUnit_phaseCorrMatrix_of_isUnit_estObsGram hM htau12 hrho hbeta haB haR hUnit2)))
    (posDef_inv_phaseCorrMatrix_of_isUnit_estObsGram hM htau11 hrho hbeta haB haR
      hUnit1).isHermitian
    (posDef_inv_phaseCorrMatrix_of_isUnit_estObsGram hM htau12 hrho hbeta haB haR
      hUnit2).isHermitian
    ha1_ne ha2_ne hRU

theorem noiseInvX21_mul_scatterBlockAtilde_mulVec {M N tau1 : ℕ} (hM : M ≠ 0) {betaBarBR : ℝ}
    (hbeta : 0 < betaBarBR) (aB : Fin M → ℂ) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (HtildeBR : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (hOmegaInv : OmegaInv * phaseCorrMatrix Phi = 1)
    {alpha : ℂ} (halpha_ne : alpha ≠ 0) (hRU : Fin N → ℂ) :
    (noiseInvX21 betaBarBR aB aR OmegaInv (phaseSumVec Phi) alpha *
      scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi).mulVec hRU =
      -(alpha * (M : ℂ))⁻¹ •
        (Matrix.vecMulVec aB (scatterLambdaVec aB HtildeBR hRU)).mulVec
          (star (phaseSumVec Phi)) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hsqrtC : (↑(Real.sqrt betaBarBR) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hbeta)
  have hcoeff : -(alpha * (M : ℂ) * ↑(Real.sqrt betaBarBR))⁻¹ * ↑(Real.sqrt betaBarBR) =
      -(alpha * (M : ℂ))⁻¹ := by field_simp [halpha_ne, hMC, hsqrtC]
  set Atilde := scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi
  set omega := phaseSumVec Phi
  have hassoc : noiseInvX21 betaBarBR aB aR OmegaInv omega alpha * Atilde =
      -(alpha * (M : ℂ) * ↑(Real.sqrt betaBarBR))⁻¹ •
        (Matrix.vecMulVec aB (star omega) *
          (OmegaInv * (risSteeringDiag aR).conjTranspose * Atilde)) := by
    rw [noiseInvX21_def]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
  rw [hassoc, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    omegaInv_mul_risSteeringDiag_conjTranspose_mul_scatterBlockAtilde_mulVec
      betaBarBR aB haR HtildeBR Phi OmegaInv hOmegaInv hRU,
    Matrix.mulVec_smul, smul_smul, hcoeff, vecMulVec_phaseSumVec_mulVec_scatterLambdaVec]

theorem noiseInvX22_mul_scatterBlockCtilde_mulVec {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    (aB : Fin M → ℂ) (HtildeBR : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) {alpha : ℂ} (halpha_ne : alpha ≠ 0) (hRU : Fin N → ℂ) :
    (noiseInvX22 tau1 aB OmegaInv (phaseSumVec Phi) alpha *
      scatterBlockCtilde HtildeBR Phi).mulVec hRU =
      (tau1 : ℂ)⁻¹ • ((HtildeBR * Matrix.diagonal hRU +
        (quadFormVec OmegaInv (phaseSumVec Phi) / ((M : ℂ) * alpha)) •
          Matrix.vecMulVec aB (scatterLambdaVec aB HtildeBR hRU)).mulVec
        (star (phaseSumVec Phi))) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
  have hMalpha : (M : ℂ) * alpha ≠ 0 := mul_ne_zero hMC halpha_ne
  have hrhs :
      ((tau1 : ℂ)⁻¹ • ((HtildeBR * Matrix.diagonal hRU +
        (quadFormVec OmegaInv (phaseSumVec Phi) / ((M : ℂ) * alpha)) •
          Matrix.vecMulVec aB (scatterLambdaVec aB HtildeBR hRU)).mulVec
        (star (phaseSumVec Phi)))) =
      ((tau1 : ℂ) / (tau1 : ℂ) * (tau1 : ℂ)⁻¹) •
        (((HtildeBR * Matrix.diagonal hRU).mulVec (star (phaseSumVec Phi))) +
          ((quadFormVec OmegaInv (phaseSumVec Phi) * (((M : ℂ) * alpha) / ((M : ℂ) * alpha)) /
              ((M : ℂ) * alpha)) •
            (Matrix.vecMulVec aB (scatterLambdaVec aB HtildeBR hRU)).mulVec
              (star (phaseSumVec Phi)))) := by
    rw [div_self htau1C, div_self hMalpha, one_mul, mul_one, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hrhs, div_self htau1C, div_self hMalpha, one_mul, mul_one,
    noiseInvX22_def, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, scatterBlockCtilde_mulVec,
    vecMulVec_star_mul_scatterBlockCtilde_mulVec, vecMulVec_phaseSumVec_mulVec_scatterLambdaVec]

/-- Closed form $\mathbf{Y}_{22} = (\tau_1 M)^{-1} [M \tilde{\mathbf{H}}^{\mathrm{BR}}
\mathrm{diag}(\mathbf{h}^{\mathrm{RU}}) - \mathbf{a}^{\mathrm{B}} \Lambda]
\boldsymbol{\omega}^*$. -/
theorem scatterErrorY22_eq_closed_form {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) (aB : Fin M → ℂ) {aR : Fin N → ℂ}
    (haR : IsUnitModulusVec aR) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (OmegaInv : Matrix (Fin N) (Fin N) ℂ)
    (hOmegaInv : OmegaInv * phaseCorrMatrix Phi = 1)
    (halpha : schurScalar tau1 (phaseSumVec Phi) OmegaInv ≠ 0) (hRU : Fin N → ℂ) :
    scatterErrorY22
      (noiseInvX21 betaBarBR aB aR OmegaInv (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) OmegaInv))
      (noiseInvX22 tau1 aB OmegaInv (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) OmegaInv))
      (scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi)
      (scatterBlockCtilde HtildeBR Phi) hRU =
      ((tau1 : ℂ) * (M : ℂ))⁻¹ •
        (((M : ℂ) • (HtildeBR * Matrix.diagonal hRU) -
          Matrix.vecMulVec aB (scatterLambdaVec aB HtildeBR hRU)).mulVec
          (star (phaseSumVec Phi))) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
  rw [scatterErrorY22_def,
    noiseInvX21_mul_scatterBlockAtilde_mulVec hM hbeta aB haR HtildeBR Phi OmegaInv hOmegaInv
      halpha hRU,
    noiseInvX22_mul_scatterBlockCtilde_mulVec hM htau1 aB HtildeBR Phi OmegaInv halpha hRU]
  have hq : quadFormVec OmegaInv (phaseSumVec Phi) =
      (tau1 : ℂ) - schurScalar tau1 (phaseSumVec Phi) OmegaInv := by simp [schurScalar_def]
  ext m
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hq]; field_simp; ring

/-- Whenever $\boldsymbol{\omega} = \mathbf{0}$, the direct BS-channel scattering error
$\mathbf{Y}_{22}$ vanishes identically. -/
theorem scatterErrorY22_eq_zero_of_phaseSumVec_eq_zero {M N tau1 : ℕ}
    (betaBarBR : ℝ) (aB : Fin M → ℂ) (aR : Fin N → ℂ) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (hPhi : phaseSumVec Phi = 0)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (alpha : ℂ) (hRU : Fin N → ℂ) :
    scatterErrorY22 (noiseInvX21 betaBarBR aB aR OmegaInv (phaseSumVec Phi) alpha)
      (noiseInvX22 tau1 aB OmegaInv (phaseSumVec Phi) alpha)
      (scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi)
      (scatterBlockCtilde HtildeBR Phi) hRU = 0 := by
  have hC : scatterBlockCtilde HtildeBR Phi = 0 := by
    ext m n; rw [scatterBlockCtilde_apply, hPhi]; simp
  rw [scatterErrorY22_def, hPhi, noiseInvX21_zero_omega, hC, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.zero_mulVec, add_zero]

/-- Exact Stage 1 LMMSE bridge $\boldsymbol{\epsilon}_1 =
(\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1} \hat{\mathbf{V}}^\dagger \tilde{\mathbf{V}}
\mathbf{h} = \begin{bmatrix} \mathbf{Y}_{11} \\ \mathbf{Y}_{22} \end{bmatrix}$. -/
theorem scatteringError_lmmse_eq_stacked_Y11_Y22 {M N tau1 : ℕ}
    (hM : M ≠ 0) (htau1 : tau1 ≠ 0) {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (HtildeBR : Matrix (Fin M) (Fin N) ℂ) {Phi : Matrix (Fin N) (Fin tau1) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi))
    (hRU : Fin N → ℂ) (hBU : Fin M → ℂ) :
    let Vhat := estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi
    let OmegaInv := (phaseCorrMatrix Phi)⁻¹
    let omega := phaseSumVec Phi
    let alpha := schurScalar tau1 omega OmegaInv
    scatteringError (lmmseEstimatorMatrix Vhat (Vhat.conjTranspose * Vhat)⁻¹)
        (errObsMatrix rho HtildeBR Phi) (stackedChannelVec hRU hBU) =
      stackedChannelVec
        (scatterErrorY11 (noiseInvX11 M betaBarBR aR OmegaInv omega alpha)
          (noiseInvX21 betaBarBR aB aR OmegaInv omega alpha)
          (scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi)
          (scatterBlockCtilde HtildeBR Phi) hRU)
        (scatterErrorY22 (noiseInvX21 betaBarBR aB aR OmegaInv omega alpha)
          (noiseInvX22 tau1 aB OmegaInv omega alpha)
          (scatterBlockAtilde (losChannelBR betaBarBR aB aR) HtildeBR Phi)
          (scatterBlockCtilde HtildeBR Phi) hRU) := by
  intro Vhat OmegaInv omega alpha
  have hrhoC : (rho : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hrho
  rw [scatteringError_def, lmmseEstimatorMatrix_def, Matrix.mul_assoc,
    inv_estObsGram_eq_smul_noiseInvMatrix hM htau1 hrho hbeta haB haR hUnit,
    conjTranspose_estObsMatrix_mul_errObsMatrix (le_of_lt hrho),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hrhoC, one_smul,
    noiseInvMatrix_def, scatterBlockBtilde_def, scatterBlockDtilde_def]
  exact fromBlocks_mul_scatterBlocks_mulVec_stackedChannelVec _ _ _ _ _ hRU hBU

end Papers.arxiv_2210_09605
