module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02184.Channels
public import Papers.arxiv_2202_02184.ContinuityBounds

/-!
# Purification, ensemble compression, and the one-shot rate region

This module provides auxiliary matrix, entropy, spectral decomposition, and SVD equal-dimension
purification lemmas, and defines the classical–quantum channel output state `σ^{UAB}` (`eq:sigma`),
its information quantities, and the one-shot weak converse rate region `𝓡^{(1)}(𝓝)`
(`eq:rate-region-general`) from `arXiv:2202.02184`, Section 4.

## Main definitions

* `maximallyMixed`: maximally mixed state `(|ι| : ℂ)⁻¹ • 1` on a finite index set `ι`.
* `cqChannelOutput`: channel output state `σ^{UAB}` (`eq:sigma`).
* `cqCoherentInfo`, `cqMarginalUB`: `I(A ⟩ B U)_σ` and the `U × B` marginal `σ^{UB}`.
* `oneShotRateRegion`: the one-shot weak converse region `𝓡^{(1)}(𝓝)` (`eq:rate-region-general`).

## Main results

* `exists_equalDim_purification`: SVD compression of any pure bipartite state on `A₀ × A'` to a
  pure state on `A' × A'` preserving `Tr_{A₀}` and `S((id ⊗ 𝓝)(·))`.
* `exists_spectral_pure_ensemble`: spectral decomposition of a density matrix into pure states.
* `exists_pure_ensemble_improvement`: purification and equal-dimension compression of an arbitrary
  classical–quantum channel output without decreasing `I(UA:B)`, `I(A⟩BU)`, or `I(U:B) + I(A⟩BU)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Auxiliary matrix, entropy, and purification lemmas -/

section Helpers

/-- Maximally mixed density matrix `(|ι| : ℂ)⁻¹ • 1` on a finite index type `ι`. -/
abbrev maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)

theorem maximallyMixed_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (i j : ι) :
    maximallyMixed ι i j = if i = j then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  simp [maximallyMixed, Matrix.smul_apply, Matrix.one_apply]

theorem vonNeumannEntropy_maximallyMixed_state (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    Cslib.Quantum.vonNeumannEntropy (maximallyMixed ι) = Real.logb 2 (Fintype.card ι) :=
  vonNeumannEntropy_maximallyMixed (ι := ι)

theorem isDensityMatrix_maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix (maximallyMixed ι) := by
  have h : maximallyMixed ι = Cslib.Quantum.partialTraceRight (classicalCorrState ι) :=
    (partialTraceRight_classicalCorrState (ι := ι)).symm
  rw [h]
  exact isDensityMatrix_classicalCorrState.partialTraceRight

/-- A positive semidefinite matrix of zero trace vanishes identically. -/
theorem posSemidef_eq_zero_of_trace_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : A.trace = 0) : A = 0 := by
  classical
  have hsum : ∑ i : ι, hA.isHermitian.eigenvalues i = 0 := by
    have h1 := hA.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h1
    have hre := congrArg Complex.re h1.symm
    simpa [Complex.re_sum] using hre
  have hev0 : ∀ i : ι, hA.isHermitian.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hA.eigenvalues_nonneg j)).mp hsum i
      (Finset.mem_univ i)
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hdiag :
      Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) = (0 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, hev0]
  rw [hspec, hdiag, Matrix.mul_zero, Matrix.zero_mul]

/-- Left amplification `id ⊗ N` commutes with left-system conjugation `(V ⊗ I) X (V ⊗ I)ᴴ`. -/
theorem tensorIdLeft_conj_left {ι₁ ι₂ ιA ιB : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (N : QuantumChannel ιA ιB) (V : Matrix ι₁ ι₂ ℂ) (X : Matrix (ι₂ × ιA) (ι₂ × ιA) ℂ) :
    N.tensorIdLeft ι₁ ((V ⊗ₖ (1 : Matrix ιA ιA ℂ)) * X * (V ⊗ₖ (1 : Matrix ιA ιA ℂ))ᴴ) =
      (V ⊗ₖ (1 : Matrix ιB ιB ℂ)) * N.tensorIdLeft ι₂ X * (V ⊗ₖ (1 : Matrix ιB ιB ℂ))ᴴ := by
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  rw [QuantumChannel.tensorIdLeft_apply]
  have hblk :
      matrixBlock ((V ⊗ₖ (1 : Matrix ιA ιA ℂ)) * X * (V ⊗ₖ (1 : Matrix ιA ιA ℂ))ᴴ) i₁ i₂ =
      ∑ j₁ : ι₂, ∑ j₂ : ι₂, (V i₁ j₁ * star (V i₂ j₂)) • matrixBlock X j₁ j₂ := by
    ext a₁ a₂
    simp only [matrixBlock_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hinner (j₂ : ι₂) :
        ∑ a' : ιA, (∑ j₁ : ι₂, ∑ a'' : ιA,
          V i₁ j₁ * (if a₁ = a'' then (1 : ℂ) else 0) * X (j₁, a'') (j₂, a')) *
          star (V i₂ j₂ * (if a₂ = a' then (1 : ℂ) else 0)) =
        ∑ j₁ : ι₂, V i₁ j₁ * star (V i₂ j₂) * X (j₁, a₁) (j₂, a₂) := by
      rw [Finset.sum_eq_single a₂]
      · simp only [ite_true, mul_one, Finset.sum_mul]
        refine sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_eq_single a₁]
        · simp only [ite_true, mul_one]; ring
        · intro a'' _ ha''; simp [Ne.symm ha'']
        · simp
      · intro a' _ ha'; simp [Ne.symm ha']
      · simp
    calc
      ∑ j₂ : ι₂, ∑ a' : ιA, (∑ j₁ : ι₂, ∑ a'' : ιA,
          V i₁ j₁ * (if a₁ = a'' then (1 : ℂ) else 0) * X (j₁, a'') (j₂, a')) *
          star (V i₂ j₂ * (if a₂ = a' then (1 : ℂ) else 0))
          = ∑ j₂ : ι₂, ∑ j₁ : ι₂, V i₁ j₁ * star (V i₂ j₂) * X (j₁, a₁) (j₂, a₂) :=
            sum_congr rfl fun j₂ _ => hinner j₂
      _ = ∑ j₁ : ι₂, ∑ j₂ : ι₂, V i₁ j₁ * star (V i₂ j₂) * X (j₁, a₁) (j₂, a₂) := Finset.sum_comm
  rw [hblk, N.map_sum]
  simp_rw [N.map_sum, N.map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  symm
  simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hR (j₂ : ι₂) :
      ∑ b' : ιB, (∑ j₁ : ι₂, ∑ b'' : ιB,
        V i₁ j₁ * (if b₁ = b'' then (1 : ℂ) else 0) * N.tensorIdLeft ι₂ X (j₁, b'') (j₂, b')) *
        star (V i₂ j₂ * (if b₂ = b' then (1 : ℂ) else 0)) =
      ∑ j₁ : ι₂, V i₁ j₁ * star (V i₂ j₂) * N (matrixBlock X j₁ j₂) b₁ b₂ := by
    rw [Finset.sum_eq_single b₂]
    · simp only [ite_true, mul_one, Finset.sum_mul]
      refine sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp only [ite_true, mul_one, QuantumChannel.tensorIdLeft_apply]; ring
      · intro b'' _ hb''; simp [Ne.symm hb'']
      · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · simp
  calc
    ∑ j₂ : ι₂, ∑ b' : ιB, (∑ j₁ : ι₂, ∑ b'' : ιB,
        V i₁ j₁ * (if b₁ = b'' then (1 : ℂ) else 0) * N.tensorIdLeft ι₂ X (j₁, b'') (j₂, b')) *
        star (V i₂ j₂ * (if b₂ = b' then (1 : ℂ) else 0))
        = ∑ j₂ : ι₂, ∑ j₁ : ι₂, V i₁ j₁ * star (V i₂ j₂) * N (matrixBlock X j₁ j₂) b₁ b₂ :=
          sum_congr rfl fun j₂ _ => hR j₂
    _ = ∑ j₁ : ι₂, ∑ j₂ : ι₂, V i₁ j₁ * star (V i₂ j₂) * N (matrixBlock X j₁ j₂) b₁ b₂ :=
          Finset.sum_comm

private theorem sum_star_mul_sum_eq_gram {ιA₀ ιA : Type*} [Fintype ιA₀] [Fintype ιA]
    (M : Matrix ιA₀ ιA ℂ) (W : Matrix ιA ιA ℂ) (i j : ιA) :
    ∑ a₀ : ιA₀, star (∑ a₁ : ιA, M a₀ a₁ * W a₁ i) *
        (∑ a₂ : ιA, M a₀ a₂ * W a₂ j) = (Wᴴ * (Mᴴ * M) * W) i j := by
  simp only [Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ a₀ : ιA₀, ∑ a₂ : ιA, ∑ a₁ : ιA,
        star (M a₀ a₁) * star (W a₁ i) * (M a₀ a₂ * W a₂ j)
        = ∑ a₂ : ιA, ∑ a₀ : ιA₀, ∑ a₁ : ιA,
            star (M a₀ a₁) * star (W a₁ i) * (M a₀ a₂ * W a₂ j) := Finset.sum_comm
    _ = ∑ a₂ : ιA, ∑ a₁ : ιA, ∑ a₀ : ιA₀,
          star (W a₁ i) * (star (M a₀ a₁) * M a₀ a₂) * W a₂ j := by
        refine sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_comm]
        exact sum_congr rfl fun a₁ _ => sum_congr rfl fun a₀ _ => by ring

/-- **SVD equal-dimension purification**: for any pure unit bipartite state `ψ` on `A₀ × A'` and
channel `N : L(A') → L(B)`, there exists a pure unit state `φ` on `A' × A'` (so `|A| = |A'|`)
with identical `A'`-marginal and identical output entropy `S((id ⊗ N)(|φ⟩⟨φ|))`. -/
theorem exists_equalDim_purification
    {ιA₀ ιA ιB : Type*} [Fintype ιA₀] [DecidableEq ιA₀]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (N : QuantumChannel ιA ιB) (ψ : EuclideanSpace ℂ (ιA₀ × ιA)) (hψ : ‖ψ‖ = 1) :
    ∃ φ : EuclideanSpace ℂ (ιA × ιA), ‖φ‖ = 1 ∧
      Cslib.Quantum.partialTraceLeft (pureState φ) =
        Cslib.Quantum.partialTraceLeft (pureState ψ) ∧
      Cslib.Quantum.vonNeumannEntropy (N.tensorIdLeft ιA (pureState φ)) =
        Cslib.Quantum.vonNeumannEntropy (N.tensorIdLeft ιA₀ (pureState ψ)) := by
  let M : Matrix ιA₀ ιA ℂ := Matrix.of fun a₀ a => ψ.ofLp (a₀, a)
  let G : Matrix ιA ιA ℂ := Mᴴ * M
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  let W : Matrix ιA ιA ℂ := hG.isHermitian.eigenvectorUnitary
  have hW_mem : W ∈ Matrix.unitaryGroup ιA ℂ := hG.isHermitian.eigenvectorUnitary.2
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_mem
  have hW'W : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_mem
  let ev : ιA → ℝ := hG.isHermitian.eigenvalues
  have hev_nonneg : ∀ i, 0 ≤ ev i := hG.eigenvalues_nonneg
  have hG_spec : G = W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ := by
    simpa [W, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hG.isHermitian.spectral_theorem
  have hWGW : Wᴴ * G * W = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    rw [hG_spec]
    calc
      Wᴴ * (W * Matrix.diagonal (fun i => (ev i : ℂ)) * Wᴴ) * W
          = (Wᴴ * W) * Matrix.diagonal (fun i => (ev i : ℂ)) * (Wᴴ * W) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (ev i : ℂ)) := by rw [hW'W, Matrix.one_mul, Matrix.mul_one]
  let φ : EuclideanSpace ℂ (ιA × ιA) :=
    WithLp.toLp 2 fun p => (Real.sqrt (ev p.1) : ℂ) * star (W p.2 p.1)
  have hptL_ψ (a₁ a₂ : ιA) : Cslib.Quantum.partialTraceLeft (pureState ψ) a₁ a₂ = G a₂ a₁ := by
    rw [Cslib.Quantum.partialTraceLeft_apply]
    simp only [G, Matrix.mul_apply, conjTranspose_apply, M, Matrix.of_apply, pureState_apply]
    exact sum_congr rfl fun a₀ _ => mul_comm _ _
  have hptL_φ (a₁ a₂ : ιA) : Cslib.Quantum.partialTraceLeft (pureState φ) a₁ a₂ = G a₂ a₁ := by
    rw [Cslib.Quantum.partialTraceLeft_apply, hG_spec, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal]
    simp only [pureState_apply, φ, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    have hsq : (Real.sqrt (ev i) : ℂ) * (Real.sqrt (ev i) : ℂ) = (ev i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nonneg i)]
    calc
      (Real.sqrt (ev i) : ℂ) * (starRingEnd ℂ) (W a₁ i) *
          ((Real.sqrt (ev i) : ℂ) * W a₂ i)
          = W a₂ i * ((Real.sqrt (ev i) : ℂ) * (Real.sqrt (ev i) : ℂ)) *
              (starRingEnd ℂ) (W a₁ i) := by ring
      _ = W a₂ i * (ev i : ℂ) * (starRingEnd ℂ) (W a₁ i) := by rw [hsq]
      _ = W a₂ i * (ev i : ℂ) * Wᴴ i a₁ := rfl
  have hptL : Cslib.Quantum.partialTraceLeft (pureState φ) =
      Cslib.Quantum.partialTraceLeft (pureState ψ) := by
    ext a₁ a₂; rw [hptL_φ, hptL_ψ]
  have hφ_norm : ‖φ‖ = 1 := by
    have htr : (pureState φ).trace = (pureState ψ).trace := by
      calc
        (pureState φ).trace = (Cslib.Quantum.partialTraceLeft (pureState φ)).trace := by
          simp only [Matrix.trace, diag_apply, Cslib.Quantum.partialTraceLeft_apply,
            Fintype.sum_prod_type_right]
        _ = (Cslib.Quantum.partialTraceLeft (pureState ψ)).trace := by rw [hptL]
        _ = (pureState ψ).trace := by
          simp only [Matrix.trace, diag_apply, Cslib.Quantum.partialTraceLeft_apply,
            Fintype.sum_prod_type_right]
    have hsqφ : (‖φ‖ ^ 2 : ℝ) = ((pureState φ).trace).re := by
      rw [EuclideanSpace.norm_sq_eq, Matrix.trace, Complex.re_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [diag_apply, pureState_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hsqψ : (‖ψ‖ ^ 2 : ℝ) = ((pureState ψ).trace).re := by
      rw [EuclideanSpace.norm_sq_eq, Matrix.trace, Complex.re_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [diag_apply, pureState_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hsq : ‖φ‖ ^ 2 = 1 := by rw [hsqφ, htr, ← hsqψ, hψ, one_pow]
    nlinarith [norm_nonneg φ]
  let S := {i : ιA // 0 < ev i}
  let χ : EuclideanSpace ℂ (S × ιA) :=
    WithLp.toLp 2 fun p => (Real.sqrt (ev p.1.1) : ℂ) * star (W p.2 p.1.1)
  let V₂ : Matrix ιA S ℂ := Matrix.of fun k i => if k = i.1 then 1 else 0
  have hV₂ : V₂ᴴ * V₂ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i.1]
    · by_cases hij : i = j
      · subst hij; simp [V₂, conjTranspose_apply]
      · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [V₂, conjTranspose_apply, hij, hne]
    · intro k _ hk; simp [V₂, conjTranspose_apply, hk]
    · simp
  have hφ_eq : pureState φ = (V₂ ⊗ₖ (1 : Matrix ιA ιA ℂ)) * pureState χ *
      (V₂ ⊗ₖ (1 : Matrix ιA ιA ℂ))ᴴ := by
    have hvec (k a : ιA) :
        ∑ i : S, V₂ k i * χ.ofLp (i, a) = φ.ofLp (k, a) := by
      by_cases hpos : 0 < ev k
      · rw [Finset.sum_eq_single ⟨k, hpos⟩]
        · simp [V₂, χ, φ]
        · intro i _ hi
          have hne : k ≠ i.1 := fun h => hi (Subtype.ext h.symm)
          simp [V₂, hne]
        · simp
      · have h0 : ev k = 0 := le_antisymm (not_lt.mp hpos) (hev_nonneg k)
        have hL : ∑ i : S, V₂ k i * χ.ofLp (i, a) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hne : k ≠ i.1 := fun h => hpos (h ▸ i.2)
            simp [V₂, hne]
        rw [hL]
        simp [φ, h0]
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
    rw [pureState_apply, ← hvec k₁ a₁, ← hvec k₂ a₂]
    simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, pureState_apply]
    symm
    calc
      ∑ i₂ : S, ∑ a' : ιA, (∑ i₁ : S, ∑ a'' : ιA,
          V₂ k₁ i₁ * (if a₁ = a'' then (1 : ℂ) else 0) *
            (χ.ofLp (i₁, a'') * star (χ.ofLp (i₂, a')))) *
          star (V₂ k₂ i₂ * (if a₂ = a' then (1 : ℂ) else 0))
          = ∑ i₂ : S, (∑ i₁ : S, V₂ k₁ i₁ * χ.ofLp (i₁, a₁)) *
              star (V₂ k₂ i₂ * χ.ofLp (i₂, a₂)) := by
            refine sum_congr rfl fun i₂ _ => ?_
            rw [Finset.sum_eq_single a₂]
            · simp only [ite_true, mul_one, star_mul', Finset.sum_mul]
              refine sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_eq_single a₁]
              · simp only [ite_true, mul_one]; ring
              · intro a'' _ ha''; simp [Ne.symm ha'']
              · simp
            · intro a' _ ha'; simp [Ne.symm ha']
            · simp
      _ = (∑ i₁ : S, V₂ k₁ i₁ * χ.ofLp (i₁, a₁)) *
            star (∑ i₂ : S, V₂ k₂ i₂ * χ.ofLp (i₂, a₂)) := by
            rw [star_sum, ← Finset.mul_sum]
  let V₁ : Matrix ιA₀ S ℂ :=
    Matrix.of fun a₀ i => ((Real.sqrt (ev i.1) : ℂ)⁻¹) * ∑ a : ιA, M a₀ a * W a i.1
  have hV₁ : V₁ᴴ * V₁ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsi : (Real.sqrt (ev i.1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr i.2).ne'
    have hsum := sum_star_mul_sum_eq_gram M W i.1 j.1
    have hcalc : ∑ a₀ : ιA₀, V₁ᴴ i a₀ * V₁ a₀ j =
        ((Real.sqrt (ev i.1) : ℂ)⁻¹ * (Real.sqrt (ev j.1) : ℂ)⁻¹) * (Wᴴ * G * W) i.1 j.1 := by
      rw [← hsum, Finset.mul_sum]
      refine sum_congr rfl fun a₀ _ => ?_
      simp only [V₁, conjTranspose_apply, Matrix.of_apply, star_mul', star_inv₀,
        Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hcalc, hWGW, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hsq : (Real.sqrt (ev i.1) : ℂ) * (Real.sqrt (ev i.1) : ℂ) = (ev i.1 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt i.2.le]
      rw [← hsq]; field_simp [hsi]
    · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hne]
  have hMW_zero (i : ιA) (hi0 : ev i = 0) (a₀ : ιA₀) : ∑ a : ιA, M a₀ a * W a i = 0 := by
    have hnorm0 : ∑ b₀ : ιA₀, ‖∑ a : ιA, M b₀ a * W a i‖ ^ 2 = 0 := by
      have hC : (∑ b₀ : ιA₀, star (∑ a₁ : ιA, M b₀ a₁ * W a₁ i) *
          (∑ a₂ : ιA, M b₀ a₂ * W a₂ i)) = 0 := by
        rw [sum_star_mul_sum_eq_gram M W i i]
        change (Wᴴ * G * W) i i = 0
        rw [hWGW, Matrix.diagonal_apply_eq, hi0]
        simp
      have hre : (∑ b₀ : ιA₀, star (∑ a₁ : ιA, M b₀ a₁ * W a₁ i) *
          (∑ a₂ : ιA, M b₀ a₂ * W a₂ i)).re = 0 := by rw [hC, Complex.zero_re]
      rw [Complex.re_sum] at hre
      rw [← hre]
      refine sum_congr rfl fun b₀ _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hsq0 : ‖∑ a : ιA, M a₀ a * W a i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hnorm0 a₀ (Finset.mem_univ a₀)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hψ_eq : pureState ψ = (V₁ ⊗ₖ (1 : Matrix ιA ιA ℂ)) * pureState χ *
      (V₁ ⊗ₖ (1 : Matrix ιA ιA ℂ))ᴴ := by
    have hvec (a₀ : ιA₀) (a' : ιA) :
        ∑ i : S, V₁ a₀ i * χ.ofLp (i, a') = ψ.ofLp (a₀, a') := by
      have hterm (i : S) :
          V₁ a₀ i * χ.ofLp (i, a') = (∑ a₁ : ιA, M a₀ a₁ * W a₁ i.1) * star (W a' i.1) := by
        have hsi : (Real.sqrt (ev i.1) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr i.2).ne'
        simp only [V₁, Matrix.of_apply, χ]
        field_simp [hsi]
      simp_rw [hterm]
      have hsub : ∑ i : S, (∑ a₁ : ιA, M a₀ a₁ * W a₁ i.1) * star (W a' i.1) =
          ∑ i : ιA, (∑ a₁ : ιA, M a₀ a₁ * W a₁ i) * star (W a' i) := by
        calc
          ∑ i : S, (∑ a₁ : ιA, M a₀ a₁ * W a₁ i.1) * star (W a' i.1)
              = ∑ i ∈ Finset.univ.filter (fun i : ιA => 0 < ev i),
                  (∑ a₁ : ιA, M a₀ a₁ * W a₁ i) * star (W a' i) :=
                Finset.sum_bij (fun i _ => i.1)
                  (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
          _ = _ := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
                rw [hMW_zero i (le_antisymm hi (hev_nonneg i)) a₀, zero_mul]
      rw [hsub]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hWW' : ∀ a₁ : ιA, ∑ i : ιA, M a₀ a₁ * W a₁ i * star (W a' i) =
          M a₀ a₁ * (W * Wᴴ) a₁ a' := fun a₁ => by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [conjTranspose_apply]; ring
      simp_rw [hWW', hWW, Matrix.one_apply]
      rw [Finset.sum_eq_single a']
      · simp [M]
      · intro a₁ _ ha₁; simp [ha₁]
      · simp
    ext ⟨a₀₁, a₁⟩ ⟨a₀₂, a₂⟩
    rw [pureState_apply, ← hvec a₀₁ a₁, ← hvec a₀₂ a₂]
    simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, pureState_apply]
    symm
    calc
      ∑ i₂ : S, ∑ a' : ιA, (∑ i₁ : S, ∑ a'' : ιA,
          V₁ a₀₁ i₁ * (if a₁ = a'' then (1 : ℂ) else 0) *
            (χ.ofLp (i₁, a'') * star (χ.ofLp (i₂, a')))) *
          star (V₁ a₀₂ i₂ * (if a₂ = a' then (1 : ℂ) else 0))
          = ∑ i₂ : S, (∑ i₁ : S, V₁ a₀₁ i₁ * χ.ofLp (i₁, a₁)) *
              star (V₁ a₀₂ i₂ * χ.ofLp (i₂, a₂)) := by
            refine sum_congr rfl fun i₂ _ => ?_
            rw [Finset.sum_eq_single a₂]
            · simp only [ite_true, mul_one, star_mul', Finset.sum_mul]
              refine sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_eq_single a₁]
              · simp only [ite_true, mul_one]; ring
              · intro a'' _ ha''; simp [Ne.symm ha'']
              · simp
            · intro a' _ ha'; simp [Ne.symm ha']
            · simp
      _ = (∑ i₁ : S, V₁ a₀₁ i₁ * χ.ofLp (i₁, a₁)) *
            star (∑ i₂ : S, V₁ a₀₂ i₂ * χ.ofLp (i₂, a₂)) := by
            rw [star_sum, ← Finset.mul_sum]
  have hV₁I : (V₁ ⊗ₖ (1 : Matrix ιB ιB ℂ))ᴴ * (V₁ ⊗ₖ (1 : Matrix ιB ιB ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hV₁, Matrix.one_mul,
      one_kronecker_one]
  have hV₂I : (V₂ ⊗ₖ (1 : Matrix ιB ιB ℂ))ᴴ * (V₂ ⊗ₖ (1 : Matrix ιB ιB ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hV₂, Matrix.one_mul,
      one_kronecker_one]
  have hχ_herm : (N.tensorIdLeft S (pureState χ)).IsHermitian :=
    ((N.tensorIdLeft S).apply_posSemidef (posSemidef_pureState χ)).isHermitian
  refine ⟨φ, hφ_norm, hptL, ?_⟩
  rw [hφ_eq, hψ_eq, tensorIdLeft_conj_left N V₂, tensorIdLeft_conj_left N V₁,
    vonNeumannEntropy_conj_isometry hV₂I hχ_herm, vonNeumannEntropy_conj_isometry hV₁I hχ_herm]

/-- Spectral decomposition of a density matrix into a finite ensemble of pure states. -/
theorem exists_spectral_pure_ensemble {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ (lam : ι → ℝ) (ψ : ι → EuclideanSpace ℂ ι),
      (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, ‖ψ k‖ = 1) ∧
      ρ = ∑ k, (lam k : ℝ) • pureState (ψ k) := by
  classical
  let U : Matrix ι ι ℂ := hρ.posSemidef.isHermitian.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := hρ.posSemidef.isHermitian.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let lam : ι → ℝ := hρ.posSemidef.isHermitian.eigenvalues
  let ψ (k : ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => U i k
  refine ⟨lam, ψ, hρ.posSemidef.eigenvalues_nonneg, ?_, ?_, ?_⟩
  · have htr := hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr.symm
    simpa [Complex.re_sum] using hre
  · intro k
    have hsq : ‖ψ k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hkk := congrFun (congrFun hU'U k) k
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hkk
      have hre := congrArg Complex.re hkk
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine sum_congr rfl fun i _ => ?_
      change ‖U i k‖ ^ 2 = ((starRingEnd ℂ) (U i k) * U i k).re
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    nlinarith [norm_nonneg (ψ k)]
  · ext i j
    have hspec := congrFun (congrFun hρ.posSemidef.isHermitian.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at hspec
    rw [hspec, Matrix.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.smul_apply, Complex.real_smul, pureState_apply]
    simp only [U, lam, ψ, Matrix.star_eq_conjTranspose, conjTranspose_apply, Function.comp_apply]
    change U i k * (lam k : ℂ) * star (U j k) = (lam k : ℂ) * (U i k * star (U j k))
    ring

/-- Lower bound `-S(A)_ρ ≤ S(A | B)_ρ` from Araki–Lieb. -/
theorem neg_entropy_le_condEntropy {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    -Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) ≤ condEntropy ρ := by
  have hal := vonNeumannEntropy_arakiLieb hρ
  rw [condEntropy_eq_sub]
  linarith

/-- Mutual information of a product state `ρ₁ ⊗ₖ ρ₂` is zero. -/
theorem mutualInfo_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ₁ : Matrix ι ι ℂ} {ρ₂ : Matrix κ κ ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) :
    mutualInfo (ρ₁ ⊗ₖ ρ₂) = 0 := by
  rw [mutualInfo_eq, vonNeumannEntropy_kronecker hρ₁ hρ₂]
  have hR : Cslib.Quantum.partialTraceRight (ρ₁ ⊗ₖ ρ₂) = ρ₁ := by
    ext i₁ i₂
    rw [Cslib.Quantum.partialTraceRight_apply]
    simp only [kroneckerMap_apply, ← Finset.mul_sum]
    simpa [Matrix.trace, diag_apply] using congrArg (ρ₁ i₁ i₂ * ·) hρ₂.trace_eq_one
  have hL : Cslib.Quantum.partialTraceLeft (ρ₁ ⊗ₖ ρ₂) = ρ₂ := by
    ext k₁ k₂
    rw [Cslib.Quantum.partialTraceLeft_apply]
    simp only [kroneckerMap_apply, ← Finset.sum_mul]
    simpa [Matrix.trace, diag_apply] using congrArg (· * ρ₂ k₁ k₂) hρ₁.trace_eq_one
  rw [hR, hL]; ring

end Helpers

/-! ### Classical–quantum channel outputs and one-shot rate region -/

section RateRegion

private def cqCohEquiv (U A B : Type*) : ((U × A) × B) ≃ (A × (B × U)) where
  toFun := fun ⟨⟨u, a⟩, b⟩ => ⟨a, ⟨b, u⟩⟩
  invFun := fun ⟨a, ⟨b, u⟩⟩ => ⟨⟨u, a⟩, b⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl

private def cqUBEquiv (U A B : Type*) : ((U × A) × B) ≃ ((U × B) × A) where
  toFun := fun ⟨⟨u, a⟩, b⟩ => ⟨⟨u, b⟩, a⟩
  invFun := fun ⟨⟨u, b⟩, a⟩ => ⟨⟨u, a⟩, b⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Classical–quantum channel output state
`σ^{UAB} = ∑_u p(u) |u⟩⟨u|^U ⊗ (id_A ⊗ N)(|φ_u⟩⟨φ_u|^{AA'})` (`eq:sigma`, `main.tex:514`)
with `|A| = |A'|` (specifically `A = ιA`), grouped as `(U × ιA) × ιB`. -/
def cqChannelOutput {ιA ιB U : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [DecidableEq U]
    (N : QuantumChannel ιA ιB) (p : U → ℝ) (φ : U → EuclideanSpace ℂ (ιA × ιA)) :
    Matrix ((U × ιA) × ιB) ((U × ιA) × ιB) ℂ :=
  Matrix.reindex (Equiv.prodAssoc U ιA ιB).symm (Equiv.prodAssoc U ιA ιB).symm
    (blockDiagState p fun u => N.tensorIdLeft ιA (pureState (φ u)))

/-- Coherent information `I(A ⟩ B U)_σ` for a tripartite state `σ` on `(U × A) × B`. -/
def cqCoherentInfo {U A B : Type*} [Fintype U] [DecidableEq U]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (σ : Matrix ((U × A) × B) ((U × A) × B) ℂ) : ℝ :=
  coherentInfo (Matrix.reindex (cqCohEquiv U A B) (cqCohEquiv U A B) σ)

/-- Bipartite `U × B` marginal `σ^{UB}` obtained by tracing out `A` from `σ` on `(U × A) × B`. -/
def cqMarginalUB {U A B : Type*} [Fintype A]
    (σ : Matrix ((U × A) × B) ((U × A) × B) ℂ) : Matrix (U × B) (U × B) ℂ :=
  Cslib.Quantum.partialTraceRight (Matrix.reindex (cqUBEquiv U A B) (cqUBEquiv U A B) σ)

theorem cqMarginalUB_apply {U A B : Type*} [Fintype A]
    (σ : Matrix ((U × A) × B) ((U × A) × B) ℂ) (u₁ u₂ : U) (b₁ b₂ : B) :
    cqMarginalUB σ (u₁, b₁) (u₂, b₂) = ∑ a : A, σ ((u₁, a), b₁) ((u₂, a), b₂) := by
  simp [cqMarginalUB, cqUBEquiv, Cslib.Quantum.partialTraceRight_apply]

theorem cqChannelOutput_apply {ιA ιB U : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [DecidableEq U]
    (N : QuantumChannel ιA ιB) (p : U → ℝ) (φ : U → EuclideanSpace ℂ (ιA × ιA))
    (u₁ u₂ : U) (a₁ a₂ : ιA) (b₁ b₂ : ιB) :
    cqChannelOutput N p φ ((u₁, a₁), b₁) ((u₂, a₂), b₂) =
      if u₁ = u₂ then (p u₁ : ℂ) * N.tensorIdLeft ιA (pureState (φ u₁)) (a₁, b₁) (a₂, b₂)
      else 0 := by
  simp [cqChannelOutput, blockDiagState_apply]

theorem partialTraceLeft_cqMarginalUB {U A B : Type*} [Fintype U] [Fintype A]
    (σ : Matrix ((U × A) × B) ((U × A) × B) ℂ) :
    Cslib.Quantum.partialTraceLeft (cqMarginalUB σ) = Cslib.Quantum.partialTraceLeft σ := by
  ext b₁ b₂
  simp [Cslib.Quantum.partialTraceLeft_apply, cqMarginalUB_apply, Fintype.sum_prod_type]

theorem partialTraceLeft_cqChannelOutput {ιA ιB U : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype U] [DecidableEq U]
    (N : QuantumChannel ιA ιB) (p : U → ℝ) (φ : U → EuclideanSpace ℂ (ιA × ιA)) :
    Cslib.Quantum.partialTraceLeft (cqChannelOutput N p φ) =
      N (∑ u : U, p u • Cslib.Quantum.partialTraceLeft (pureState (φ u))) := by
  ext b₁ b₂
  rw [Cslib.Quantum.partialTraceLeft_apply, Fintype.sum_prod_type, N.map_sum, Matrix.sum_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [N.map_real_smul, Matrix.smul_apply, Complex.real_smul]
  simp_rw [cqChannelOutput_apply, ite_true, ← Finset.mul_sum]
  congr 1
  simp_rw [QuantumChannel.tensorIdLeft_apply]
  rw [← Matrix.sum_apply, ← N.map_sum]
  congr 2; ext a₁ a₂; simp [Cslib.Quantum.partialTraceLeft_apply, matrixBlock_apply]

theorem partialTraceRight_cqChannelOutput {ιA ιB U : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [DecidableEq U]
    (N : QuantumChannel ιA ιB) (p : U → ℝ) (φ : U → EuclideanSpace ℂ (ιA × ιA)) :
    Cslib.Quantum.partialTraceRight (cqChannelOutput N p φ) =
      blockDiagState p fun u => Cslib.Quantum.partialTraceRight (pureState (φ u)) := by
  ext ⟨u₁, a₁⟩ ⟨u₂, a₂⟩
  rw [Cslib.Quantum.partialTraceRight_apply, blockDiagState_apply]
  simp_rw [cqChannelOutput_apply]
  by_cases hu : u₁ = u₂
  · subst hu
    simp only [ite_true, ← Finset.mul_sum]
    congr 1
    have h := congrFun (congrFun (N.partialTraceRight_tensorIdLeft (pureState (φ u₁))) a₁) a₂
    simpa [Cslib.Quantum.partialTraceRight_apply] using h
  · simp [hu]

theorem cqMarginalUB_cqChannelOutput {ιA ιB U : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [DecidableEq U]
    (N : QuantumChannel ιA ιB) (p : U → ℝ) (φ : U → EuclideanSpace ℂ (ιA × ιA)) :
    cqMarginalUB (cqChannelOutput N p φ) =
      blockDiagState p fun u => N (Cslib.Quantum.partialTraceLeft (pureState (φ u))) := by
  ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
  rw [cqMarginalUB_apply, blockDiagState_apply]
  simp_rw [cqChannelOutput_apply]
  by_cases hu : u₁ = u₂
  · subst hu
    simp only [ite_true, ← Finset.mul_sum]
    congr 1
    simp_rw [QuantumChannel.tensorIdLeft_apply]
    rw [← Matrix.sum_apply, ← N.map_sum]
    congr 2; ext a₁ a₂; simp [Cslib.Quantum.partialTraceLeft_apply, matrixBlock_apply]
  · simp [hu]

theorem vonNeumannEntropy_cqChannelOutput {ιA ιB U : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype U] [DecidableEq U]
    (N : QuantumChannel ιA ιB) {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {φ : U → EuclideanSpace ℂ (ιA × ιA)} (hφ : ∀ u, ‖φ u‖ = 1) :
    Cslib.Quantum.vonNeumannEntropy (cqChannelOutput N p φ) =
      (∑ u : U, Real.negMulLog (p u)) / Real.log 2 +
        ∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy
          (N.tensorIdLeft ιA (pureState (φ u))) := by
  have hd : IsDensityMatrix
      (blockDiagState p fun u => N.tensorIdLeft ιA (pureState (φ u))) :=
    isDensityMatrix_blockDiagState hp0 hp1 fun u =>
      (N.tensorIdLeft ιA).apply_isDensityMatrix (isDensityMatrix_pureState (hφ u))
  rw [cqChannelOutput, vonNeumannEntropy_reindex (Equiv.prodAssoc U ιA ιB).symm
    hd.posSemidef.isHermitian,
    vonNeumannEntropy_blockDiagState p fun u =>
      (N.tensorIdLeft ιA).apply_isDensityMatrix (isDensityMatrix_pureState (hφ u))]

theorem isDensityMatrix_cqChannelOutput {ιA ιB U : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype U] [DecidableEq U]
    (N : QuantumChannel ιA ιB) {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {φ : U → EuclideanSpace ℂ (ιA × ιA)} (hφ : ∀ u, ‖φ u‖ = 1) :
    IsDensityMatrix (cqChannelOutput N p φ) :=
  isDensityMatrix_reindex _ (isDensityMatrix_blockDiagState hp0 hp1 fun u =>
    (N.tensorIdLeft ιA).apply_isDensityMatrix (isDensityMatrix_pureState (hφ u)))

theorem cqCoherentInfo_eq_sub {U A B : Type*} [Fintype U] [DecidableEq U]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {σ : Matrix ((U × A) × B) ((U × A) × B) ℂ} (hσ : IsDensityMatrix σ) :
    cqCoherentInfo σ =
      Cslib.Quantum.vonNeumannEntropy (cqMarginalUB σ) - Cslib.Quantum.vonNeumannEntropy σ := by
  simp only [cqCoherentInfo, coherentInfo_eq_sub]
  rw [vonNeumannEntropy_reindex (cqCohEquiv U A B) hσ.posSemidef.isHermitian]
  congr 1
  let eSw : (B × U) ≃ (U × B) := Equiv.prodComm B U
  have hEq : Matrix.reindex eSw eSw
      (Cslib.Quantum.partialTraceLeft (Matrix.reindex (cqCohEquiv U A B) (cqCohEquiv U A B) σ)) =
      cqMarginalUB σ := by
    ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
    simp [cqMarginalUB, cqCohEquiv, cqUBEquiv, Cslib.Quantum.partialTraceLeft_apply,
      Cslib.Quantum.partialTraceRight_apply, eSw]
  rw [← hEq, vonNeumannEntropy_reindex eSw
    ((isDensityMatrix_reindex (cqCohEquiv U A B) hσ).partialTraceLeft.posSemidef.isHermitian)]

/-- The one-shot weak converse rate region `𝓡^{(1)}(𝓝)` (`eq:rate-region-general`,
`main.tex:612-617`), parameterized by finite classical alphabets `U = Fin k` and pure states
`φ_u^{AA'}` with `|A| = |A'|`. -/
@[expose] def oneShotRateRegion {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (N : QuantumChannel ιA ιB) : Set (ℝ × ℝ × ℝ) :=
  { r | ∃ (k : ℕ) (p : Fin k → ℝ) (φ : Fin k → EuclideanSpace ℂ (ιA × ιA)),
      (∀ u, 0 ≤ p u) ∧ (∑ u, p u = 1) ∧ (∀ u, ‖φ u‖ = 1) ∧
      let σ := cqChannelOutput N p φ
      r.1 + 2 * r.2.1 ≤ mutualInfo σ ∧
      r.2.1 - r.2.2 ≤ cqCoherentInfo σ ∧
      r.1 + r.2.1 - r.2.2 ≤ mutualInfo (cqMarginalUB σ) + cqCoherentInfo σ }

theorem cqChannelOutput_info_reindex {ιA ιB U₁ U₂ : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂]
    (N : QuantumChannel ιA ιB) (eU : U₁ ≃ U₂) (p : U₁ → ℝ)
    (φ : U₁ → EuclideanSpace ℂ (ιA × ιA))
    (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1) (hφ : ∀ u, ‖φ u‖ = 1) :
    let σ₁ := cqChannelOutput N p φ
    let σ₂ := cqChannelOutput N (p ∘ eU.symm) (φ ∘ eU.symm)
    mutualInfo σ₁ = mutualInfo σ₂ ∧
      cqCoherentInfo σ₁ = cqCoherentInfo σ₂ ∧
      mutualInfo (cqMarginalUB σ₁) = mutualInfo (cqMarginalUB σ₂) := by
  intro σ₁ σ₂
  have hσ₁ := isDensityMatrix_cqChannelOutput N hp0 hp1 hφ
  let eTot : ((U₁ × ιA) × ιB) ≃ ((U₂ × ιA) × ιB) :=
    (eU.prodCongr (Equiv.refl ιA)).prodCongr (Equiv.refl ιB)
  have hre : Matrix.reindex eTot eTot σ₁ = σ₂ := by
    ext ⟨⟨u₂, a₁⟩, b₁⟩ ⟨⟨u₂', a₂⟩, b₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, σ₁, σ₂, cqChannelOutput,
      blockDiagState_apply, Equiv.prodAssoc_apply, Equiv.symm_symm, eTot, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.refl_symm, Function.comp_apply]
    by_cases h : eU.symm u₂ = eU.symm u₂'
    · have h2 : u₂ = u₂' := eU.symm.injective h
      subst h2; simp
    · have h2 : u₂ ≠ u₂' := fun heq => h (congrArg eU.symm heq)
      simp [h, h2]
  have hσ₂ : IsDensityMatrix σ₂ := hre ▸ isDensityMatrix_reindex eTot hσ₁
  have hS : Cslib.Quantum.vonNeumannEntropy σ₁ = Cslib.Quantum.vonNeumannEntropy σ₂ := by
    rw [← hre, vonNeumannEntropy_reindex eTot hσ₁.posSemidef.isHermitian]
  have hL : Cslib.Quantum.partialTraceLeft σ₁ = Cslib.Quantum.partialTraceLeft σ₂ := by
    ext b₁ b₂
    rw [← hre, Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceLeft_apply]
    exact ((eU.prodCongr (Equiv.refl ιA)).symm.sum_comp
      fun p => σ₁ (p, b₁) (p, b₂)).symm
  have hR : Matrix.reindex (eU.prodCongr (Equiv.refl ιA)) (eU.prodCongr (Equiv.refl ιA))
      (Cslib.Quantum.partialTraceRight σ₁) = Cslib.Quantum.partialTraceRight σ₂ := by
    ext ⟨u₂, a₁⟩ ⟨u₂', a₂⟩
    rw [← hre]
    simp [Cslib.Quantum.partialTraceRight_apply, eTot]
  have hSR : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σ₁) =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σ₂) := by
    rw [← hR, vonNeumannEntropy_reindex _ hσ₁.partialTraceRight.posSemidef.isHermitian]
  have hUB : Matrix.reindex (eU.prodCongr (Equiv.refl ιB)) (eU.prodCongr (Equiv.refl ιB))
      (cqMarginalUB σ₁) = cqMarginalUB σ₂ := by
    ext ⟨u₂, b₁⟩ ⟨u₂', b₂⟩
    rw [← hre]
    simp [cqMarginalUB, cqUBEquiv, Cslib.Quantum.partialTraceRight_apply, eTot]
  have hSUB : Cslib.Quantum.vonNeumannEntropy (cqMarginalUB σ₁) =
      Cslib.Quantum.vonNeumannEntropy (cqMarginalUB σ₂) := by
    have hd : IsDensityMatrix (cqMarginalUB σ₁) := (isDensityMatrix_reindex _ hσ₁).partialTraceRight
    rw [← hUB, vonNeumannEntropy_reindex _ hd.posSemidef.isHermitian]
  have hSU : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight (cqMarginalUB σ₁)) =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight (cqMarginalUB σ₂)) := by
    have hd : IsDensityMatrix (cqMarginalUB σ₁) := (isDensityMatrix_reindex _ hσ₁).partialTraceRight
    have hUeq : Matrix.reindex eU eU (Cslib.Quantum.partialTraceRight (cqMarginalUB σ₁)) =
        Cslib.Quantum.partialTraceRight (cqMarginalUB σ₂) := by
      ext u₂ u₂'
      rw [← hUB]
      simp [Cslib.Quantum.partialTraceRight_apply]
    rw [← hUeq, vonNeumannEntropy_reindex eU hd.partialTraceRight.posSemidef.isHermitian]
  have hSB_UB : Cslib.Quantum.partialTraceLeft (cqMarginalUB σ₁) =
      Cslib.Quantum.partialTraceLeft (cqMarginalUB σ₂) := by
    ext b₁ b₂
    rw [← hUB, Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceLeft_apply]
    exact (eU.symm.sum_comp fun u => cqMarginalUB σ₁ (u, b₁) (u, b₂)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [mutualInfo_eq, mutualInfo_eq, hSR, hL, hS]
  · rw [cqCoherentInfo_eq_sub hσ₁, cqCoherentInfo_eq_sub hσ₂, hSUB, hS]
  · rw [mutualInfo_eq, mutualInfo_eq, hSU, hSB_UB, hSUB]

/-- **Ensemble purification and dimension compression**: given any classical–quantum channel output
`σ₀ = ∑_{u₀} p₀(u₀) |u₀⟩⟨u₀| ⊗ (id_{A₀} ⊗ N)(ω_{u₀})` with arbitrary mixed inputs `ω_{u₀}` on
`A₀ × A'`, there exists a finite pure-state ensemble `(Fin k, p, φ)` with `φ_u` on `A' × A'`
(`|A| = |A'|`) whose output `σ = cqChannelOutput N p φ` simultaneously dominates all three
converse quantities `I(UA:B)`, `I(A⟩BU)`, and `I(U:B) + I(A⟩BU)`. -/
theorem exists_pure_ensemble_improvement
    {ιA₀ ιA ιB U₀ : Type*} [Fintype ιA₀] [DecidableEq ιA₀]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype U₀] [DecidableEq U₀]
    (N : QuantumChannel ιA ιB)
    {p₀ : U₀ → ℝ} (hp₀0 : ∀ u, 0 ≤ p₀ u) (hp₀1 : ∑ u, p₀ u = 1)
    {ω : U₀ → Matrix (ιA₀ × ιA) (ιA₀ × ιA) ℂ} (hω : ∀ u, IsDensityMatrix (ω u)) :
    let σ₀ : Matrix ((U₀ × ιA₀) × ιB) ((U₀ × ιA₀) × ιB) ℂ :=
      Matrix.reindex (Equiv.prodAssoc U₀ ιA₀ ιB).symm (Equiv.prodAssoc U₀ ιA₀ ιB).symm
        (blockDiagState p₀ fun u => N.tensorIdLeft ιA₀ (ω u))
    ∃ (k : ℕ) (p : Fin k → ℝ) (φ : Fin k → EuclideanSpace ℂ (ιA × ιA)),
      (∀ u, 0 ≤ p u) ∧ (∑ u, p u = 1) ∧ (∀ u, ‖φ u‖ = 1) ∧
      let σ := cqChannelOutput N p φ
      mutualInfo σ₀ ≤ mutualInfo σ ∧
      cqCoherentInfo σ₀ ≤ cqCoherentInfo σ ∧
      mutualInfo (cqMarginalUB σ₀) + cqCoherentInfo σ₀ ≤
        mutualInfo (cqMarginalUB σ) + cqCoherentInfo σ := by
  intro σ₀
  -- Step 1: Spectral decomposition of each `ω u₀` into pure states `ψ u₀ k` on `ιA₀ × ιA`.
  choose lam ψ hlam0 hlam1 hψnorm hω_eq using fun u₀ => exists_spectral_pure_ensemble (hω u₀)
  let K := ιA₀ × ιA
  let U := U₀ × K
  let p₁ : U → ℝ := fun u => p₀ u.1 * lam u.1 u.2
  have hp₁0 : ∀ u, 0 ≤ p₁ u := fun u => mul_nonneg (hp₀0 u.1) (hlam0 u.1 u.2)
  have hσ₀_dens : IsDensityMatrix σ₀ :=
    isDensityMatrix_reindex _ (isDensityMatrix_blockDiagState hp₀0 hp₀1 fun u =>
      (N.tensorIdLeft ιA₀).apply_isDensityMatrix (hω u))
  have hp₁1 : ∑ u : U, p₁ u = 1 := by
    rw [Fintype.sum_prod_type]
    exact (sum_congr rfl fun u₀ _ => by
      dsimp only [p₁]; rw [← Finset.mul_sum, hlam1, mul_one]).trans hp₀1
  let σ₁ : Matrix ((U × ιA₀) × ιB) ((U × ιA₀) × ιB) ℂ :=
    Matrix.reindex (Equiv.prodAssoc U ιA₀ ιB).symm (Equiv.prodAssoc U ιA₀ ιB).symm
      (blockDiagState p₁ fun u => N.tensorIdLeft ιA₀ (pureState (ψ u.1 u.2)))
  have hσ₁_dens : IsDensityMatrix σ₁ :=
    isDensityMatrix_reindex _ (isDensityMatrix_blockDiagState hp₁0 hp₁1 fun u =>
      (N.tensorIdLeft ιA₀).apply_isDensityMatrix (isDensityMatrix_pureState (hψnorm u.1 u.2)))
  -- Tracing out `K` from `σ₁` recovers `σ₀` identically.
  let eTraceK : ((U × ιA₀) × ιB) ≃ (((U₀ × ιA₀) × ιB) × K) :=
    { toFun := fun ⟨⟨⟨u₀, k⟩, a₀⟩, b⟩ => ⟨⟨⟨u₀, a₀⟩, b⟩, k⟩
      invFun := fun ⟨⟨⟨u₀, a₀⟩, b⟩, k⟩ => ⟨⟨⟨u₀, k⟩, a₀⟩, b⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  have htraceK_UB : Cslib.Quantum.partialTraceRight (Matrix.reindex eTraceK eTraceK σ₁) = σ₀ := by
    ext ⟨⟨u₀, a₀₁⟩, b₁⟩ ⟨⟨u₀', a₀₂⟩, b₂⟩
    rw [Cslib.Quantum.partialTraceRight_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, σ₁, σ₀, eTraceK,
      Equiv.coe_fn_symm_mk, blockDiagState_apply, Equiv.prodAssoc_apply, Equiv.symm_symm]
    by_cases hu : u₀ = u₀'
    · subst hu
      simp only [ite_true, p₁]
      change ∑ k : K, ((p₀ u₀ * lam u₀ k : ℝ) : ℂ) *
          N.tensorIdLeft ιA₀ (pureState (ψ u₀ k)) (a₀₁, b₁) (a₀₂, b₂) =
        (p₀ u₀ : ℂ) * N.tensorIdLeft ιA₀ (ω u₀) (a₀₁, b₁) (a₀₂, b₂)
      have hN : N.tensorIdLeft ιA₀ (ω u₀) (a₀₁, b₁) (a₀₂, b₂) =
          ∑ k : K, (lam u₀ k : ℂ) *
            N.tensorIdLeft ιA₀ (pureState (ψ u₀ k)) (a₀₁, b₁) (a₀₂, b₂) := by
        rw [hω_eq u₀, (N.tensorIdLeft ιA₀).map_sum, Matrix.sum_apply]
        refine sum_congr rfl fun k _ => ?_
        rw [(N.tensorIdLeft ιA₀).map_real_smul, Matrix.smul_apply, Complex.real_smul]
      rw [hN, Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [Complex.ofReal_mul]; ring
    · simp only [hu, ite_false]
      exact Finset.sum_eq_zero fun k _ => by
        have hne : (u₀, k) ≠ (u₀', k) := fun h => hu (congrArg Prod.fst h)
        simp [hne]
  -- Compare `σ₀` vs `σ₁` via SSA / data processing (tracing out classical `K`).
  have h1_mi : mutualInfo σ₀ ≤ mutualInfo σ₁ := by
    let e₁ : ((U × ιA₀) × ιB) ≃ (ιB × ((U₀ × ιA₀) × K)) :=
      { toFun := fun ⟨⟨⟨u₀, k⟩, a₀⟩, b⟩ => ⟨b, ⟨⟨u₀, a₀⟩, k⟩⟩
        invFun := fun ⟨b, ⟨⟨u₀, a₀⟩, k⟩⟩ => ⟨⟨⟨u₀, k⟩, a₀⟩, b⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl }
    have hd1 : IsDensityMatrix (Matrix.reindex e₁ e₁ σ₁) := isDensityMatrix_reindex e₁ hσ₁_dens
    have hle := mutualInfo_partialTraceRight_le hd1.posSemidef
    have hLHS : mutualInfo (Cslib.Quantum.partialTraceRight
        (Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
          (Matrix.reindex e₁ e₁ σ₁))) = mutualInfo σ₀ := by
      have heq : Cslib.Quantum.partialTraceRight
          (Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
            (Matrix.reindex e₁ e₁ σ₁)) =
          Matrix.reindex (Equiv.prodComm (U₀ × ιA₀) ιB) (Equiv.prodComm (U₀ × ιA₀) ιB) σ₀ := by
        rw [← htraceK_UB]
        ext ⟨b₁, p₁'⟩ ⟨b₂, p₂'⟩
        simp [Cslib.Quantum.partialTraceRight_apply, e₁, eTraceK]
      rw [heq, mutualInfo_comm hσ₀_dens.posSemidef.isHermitian]
    have hRHS : mutualInfo (Matrix.reindex e₁ e₁ σ₁) = mutualInfo σ₁ := by
      let eSwapUK : ((U₀ × ιA₀) × K) ≃ (U × ιA₀) :=
        { toFun := fun ⟨⟨u₀, a₀⟩, k⟩ => ⟨⟨u₀, k⟩, a₀⟩
          invFun := fun ⟨⟨u₀, k⟩, a₀⟩ => ⟨⟨u₀, a₀⟩, k⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      let e₂ : (ιB × ((U₀ × ιA₀) × K)) ≃ (ιB × (U × ιA₀)) :=
        (Equiv.refl ιB).prodCongr eSwapUK
      have hcomm :
          Matrix.reindex (Equiv.prodComm (U × ιA₀) ιB) (Equiv.prodComm (U × ιA₀) ιB) σ₁ =
          Matrix.reindex e₂ e₂ (Matrix.reindex e₁ e₁ σ₁) := by
        ext ⟨b₁, ⟨⟨u₁, k₁⟩, a₁⟩⟩ ⟨b₂, ⟨⟨u₂, k₂⟩, a₂⟩⟩; rfl
      rw [← mutualInfo_comm hσ₁_dens.posSemidef.isHermitian, hcomm]
      have hS := vonNeumannEntropy_reindex e₂ hd1.posSemidef.isHermitian
      have hR : Cslib.Quantum.partialTraceRight (Matrix.reindex e₂ e₂ (Matrix.reindex e₁ e₁ σ₁)) =
          Cslib.Quantum.partialTraceRight (Matrix.reindex e₁ e₁ σ₁) := by
        ext b₁ b₂
        rw [Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceRight_apply]
        exact eSwapUK.symm.sum_comp fun p => Matrix.reindex e₁ e₁ σ₁ (b₁, p) (b₂, p)
      have hL : Matrix.reindex eSwapUK eSwapUK
          (Cslib.Quantum.partialTraceLeft (Matrix.reindex e₁ e₁ σ₁)) =
          Cslib.Quantum.partialTraceLeft (Matrix.reindex e₂ e₂ (Matrix.reindex e₁ e₁ σ₁)) := by
        ext ⟨u₁, a₁⟩ ⟨u₂, a₂⟩
        simp [Cslib.Quantum.partialTraceLeft_apply, e₂]
      rw [mutualInfo_eq, mutualInfo_eq, hS, hR, ← hL,
        vonNeumannEntropy_reindex eSwapUK hd1.partialTraceLeft.posSemidef.isHermitian]
    linarith
  have h1_coh : cqCoherentInfo σ₀ ≤ cqCoherentInfo σ₁ := by
    let e₁ : ((U × ιA₀) × ιB) ≃ (ιA₀ × ((ιB × U₀) × K)) :=
      { toFun := fun ⟨⟨⟨u₀, k⟩, a₀⟩, b⟩ => ⟨a₀, ⟨⟨b, u₀⟩, k⟩⟩
        invFun := fun ⟨a₀, ⟨⟨b, u₀⟩, k⟩⟩ => ⟨⟨⟨u₀, k⟩, a₀⟩, b⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl }
    have hd1 : IsDensityMatrix (Matrix.reindex e₁ e₁ σ₁) := isDensityMatrix_reindex e₁ hσ₁_dens
    have hle := coherentInfo_partialTraceRight_le hd1.posSemidef
    have hLHS : coherentInfo (Cslib.Quantum.partialTraceRight
        (Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
          (Matrix.reindex e₁ e₁ σ₁))) = cqCoherentInfo σ₀ := by
      congr 1
      rw [← htraceK_UB]
      ext ⟨a₁, b₁, u₁⟩ ⟨a₂, b₂, u₂⟩
      simp [Cslib.Quantum.partialTraceRight_apply, e₁, eTraceK, cqCohEquiv]
    have hRHS : coherentInfo (Matrix.reindex e₁ e₁ σ₁) = cqCoherentInfo σ₁ := by
      let eB : ((ιB × U₀) × K) ≃ (ιB × U) :=
        { toFun := fun ⟨⟨b, u₀⟩, k⟩ => ⟨b, ⟨u₀, k⟩⟩
          invFun := fun ⟨b, ⟨u₀, k⟩⟩ => ⟨⟨b, u₀⟩, k⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      have hre : Matrix.reindex ((Equiv.refl ιA₀).prodCongr eB) ((Equiv.refl ιA₀).prodCongr eB)
          (Matrix.reindex e₁ e₁ σ₁) =
          Matrix.reindex (cqCohEquiv U ιA₀ ιB) (cqCohEquiv U ιA₀ ιB) σ₁ := by
        ext ⟨a₁, b₁, ⟨u₁, k₁⟩⟩ ⟨a₂, b₂, ⟨u₂, k₂⟩⟩; rfl
      have hL : Matrix.reindex eB eB (Cslib.Quantum.partialTraceLeft (Matrix.reindex e₁ e₁ σ₁)) =
          Cslib.Quantum.partialTraceLeft (Matrix.reindex ((Equiv.refl ιA₀).prodCongr eB)
            ((Equiv.refl ιA₀).prodCongr eB) (Matrix.reindex e₁ e₁ σ₁)) := by
        ext ⟨b₁, u₁⟩ ⟨b₂, u₂⟩; simp [Cslib.Quantum.partialTraceLeft_apply, eB]
      simp only [cqCoherentInfo, coherentInfo_eq_sub]
      rw [← hre,
        vonNeumannEntropy_reindex ((Equiv.refl ιA₀).prodCongr eB) hd1.posSemidef.isHermitian,
        ← hL, vonNeumannEntropy_reindex eB hd1.partialTraceLeft.posSemidef.isHermitian]
    linarith
  have h1_ub : mutualInfo (cqMarginalUB σ₀) ≤ mutualInfo (cqMarginalUB σ₁) := by
    let e₁ : (U × ιB) ≃ (ιB × (U₀ × K)) :=
      { toFun := fun ⟨⟨u₀, k⟩, b⟩ => ⟨b, ⟨u₀, k⟩⟩
        invFun := fun ⟨b, ⟨u₀, k⟩⟩ => ⟨⟨u₀, k⟩, b⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    have hd1 : IsDensityMatrix (Matrix.reindex e₁ e₁ (cqMarginalUB σ₁)) :=
      isDensityMatrix_reindex e₁ ((isDensityMatrix_reindex _ hσ₁_dens).partialTraceRight)
    have hle := mutualInfo_partialTraceRight_le hd1.posSemidef
    have hLHS : mutualInfo (Cslib.Quantum.partialTraceRight
        (Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
          (Matrix.reindex e₁ e₁ (cqMarginalUB σ₁)))) = mutualInfo (cqMarginalUB σ₀) := by
      have heq : Cslib.Quantum.partialTraceRight
          (Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
            (Matrix.reindex e₁ e₁ (cqMarginalUB σ₁))) =
          Matrix.reindex (Equiv.prodComm U₀ ιB) (Equiv.prodComm U₀ ιB) (cqMarginalUB σ₀) := by
        ext ⟨b₁, u₁⟩ ⟨b₂, u₂⟩
        rw [← htraceK_UB]
        simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, cqMarginalUB, cqUBEquiv, e₁, eTraceK]
        exact Finset.sum_comm
      have hUB0 : (cqMarginalUB σ₀).IsHermitian :=
        (isDensityMatrix_reindex (cqUBEquiv U₀ ιA₀ ιB)
          hσ₀_dens).partialTraceRight.posSemidef.isHermitian
      rw [heq, mutualInfo_comm hUB0]
    have hRHS :
        mutualInfo (Matrix.reindex e₁ e₁ (cqMarginalUB σ₁)) = mutualInfo (cqMarginalUB σ₁) := by
      have heq : Matrix.reindex e₁ e₁ (cqMarginalUB σ₁) =
          Matrix.reindex (Equiv.prodComm U ιB) (Equiv.prodComm U ιB) (cqMarginalUB σ₁) := by
        ext ⟨b₁, u₁⟩ ⟨b₂, u₂⟩; simp [e₁]
      have hUB1 : (cqMarginalUB σ₁).IsHermitian :=
        (isDensityMatrix_reindex (cqUBEquiv U ιA₀ ιB)
          hσ₁_dens).partialTraceRight.posSemidef.isHermitian
      rw [heq, mutualInfo_comm hUB1]
    linarith
  -- Step 2: SVD equal-dimension purification of each `ψ u.1 u.2` on `ιA₀ × ιA` to `φ₀ u`.
  choose φ₀ hφ₀_norm hφ₀_ptL hφ₀_ent using
    fun u : U => exists_equalDim_purification N (ψ u.1 u.2) (hψnorm u.1 u.2)
  let σ₂ := cqChannelOutput N p₁ φ₀
  have hσ₂_dens : IsDensityMatrix σ₂ := isDensityMatrix_cqChannelOutput N hp₁0 hp₁1 hφ₀_norm
  have hUB_eq : cqMarginalUB σ₁ = cqMarginalUB σ₂ := by
    ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
    simp only [cqMarginalUB, cqUBEquiv, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, σ₁, σ₂, cqChannelOutput, Equiv.symm_symm, Equiv.prodAssoc_apply,
      Equiv.coe_fn_symm_mk, blockDiagState_apply]
    by_cases hu : u₁ = u₂
    · subst hu
      simp only [ite_true]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      have h1 : ∑ x : ιA₀, N.tensorIdLeft ιA₀ (pureState (ψ u₁.1 u₁.2)) (x, b₁) (x, b₂) =
          N (Cslib.Quantum.partialTraceLeft (pureState (ψ u₁.1 u₁.2))) b₁ b₂ := by
        simp_rw [QuantumChannel.tensorIdLeft_apply]
        rw [← Matrix.sum_apply, ← N.map_sum]
        congr 2; ext a₁ a₂; simp [Cslib.Quantum.partialTraceLeft_apply]
      have h2 : ∑ x : ιA, N.tensorIdLeft ιA (pureState (φ₀ u₁)) (x, b₁) (x, b₂) =
          N (Cslib.Quantum.partialTraceLeft (pureState (φ₀ u₁))) b₁ b₂ := by
        simp_rw [QuantumChannel.tensorIdLeft_apply]
        rw [← Matrix.sum_apply, ← N.map_sum]
        congr 2; ext a₁ a₂; simp [Cslib.Quantum.partialTraceLeft_apply]
      change ∑ x : ιA₀, N.tensorIdLeft ιA₀ (pureState (ψ u₁.1 u₁.2)) (x, b₁) (x, b₂) =
        ∑ x : ιA, N.tensorIdLeft ιA (pureState (φ₀ u₁)) (x, b₁) (x, b₂)
      rw [h1, h2, hφ₀_ptL u₁]
    · simp [hu]
  have hB_eq : Cslib.Quantum.partialTraceLeft σ₁ = Cslib.Quantum.partialTraceLeft σ₂ := by
    ext b₁ b₂
    have h1 : Cslib.Quantum.partialTraceLeft σ₁ b₁ b₂ =
        Cslib.Quantum.partialTraceLeft (cqMarginalUB σ₁) b₁ b₂ := by
      simp [Cslib.Quantum.partialTraceLeft_apply, cqMarginalUB, cqUBEquiv,
        Cslib.Quantum.partialTraceRight_apply, Fintype.sum_prod_type]
    have h2 : Cslib.Quantum.partialTraceLeft σ₂ b₁ b₂ =
        Cslib.Quantum.partialTraceLeft (cqMarginalUB σ₂) b₁ b₂ := by
      simp [Cslib.Quantum.partialTraceLeft_apply, cqMarginalUB, cqUBEquiv,
        Cslib.Quantum.partialTraceRight_apply, Fintype.sum_prod_type]
    rw [h1, h2, hUB_eq]
  have hS_eq : Cslib.Quantum.vonNeumannEntropy σ₁ = Cslib.Quantum.vonNeumannEntropy σ₂ := by
    have h1 : Cslib.Quantum.vonNeumannEntropy σ₁ =
        Cslib.Quantum.vonNeumannEntropy
          (blockDiagState p₁ fun u => N.tensorIdLeft ιA₀ (pureState (ψ u.1 u.2))) :=
      vonNeumannEntropy_reindex (Equiv.prodAssoc U ιA₀ ιB).symm
        (isDensityMatrix_blockDiagState hp₁0 hp₁1 fun u =>
          (N.tensorIdLeft ιA₀).apply_isDensityMatrix
            (isDensityMatrix_pureState (hψnorm u.1 u.2))).posSemidef.isHermitian
    have h2 : Cslib.Quantum.vonNeumannEntropy σ₂ =
        Cslib.Quantum.vonNeumannEntropy
          (blockDiagState p₁ fun u => N.tensorIdLeft ιA (pureState (φ₀ u))) :=
      vonNeumannEntropy_reindex (Equiv.prodAssoc U ιA ιB).symm
        (isDensityMatrix_blockDiagState hp₁0 hp₁1 fun u =>
          (N.tensorIdLeft ιA).apply_isDensityMatrix
            (isDensityMatrix_pureState (hφ₀_norm u))).posSemidef.isHermitian
    rw [h1, h2,
      vonNeumannEntropy_blockDiagState p₁ (fun u =>
        (N.tensorIdLeft ιA₀).apply_isDensityMatrix (isDensityMatrix_pureState (hψnorm u.1 u.2))),
      vonNeumannEntropy_blockDiagState p₁ (fun u =>
        (N.tensorIdLeft ιA).apply_isDensityMatrix (isDensityMatrix_pureState (hφ₀_norm u)))]
    congr 1
    exact sum_congr rfl fun u _ => by rw [hφ₀_ent u]
  have hSR_eq : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σ₁) =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σ₂) := by
    have hR1 : Cslib.Quantum.partialTraceRight σ₁ =
        blockDiagState p₁ fun u => Cslib.Quantum.partialTraceRight (pureState (ψ u.1 u.2)) := by
      ext ⟨u₁, x₁⟩ ⟨u₂, x₂⟩
      simp only [Cslib.Quantum.partialTraceRight_apply, σ₁, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, blockDiagState_apply]
      by_cases hu : u₁ = u₂
      · subst hu
        simp only [ite_true, ← Finset.mul_sum]
        congr 1
        have := congrFun (congrFun (N.partialTraceRight_tensorIdLeft
          (pureState (ψ u₁.1 u₁.2))) x₁) x₂
        simpa [Cslib.Quantum.partialTraceRight_apply] using this
      · simp [hu]
    have hR2 : Cslib.Quantum.partialTraceRight σ₂ =
        blockDiagState p₁ fun u => Cslib.Quantum.partialTraceRight (pureState (φ₀ u)) := by
      ext ⟨u₁, x₁⟩ ⟨u₂, x₂⟩
      simp only [Cslib.Quantum.partialTraceRight_apply, σ₂, cqChannelOutput, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, blockDiagState_apply]
      by_cases hu : u₁ = u₂
      · subst hu
        simp only [ite_true, ← Finset.mul_sum]
        congr 1
        have := congrFun (congrFun (N.partialTraceRight_tensorIdLeft (pureState (φ₀ u₁))) x₁) x₂
        simpa [Cslib.Quantum.partialTraceRight_apply] using this
      · simp [hu]
    rw [hR1, hR2,
      vonNeumannEntropy_blockDiagState p₁ (fun u =>
        (isDensityMatrix_pureState (hψnorm u.1 u.2)).partialTraceRight),
      vonNeumannEntropy_blockDiagState p₁ (fun u =>
        (isDensityMatrix_pureState (hφ₀_norm u)).partialTraceRight)]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [vonNeumannEntropy_partialTrace_pureState_eq (ψ u.1 u.2),
      vonNeumannEntropy_partialTrace_pureState_eq (φ₀ u), hφ₀_ptL u]
  have h2_mi : mutualInfo σ₁ = mutualInfo σ₂ := by
    rw [mutualInfo_eq, mutualInfo_eq, hSR_eq, hB_eq, hS_eq]
  have h2_coh : cqCoherentInfo σ₁ = cqCoherentInfo σ₂ := by
    rw [cqCoherentInfo_eq_sub hσ₁_dens, cqCoherentInfo_eq_sub hσ₂_dens, hUB_eq, hS_eq]
  -- Step 3: Reindex `U` to `Fin (Fintype.card U)`.
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  have hp_fin0 : ∀ u, 0 ≤ (p₁ ∘ eU.symm) u := fun u => hp₁0 (eU.symm u)
  have hp_fin1 : ∑ u, (p₁ ∘ eU.symm) u = 1 := by
    simpa [Function.comp_apply] using (eU.symm.sum_comp p₁).trans hp₁1
  have hφ_fin : ∀ u, ‖(φ₀ ∘ eU.symm) u‖ = 1 := fun u => hφ₀_norm (eU.symm u)
  obtain ⟨h3_mi, h3_coh, h3_ub⟩ :=
    cqChannelOutput_info_reindex N eU p₁ φ₀ hp₁0 hp₁1 hφ₀_norm
  refine ⟨Fintype.card U, p₁ ∘ eU.symm, φ₀ ∘ eU.symm, hp_fin0, hp_fin1, hφ_fin, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [← h3_ub, ← h3_coh, ← hUB_eq, ← h2_coh]; linarith

end RateRegion

end Papers.arxiv_2202_02184
