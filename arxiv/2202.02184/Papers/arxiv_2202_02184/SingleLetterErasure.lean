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

public import Papers.arxiv_2202_02184.EACQCode
public import Papers.arxiv_2202_02184.ErasureChannels
public import Papers.arxiv_2202_02184.ErasureGeometry
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-letter erasure region and i.i.d. tensor-power superadditivity (Section 5)

This module proves the single-letter characterization
`𝓡^{(1)}(𝓔_{q, δ}) = erasureParamRegion q δ` (`eq:iiderasure:1`–`eq:iiderasure:4`,
`main.tex:670-697`), the exact tensor-power multiplicativity of the three converse information
quantities for `𝓔_{q, δ}^{⊗ n}`, and the superadditivity inclusion
`n • erasureParamRegion q δ ⊆ 𝓡^{(1)}(𝓔_{q, δ}^{⊗ n})`.

## Main results

* `vonNeumannEntropy_erasureChannel_tensorIdLeft`: entropy formula for `(id_κ ⊗ 𝓔_{q, δ})(X)`.
* `erasureChannel_info_formulas`: exact evaluation of `I(UA:B)`, `I(A⟩BU)`, and
  `I(U:B) + I(A⟩BU)` for `𝓔_{q, δ}`.
* `oneShotRateRegion_erasureChannel_eq`: `𝓡^{(1)}(𝓔_{q, δ}) = erasureParamRegion q δ`.
* `cqChannelOutput_iid_tensorPower`: `m`-fold i.i.d. tensor-power scaling on `𝓔_{q, δ}^{⊗ n}`.
* `nsmul_erasureParamRegion_subset_oneShotRateRegion_iid`:
  `n • erasureParamRegion q δ ⊆ 𝓡^{(1)}(𝓔_{q, δ}^{⊗ n})`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum Matrix
open scoped ComplexOrder Kronecker MatrixOrder Pointwise

/-! ### Part 1: Single-letter erasure channel evaluation -/

section SingleLetterErasure

/-- Entropy of `(id_κ ⊗ 𝓔_{q, δ})(X)` for any density matrix `X` on `κ × Fin q` (`1 ≤ q`):
`S((id_κ ⊗ 𝓔_{q, δ})(X)) = H₂(δ) + (1 - δ) S(X) + δ S(Tr_{Fin q}(X))`. -/
theorem vonNeumannEntropy_erasureChannel_tensorIdLeft {κ : Type*} [Fintype κ] [DecidableEq κ]
    {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {X : Matrix (κ × Fin q) (κ × Fin q) ℂ} (hX : IsDensityMatrix X) :
    Cslib.Quantum.vonNeumannEntropy ((erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X) =
      binaryEntropy δ + (1 - δ) * Cslib.Quantum.vonNeumannEntropy X +
        δ * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight X) := by
  let q0 : Fin q := ⟨0, hq⟩
  let f : κ × Option (Fin q) → Bool × (κ × Fin q) := fun p =>
    match p.2 with
    | some i => (false, (p.1, i))
    | none => (true, (p.1, q0))
  have hf_inj : Function.Injective f := by
    rintro ⟨k₁, o₁⟩ ⟨k₂, o₂⟩ h
    cases o₁ <;> cases o₂
    · simp only [f, Prod.mk.injEq, and_true, true_and] at h
      exact Prod.ext h rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 (congrArg some h.2)
  let V : Matrix (Bool × (κ × Fin q)) (κ × Option (Fin q)) ℂ :=
    Matrix.of fun p x => if p = f x then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext x₁ x₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (f x₁)]
    · by_cases hx : x₁ = x₂
      · subst hx; simp [V, conjTranspose_apply]
      · have hne : f x₁ ≠ f x₂ := fun h => hx (hf_inj h)
        simp [V, conjTranspose_apply, hx, hne]
    · intro p _ hp; simp [V, conjTranspose_apply, hp]
    · simp
  let pBool : Bool → ℝ := fun b => if b then δ else 1 - δ
  let ρBool : Bool → Matrix (κ × Fin q) (κ × Fin q) ℂ := fun b =>
    if b then Cslib.Quantum.partialTraceRight X ⊗ₖ Matrix.single q0 q0 (1 : ℂ) else X
  have hρBool (b : Bool) : IsDensityMatrix (ρBool b) := by
    cases b
    · exact hX
    · exact EACQCode.isDensityMatrix_kronecker hX.partialTraceRight (isDensityMatrix_single q0)
  have hconj : V * ((erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X) * Vᴴ =
      blockDiagState pBool ρBool := by
    ext ⟨b₁, ⟨k₁, i₁⟩⟩ ⟨b₂, ⟨k₂, i₂⟩⟩
    rw [blockDiagState_apply]
    have hmul_val (x₁ x₂ : κ × Option (Fin q)) :
        (V * ((erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X) * Vᴴ) (f x₁) (f x₂) =
          (erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X x₁ x₂ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single x₂]
      · rw [Matrix.mul_apply, Finset.sum_eq_single x₁]
        · simp [V, conjTranspose_apply]
        · intro y _ hy
          have hne : f x₁ ≠ f y := fun h => hy (hf_inj h).symm
          simp [V, hne]
        · simp
      · intro y _ hy
        have hne : f x₂ ≠ f y := fun h => hy (hf_inj h).symm
        simp [V, conjTranspose_apply, hne]
      · simp
    cases b₁ <;> cases b₂
    · have h0 := hmul_val (k₁, some i₁) (k₂, some i₂)
      change (V * ((erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X) * Vᴴ)
        (false, (k₁, i₁)) (false, (k₂, i₂)) = _ at h0
      rw [h0, QuantumChannel.tensorIdLeft_apply, erasureChannel_apply_some_some]
      simp [pBool, ρBool, matrixBlock_apply]
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hi₂ : i₂ = q0
      · subst hi₂
        have h0 := hmul_val (k₁, some i₁) (k₂, none)
        change (V * ((erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X) * Vᴴ)
          (false, (k₁, i₁)) (true, (k₂, q0)) = _ at h0
        rw [h0, QuantumChannel.tensorIdLeft_apply, erasureChannel_apply_some_none]
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : (true, (k₂, i₂)) ≠ f y := by
          rcases y with ⟨k, o⟩; cases o <;> simp [f, hi₂]
        simp [V, conjTranspose_apply, hne]
    · simp only [Bool.true_eq_false, ite_false]
      by_cases hi₁ : i₁ = q0
      · subst hi₁
        have h0 := hmul_val (k₁, none) (k₂, some i₂)
        change (V * ((erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X) * Vᴴ)
          (true, (k₁, q0)) (false, (k₂, i₂)) = _ at h0
        rw [h0, QuantumChannel.tensorIdLeft_apply, erasureChannel_apply_none_some]
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        suffices h0 : (V * (erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X) (true, (k₁, i₁)) y = 0 by
          rw [h0, zero_mul]
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ => ?_
        have hne : (true, (k₁, i₁)) ≠ f z := by
          rcases z with ⟨k, o⟩; cases o <;> simp [f, hi₁]
        simp [V, hne]
    · simp only [ite_true]
      by_cases hq12 : i₁ = q0 ∧ i₂ = q0
      · obtain ⟨rfl, rfl⟩ := hq12
        have h0 := hmul_val (k₁, none) (k₂, none)
        change (V * ((erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X) * Vᴴ)
          (true, (k₁, q0)) (true, (k₂, q0)) = _ at h0
        rw [h0, QuantumChannel.tensorIdLeft_apply, erasureChannel_apply_none_none]
        simp only [pBool, ρBool, ite_true, kroneckerMap_apply, Matrix.single_apply, and_self,
          mul_one]
        congr 1
        simp [Matrix.trace, diag_apply, matrixBlock_apply, Cslib.Quantum.partialTraceRight_apply]
      · have hR0 : (pBool true : ℂ) * ρBool true (k₁, i₁) (k₂, i₂) = 0 := by
          simp only [pBool, ρBool, ite_true, kroneckerMap_apply, Matrix.single_apply]
          have hnot : ¬ (q0 = i₁ ∧ q0 = i₂) := fun ⟨a, b⟩ => hq12 ⟨a.symm, b.symm⟩
          simp [hnot]
        rw [hR0]
        have hdisj : i₁ ≠ q0 ∨ i₂ ≠ q0 := by by_contra h; push Not at h; exact hq12 h
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        rcases hdisj with hi₁ | hi₂
        · suffices h0 : (V * (erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X)
              (true, (k₁, i₁)) y = 0 by rw [h0, zero_mul]
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun z _ => ?_
          have hne : (true, (k₁, i₁)) ≠ f z := by
            rcases z with ⟨k, o⟩; cases o <;> simp [f, hi₁]
          simp [V, hne]
        · have hne : (true, (k₂, i₂)) ≠ f y := by
            rcases y with ⟨k, o⟩; cases o <;> simp [f, hi₂]
          simp [V, conjTranspose_apply, hne]
  have hout_herm : ((erasureChannel q δ hδ0 hδ1).tensorIdLeft κ X).IsHermitian :=
    ((erasureChannel q δ hδ0 hδ1).tensorIdLeft κ).apply_isDensityMatrix hX |>.posSemidef.isHermitian
  rw [← vonNeumannEntropy_conj_isometry hV hout_herm, hconj,
    vonNeumannEntropy_blockDiagState pBool hρBool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [pBool, ρBool, ite_true, Bool.false_eq_true, ite_false]
  rw [vonNeumannEntropy_kronecker hX.partialTraceRight (isDensityMatrix_single q0),
    vonNeumannEntropy_single, add_zero, binaryEntropy_eq_div,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- Exact single-letter evaluation of the three converse information quantities for `𝓔_{q, δ}`
(`eq:iiderasure:1`–`eq:iiderasure:3`, `main.tex:682-691`). -/
theorem erasureChannel_info_formulas {U : Type*} [Fintype U] [DecidableEq U]
    {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {φ : U → EuclideanSpace ℂ (Fin q × Fin q)} (hφ : ∀ u, ‖φ u‖ = 1) :
    let σ := cqChannelOutput (erasureChannel q δ hδ0 hδ1) p φ
    let ρ : U → Matrix (Fin q) (Fin q) ℂ :=
      fun u => Cslib.Quantum.partialTraceLeft (pureState (φ u))
    let ρBar : Matrix (Fin q) (Fin q) ℂ := ∑ u : U, p u • ρ u
    let t : ℝ := ∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy (ρ u)
    mutualInfo σ = (1 - δ) * (Cslib.Quantum.vonNeumannEntropy ρBar + t) ∧
      cqCoherentInfo σ = (1 - 2 * δ) * t ∧
      mutualInfo (cqMarginalUB σ) + cqCoherentInfo σ =
        (1 - δ) * Cslib.Quantum.vonNeumannEntropy ρBar - δ * t := by
  intro σ ρ ρBar t
  let N := erasureChannel q δ hδ0 hδ1
  have hρ_dens (u : U) : IsDensityMatrix (ρ u) :=
    (isDensityMatrix_pureState (hφ u)).partialTraceLeft
  have hρBar_dens : IsDensityMatrix ρBar := by
    refine ⟨posSemidef_sum _ fun u _ => (hρ_dens u).posSemidef.smul (hp0 u), ?_⟩
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, (hρ_dens _).trace_eq_one, Complex.real_smul, mul_one,
      ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  have hσ_dens : IsDensityMatrix σ := isDensityMatrix_cqChannelOutput N hp0 hp1 hφ
  have hent_single (M : Matrix (Fin q) (Fin q) ℂ) (hM : IsDensityMatrix M) :
      Cslib.Quantum.vonNeumannEntropy (N M) =
        binaryEntropy δ + (1 - δ) * Cslib.Quantum.vonNeumannEntropy M := by
    let eU : (Unit × Fin q) ≃ Fin q := Equiv.punitProd _
    let eUB : (Unit × Option (Fin q)) ≃ Option (Fin q) := Equiv.punitProd _
    have hN_eq : Matrix.reindex eUB eUB (N.tensorIdLeft Unit (Matrix.reindex eU.symm eU.symm M)) =
        N M := by
      ext b₁ b₂
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, QuantumChannel.tensorIdLeft_apply]
      exact congrArg (fun X => N X b₁ b₂) (by ext a₁ a₂; simp [matrixBlock_apply, eU])
    have hUnit0 : Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceRight (Matrix.reindex eU.symm eU.symm M)) = 0 := by
      have hd := (isDensityMatrix_reindex eU.symm hM).partialTraceRight
      have hhi := vonNeumannEntropy_le_logb_card hd
      have hlo := vonNeumannEntropy_nonneg hd
      simp only [Fintype.card_unique, Nat.cast_one, Real.logb_one] at hhi
      linarith
    rw [← hN_eq, vonNeumannEntropy_reindex eUB
        ((N.tensorIdLeft Unit).apply_isDensityMatrix
          (isDensityMatrix_reindex eU.symm hM)).posSemidef.isHermitian,
      vonNeumannEntropy_erasureChannel_tensorIdLeft hq hδ0 hδ1
        (isDensityMatrix_reindex eU.symm hM),
      vonNeumannEntropy_reindex eU.symm hM.posSemidef.isHermitian, hUnit0, mul_zero, add_zero]
  let Hp : ℝ := (∑ u : U, Real.negMulLog (p u)) / Real.log 2
  have hS_B : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σ) =
      binaryEntropy δ + (1 - δ) * Cslib.Quantum.vonNeumannEntropy ρBar := by
    rw [partialTraceLeft_cqChannelOutput N p φ]
    exact hent_single ρBar hρBar_dens
  have hS_U :
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight (cqMarginalUB σ)) = Hp := by
    rw [cqMarginalUB_cqChannelOutput N p φ,
      partialTraceRight_blockDiagState p
        (fun u => (N.apply_isDensityMatrix (hρ_dens u)).trace_eq_one),
      vonNeumannEntropy_diagonal]
  have hS_UA : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σ) = Hp + t := by
    rw [partialTraceRight_cqChannelOutput N p φ,
      vonNeumannEntropy_blockDiagState p
        (fun u => (isDensityMatrix_pureState (hφ u)).partialTraceRight)]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [vonNeumannEntropy_partialTrace_pureState_eq (φ u)]
  have hS_UB : Cslib.Quantum.vonNeumannEntropy (cqMarginalUB σ) =
      Hp + binaryEntropy δ + (1 - δ) * t := by
    rw [cqMarginalUB_cqChannelOutput N p φ,
      vonNeumannEntropy_blockDiagState p fun u => N.apply_isDensityMatrix (hρ_dens u)]
    simp_rw [hent_single (ρ _) (hρ_dens _), mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hp1, one_mul]
    have hmul : ∑ u : U, p u * ((1 - δ) * Cslib.Quantum.vonNeumannEntropy (ρ u)) =
        (1 - δ) * t := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun u _ => by ring
    rw [hmul]; ring
  have hS_UAB : Cslib.Quantum.vonNeumannEntropy σ = Hp + binaryEntropy δ + δ * t := by
    rw [vonNeumannEntropy_cqChannelOutput N hp0 hp1 hφ]
    have hent_u (u : U) : Cslib.Quantum.vonNeumannEntropy
        (N.tensorIdLeft (Fin q) (pureState (φ u))) =
        binaryEntropy δ + δ * Cslib.Quantum.vonNeumannEntropy (ρ u) := by
      rw [vonNeumannEntropy_erasureChannel_tensorIdLeft hq hδ0 hδ1
        (isDensityMatrix_pureState (hφ u)),
        vonNeumannEntropy_pureState (hφ u), mul_zero, add_zero,
        vonNeumannEntropy_partialTrace_pureState_eq (φ u)]
    simp_rw [hent_u, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
    have hmul : ∑ u : U, p u * (δ * Cslib.Quantum.vonNeumannEntropy (ρ u)) = δ * t := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun u _ => by ring
    rw [hmul]; ring
  have hcoh := cqCoherentInfo_eq_sub hσ_dens
  have hL_UB := partialTraceLeft_cqMarginalUB σ
  refine ⟨?_, ?_, ?_⟩
  · rw [mutualInfo_eq, hS_UA, hS_B, hS_UAB]; ring
  · rw [hcoh, hS_UB, hS_UAB]; ring
  · rw [mutualInfo_eq, hS_U, hL_UB, hS_B, hcoh, hS_UAB]; ring

/-- Single-letter rate region identity (`main.tex:670-697`):
`𝓡^{(1)}(𝓔_{q, δ}) = erasureParamRegion q δ` for all `1 ≤ q` and `0 ≤ δ ≤ 1`. -/
theorem oneShotRateRegion_erasureChannel_eq {q : ℕ} (hq : 1 ≤ q) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    oneShotRateRegion (erasureChannel q δ hδ0 hδ1) = erasureParamRegion q δ := by
  ext ⟨C, Q, E⟩
  constructor
  · rintro ⟨k, p, φ, hp0, hp1, hφ, h1, h2, h3⟩
    obtain ⟨hI1, hI2, hI3⟩ := erasureChannel_info_formulas hq hδ0 hδ1 hp0 hp1 hφ
    let ρ : Fin k → Matrix (Fin q) (Fin q) ℂ :=
      fun u => Cslib.Quantum.partialTraceLeft (pureState (φ u))
    let ρBar : Matrix (Fin q) (Fin q) ℂ := ∑ u : Fin k, p u • ρ u
    let t : ℝ := ∑ u : Fin k, p u * Cslib.Quantum.vonNeumannEntropy (ρ u)
    have hρ_dens (u : Fin k) : IsDensityMatrix (ρ u) :=
      (isDensityMatrix_pureState (hφ u)).partialTraceLeft
    have hρBar_dens : IsDensityMatrix ρBar := by
      refine ⟨posSemidef_sum _ fun u _ => (hρ_dens u).posSemidef.smul (hp0 u), ?_⟩
      rw [Matrix.trace_sum]
      simp_rw [Matrix.trace_smul, (hρ_dens _).trace_eq_one, Complex.real_smul, mul_one,
        ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun u _ =>
      mul_nonneg (hp0 u) (vonNeumannEntropy_nonneg (hρ_dens u))
    have hconc : t ≤ Cslib.Quantum.vonNeumannEntropy ρBar :=
      sum_mul_vonNeumannEntropy_le hp0 hp1 hρ_dens
    have hub : Cslib.Quantum.vonNeumannEntropy ρBar ≤ Real.logb 2 q := by
      simpa using vonNeumannEntropy_le_logb_card hρBar_dens
    have ht_le : t ≤ Real.logb 2 q := hconc.trans hub
    refine ⟨t, ht0, ht_le, ?_, ?_, ?_⟩
    · rw [hI1] at h1; nlinarith
    · rw [hI2] at h2; exact h2
    · rw [hI3] at h3; nlinarith
  · rintro ⟨t, ht0, htL, h1, h2, h3⟩
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    -- Construct a probability distribution `μ` on `Fin q` with Shannon entropy `H(μ) = t`.
    let μ (s : ℝ) (i : Fin q) : ℝ := if i.1 = 0 then (1 - s) + s / (q : ℝ) else s / (q : ℝ)
    let g (s : ℝ) : ℝ := (∑ i : Fin q, Real.negMulLog (μ s i)) / Real.log 2
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
      refine Continuous.continuousOn ?_
      refine Continuous.div_const ?_ _
      have hneg : Continuous Real.negMulLog := by
        have hfun : Real.negMulLog = fun x : ℝ => -(x * Real.log x) :=
          funext fun x => by simp [Real.negMulLog]
        rw [hfun]
        exact Real.continuous_mul_log.neg
      have hterm (i : Fin q) : Continuous (fun s => Real.negMulLog (μ s i)) := by
        refine hneg.comp ?_
        by_cases hi : i.1 = 0
        · simp only [μ, hi, ite_true]
          exact (continuous_const.sub continuous_id).add (continuous_id.div_const _)
        · simp only [μ, hi, ite_false]
          exact continuous_id.div_const _
      suffices ∀ s : Finset (Fin q), Continuous (fun x => ∑ i ∈ s, Real.negMulLog (μ x i)) from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    have hg0 : g 0 = 0 := by
      have hsum : ∑ i : Fin q, Real.negMulLog (μ 0 i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i.1 = 0 <;> simp [μ, hi]
      simp [g, hsum]
    have hg1 : g 1 = Real.logb 2 q := by
      have hμ1 (i : Fin q) : μ 1 i = (q : ℝ)⁻¹ := by
        by_cases hi : i.1 = 0 <;> simp [μ, hi]
      simp only [g, hμ1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.negMulLog, Real.log_inv, Real.logb]
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      field_simp [hq_pos.ne', hlog2.ne']
    have hmem : t ∈ Set.Icc (g 0) (g 1) := by rw [hg0, hg1]; exact ⟨ht0, htL⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont hmem
    have hμ0 (i : Fin q) : 0 ≤ μ s i := by
      have hs0 := hs.1; have hs1 := hs.2
      by_cases hi : i.1 = 0
      · simp only [μ, hi, ite_true]; positivity
      · simp only [μ, hi, ite_false]; positivity
    have hμ1 : ∑ i : Fin q, μ s i = 1 := by
      have hsplit : ∑ i : Fin q, μ s i =
          (∑ i : Fin q, if i.1 = 0 then (1 - s) else 0) + ∑ _i : Fin q, s / (q : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 = 0 <;> simp [μ, hi]
      rw [hsplit, Finset.sum_eq_single (⟨0, hq⟩ : Fin q)]
      · simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hq_pos.ne']; ring
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        simp [hne]
      · simp
    -- Cyclic shifts on `Fin q` give `S(ρ_u) = t` for every `u` and `ρ̄ = maximallyMixed (Fin q)`.
    let rot (u a : Fin q) : Fin q := ⟨(a.1 + u.1) % q, Nat.mod_lt _ hq⟩
    have hrot_equiv_a (u : Fin q) : Function.Bijective (rot u) := by
      refine (Fintype.bijective_iff_injective_and_card (rot u)).mpr ⟨?_, rfl⟩
      intro a₁ a₂ heq
      have h1 : (a₁.1 + u.1) % q = (a₂.1 + u.1) % q := congrArg Fin.val heq
      have hmod : a₁.1 % q = a₂.1 % q := by
        have hsub := congrArg (fun x => (x + (q - u.1)) % q) h1
        simp only [Nat.mod_add_mod] at hsub
        have hl : a₁.1 + u.1 + (q - u.1) = a₁.1 + q := by omega
        have hr : a₂.1 + u.1 + (q - u.1) = a₂.1 + q := by omega
        rw [hl, hr, Nat.add_mod_right, Nat.add_mod_right] at hsub
        exact hsub
      rw [Nat.mod_eq_of_lt a₁.2, Nat.mod_eq_of_lt a₂.2] at hmod
      exact Fin.ext hmod
    have hrot_equiv_u (a : Fin q) : Function.Bijective (fun u => rot u a) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro u₁ u₂ heq
      have h1 : (a.1 + u₁.1) % q = (a.1 + u₂.1) % q := congrArg Fin.val heq
      have hmod : u₁.1 % q = u₂.1 % q := by
        have hsub := congrArg (fun x => (x + (q - a.1)) % q) h1
        simp only [Nat.mod_add_mod] at hsub
        have hl : a.1 + u₁.1 + (q - a.1) = u₁.1 + q := by omega
        have hr : a.1 + u₂.1 + (q - a.1) = u₂.1 + q := by omega
        rw [hl, hr, Nat.add_mod_right, Nat.add_mod_right] at hsub
        exact hsub
      rw [Nat.mod_eq_of_lt u₁.2, Nat.mod_eq_of_lt u₂.2] at hmod
      exact Fin.ext hmod
    let p : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
    let φ : Fin q → EuclideanSpace ℂ (Fin q × Fin q) := fun u =>
      WithLp.toLp 2 fun x => if x.1 = x.2 then (Real.sqrt (μ s (rot u x.1)) : ℂ) else 0
    have hp0 : ∀ u, 0 ≤ p u := fun _ => inv_nonneg.mpr hq_pos.le
    have hp1 : ∑ u : Fin q, p u = 1 := by simp [p, hq_pos.ne']
    have hφ (u : Fin q) : ‖φ u‖ = 1 := by
      have hsq : ‖φ u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have hrow (a : Fin q) : ∑ b : Fin q, ‖(φ u).ofLp (a, b)‖ ^ 2 = μ s (rot u a) := by
          rw [Finset.sum_eq_single a]
          · simp only [φ, ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            exact Real.sq_sqrt (hμ0 _)
          · intro b _ hb; simp [φ, Ne.symm hb]
          · simp
        simp_rw [hrow]
        exact (Fintype.sum_equiv (Equiv.ofBijective _ (hrot_equiv_a u)) _ _ fun _ => rfl).trans hμ1
      nlinarith [norm_nonneg (φ u)]
    have hρ_eq (u : Fin q) : Cslib.Quantum.partialTraceLeft (pureState (φ u)) =
        Matrix.diagonal fun a => (μ s (rot u a) : ℂ) := by
      ext a₁ a₂
      rw [Cslib.Quantum.partialTraceLeft_apply, Matrix.diagonal_apply]
      by_cases ha : a₁ = a₂
      · subst ha
        rw [Finset.sum_eq_single a₁]
        · simp only [pureState_apply, φ, ite_true, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ0 _)]
        · intro b _ hb; simp [pureState_apply, φ, hb]
        · simp
      · simp only [ha, ite_false]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases h1 : b = a₁
        · subst h1; simp [pureState_apply, φ, ha]
        · simp [pureState_apply, φ, h1]
    have hS_ρ (u : Fin q) : Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceLeft (pureState (φ u))) = t := by
      have hsum : ∑ i : Fin q, Real.negMulLog (μ s (rot u i)) =
          ∑ i : Fin q, Real.negMulLog (μ s i) :=
        Fintype.sum_equiv (Equiv.ofBijective _ (hrot_equiv_a u)) _ _ fun _ => rfl
      rw [hρ_eq u, vonNeumannEntropy_diagonal, hsum]
      exact hgs
    have hρBar_eq : (∑ u : Fin q, p u • Cslib.Quantum.partialTraceLeft (pureState (φ u))) =
        maximallyMixed (Fin q) := by
      ext a₁ a₂
      rw [Matrix.sum_apply]
      simp_rw [Matrix.smul_apply, hρ_eq, Matrix.diagonal_apply]
      by_cases ha : a₁ = a₂
      · subst ha
        have hsum : ∑ u : Fin q, μ s (rot u a₁) = 1 :=
          (Fintype.sum_equiv (Equiv.ofBijective _ (hrot_equiv_u a₁)) _ _ fun _ => rfl).trans hμ1
        simp only [ite_true, Complex.real_smul, p, ← Finset.mul_sum, ← Complex.ofReal_sum, hsum,
          Complex.ofReal_one, mul_one, Complex.ofReal_inv, Complex.ofReal_natCast,
          Matrix.one_apply_eq, smul_eq_mul, Fintype.card_fin]
      · simp [ha]
    have hS_bar : Cslib.Quantum.vonNeumannEntropy
        (∑ u : Fin q, p u • Cslib.Quantum.partialTraceLeft (pureState (φ u))) = Real.logb 2 q := by
      rw [hρBar_eq]
      have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
      simpa using vonNeumannEntropy_maximallyMixed_state (Fin q)
    obtain ⟨hI1, hI2, hI3⟩ := erasureChannel_info_formulas hq hδ0 hδ1 hp0 hp1 hφ
    have ht_eq : ∑ u : Fin q, p u *
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (pureState (φ u))) = t := by
      simp_rw [hS_ρ, ← Finset.sum_mul, hp1, one_mul]
    refine ⟨q, p, φ, hp0, hp1, hφ, ?_, ?_, ?_⟩
    · rw [hI1, hS_bar, ht_eq]; exact h1
    · rw [hI2, ht_eq]; exact h2
    · rw [hI3, hS_bar, ht_eq]; exact h3

end SingleLetterErasure

/-! ### Part 2: Tensor-power additivity and superadditivity -/

section TensorPowerErasure

/-- Product of `n` density matrices under `piTensorMatrix` is a density matrix, with additive
von Neumann entropy `S(⨂_i ρ_i) = ∑_i S(ρ_i)`. -/
private theorem isDensityMatrix_and_entropy_piTensorMatrix {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {n : ℕ} (ρ : Fin n → Matrix α α ℂ), (∀ i, IsDensityMatrix (ρ i)) →
      IsDensityMatrix (piTensorMatrix ρ) ∧
        Cslib.Quantum.vonNeumannEntropy (piTensorMatrix ρ) =
          ∑ i : Fin n, Cslib.Quantum.vonNeumannEntropy (ρ i)
  | 0, ρ, _ => by
      have h1 : piTensorMatrix ρ = (1 : Matrix (Fin 0 → α) (Fin 0 → α) ℂ) := by
        ext x y
        have hxy : x = y := funext fun i => Fin.elim0 i
        subst hxy
        simp [piTensorMatrix_apply]
      have hdens : IsDensityMatrix (piTensorMatrix ρ) := by
        rw [h1]
        refine ⟨Matrix.PosSemidef.one, ?_⟩
        simp [Matrix.trace_one]
      refine ⟨hdens, ?_⟩
      have hhi := vonNeumannEntropy_le_logb_card hdens
      have hlo := vonNeumannEntropy_nonneg hdens
      simp at hhi ⊢
      linarith
  | n + 1, ρ, hρ => by
      have ⟨hdTail, hSTail⟩ := isDensityMatrix_and_entropy_piTensorMatrix
        (fun i : Fin n => ρ i.succ) (fun i => hρ i.succ)
      let e : (Fin (n + 1) → α) ≃ (α × (Fin n → α)) :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨a, f⟩ => by ext <;> simp }
      have hre : Matrix.reindex e e (piTensorMatrix ρ) =
          ρ 0 ⊗ₖ piTensorMatrix (fun i : Fin n => ρ i.succ) := by
        ext ⟨a₁, f₁⟩ ⟨a₂, f₂⟩
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, piTensorMatrix_apply, e,
          Fin.prod_univ_succ, kroneckerMap_apply]
      have hdens : IsDensityMatrix (piTensorMatrix ρ) := by
        have h := isDensityMatrix_reindex e.symm (EACQCode.isDensityMatrix_kronecker (hρ 0) hdTail)
        have hinv : Matrix.reindex e.symm e.symm (ρ 0 ⊗ₖ piTensorMatrix (fun i => ρ i.succ)) =
            piTensorMatrix ρ := by rw [← hre]; ext x y; simp
        rwa [hinv] at h
      refine ⟨hdens, ?_⟩
      rw [← vonNeumannEntropy_reindex e hdens.posSemidef.isHermitian, hre,
        vonNeumannEntropy_kronecker (hρ 0) hdTail, hSTail, Fin.sum_univ_succ]

/-- Equivalence splitting `Fin (m * n) → α` into `Fin m → Fin n → α` via `finProdFinEquiv`. -/
private def piMulEquiv (m n : ℕ) (α : Type*) : (Fin (m * n) → α) ≃ (Fin m → Fin n → α) where
  toFun := fun x i r => x (finProdFinEquiv (i, r))
  invFun := fun f k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv := fun x => by funext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv := fun f => by funext i r; simp

/-- Blockwise tensor factorization of `iidErasureChannel q (m * n) δ` into `m` copies of
`iidErasureChannel q n δ`. -/
private theorem iidErasureChannel_mul_piTensorMatrix (q m n : ℕ) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (A : Fin m → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    iidErasureChannel q (m * n) δ hδ0 hδ1
        (Matrix.reindex (piMulEquiv m n (Fin q)).symm (piMulEquiv m n (Fin q)).symm
          (piTensorMatrix A)) =
      Matrix.reindex (piMulEquiv m n (Option (Fin q))).symm
        (piMulEquiv m n (Option (Fin q))).symm
        (piTensorMatrix fun i => iidErasureChannel q n δ hδ0 hδ1 (A i)) := by
  ext y₁ y₂
  rw [iidErasureChannel_apply, Matrix.sum_apply]
  conv_rhs =>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, piTensorMatrix_apply]
  let f₁ : Fin m → Fin n → Option (Fin q) := piMulEquiv m n (Option (Fin q)) y₁
  let f₂ : Fin m → Fin n → Option (Fin q) := piMulEquiv m n (Option (Fin q)) y₂
  by_cases hsame : erasedSet y₁ = erasedSet y₂
  · set J := erasedSet y₁
    have hsame_i (i : Fin m) : erasedSet (f₁ i) = erasedSet (f₂ i) := by
      ext r
      have hmem : finProdFinEquiv (i, r) ∈ J ↔ finProdFinEquiv (i, r) ∈ erasedSet y₂ := by
        rw [hsame]
      simpa [J, mem_erasedSet, f₁, f₂, piMulEquiv] using hmem
    let Ji (i : Fin m) : Finset (Fin n) := erasedSet (f₁ i)
    -- Evaluate LHS at the unique surviving subset `J`.
    rw [Finset.sum_eq_single J]
    · rw [Matrix.smul_apply, Complex.real_smul,
        eraseSubsetChannel_apply_of_erasedSet_eq J _ rfl hsame.symm]
      -- Evaluate RHS as product over `i : Fin m` of the unique surviving subset `Ji i`.
      have hRHS_i (i : Fin m) :
          iidErasureChannel q n δ hδ0 hδ1 (A i) (f₁ i) (f₂ i) =
            ((δ ^ #(Ji i) * (1 - δ) ^ (n - #(Ji i)) : ℝ) : ℂ) *
              ∑ z : {r : Fin n // r ∈ Ji i} → Fin q,
                A i
                  (fun r => if hr : r ∈ Ji i then z ⟨r, hr⟩
                    else (f₁ i r).get (Option.isSome_iff_ne_none.mpr (by
                      simpa [Ji, mem_erasedSet] using hr)))
                  (fun r => if hr : r ∈ Ji i then z ⟨r, hr⟩
                    else (f₂ i r).get (Option.isSome_iff_ne_none.mpr (by
                      have : r ∉ erasedSet (f₂ i) := hsame_i i ▸ hr
                      simpa [mem_erasedSet] using this))) := by
        rw [iidErasureChannel_apply, Matrix.sum_apply, Finset.sum_eq_single (Ji i)]
        · rw [Matrix.smul_apply, Complex.real_smul,
            eraseSubsetChannel_apply_of_erasedSet_eq (Ji i) (A i) rfl (hsame_i i).symm]
        · intro J' _ hJ'
          rw [Matrix.smul_apply,
            eraseSubsetChannel_apply_eq_zero_of_ne J' _ (Or.inl (Ne.symm hJ')), smul_zero]
        · simp
      have hRHS_prod :
          (∏ i : Fin m, iidErasureChannel q n δ hδ0 hδ1 (A i) (f₁ i) (f₂ i)) =
            (∏ i : Fin m, ((δ ^ #(Ji i) * (1 - δ) ^ (n - #(Ji i)) : ℝ) : ℂ)) *
              ∏ i : Fin m, ∑ z : {r : Fin n // r ∈ Ji i} → Fin q,
                A i
                  (fun r => if hr : r ∈ Ji i then z ⟨r, hr⟩
                    else (f₁ i r).get (Option.isSome_iff_ne_none.mpr (by
                      simpa [Ji, mem_erasedSet] using hr)))
                  (fun r => if hr : r ∈ Ji i then z ⟨r, hr⟩
                    else (f₂ i r).get (Option.isSome_iff_ne_none.mpr (by
                      have : r ∉ erasedSet (f₂ i) := hsame_i i ▸ hr
                      simpa [mem_erasedSet] using this))) := by
        simp_rw [hRHS_i, Finset.prod_mul_distrib]
      change _ = ∏ i : Fin m, iidErasureChannel q n δ hδ0 hδ1 (A i) (f₁ i) (f₂ i)
      rw [hRHS_prod]
      have hcard_sum : #J = ∑ i : Fin m, #(Ji i) := by
        have hbij : (Σ i : Fin m, {r : Fin n // r ∈ Ji i}) ≃ {k : Fin (m * n) // k ∈ J} :=
          { toFun := fun ⟨i, ⟨r, hr⟩⟩ => ⟨finProdFinEquiv (i, r), by
              simpa [J, Ji, mem_erasedSet, f₁, piMulEquiv] using hr⟩
            invFun := fun ⟨k, hk⟩ => ⟨(finProdFinEquiv.symm k).1, ⟨(finProdFinEquiv.symm k).2, by
              have hk' : y₁ k = none := mem_erasedSet.mp hk
              refine mem_erasedSet.mpr ?_
              simp only [f₁, piMulEquiv, Equiv.coe_fn_mk]
              rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
              exact hk'⟩⟩
            left_inv := fun ⟨i, ⟨r, _⟩⟩ => by
              dsimp only
              generalize_proofs hp
              revert hp
              rw [finProdFinEquiv.symm_apply_apply]
              intro _; rfl
            right_inv := fun ⟨k, _⟩ => Subtype.ext (finProdFinEquiv.apply_symm_apply k) }
        have hc := Fintype.card_congr hbij
        simpa [Fintype.card_sigma, Fintype.card_coe] using hc.symm
      have hrem_sum : m * n - #J = ∑ i : Fin m, (n - #(Ji i)) := by
        have hle (i : Fin m) : #(Ji i) ≤ n := by simpa using Finset.card_le_univ (Ji i)
        have htot : ∑ i : Fin m, (#(Ji i) + (n - #(Ji i))) = m * n := by
          have : ∀ i : Fin m, #(Ji i) + (n - #(Ji i)) = n := fun i => Nat.add_sub_of_le (hle i)
          simp [this]
        rw [Finset.sum_add_distrib] at htot
        omega
      have hwt : ((δ ^ #J * (1 - δ) ^ (m * n - #J) : ℝ) : ℂ) =
          ∏ i : Fin m, ((δ ^ #(Ji i) * (1 - δ) ^ (n - #(Ji i)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_prod, hrem_sum, hcard_sum, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      rw [hwt]
      congr 1
      -- Match the sum over `z : {k // k ∈ J} → Fin q` with `∏ i, ∑ z_i`.
      rw [Fintype.prod_sum]
      let eZ : ({k : Fin (m * n) // k ∈ J} → Fin q) ≃
          (∀ i : Fin m, {r : Fin n // r ∈ Ji i} → Fin q) :=
        { toFun := fun z i r => z ⟨finProdFinEquiv (i, r.1), by
            simpa [J, Ji, mem_erasedSet, f₁, piMulEquiv] using r.2⟩
          invFun := fun g k => g (finProdFinEquiv.symm k.1).1
            ⟨(finProdFinEquiv.symm k.1).2, by
              have hk' : y₁ k.1 = none := mem_erasedSet.mp k.2
              refine mem_erasedSet.mpr ?_
              simp only [f₁, piMulEquiv, Equiv.coe_fn_mk]
              rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
              exact hk'⟩
          left_inv := fun z => funext fun ⟨k, _⟩ =>
            congrArg z (Subtype.ext (finProdFinEquiv.apply_symm_apply k))
          right_inv := fun g => funext fun i => funext fun ⟨r, _⟩ => by
            dsimp only
            generalize_proofs hp
            revert hp
            rw [finProdFinEquiv.symm_apply_apply]
            intro _; rfl }
      refine Fintype.sum_equiv eZ _ _ fun z => ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        piTensorMatrix_apply]
      refine prod_congr rfl fun i _ => ?_
      congr 1 <;> funext r <;> by_cases hr : r ∈ Ji i
      · have hk : finProdFinEquiv (i, r) ∈ J := by
          simpa [J, Ji, mem_erasedSet, f₁, piMulEquiv] using hr
        simp [piMulEquiv, hr, hk, eZ]
      · have hk : finProdFinEquiv (i, r) ∉ J := by
          simpa [J, Ji, mem_erasedSet, f₁, piMulEquiv] using hr
        simp [piMulEquiv, hr, hk, f₁]
      · have hk : finProdFinEquiv (i, r) ∈ J := by
          simpa [J, Ji, mem_erasedSet, f₁, piMulEquiv] using hr
        simp [piMulEquiv, hr, hk, eZ]
      · have hk : finProdFinEquiv (i, r) ∉ J := by
          simpa [J, Ji, mem_erasedSet, f₁, piMulEquiv] using hr
        simp [piMulEquiv, hr, hk, f₂]
    · intro J' _ hJ'
      rw [Matrix.smul_apply, eraseSubsetChannel_apply_eq_zero_of_ne J' _ (Or.inl (Ne.symm hJ')),
        smul_zero]
    · simp
  · -- When `erasedSet y₁ ≠ erasedSet y₂`, both sides vanish.
    let X := Matrix.reindex (piMulEquiv m n (Fin q)).symm (piMulEquiv m n (Fin q)).symm
      (piTensorMatrix A)
    have hL0 : ∑ J : Finset (Fin (m * n)),
        ((δ ^ #J * (1 - δ) ^ (m * n - #J)) • eraseSubsetChannel q (m * n) J X) y₁ y₂ = 0 := by
      refine Finset.sum_eq_zero fun J _ => ?_
      have hne : erasedSet y₁ ≠ J ∨ erasedSet y₂ ≠ J := by
        by_contra h; push Not at h; exact hsame (h.1.trans h.2.symm)
      rw [Matrix.smul_apply, eraseSubsetChannel_apply_eq_zero_of_ne J _ hne, smul_zero]
    have hex : ∃ i : Fin m, erasedSet (f₁ i) ≠ erasedSet (f₂ i) := by
      by_contra hall; push Not at hall
      apply hsame; ext k
      have hi := hall (finProdFinEquiv.symm k).1
      have hr : (finProdFinEquiv.symm k).2 ∈ erasedSet (f₁ (finProdFinEquiv.symm k).1) ↔
          (finProdFinEquiv.symm k).2 ∈ erasedSet (f₂ (finProdFinEquiv.symm k).1) := by rw [hi]
      simp only [mem_erasedSet] at hr ⊢
      simp only [f₁, f₂, piMulEquiv, Equiv.coe_fn_mk] at hr
      rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at hr
    obtain ⟨i₀, hi₀⟩ := hex
    have hR0 : ∏ i : Fin m, iidErasureChannel q n δ hδ0 hδ1 (A i) (f₁ i) (f₂ i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [iidErasureChannel_apply, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun J _ => ?_
      have hne : erasedSet (f₁ i₀) ≠ J ∨ erasedSet (f₂ i₀) ≠ J := by
        by_contra h; push Not at h; exact hi₀ (h.1.trans h.2.symm)
      rw [Matrix.smul_apply, eraseSubsetChannel_apply_eq_zero_of_ne J _ hne, smul_zero]
    change _ = ∏ i : Fin m, iidErasureChannel q n δ hδ0 hδ1 (A i) (f₁ i) (f₂ i)
    rw [hL0, hR0]

/-- **Tensor-power multiplicativity** for `iidErasureChannel`: taking the `m`-fold i.i.d. tensor
power of any pure ensemble `(p, φ)` on `n` channel uses produces a finite pure ensemble on
`m * n` channel uses whose three converse information quantities scale by exact factor `m`. -/
theorem cqChannelOutput_iid_tensorPower (q n m : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {U : Type*} [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {φ : U → EuclideanSpace ℂ ((Fin n → Fin q) × (Fin n → Fin q))} (hφ : ∀ u, ‖φ u‖ = 1) :
    let σ₁ := cqChannelOutput (iidErasureChannel q n δ hδ0 hδ1) p φ
    ∃ (k : ℕ) (p' : Fin k → ℝ)
      (φ' : Fin k → EuclideanSpace ℂ ((Fin (m * n) → Fin q) × (Fin (m * n) → Fin q))),
      (∀ u, 0 ≤ p' u) ∧ (∑ u, p' u = 1) ∧ (∀ u, ‖φ' u‖ = 1) ∧
      let σₘ := cqChannelOutput (iidErasureChannel q (m * n) δ hδ0 hδ1) p' φ'
      mutualInfo σₘ = (m : ℝ) * mutualInfo σ₁ ∧
      cqCoherentInfo σₘ = (m : ℝ) * cqCoherentInfo σ₁ ∧
      mutualInfo (cqMarginalUB σₘ) = (m : ℝ) * mutualInfo (cqMarginalUB σ₁) := by
  intro σ₁
  let N₁ := iidErasureChannel q n δ hδ0 hδ1
  let Nₘ := iidErasureChannel q (m * n) δ hδ0 hδ1
  let Uₘ := Fin m → U
  let pₘ : Uₘ → ℝ := fun u => ∏ i : Fin m, p (u i)
  have hpₘ0 (u : Uₘ) : 0 ≤ pₘ u := Finset.prod_nonneg fun i _ => hp0 (u i)
  have hpₘ1 : ∑ u : Uₘ, pₘ u = 1 := by
    rw [← Fintype.prod_sum]; simp [hp1]
  let eA : (Fin (m * n) → Fin q) ≃ (Fin m → Fin n → Fin q) := piMulEquiv m n (Fin q)
  let eB : (Fin (m * n) → Option (Fin q)) ≃ (Fin m → Fin n → Option (Fin q)) :=
    piMulEquiv m n (Option (Fin q))
  let φₘ : Uₘ → EuclideanSpace ℂ ((Fin (m * n) → Fin q) × (Fin (m * n) → Fin q)) := fun u =>
    WithLp.toLp 2 fun x => ∏ i : Fin m, (φ (u i)).ofLp (eA x.1 i, eA x.2 i)
  let eAA : ((Fin (m * n) → Fin q) × (Fin (m * n) → Fin q)) ≃
      (Fin m → (Fin n → Fin q) × (Fin n → Fin q)) :=
    { toFun := fun ⟨x, y⟩ i => (eA x i, eA y i)
      invFun := fun f => (eA.symm fun i => (f i).1, eA.symm fun i => (f i).2)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun f => by funext i; simp }
  have hφₘ (u : Uₘ) : ‖φₘ u‖ = 1 := by
    have hsq : ‖φₘ u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (x : (Fin (m * n) → Fin q) × (Fin (m * n) → Fin q)) :
          ‖(φₘ u).ofLp x‖ ^ 2 = ∏ i : Fin m, ‖(φ (u i)).ofLp (eAA x i)‖ ^ 2 := by
        simp [φₘ, eAA, Finset.prod_pow]
      simp_rw [hterm]
      rw [eAA.sum_comp (fun f => ∏ i : Fin m, ‖(φ (u i)).ofLp (f i)‖ ^ 2),
        ← Fintype.prod_sum (fun i x => ‖(φ (u i)).ofLp x‖ ^ 2)]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [← EuclideanSpace.norm_sq_eq, hφ (u i), one_pow]
    nlinarith [norm_nonneg (φₘ u)]
  let σₘ := cqChannelOutput Nₘ pₘ φₘ
  have hσ₁_dens : IsDensityMatrix σ₁ := isDensityMatrix_cqChannelOutput N₁ hp0 hp1 hφ
  have hσₘ_dens : IsDensityMatrix σₘ := isDensityMatrix_cqChannelOutput Nₘ hpₘ0 hpₘ1 hφₘ
  let ρ₁ (u : U) : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
    Cslib.Quantum.partialTraceLeft (pureState (φ u))
  let ρₘ (u : Uₘ) : Matrix (Fin (m * n) → Fin q) (Fin (m * n) → Fin q) ℂ :=
    Cslib.Quantum.partialTraceLeft (pureState (φₘ u))
  have hρ₁_dens (u : U) : IsDensityMatrix (ρ₁ u) :=
    (isDensityMatrix_pureState (hφ u)).partialTraceLeft
  have hρₘ_dens (u : Uₘ) : IsDensityMatrix (ρₘ u) :=
    (isDensityMatrix_pureState (hφₘ u)).partialTraceLeft
  have hρₘ_eq (u : Uₘ) : Matrix.reindex eA eA (ρₘ u) = piTensorMatrix (fun i => ρ₁ (u i)) := by
    ext f₁ f₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ρₘ,
      Cslib.Quantum.partialTraceLeft_apply, piTensorMatrix_apply, ρ₁]
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv eA _ _ fun a => ?_
    simp only [pureState_apply, φₘ, star_prod, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp
  have hS_ρₘ (u : Uₘ) : Cslib.Quantum.vonNeumannEntropy (ρₘ u) =
      ∑ i : Fin m, Cslib.Quantum.vonNeumannEntropy (ρ₁ (u i)) := by
    rw [← vonNeumannEntropy_reindex eA (hρₘ_dens u).posSemidef.isHermitian, hρₘ_eq u]
    exact (isDensityMatrix_and_entropy_piTensorMatrix _ fun i => hρ₁_dens (u i)).2
  let ρBar₁ : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ := ∑ u : U, p u • ρ₁ u
  let ρBarₘ : Matrix (Fin (m * n) → Fin q) (Fin (m * n) → Fin q) ℂ := ∑ u : Uₘ, pₘ u • ρₘ u
  have hρBar₁_dens : IsDensityMatrix ρBar₁ := by
    refine ⟨posSemidef_sum _ fun u _ => (hρ₁_dens u).posSemidef.smul (hp0 u), ?_⟩
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, (hρ₁_dens _).trace_eq_one, Complex.real_smul, mul_one,
      ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  have hρBarₘ_eq : Matrix.reindex eA eA ρBarₘ = piTensorMatrix (fun _ : Fin m => ρBar₁) := by
    ext f₁ f₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ρBarₘ, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul, piTensorMatrix_apply, ρBar₁]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun u _ => ?_
    have h1 := congrFun (congrFun (hρₘ_eq u) f₁) f₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piTensorMatrix_apply] at h1
    rw [h1]
    simp only [pₘ, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  -- Evaluate the 5 entropies of `σₘ` as `m` times those of `σ₁`.
  let Hp₁ : ℝ := (∑ u : U, Real.negMulLog (p u)) / Real.log 2
  let Hpₘ : ℝ := (∑ u : Uₘ, Real.negMulLog (pₘ u)) / Real.log 2
  have hHp_eq : Hpₘ = (m : ℝ) * Hp₁ := by
    have hdiag₁ : IsDensityMatrix (Matrix.diagonal fun u : U => (p u : ℂ)) := by
      refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun u =>
        Complex.nonneg_iff.mpr ⟨hp0 u, rfl⟩, ?_⟩
      rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
    have hpi := (isDensityMatrix_and_entropy_piTensorMatrix
      (fun _ : Fin m => Matrix.diagonal fun u : U => (p u : ℂ)) fun _ => hdiag₁).2
    have hpi_diag : piTensorMatrix (fun _ : Fin m => Matrix.diagonal fun u : U => (p u : ℂ)) =
        Matrix.diagonal fun u : Uₘ => (pₘ u : ℂ) := by
      ext u₁ u₂
      rw [piTensorMatrix_apply, Matrix.diagonal_apply]
      by_cases hu : u₁ = u₂
      · subst hu; simp [pₘ, Complex.ofReal_prod]
      · simp only [hu, ite_false]
        have hex : ∃ i : Fin m, u₁ i ≠ u₂ i := by
          by_contra h; push Not at h; exact hu (funext h)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hpi_diag, vonNeumannEntropy_diagonal] at hpi
    simp only [vonNeumannEntropy_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hpi
    exact hpi
  have havg_sum (g : U → ℝ) :
      ∑ u : Uₘ, pₘ u * ∑ i : Fin m, g (u i) = (m : ℝ) * ∑ u : U, p u * g u := by
    have hswap : ∑ u : Uₘ, pₘ u * ∑ i : Fin m, g (u i) =
        ∑ i : Fin m, ∑ u : Uₘ, pₘ u * g (u i) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hterm (i : Fin m) : ∑ u : Uₘ, pₘ u * g (u i) = ∑ u : U, p u * g u := by
      let eSplit : Uₘ ≃ (U × ({j : Fin m // j ≠ i} → U)) :=
        { toFun := fun u => (u i, fun j => u j.1)
          invFun := fun q j => if h : j = i then q.1 else q.2 ⟨j, h⟩
          left_inv := fun u => by funext j; by_cases h : j = i <;> simp [h]
          right_inv := fun ⟨a, f⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
      rw [← eSplit.symm.sum_comp (fun u => pₘ u * g (u i)), Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      have hfac (f : {j : Fin m // j ≠ i} → U) :
          pₘ (eSplit.symm (a, f)) * g (eSplit.symm (a, f) i) =
            (p a * g a) * ∏ j : {j : Fin m // j ≠ i}, p (f j) := by
        have hpi : pₘ (eSplit.symm (a, f)) = p a * ∏ j : {j : Fin m // j ≠ i}, p (f j) := by
          simp only [pₘ]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          congr 1
          · simp [eSplit]
          · rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
            let eSub : {j : Fin m // j ∈ Finset.univ.erase i} ≃ {j : Fin m // j ≠ i} :=
              { toFun := fun ⟨j, hj⟩ => ⟨j, (Finset.mem_erase.mp hj).1⟩
                invFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            refine Fintype.prod_equiv eSub _ _ fun ⟨j, hj⟩ => ?_
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [eSplit, eSub, hne]
        rw [hpi]
        have heq : eSplit.symm (a, f) i = a := by simp [eSplit]
        rw [heq]; ring
      simp_rw [hfac, ← Finset.mul_sum, ← Fintype.prod_sum, hp1, Finset.prod_const_one, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS_U₁ : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight (cqMarginalUB σ₁)) =
      Hp₁ := by
    rw [cqMarginalUB_cqChannelOutput N₁ p φ,
      partialTraceRight_blockDiagState p
        (fun u => (N₁.apply_isDensityMatrix (hρ₁_dens u)).trace_eq_one),
      vonNeumannEntropy_diagonal]
  have hS_Uₘ : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight (cqMarginalUB σₘ)) =
      (m : ℝ) * Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceRight (cqMarginalUB σ₁)) := by
    rw [cqMarginalUB_cqChannelOutput Nₘ pₘ φₘ,
      partialTraceRight_blockDiagState pₘ
        (fun u => (Nₘ.apply_isDensityMatrix (hρₘ_dens u)).trace_eq_one),
      vonNeumannEntropy_diagonal, hS_U₁]
    exact hHp_eq
  have hS_Bₘ : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σₘ) =
      (m : ℝ) * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σ₁) := by
    rw [partialTraceLeft_cqChannelOutput Nₘ pₘ φₘ, partialTraceLeft_cqChannelOutput N₁ p φ]
    have hNbar : Nₘ ρBarₘ = Matrix.reindex eB.symm eB.symm
        (piTensorMatrix fun _ : Fin m => N₁ ρBar₁) := by
      have hinv : ρBarₘ = Matrix.reindex eA.symm eA.symm
          (piTensorMatrix fun _ : Fin m => ρBar₁) := by
        rw [← hρBarₘ_eq]; ext x y; simp
      rw [hinv]
      exact iidErasureChannel_mul_piTensorMatrix q m n δ hδ0 hδ1 _
    rw [hNbar, vonNeumannEntropy_reindex eB.symm
        (isDensityMatrix_and_entropy_piTensorMatrix _
          fun _ => N₁.apply_isDensityMatrix hρBar₁_dens).1.posSemidef.isHermitian,
      (isDensityMatrix_and_entropy_piTensorMatrix _
        fun _ => N₁.apply_isDensityMatrix hρBar₁_dens).2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hS_UAₘ : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σₘ) =
      (m : ℝ) * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σ₁) := by
    rw [partialTraceRight_cqChannelOutput Nₘ pₘ φₘ, partialTraceRight_cqChannelOutput N₁ p φ,
      vonNeumannEntropy_blockDiagState pₘ
        (fun u => (isDensityMatrix_pureState (hφₘ u)).partialTraceRight),
      vonNeumannEntropy_blockDiagState p
        (fun u => (isDensityMatrix_pureState (hφ u)).partialTraceRight)]
    simp_rw [fun u => vonNeumannEntropy_partialTrace_pureState_eq (φₘ u),
      fun u => vonNeumannEntropy_partialTrace_pureState_eq (φ u)]
    change Hpₘ + ∑ u : Uₘ, pₘ u * Cslib.Quantum.vonNeumannEntropy (ρₘ u) =
      (m : ℝ) * (Hp₁ + ∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy (ρ₁ u))
    simp_rw [hS_ρₘ]
    rw [hHp_eq, havg_sum (fun u => Cslib.Quantum.vonNeumannEntropy (ρ₁ u))]
    ring
  have hS_UBₘ : Cslib.Quantum.vonNeumannEntropy (cqMarginalUB σₘ) =
      (m : ℝ) * Cslib.Quantum.vonNeumannEntropy (cqMarginalUB σ₁) := by
    rw [cqMarginalUB_cqChannelOutput Nₘ pₘ φₘ, cqMarginalUB_cqChannelOutput N₁ p φ,
      vonNeumannEntropy_blockDiagState pₘ (fun u => Nₘ.apply_isDensityMatrix (hρₘ_dens u)),
      vonNeumannEntropy_blockDiagState p (fun u => N₁.apply_isDensityMatrix (hρ₁_dens u))]
    have hent_u (u : Uₘ) : Cslib.Quantum.vonNeumannEntropy (Nₘ (ρₘ u)) =
        ∑ i : Fin m, Cslib.Quantum.vonNeumannEntropy (N₁ (ρ₁ (u i))) := by
      have hinv : ρₘ u = Matrix.reindex eA.symm eA.symm (piTensorMatrix fun i => ρ₁ (u i)) := by
        rw [← hρₘ_eq u]; ext x y; simp
      rw [hinv, iidErasureChannel_mul_piTensorMatrix q m n δ hδ0 hδ1,
        vonNeumannEntropy_reindex eB.symm
          (isDensityMatrix_and_entropy_piTensorMatrix _
            fun i => N₁.apply_isDensityMatrix (hρ₁_dens (u i))).1.posSemidef.isHermitian,
        (isDensityMatrix_and_entropy_piTensorMatrix _
          fun i => N₁.apply_isDensityMatrix (hρ₁_dens (u i))).2]
    simp_rw [hent_u]
    change Hpₘ + ∑ u : Uₘ, pₘ u * ∑ i : Fin m, Cslib.Quantum.vonNeumannEntropy (N₁ (ρ₁ (u i))) =
      (m : ℝ) * (Hp₁ + ∑ u : U, p u * Cslib.Quantum.vonNeumannEntropy (N₁ (ρ₁ u)))
    rw [hHp_eq, havg_sum (fun u => Cslib.Quantum.vonNeumannEntropy (N₁ (ρ₁ u)))]
    ring
  have hS_UABₘ : Cslib.Quantum.vonNeumannEntropy σₘ =
      (m : ℝ) * Cslib.Quantum.vonNeumannEntropy σ₁ := by
    rw [vonNeumannEntropy_cqChannelOutput Nₘ hpₘ0 hpₘ1 hφₘ,
      vonNeumannEntropy_cqChannelOutput N₁ hp0 hp1 hφ]
    let eAB : ((Fin (m * n) → Fin q) × (Fin (m * n) → Option (Fin q))) ≃
        (Fin m → (Fin n → Fin q) × (Fin n → Option (Fin q))) :=
      { toFun := fun ⟨x, y⟩ i => (eA x i, eB y i)
        invFun := fun f => (eA.symm fun i => (f i).1, eB.symm fun i => (f i).2)
        left_inv := fun ⟨x, y⟩ => by simp
        right_inv := fun f => by funext i; simp }
    have hent_u (u : Uₘ) : Cslib.Quantum.vonNeumannEntropy
        (Nₘ.tensorIdLeft (Fin (m * n) → Fin q) (pureState (φₘ u))) =
        ∑ i : Fin m, Cslib.Quantum.vonNeumannEntropy
          (N₁.tensorIdLeft (Fin n → Fin q) (pureState (φ (u i)))) := by
      have hre : Matrix.reindex eAB eAB
          (Nₘ.tensorIdLeft (Fin (m * n) → Fin q) (pureState (φₘ u))) =
          piTensorMatrix fun i => N₁.tensorIdLeft (Fin n → Fin q) (pureState (φ (u i))) := by
        ext p₁ p₂
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piTensorMatrix_apply]
        have hblk : matrixBlock (pureState (φₘ u))
            (eA.symm fun i => (p₁ i).1) (eA.symm fun i => (p₂ i).1) =
            Matrix.reindex eA.symm eA.symm (piTensorMatrix fun i =>
              matrixBlock (pureState (φ (u i))) (p₁ i).1 (p₂ i).1) := by
          ext x₁ x₂
          simp only [matrixBlock_apply, pureState_apply, φₘ, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm, piTensorMatrix_apply, star_prod,
            ← Finset.prod_mul_distrib]
          refine prod_congr rfl fun i _ => by simp
        have hfun : (eAB.symm p₁).1 = eA.symm (fun i => (p₁ i).1) ∧
            (eAB.symm p₂).1 = eA.symm (fun i => (p₂ i).1) ∧
            (eAB.symm p₁).2 = eB.symm (fun i => (p₁ i).2) ∧
            (eAB.symm p₂).2 = eB.symm (fun i => (p₂ i).2) := ⟨rfl, rfl, rfl, rfl⟩
        change (Nₘ.tensorIdLeft (Fin (m * n) → Fin q) (pureState (φₘ u)))
            (eAB.symm p₁) (eAB.symm p₂) =
          ∏ i : Fin m, (N₁.tensorIdLeft (Fin n → Fin q) (pureState (φ (u i)))) (p₁ i) (p₂ i)
        rw [QuantumChannel.tensorIdLeft_apply, hfun.1, hfun.2.1, hfun.2.2.1, hfun.2.2.2, hblk,
          iidErasureChannel_mul_piTensorMatrix q m n δ hδ0 hδ1]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          piTensorMatrix_apply]
        refine prod_congr rfl fun i _ => ?_
        have hti := QuantumChannel.tensorIdLeft_apply (κ := Fin n → Fin q) N₁
          (pureState (φ (u i))) (p₁ i).1 (p₂ i).1 (p₁ i).2 (p₂ i).2
        change (N₁ (matrixBlock (pureState (φ (u i))) (p₁ i).1 (p₂ i).1))
            (eB (eB.symm fun j => (p₁ j).2) i) (eB (eB.symm fun j => (p₂ j).2) i) =
          (N₁.tensorIdLeft (Fin n → Fin q) (pureState (φ (u i))))
            ((p₁ i).1, (p₁ i).2) ((p₂ i).1, (p₂ i).2)
        rw [hti, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [← vonNeumannEntropy_reindex eAB
          ((Nₘ.tensorIdLeft _).apply_isDensityMatrix
            (isDensityMatrix_pureState (hφₘ u))).posSemidef.isHermitian,
        hre,
        (isDensityMatrix_and_entropy_piTensorMatrix _ fun i =>
          (N₁.tensorIdLeft _).apply_isDensityMatrix (isDensityMatrix_pureState (hφ (u i)))).2]
    simp_rw [hent_u]
    change Hpₘ + ∑ u : Uₘ, pₘ u * ∑ i : Fin m,
        Cslib.Quantum.vonNeumannEntropy
          (N₁.tensorIdLeft (Fin n → Fin q) (pureState (φ (u i)))) =
      (m : ℝ) * (Hp₁ + ∑ u : U, p u *
        Cslib.Quantum.vonNeumannEntropy (N₁.tensorIdLeft (Fin n → Fin q) (pureState (φ u))))
    rw [hHp_eq, havg_sum (fun u =>
      Cslib.Quantum.vonNeumannEntropy (N₁.tensorIdLeft (Fin n → Fin q) (pureState (φ u))))]
    ring
  -- Reindex `Uₘ` to `Fin (Fintype.card Uₘ)`.
  let eFin : Uₘ ≃ Fin (Fintype.card Uₘ) := Fintype.equivFin Uₘ
  obtain ⟨hmi_re, hcoh_re, hub_re⟩ :=
    cqChannelOutput_info_reindex Nₘ eFin pₘ φₘ hpₘ0 hpₘ1 hφₘ
  refine ⟨Fintype.card Uₘ, pₘ ∘ eFin.symm, φₘ ∘ eFin.symm,
    fun u => hpₘ0 _, by simp only [Function.comp_apply]; rw [eFin.symm.sum_comp pₘ, hpₘ1],
    fun u => hφₘ _, ?_, ?_, ?_⟩
  · rw [← hmi_re, mutualInfo_eq, mutualInfo_eq, hS_UAₘ, hS_Bₘ, hS_UABₘ]; ring
  · rw [← hcoh_re, cqCoherentInfo_eq_sub hσₘ_dens, cqCoherentInfo_eq_sub hσ₁_dens,
      hS_UBₘ, hS_UABₘ]; ring
  · rw [← hub_re, mutualInfo_eq, mutualInfo_eq, partialTraceLeft_cqMarginalUB,
      partialTraceLeft_cqMarginalUB, hS_Uₘ, hS_Bₘ, hS_UBₘ]; ring

/-- **Superadditivity of the erasure rate region**:
`n • erasureParamRegion q δ ⊆ 𝓡^{(1)}(𝓔_{q, δ}^{⊗ n})` for all `1 ≤ q`, `n : ℕ`, `0 ≤ δ ≤ 1`. -/
theorem nsmul_erasureParamRegion_subset_oneShotRateRegion_iid {q : ℕ} (hq : 1 ≤ q) (n : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (n : ℝ) • erasureParamRegion q δ ⊆
      oneShotRateRegion (iidErasureChannel q n δ hδ0 hδ1) := by
  rintro r ⟨⟨C, Q, E⟩, hmem, rfl⟩
  rw [← oneShotRateRegion_erasureChannel_eq hq hδ0 hδ1] at hmem
  obtain ⟨k, p, φ, hp0, hp1, hφ, h1, h2, h3⟩ := hmem
  -- Transport ensemble from `Fin q` (`erasureChannel`) to `Fin 1 → Fin q`.
  let e1A : (Fin 1 → Fin q) ≃ Fin q := Equiv.funUnique (Fin 1) (Fin q)
  let e1B : (Fin 1 → Option (Fin q)) ≃ Option (Fin q) := Equiv.funUnique (Fin 1) (Option (Fin q))
  let φ₁ : Fin k → EuclideanSpace ℂ ((Fin 1 → Fin q) × (Fin 1 → Fin q)) := fun u =>
    WithLp.toLp 2 fun x => (φ u).ofLp (e1A x.1, e1A x.2)
  have hφ₁ (u : Fin k) : ‖φ₁ u‖ = 1 := by
    have hsq : ‖φ₁ u‖ ^ 2 = ‖φ u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact (e1A.prodCongr e1A).sum_comp fun y => ‖(φ u).ofLp y‖ ^ 2
    rw [hφ u, one_pow] at hsq
    nlinarith [norm_nonneg (φ₁ u)]
  have hiid1 (M : Matrix (Fin 1 → Fin q) (Fin 1 → Fin q) ℂ) :
      Matrix.reindex e1B e1B (iidErasureChannel q 1 δ hδ0 hδ1 M) =
        erasureChannel q δ hδ0 hδ1 (Matrix.reindex e1A e1A M) := by
    have hpi : M = piTensorMatrix (fun _ : Fin 1 => Matrix.reindex e1A e1A M) := by
      ext x y
      simp only [piTensorMatrix_apply, Fin.prod_univ_one, Matrix.reindex_apply,
        Matrix.submatrix_apply, e1A, Equiv.funUnique_symm_apply]
      congr 1 <;> funext i <;> fin_cases i <;> rfl
    conv_lhs => rw [hpi, iidErasureChannel_piTensorMatrix]
    ext y₁ y₂
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, piTensorMatrix_apply, e1B]
  let σ₀ := cqChannelOutput (erasureChannel q δ hδ0 hδ1) p φ
  let σ₁ := cqChannelOutput (iidErasureChannel q 1 δ hδ0 hδ1) p φ₁
  let eTot : ((Fin k × (Fin 1 → Fin q)) × (Fin 1 → Option (Fin q))) ≃
      ((Fin k × Fin q) × Option (Fin q)) :=
    ((Equiv.refl (Fin k)).prodCongr e1A).prodCongr e1B
  have hre_σ : Matrix.reindex eTot eTot σ₁ = σ₀ := by
    ext ⟨⟨u₁, a₁⟩, b₁⟩ ⟨⟨u₂, a₂⟩, b₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, σ₁, σ₀, cqChannelOutput_apply,
      eTot, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    by_cases hu : u₁ = u₂
    · subst hu
      simp only [ite_true]
      congr 1
      change ((iidErasureChannel q 1 δ hδ0 hδ1).tensorIdLeft (Fin 1 → Fin q) (pureState (φ₁ u₁)))
          (e1A.symm a₁, e1B.symm b₁) (e1A.symm a₂, e1B.symm b₂) =
        ((erasureChannel q δ hδ0 hδ1).tensorIdLeft (Fin q) (pureState (φ u₁))) (a₁, b₁) (a₂, b₂)
      rw [QuantumChannel.tensorIdLeft_apply, QuantumChannel.tensorIdLeft_apply]
      have h1' := congrFun (congrFun (hiid1
        (matrixBlock (pureState (φ₁ u₁)) (e1A.symm a₁) (e1A.symm a₂))) b₁) b₂
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h1'
      have hblk : (matrixBlock (pureState (φ₁ u₁)) (e1A.symm a₁) (e1A.symm a₂)).submatrix
          e1A.symm e1A.symm = matrixBlock (pureState (φ u₁)) a₁ a₂ := by
        ext x₁ x₂; simp [matrixBlock_apply, pureState_apply, φ₁, e1A]
      dsimp only
      rw [h1', hblk]
    · simp [hu]
  have hσ₁_dens : IsDensityMatrix σ₁ := isDensityMatrix_cqChannelOutput _ hp0 hp1 hφ₁
  have hσ₀_dens : IsDensityMatrix σ₀ := isDensityMatrix_cqChannelOutput _ hp0 hp1 hφ
  have hS_eq : Cslib.Quantum.vonNeumannEntropy σ₁ = Cslib.Quantum.vonNeumannEntropy σ₀ := by
    rw [← hre_σ, vonNeumannEntropy_reindex eTot hσ₁_dens.posSemidef.isHermitian]
  have hUB_re : Matrix.reindex ((Equiv.refl (Fin k)).prodCongr e1B)
      ((Equiv.refl (Fin k)).prodCongr e1B) (cqMarginalUB σ₁) = cqMarginalUB σ₀ := by
    ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
    rw [← hre_σ]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cqMarginalUB_apply, eTot,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    exact (e1A.symm.sum_comp fun a => σ₁ ((u₁, a), e1B.symm b₁) ((u₂, a), e1B.symm b₂)).symm
  have hmi_eq : mutualInfo σ₁ = mutualInfo σ₀ := by
    have hR : Matrix.reindex ((Equiv.refl (Fin k)).prodCongr e1A)
        ((Equiv.refl (Fin k)).prodCongr e1A) (Cslib.Quantum.partialTraceRight σ₁) =
        Cslib.Quantum.partialTraceRight σ₀ := by
      ext ⟨u₁, a₁⟩ ⟨u₂, a₂⟩
      rw [← hre_σ]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
        Cslib.Quantum.partialTraceRight_apply, eTot, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply]
      exact (e1B.symm.sum_comp fun b => σ₁ ((u₁, e1A.symm a₁), b) ((u₂, e1A.symm a₂), b)).symm
    have hL : Matrix.reindex e1B e1B (Cslib.Quantum.partialTraceLeft σ₁) =
        Cslib.Quantum.partialTraceLeft σ₀ := by
      ext b₁ b₂
      rw [← hre_σ]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Cslib.Quantum.partialTraceLeft_apply,
        eTot, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm]
      exact (((Equiv.refl (Fin k)).prodCongr e1A).symm.sum_comp
        fun p => σ₁ (p, e1B.symm b₁) (p, e1B.symm b₂)).symm
    rw [mutualInfo_eq, mutualInfo_eq, hS_eq,
      ← vonNeumannEntropy_reindex ((Equiv.refl (Fin k)).prodCongr e1A)
        hσ₁_dens.partialTraceRight.posSemidef.isHermitian, hR,
      ← vonNeumannEntropy_reindex e1B hσ₁_dens.partialTraceLeft.posSemidef.isHermitian, hL]
  have hd1 : IsDensityMatrix (cqMarginalUB σ₁) := by
    rw [cqMarginalUB_cqChannelOutput]
    exact isDensityMatrix_blockDiagState hp0 hp1 fun u =>
      (iidErasureChannel q 1 δ hδ0 hδ1).apply_isDensityMatrix
        (isDensityMatrix_pureState (hφ₁ u)).partialTraceLeft
  have hSUB : Cslib.Quantum.vonNeumannEntropy (cqMarginalUB σ₁) =
      Cslib.Quantum.vonNeumannEntropy (cqMarginalUB σ₀) := by
    rw [← hUB_re, vonNeumannEntropy_reindex ((Equiv.refl (Fin k)).prodCongr e1B)
      hd1.posSemidef.isHermitian]
  have hcoh_eq : cqCoherentInfo σ₁ = cqCoherentInfo σ₀ := by
    rw [cqCoherentInfo_eq_sub hσ₁_dens, cqCoherentInfo_eq_sub hσ₀_dens, hSUB, hS_eq]
  have hub_eq : mutualInfo (cqMarginalUB σ₁) = mutualInfo (cqMarginalUB σ₀) := by
    have hU : Cslib.Quantum.partialTraceRight (cqMarginalUB σ₁) =
        Cslib.Quantum.partialTraceRight (cqMarginalUB σ₀) := by
      ext u₁ u₂
      rw [← hUB_re]
      simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_symm, Equiv.refl_apply]
      exact (e1B.symm.sum_comp fun b => cqMarginalUB σ₁ (u₁, b) (u₂, b)).symm
    have hB : Matrix.reindex e1B e1B (Cslib.Quantum.partialTraceLeft (cqMarginalUB σ₁)) =
        Cslib.Quantum.partialTraceLeft (cqMarginalUB σ₀) := by
      ext b₁ b₂
      rw [← hUB_re]
      simp [Cslib.Quantum.partialTraceLeft_apply]
    rw [mutualInfo_eq, mutualInfo_eq, hU, hSUB,
      ← vonNeumannEntropy_reindex e1B hd1.partialTraceLeft.posSemidef.isHermitian, hB]
  -- Apply `n`-fold tensor power to `iidErasureChannel q 1 δ` (`n * 1 = n`).
  suffices hmul : (n : ℝ) • (C, Q, E) ∈
      oneShotRateRegion (iidErasureChannel q (n * 1) δ hδ0 hδ1) by
    rwa [Nat.mul_one] at hmul
  obtain ⟨k', p', φ', hp'0, hp'1, hφ', hmi_n, hcoh_n, hub_n⟩ :=
    cqChannelOutput_iid_tensorPower q 1 n δ hδ0 hδ1 hp0 hp1 hφ₁
  refine ⟨k', p', φ', hp'0, hp'1, hφ', ?_, ?_, ?_⟩
  · simp only [Prod.smul_mk, smul_eq_mul]
    rw [hmi_n, hmi_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · simp only [Prod.smul_mk, smul_eq_mul]
    rw [hcoh_n, hcoh_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · simp only [Prod.smul_mk, smul_eq_mul]
    rw [hub_n, hcoh_n, hub_eq, hcoh_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]

end TensorPowerErasure

end Papers.arxiv_2202_02184
