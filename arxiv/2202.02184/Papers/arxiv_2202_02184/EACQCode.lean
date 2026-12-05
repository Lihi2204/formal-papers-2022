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

public import Papers.arxiv_2202_02184.Purification

/-!
# Quantum instruments and catalytic EACQ codes (Section 2)

This module formalizes finite-dimensional quantum instruments, catalytic entanglement-assisted
classical and quantum error correcting codes (EACQ codes) over a quantum channel `𝓝`, their four
snapshot states `Γ`, `Ω`, `Ω̄`, `Γ̄`, ideal output `Γ̄_ideal`, trace-distance error criterion,
marginal error bounds, and untouched marginals `M R T_B` in `Ω̄` and `M R` in `Γ̄`
(`arXiv:2202.02184`, Section 2).

## Main definitions

* `QuantumInstrument`: finite family of completely positive maps summing to a trace-preserving map.
* `EACQCode`: general catalytic EACQ code `(φ_i, φ_f, 𝓔, 𝓓)` over a quantum channel `𝓝`.
* `EACQCode.Gamma`, `EACQCode.Omega`, `EACQCode.OmegaBar`, `EACQCode.GammaBar`,
  `EACQCode.GammaBarIdeal`, `EACQCode.HasError`: the four snapshot states and error criterion.

## Main results

* `EACQCode.hasError_marginals`: marginal trace-distance error bounds (`main.tex:377-385`).
* `EACQCode.OmegaBar_marginal_MRTB`: `Ω̄^{MR T_B} = π^M ⊗ π^R ⊗ φ_i^{T_B}`.
* `EACQCode.GammaBar_marginal_MR`: `Γ̄^{MR} = π^M ⊗ π^R`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Quantum instruments -/

section QuantumInstruments

/-- A finite-dimensional quantum instrument: a finite family of completely positive maps whose
sum is trace preserving. -/
@[ext]
structure QuantumInstrument (ιA : Type*) (ιB : Type*) (κ : Type*)
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype κ] [DecidableEq κ] where
  /-- The CP map corresponding to classical outcome `k : κ`. -/
  branch : κ → (Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
  /-- Each branch is completely positive. -/
  isCP : ∀ k, IsCompletelyPositive (branch k)
  /-- The sum of all branches is trace preserving. -/
  sum_isTP : IsTracePreserving (∑ k : κ, branch k)

namespace QuantumInstrument

variable {ιA ιB κ : Type*} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype κ] [DecidableEq κ]

private def toLinearMapAux (I : QuantumInstrument ιA ιB κ) :
    Matrix ιA ιA ℂ →ₗ[ℂ] Matrix (κ × ιB) (κ × ιB) ℂ where
  toFun X := Matrix.of fun p q => if p.1 = q.1 then I.branch p.1 X p.2 q.2 else 0
  map_add' X Y := by
    ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩; by_cases h : k₁ = k₂ <;> simp [h, map_add]
  map_smul' c X := by
    ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩; by_cases h : k₁ = k₂ <;> simp [h, map_smul]

/-- The classical–quantum channel `X ↦ ∑_k |k⟩⟨k| ⊗ I_k(X)` induced by an instrument `I`. -/
def toChannel (I : QuantumInstrument ιA ιB κ) : QuantumChannel ιA (κ × ιB) where
  toLinearMap := I.toLinearMapAux
  isCP := fun α _ _ X hX => by
    have heq : tensorIdMap α I.toLinearMapAux X =
        ∑ k : κ,
          let P : Matrix (α × (κ × ιB)) (α × ιB) ℂ :=
            Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = k ∧ p.2.2 = q.2 then 1 else 0
          P * tensorIdMap α (I.branch k) X * Pᴴ := by
      ext ⟨a₁, k₁, b₁⟩ ⟨a₂, k₂, b₂⟩
      rw [tensorIdMap_apply, Matrix.sum_apply]
      dsimp only [toLinearMapAux, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [ite_true]
        rw [Finset.sum_eq_single k₁]
        · rw [Matrix.mul_apply, Finset.sum_eq_single (a₂, b₂)]
          · rw [Matrix.mul_apply, Finset.sum_eq_single (a₁, b₁)]
            · simp
            · intro q _ hq
              have hne : ¬ (a₁ = q.1 ∧ b₁ = q.2) := fun ⟨h1, h2⟩ => hq (Prod.ext h1.symm h2.symm)
              simp [hne]
            · simp
          · intro q _ hq
            have hne : ¬ (a₂ = q.1 ∧ b₂ = q.2) := fun ⟨h1, h2⟩ => hq (Prod.ext h1.symm h2.symm)
            simp [conjTranspose_apply, hne]
          · simp
        · intro k _ hk'
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun q _ => ?_
          simp [conjTranspose_apply, Ne.symm hk']
        · simp
      · simp only [hk, ite_false]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases h1 : k₁ = k
        · subst h1; simp [conjTranspose_apply, Ne.symm hk]
        · suffices h0 : ∑ r : α × ιB,
              (if a₁ = r.1 ∧ k₁ = k ∧ b₁ = r.2 then (1 : ℂ) else 0) *
                tensorIdMap α (I.branch k) X r q = 0 by
            simp only [Matrix.mul_apply, Matrix.of_apply]
            rw [h0, zero_mul]
          exact Finset.sum_eq_zero fun r _ => by simp [h1]
    rw [heq]
    exact posSemidef_sum _ fun k _ =>
      ((I.isCP k).tensorIdMap_posSemidef_any α hX).mul_mul_conjTranspose_same _
  isTP := fun X => by
    rw [Matrix.trace, Fintype.sum_prod_type]
    have h1 := I.sum_isTP X
    rw [LinearMap.coe_sum, Finset.sum_apply, Matrix.trace_sum] at h1
    rw [← h1]
    refine sum_congr rfl fun k _ => ?_
    simp [toLinearMapAux, Matrix.trace, diag_apply]

@[simp]
theorem toChannel_apply (I : QuantumInstrument ιA ιB κ) (X : Matrix ιA ιA ℂ)
    (k₁ k₂ : κ) (b₁ b₂ : ιB) :
    I.toChannel X (k₁, b₁) (k₂, b₂) = if k₁ = k₂ then I.branch k₁ X b₁ b₂ else 0 := by
  simp [toChannel, toLinearMapAux]

end QuantumInstrument

end QuantumInstruments

/-! ### Catalytic EACQ codes and snapshot states (Section 2) -/

section EACQSetup

/-- A general catalytic **entanglement-assisted classical and quantum error correcting code**
(EACQ code) over a quantum channel `N : L(ιA) → L(ιB)` (`main.tex:327-390`). -/
structure EACQCode {ιA ιB M X TA TB TA' TB' V W : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype TA] [DecidableEq TA] [Nonempty TA]
    [Fintype TB] [DecidableEq TB] [Nonempty TB]
    [Fintype TA'] [DecidableEq TA'] [Nonempty TA']
    [Fintype TB'] [DecidableEq TB'] [Nonempty TB']
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    (N : QuantumChannel ιA ιB) where
  /-- Initial shared pure entangled state `φ_i^{T_A T_B}`. -/
  phiInit : EuclideanSpace ℂ (TA × TB)
  /-- Normalization `‖φ_i‖ = 1`. -/
  phiInit_norm : ‖phiInit‖ = 1
  /-- Target final shared pure entangled state `φ_f^{T_A' T_B'}`. -/
  phiFinal : EuclideanSpace ℂ (TA' × TB')
  /-- Normalization `‖φ_f‖ = 1`. -/
  phiFinal_norm : ‖phiFinal‖ = 1
  /-- Encoding quantum instruments `{𝓔_{m, v} : L(X T_A) → L(T_A' A W)}_{v ∈ V}` for `m ∈ M`. -/
  encode : M → QuantumInstrument (X × TA) (TA' × (ιA × W)) V
  /-- Decoding quantum instruments `{𝓓_{v, m'} : L(B W T_B) → L(X̂ T_B')}_{m' ∈ M}` for `v ∈ V`. -/
  decode : V → QuantumInstrument (ιB × (W × TB)) (X × TB') M

namespace EACQCode

variable {ιA ιB M X TA TB TA' TB' V W : Type*}
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype M] [DecidableEq M] [Nonempty M]
  [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype TA] [DecidableEq TA] [Nonempty TA]
  [Fintype TB] [DecidableEq TB] [Nonempty TB]
  [Fintype TA'] [DecidableEq TA'] [Nonempty TA']
  [Fintype TB'] [DecidableEq TB'] [Nonempty TB']
  [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype W] [DecidableEq W] [Nonempty W]
  {N : QuantumChannel ιA ιB}

/-- Initial entanglement `E₁ = S(φ_i^{T_A})` in ebits. -/
@[expose] def E1 (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight (pureState code.phiInit))

/-- Generated final entanglement `E₂ = S(φ_f^{T_A'})` in ebits. -/
@[expose] def E2 (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight (pureState code.phiFinal))

/-- Invested noiseless quantum transmission `Q₁ = log₂ |W|` in qubits. -/
@[expose] def Q1 (_code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) : ℝ := Real.logb 2 (Fintype.card W)

/-- Transmitted quantum information `Q₂ = log₂ |X|` in qubits. -/
@[expose] def Q2 (_code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) : ℝ := Real.logb 2 (Fintype.card X)

/-- Invested noiseless classical transmission `C₁ = log₂ |V|` in cbits. -/
@[expose] def C1 (_code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) : ℝ := Real.logb 2 (Fintype.card V)

/-- Transmitted classical information `C₂ = log₂ |M|` in cbits. -/
@[expose] def C2 (_code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) : ℝ := Real.logb 2 (Fintype.card M)

/-- Net (amortized) entanglement consumption `E = E₁ - E₂`. -/
@[expose] def netE (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) : ℝ := code.E1 - code.E2

/-- Net (amortized) quantum transmission `Q = Q₂ - Q₁`. -/
@[expose] def netQ (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) : ℝ := code.Q2 - code.Q1

/-- Net (amortized) classical transmission `C = C₂ - C₁`. -/
@[expose] def netC (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) : ℝ := code.C2 - code.C1

theorem E1_eq_entropy (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) :
    code.E1 = Cslib.Quantum.vonNeumannEntropy
      (Cslib.Quantum.partialTraceRight (pureState code.phiInit)) := rfl

theorem E2_eq_entropy (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) :
    code.E2 = Cslib.Quantum.vonNeumannEntropy
      (Cslib.Quantum.partialTraceRight (pureState code.phiFinal)) := rfl

theorem Q1_eq_logb (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) : code.Q1 = Real.logb 2 (Fintype.card W) := rfl

theorem Q2_eq_logb (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) : code.Q2 = Real.logb 2 (Fintype.card X) := rfl

theorem C1_eq_logb (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) : code.C1 = Real.logb 2 (Fintype.card V) := rfl

theorem C2_eq_logb (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) : code.C2 = Real.logb 2 (Fintype.card M) := rfl

theorem netE_eq_sub (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) : code.netE = code.E1 - code.E2 := rfl

theorem netQ_eq_sub (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) : code.netQ = code.Q2 - code.Q1 := rfl

theorem netC_eq_sub (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) : code.netC = code.C2 - code.C1 := rfl

/-- Product of two density matrices under the Kronecker product is a density matrix. -/
theorem isDensityMatrix_kronecker {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) :
    IsDensityMatrix (A ⊗ₖ B) :=
  ⟨hA.posSemidef.kronecker hB.posSemidef, by
    rw [Matrix.trace_kronecker, hA.trace_eq_one, hB.trace_eq_one, mul_one]⟩

private theorem trace_reindex_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix α α ℂ) : (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp fun a => A a a

/-- Initial quantum state `γ^{R X T_A T_B} = Φ^{RX} ⊗ φ_i^{T_A T_B}` (`main.tex:340`). -/
def gammaInit (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) : Matrix ((X × X) × (TA × TB)) ((X × X) × (TA × TB)) ℂ :=
  maxEntangledState X ⊗ₖ pureState code.phiInit

theorem isDensityMatrix_gammaInit
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) : IsDensityMatrix code.gammaInit :=
  isDensityMatrix_kronecker (isDensityMatrix_maxEntangledState (ι := X))
    (isDensityMatrix_pureState code.phiInit_norm)

/-- Snapshot 1: initial joint state `Γ^{M R X T_A T_B}` (`main.tex:342`). -/
def Gamma (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) : Matrix (M × ((X × X) × (TA × TB))) (M × ((X × X) × (TA × TB))) ℂ :=
  blockDiagState (fun _ : M => (Fintype.card M : ℝ)⁻¹) (fun _ => code.gammaInit)

private def eInitGroup : ((X × X) × (TA × TB)) ≃ ((X × TB) × (X × TA)) where
  toFun := fun ⟨⟨r, x⟩, ⟨ta, tb⟩⟩ => ⟨⟨r, tb⟩, ⟨x, ta⟩⟩
  invFun := fun ⟨⟨r, tb⟩, ⟨x, ta⟩⟩ => ⟨⟨r, x⟩, ⟨ta, tb⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

private def eEncOut : ((X × TB) × (TA' × (ιA × W))) ≃ ((X × TA' × W × TB) × ιA) where
  toFun := fun ⟨⟨r, tb⟩, ⟨ta', ⟨a, w⟩⟩⟩ => ⟨⟨r, ta', w, tb⟩, a⟩
  invFun := fun ⟨⟨r, ta', w, tb⟩, a⟩ => ⟨⟨r, tb⟩, ⟨ta', ⟨a, w⟩⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl

/-- Unnormalized post-encoding branch `(id_{R T_B} ⊗ 𝓔_{m, v})(γ^{R X T_A T_B})` on
`(R × T_A' × W × T_B) × A` (`main.tex:346-348`). -/
def encUnnorm (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) (m : M) (v : V) :
    Matrix ((X × TA' × W × TB) × ιA) ((X × TA' × W × TB) × ιA) ℂ :=
  Matrix.reindex eEncOut eEncOut
    (tensorIdMap (X × TB) ((code.encode m).branch v)
      (Matrix.reindex eInitGroup eInitGroup code.gammaInit))

theorem posSemidef_encUnnorm
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) (m : M) (v : V) : (code.encUnnorm m v).PosSemidef := by
  have h1 := ((code.encode m).isCP v).tensorIdMap_posSemidef_any (X × TB)
    (isDensityMatrix_reindex eInitGroup code.isDensityMatrix_gammaInit).posSemidef
  simpa [encUnnorm, Matrix.reindex_apply] using h1.submatrix eEncOut.symm

/-- Conditional probability `p_{V|M}(v|m) = Tr[(id ⊗ 𝓔_{m,v})(γ)]` (`main.tex:346`). -/
def encProb (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) (m : M) (v : V) : ℝ := ((code.encUnnorm m v).trace).re

theorem encProb_nonneg
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) (m : M) (v : V) : 0 ≤ code.encProb m v :=
  (Complex.nonneg_iff.mp (code.posSemidef_encUnnorm m v).trace_nonneg).1

theorem sum_encProb
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) (m : M) : ∑ v : V, code.encProb m v = 1 := by
  have htr : ∑ v : V, (code.encUnnorm m v).trace = 1 := by
    have h1 : ∑ v : V, (code.encUnnorm m v).trace =
        (tensorIdMap (X × TB) (∑ v : V, (code.encode m).branch v)
          (Matrix.reindex eInitGroup eInitGroup code.gammaInit)).trace := by
      have hsum : ∑ v : V, (code.encUnnorm m v).trace =
          ∑ v : V, (tensorIdMap (X × TB) ((code.encode m).branch v)
            (Matrix.reindex eInitGroup eInitGroup code.gammaInit)).trace :=
        sum_congr rfl fun v _ => trace_reindex_eq eEncOut _
      rw [hsum, ← Matrix.trace_sum]
      congr 1; ext ⟨rtb₁, y₁⟩ ⟨rtb₂, y₂⟩; simp [Matrix.sum_apply]
    rw [h1, Matrix.trace, Fintype.sum_prod_type]
    have htp : ∀ rtb : X × TB,
        ∑ y : TA' × (ιA × W),
          (tensorIdMap (X × TB) (∑ v : V, (code.encode m).branch v)
            (Matrix.reindex eInitGroup eInitGroup code.gammaInit)) (rtb, y) (rtb, y) =
        (matrixBlock (Matrix.reindex eInitGroup eInitGroup code.gammaInit) rtb rtb).trace :=
      fun rtb => by
        simpa [Matrix.trace, diag_apply] using
          (code.encode m).sum_isTP
            (matrixBlock (Matrix.reindex eInitGroup eInitGroup code.gammaInit) rtb rtb)
    simp_rw [diag_apply, htp, Matrix.trace, diag_apply, matrixBlock_apply]
    have htr0 : (Matrix.reindex eInitGroup eInitGroup code.gammaInit).trace = 1 := by
      rw [trace_reindex_eq, code.isDensityMatrix_gammaInit.trace_eq_one]
    exact (Fintype.sum_prod_type _).symm.trans (by simpa [Matrix.trace, diag_apply] using htr0)
  have hre := congrArg Complex.re htr
  simpa [encProb, Complex.re_sum] using hre

theorem nonempty_input
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) : Nonempty ιA := by
  by_contra h
  have : IsEmpty ιA := not_nonempty_iff.mp h
  have h0 : ∑ v : V, code.encProb (Classical.arbitrary M) v = 0 :=
    Finset.sum_eq_zero fun v _ => by simp [encProb, Matrix.trace]
  linarith [code.sum_encProb (Classical.arbitrary M)]

/-- Normalized post-encoding state `ω_{mv}^{R T_A' W T_B A}` (`main.tex:348`). -/
def encState (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) (m : M) (v : V) :
    Matrix ((X × TA' × W × TB) × ιA) ((X × TA' × W × TB) × ιA) ℂ :=
  if 0 < code.encProb m v then (code.encProb m v)⁻¹ • code.encUnnorm m v
  else maximallyMixed ((X × TA' × W × TB) × ιA)

theorem isDensityMatrix_encState
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) (m : M) (v : V) : IsDensityMatrix (code.encState m v) := by
  rw [encState]
  split_ifs with hpos
  · refine ⟨(code.posSemidef_encUnnorm m v).smul (inv_nonneg.mpr hpos.le), ?_⟩
    rw [Matrix.trace_smul, Complex.real_smul]
    have him : ((code.encUnnorm m v).trace).im = 0 :=
      (Complex.nonneg_iff.mp (code.posSemidef_encUnnorm m v).trace_nonneg).2.symm
    have htr : (code.encUnnorm m v).trace = (code.encProb m v : ℂ) :=
      Complex.ext rfl (by simp [him])
    rw [htr, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  · have : Nonempty ιA := code.nonempty_input
    exact isDensityMatrix_maximallyMixed _

theorem encProb_smul_encState
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) (m : M) (v : V) :
    code.encProb m v • code.encState m v = code.encUnnorm m v := by
  rw [encState]
  split_ifs with hpos
  · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · have h0 : code.encProb m v = 0 := le_antisymm (not_lt.mp hpos) (code.encProb_nonneg m v)
    have htr0 : (code.encUnnorm m v).trace = 0 :=
      Complex.ext (by simpa [encProb] using h0)
        (Complex.nonneg_iff.mp (code.posSemidef_encUnnorm m v).trace_nonneg).2.symm
    rw [h0, zero_smul, posSemidef_eq_zero_of_trace_eq_zero (code.posSemidef_encUnnorm m v) htr0]

/-- Joint classical distribution `p_{MV}(m, v) = |M|⁻¹ p_{V|M}(v|m)`. -/
def mvProb (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) (mv : M × V) : ℝ :=
  (Fintype.card M : ℝ)⁻¹ * code.encProb mv.1 mv.2

theorem mvProb_nonneg
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) (mv : M × V) : 0 ≤ code.mvProb mv :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (code.encProb_nonneg mv.1 mv.2)

theorem sum_mvProb
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) : ∑ mv : M × V, code.mvProb mv = 1 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ m : M, ∑ v : V, code.mvProb (m, v) = (Fintype.card M : ℝ)⁻¹ := fun m => by
    simp only [mvProb]
    rw [← Finset.mul_sum, code.sum_encProb, mul_one]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Snapshot 2: post-encoding state `Ω^{M V R T_A' W T_B A}` (`def:O`, `main.tex:350`),
grouped as `((M × V) × (R × T_A' × W × T_B)) × A`. -/
def Omega (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) :
    Matrix (((M × V) × (X × TA' × W × TB)) × ιA)
      (((M × V) × (X × TA' × W × TB)) × ιA) ℂ :=
  Matrix.reindex (Equiv.prodAssoc (M × V) (X × TA' × W × TB) ιA).symm
    (Equiv.prodAssoc (M × V) (X × TA' × W × TB) ιA).symm
    (blockDiagState code.mvProb fun mv => code.encState mv.1 mv.2)

theorem isDensityMatrix_Omega
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) : IsDensityMatrix code.Omega :=
  isDensityMatrix_reindex (Equiv.prodAssoc (M × V) (X × TA' × W × TB) ιA).symm
    (isDensityMatrix_blockDiagState code.mvProb_nonneg code.sum_mvProb
      fun mv => code.isDensityMatrix_encState mv.1 mv.2)

/-- Snapshot 3: post-channel state `Ω̄^{M V R T_A' W T_B B}` (`def:barO`, `main.tex:356`),
grouped as `((M × V) × (R × T_A' × W × T_B)) × B`. -/
def OmegaBar (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) :
    Matrix (((M × V) × (X × TA' × W × TB)) × ιB)
      (((M × V) × (X × TA' × W × TB)) × ιB) ℂ :=
  N.tensorIdLeft ((M × V) × (X × TA' × W × TB)) code.Omega

theorem isDensityMatrix_OmegaBar
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) : IsDensityMatrix code.OmegaBar :=
  @QuantumChannel.apply_isDensityMatrix _ _ _ instDecidableEqProd _ instDecidableEqProd
    (N.tensorIdLeft ((M × V) × (X × TA' × W × TB))) code.Omega code.isDensityMatrix_Omega

theorem OmegaBar_eq_blockDiag
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) :
    code.OmegaBar =
      Matrix.reindex (Equiv.prodAssoc (M × V) (X × TA' × W × TB) ιB).symm
        (Equiv.prodAssoc (M × V) (X × TA' × W × TB) ιB).symm
        (blockDiagState code.mvProb fun mv =>
          N.tensorIdLeft (X × TA' × W × TB) (code.encState mv.1 mv.2)) := by
  ext ⟨⟨mv₁, a₁⟩, b₁⟩ ⟨⟨mv₂, a₂⟩, b₂⟩
  rw [OmegaBar, QuantumChannel.tensorIdLeft_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
    blockDiagState_apply]
  by_cases hmv : mv₁ = mv₂
  · subst hmv
    simp only [ite_true]
    have hblk : matrixBlock code.Omega (mv₁, a₁) (mv₁, a₂) =
        (code.mvProb mv₁ : ℂ) • matrixBlock (code.encState mv₁.1 mv₁.2) a₁ a₂ := by
      ext i j; simp [Omega, blockDiagState_apply]
    rw [hblk, N.toLinearMap.map_smul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    exact (QuantumChannel.tensorIdLeft_apply (κ := X × TA' × W × TB) N
      (code.encState mv₁.1 mv₁.2) a₁ a₂ b₁ b₂).symm
  · simp only [hmv, ite_false]
    have hblk : matrixBlock code.Omega (mv₁, a₁) (mv₂, a₂) = 0 := by
      ext i j; simp [Omega, blockDiagState_apply, hmv]
    rw [hblk, N.toLinearMap.map_zero, Matrix.zero_apply]

theorem OmegaBar_apply_ne_mv
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N)
    {mv₁ mv₂ : M × V} (h : mv₁ ≠ mv₂) (a₁ a₂ : X × TA' × W × TB) (b₁ b₂ : ιB) :
    code.OmegaBar ((mv₁, a₁), b₁) ((mv₂, a₂), b₂) = 0 := by
  rw [code.OmegaBar_eq_blockDiag]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagState_apply, h]

private def decodeLinearMapAux
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) :
    Matrix (V × (ιB × (W × TB))) (V × (ιB × (W × TB))) ℂ →ₗ[ℂ]
      Matrix (M × (X × TB')) (M × (X × TB')) ℂ where
  toFun Y := ∑ v : V, (code.decode v).toChannel (matrixBlock Y v v)
  map_add' Y₁ Y₂ := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have hblk : matrixBlock (Y₁ + Y₂) v v = matrixBlock Y₁ v v + matrixBlock Y₂ v v := by
      ext i j; simp
    rw [hblk, QuantumChannel.map_add]
  map_smul' c Y := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine sum_congr rfl fun v _ => ?_
    have hblk : matrixBlock (c • Y) v v = c • matrixBlock Y v v := by
      ext i j; simp
    rw [hblk, QuantumChannel.map_smul]

/-- Combined decoding quantum channel `𝓓 : L(V × (B × W × T_B)) → L(M̂ × (X̂ × T_B'))`
which reads the classical register `V` and applies the instrument `code.decode v`. -/
def decodeChannel (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) : QuantumChannel (V × (ιB × (W × TB))) (M × (X × TB')) where
  toLinearMap := code.decodeLinearMapAux
  isCP := fun α _ _ Y hY => by
    have heq : tensorIdMap α code.decodeLinearMapAux Y =
        ∑ v : V,
          let Q : Matrix (α × (ιB × (W × TB))) (α × (V × (ιB × (W × TB)))) ℂ :=
            Matrix.of fun p q => if p.1 = q.1 ∧ q.2.1 = v ∧ p.2 = q.2.2 then 1 else 0
          ((code.decode v).toChannel).tensorIdLeft α (Q * Y * Qᴴ) := by
      ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
      rw [tensorIdMap_apply, Matrix.sum_apply]
      dsimp only [decodeLinearMapAux, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.sum_apply]
      refine sum_congr rfl fun v _ => ?_
      change (code.decode v).toChannel (matrixBlock (matrixBlock Y a₁ a₂) v v) y₁ y₂ =
        ((code.decode v).toChannel).tensorIdLeft α _ (a₁, y₁) (a₂, y₂)
      rw [QuantumChannel.tensorIdLeft_apply]
      congr 2
      ext x₁ x₂
      simp only [matrixBlock_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (a₂, (v, x₂))]
      · rw [Finset.sum_eq_single (a₁, (v, x₁))]
        · simp
        · intro q _ hq
          have hnot : ¬ (a₁ = q.1 ∧ q.2.1 = v ∧ x₁ = q.2.2) := fun ⟨h1, h2, h3⟩ =>
            hq (Prod.ext h1.symm (Prod.ext h2 h3.symm))
          simp [hnot]
        · simp
      · intro q _ hq
        have hnot : ¬ (a₂ = q.1 ∧ q.2.1 = v ∧ x₂ = q.2.2) := fun ⟨h1, h2, h3⟩ =>
          hq (Prod.ext h1.symm (Prod.ext h2 h3.symm))
        simp [hnot]
      · simp
    rw [heq]
    exact posSemidef_sum _ fun v _ =>
      ((code.decode v).toChannel.tensorIdLeft α).apply_posSemidef
        (hY.mul_mul_conjTranspose_same _)
  isTP := fun Y => by
    dsimp only [decodeLinearMapAux, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.trace_sum, Matrix.trace, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    simpa [Matrix.trace, diag_apply] using (code.decode v).toChannel.isTP (matrixBlock Y v v)

private def eSplitDec :
    (((M × V) × (X × TA' × W × TB)) × ιB) ≃
      (((M × V) × (X × TA')) × (ιB × (W × TB))) where
  toFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta'⟩⟩, ⟨b, ⟨w, tb⟩⟩⟩
  invFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta'⟩⟩, ⟨b, ⟨w, tb⟩⟩⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩
  left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩, _⟩ => rfl
  right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl

/-- Classical copy isometry duplicating `V` for Bob's decoding. -/
private def copyVIsometry :
    Matrix ((((M × V) × (X × TA')) × (V × (ιB × (W × TB)))))
      ((((M × V) × (X × TA')) × (ιB × (W × TB)))) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.1 = q.1.1.2 ∧ p.2.2 = q.2 then 1 else 0

omit [Nonempty M] [Nonempty X] [Nonempty TB] [Nonempty TA'] [Nonempty V] [Nonempty W] in
private theorem copyVIsometry_isometry :
    (copyVIsometry (M := M) (V := V) (X := X) (TA' := TA') (ιB := ιB) (W := W) (TB := TB))ᴴ *
      copyVIsometry (M := M) (V := V) (X := X) (TA' := TA') (ιB := ιB) (W := W) (TB := TB) =
      1 := by
  ext q₁ q₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  let p₁ : (((M × V) × (X × TA')) × (V × (ιB × (W × TB)))) := (q₁.1, (q₁.1.1.2, q₁.2))
  rw [Finset.sum_eq_single p₁]
  · by_cases hq : q₁ = q₂
    · subst hq; simp [copyVIsometry, conjTranspose_apply, p₁]
    · simp only [hq, ite_false, copyVIsometry, conjTranspose_apply, Matrix.of_apply, p₁,
        and_self, ite_true, star_one, one_mul]
      have hnot : ¬ (q₁.1 = q₂.1 ∧ q₁.1.1.2 = q₂.1.1.2 ∧ q₁.2 = q₂.2) := fun ⟨h1, _, h2⟩ =>
        hq (Prod.ext h1 h2)
      simp [hnot]
  · intro p _ hp
    have hnot : ¬ (p.1 = q₁.1 ∧ p.2.1 = q₁.1.1.2 ∧ p.2.2 = q₁.2) := fun ⟨h1, h2, h3⟩ =>
      hp (Prod.ext h1 (Prod.ext h2 h3))
    simp [copyVIsometry, conjTranspose_apply, hnot]
  · intro h; exact absurd (Finset.mem_univ p₁) h

/-- `Ω̄` with classical register `V` copied to Bob's side `V̂`. -/
def OmegaBarCopy (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) :
    Matrix ((((M × V) × (X × TA')) × (V × (ιB × (W × TB)))))
      ((((M × V) × (X × TA')) × (V × (ιB × (W × TB))))) ℂ :=
  copyVIsometry * Matrix.reindex eSplitDec eSplitDec code.OmegaBar * copyVIsometryᴴ

theorem isDensityMatrix_OmegaBarCopy
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) : IsDensityMatrix code.OmegaBarCopy :=
  (isDensityMatrix_reindex eSplitDec code.isDensityMatrix_OmegaBar).conj_isometry
    copyVIsometry_isometry

theorem OmegaBarCopy_apply
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N)
    (m₁ m₂ : M) (v₁ v₂ vHat1 vHat2 : V) (r₁ r₂ : X) (ta'₁ ta'₂ : TA')
    (b₁ b₂ : ιB) (w₁ w₂ : W) (tb₁ tb₂ : TB) :
    code.OmegaBarCopy (((m₁, v₁), (r₁, ta'₁)), (vHat1, (b₁, (w₁, tb₁))))
        (((m₂, v₂), (r₂, ta'₂)), (vHat2, (b₂, (w₂, tb₂)))) =
      if vHat1 = v₁ ∧ vHat2 = v₂ then
        code.OmegaBar (((m₁, v₁), (r₁, ta'₁, w₁, tb₁)), b₁)
          (((m₂, v₂), (r₂, ta'₂, w₂, tb₂)), b₂)
      else 0 := by
  simp only [OmegaBarCopy, Matrix.mul_apply, conjTranspose_apply, copyVIsometry, Matrix.of_apply]
  by_cases h : vHat1 = v₁ ∧ vHat2 = v₂
  · obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    simp only [and_self, ite_true]
    rw [Finset.sum_eq_single (((m₂, vHat2), (r₂, ta'₂)), (b₂, (w₂, tb₂)))]
    · rw [Finset.sum_eq_single (((m₁, vHat1), (r₁, ta'₁)), (b₁, (w₁, tb₁)))]
      · simp [eSplitDec]
      · intro q _ hq
        have hnot : ¬ (((m₁, vHat1), (r₁, ta'₁)) = q.1 ∧ vHat1 = q.1.1.2 ∧ (b₁, (w₁, tb₁)) = q.2) :=
          fun ⟨ha, _, hb⟩ => hq (Prod.ext ha.symm hb.symm)
        simp [hnot]
      · simp
    · intro q _ hq
      have hnot : ¬ (((m₂, vHat2), (r₂, ta'₂)) = q.1 ∧ vHat2 = q.1.1.2 ∧ (b₂, (w₂, tb₂)) = q.2) :=
        fun ⟨ha, _, hb⟩ => hq (Prod.ext ha.symm hb.symm)
      simp [hnot]
    · simp
  · simp only [h, ite_false]
    have hdisj : vHat1 ≠ v₁ ∨ vHat2 ≠ v₂ := by
      by_contra hn; push Not at hn; exact h hn
    refine Finset.sum_eq_zero fun q₂ _ => ?_
    rcases hdisj with h1 | h2
    · suffices h0 : ∑ q₁,
          (if ((m₁, v₁), (r₁, ta'₁)) = q₁.1 ∧ vHat1 = q₁.1.1.2 ∧ (b₁, (w₁, tb₁)) = q₁.2 then (1 : ℂ)
            else 0) * Matrix.reindex eSplitDec eSplitDec code.OmegaBar q₁ q₂ = 0 by
        rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun q₁ _ => ?_
      have hnot : ¬ (((m₁, v₁), (r₁, ta'₁)) = q₁.1 ∧ vHat1 = q₁.1.1.2 ∧ (b₁, (w₁, tb₁)) = q₁.2) :=
        fun ⟨ha, hb, _⟩ => h1 (hb.trans (congrArg (fun p => p.1.2) ha.symm))
      simp [hnot]
    · have hnot : ¬ (((m₂, v₂), (r₂, ta'₂)) = q₂.1 ∧ vHat2 = q₂.1.1.2 ∧ (b₂, (w₂, tb₂)) = q₂.2) :=
        fun ⟨ha, hb, _⟩ => h2 (hb.trans (congrArg (fun p => p.1.2) ha.symm))
      simp [hnot]

private def eDecToGammaFull :
    (((M × V) × (X × TA')) × (M × (X × TB'))) ≃
      (V × ((M × M) × ((X × X) × (TA' × TB')))) where
  toFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta'⟩⟩, ⟨m', ⟨x', tb'⟩⟩⟩ => ⟨v, ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩⟩
  invFun := fun ⟨v, ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta'⟩⟩, ⟨m', ⟨x', tb'⟩⟩⟩
  left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl
  right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩ => rfl

/-- Snapshot 4 (full): post-decoding state `Γ̄^{V M M̂ R X̂ T_A' T_B'}` (`main.tex:363`). -/
def GammaBarFull (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
    (V := V) (W := W) N) :
    Matrix (V × ((M × M) × ((X × X) × (TA' × TB'))))
      (V × ((M × M) × ((X × X) × (TA' × TB')))) ℂ :=
  Matrix.reindex eDecToGammaFull eDecToGammaFull
    (code.decodeChannel.tensorIdLeft ((M × V) × (X × TA')) code.OmegaBarCopy)

theorem isDensityMatrix_GammaBarFull
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) : IsDensityMatrix code.GammaBarFull :=
  isDensityMatrix_reindex eDecToGammaFull
    ((code.decodeChannel.tensorIdLeft ((M × V) × (X × TA'))).apply_isDensityMatrix
      code.isDensityMatrix_OmegaBarCopy)

theorem GammaBarFull_apply
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N)
    (v₁ v₂ : V) (m₁ m₂ m'₁ m'₂ : M) (r₁ r₂ x'₁ x'₂ : X) (ta'₁ ta'₂ : TA') (tb'₁ tb'₂ : TB') :
    code.GammaBarFull (v₁, ((m₁, m'₁), ((r₁, x'₁), (ta'₁, tb'₁))))
        (v₂, ((m₂, m'₂), ((r₂, x'₂), (ta'₂, tb'₂)))) =
      code.decodeChannel.tensorIdLeft ((M × V) × (X × TA')) code.OmegaBarCopy
        (((m₁, v₁), (r₁, ta'₁)), (m'₁, (x'₁, tb'₁)))
        (((m₂, v₂), (r₂, ta'₂)), (m'₂, (x'₂, tb'₂))) := by
  simp [GammaBarFull, eDecToGammaFull]

/-- Snapshot 4 (output): `Γ̄^{M M̂ R X̂ T_A' T_B'} = Tr_V(Γ̄^{V M M̂ R X̂ T_A' T_B'})`
(`main.tex:372`). -/
@[expose] def GammaBar (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) :
    Matrix ((M × M) × ((X × X) × (TA' × TB'))) ((M × M) × ((X × X) × (TA' × TB'))) ℂ :=
  Cslib.Quantum.partialTraceLeft code.GammaBarFull

theorem GammaBar_eq_partialTraceLeft_GammaBarFull
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) :
    code.GammaBar = Cslib.Quantum.partialTraceLeft code.GammaBarFull := rfl

theorem isDensityMatrix_GammaBar
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) : IsDensityMatrix code.GammaBar :=
  code.isDensityMatrix_GammaBarFull.partialTraceLeft

/-- Ideal output state `Γ̄_ideal^{M M̂ R X̂ T_A' T_B'} = Φ̄^{M M̂} ⊗ Φ^{R X̂} ⊗ φ_f^{T_A' T_B'}`
(`eq:def:barGideal`, `main.tex:368`). -/
@[expose] def GammaBarIdeal (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) :
    Matrix ((M × M) × ((X × X) × (TA' × TB'))) ((M × M) × ((X × X) × (TA' × TB'))) ℂ :=
  classicalCorrState M ⊗ₖ (maxEntangledState X ⊗ₖ pureState code.phiFinal)

theorem GammaBarIdeal_eq_kronecker
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) :
    code.GammaBarIdeal =
      classicalCorrState M ⊗ₖ (maxEntangledState X ⊗ₖ pureState code.phiFinal) := rfl

theorem isDensityMatrix_GammaBarIdeal
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) : IsDensityMatrix code.GammaBarIdeal :=
  isDensityMatrix_kronecker (isDensityMatrix_classicalCorrState (ι := M))
    (isDensityMatrix_kronecker (isDensityMatrix_maxEntangledState (ι := X))
      (isDensityMatrix_pureState code.phiFinal_norm))

/-- Error criterion `½ ‖Γ̄^{M M̂ R X̂ T_A' T_B'} - Γ̄_ideal^{M M̂ R X̂ T_A' T_B'}‖₁ ≤ ε`
(`eq:distancebound`, `main.tex:372`). -/
@[expose] def HasError (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA')
    (TB' := TB') (V := V) (W := W) N) (ε : ℝ) : Prop :=
  traceDistance code.GammaBar code.GammaBarIdeal ≤ ε

theorem hasError_iff_traceDistance
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) (ε : ℝ) :
    code.HasError ε ↔ traceDistance code.GammaBar code.GammaBarIdeal ≤ ε := Iff.rfl

theorem partialTraceRight_kronecker {α β : Type*} [Fintype β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hB : IsDensityMatrix B) : Cslib.Quantum.partialTraceRight (A ⊗ₖ B) = A := by
  ext i j
  rw [Cslib.Quantum.partialTraceRight_apply]
  simp only [kroneckerMap_apply, ← Finset.mul_sum]
  simpa [Matrix.trace, diag_apply] using congrArg (A i j * ·) hB.trace_eq_one

theorem partialTraceLeft_kronecker {α β : Type*} [Fintype α]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : IsDensityMatrix A) : Cslib.Quantum.partialTraceLeft (A ⊗ₖ B) = B := by
  ext i j
  rw [Cslib.Quantum.partialTraceLeft_apply]
  simp only [kroneckerMap_apply, ← Finset.sum_mul]
  simpa [Matrix.trace, diag_apply] using congrArg (· * B i j) hA.trace_eq_one

/-- Marginal trace-distance error bounds (`main.tex:377-385`):
`½ ‖Γ̄^{M M̂} - Φ̄^{M M̂}‖₁ ≤ ε`, `½ ‖Γ̄^{R X̂} - Φ^{R X̂}‖₁ ≤ ε`, and
`½ ‖Γ̄^{T_A' T_B'} - φ_f^{T_A' T_B'}‖₁ ≤ ε`. -/
theorem hasError_marginals
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) {ε : ℝ} (hε : code.HasError ε) :
    traceDistance (Cslib.Quantum.partialTraceRight code.GammaBar) (classicalCorrState M) ≤ ε ∧
      traceDistance (Cslib.Quantum.partialTraceRight (Cslib.Quantum.partialTraceLeft code.GammaBar))
        (maxEntangledState X) ≤ ε ∧
      traceDistance (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceLeft code.GammaBar))
        (pureState code.phiFinal) ≤ ε := by
  have hL : traceDistance (Cslib.Quantum.partialTraceLeft code.GammaBar)
      (maxEntangledState X ⊗ₖ pureState code.phiFinal) ≤ ε := by
    have hEq : Cslib.Quantum.partialTraceLeft code.GammaBarIdeal =
        maxEntangledState X ⊗ₖ pureState code.phiFinal :=
      partialTraceLeft_kronecker (isDensityMatrix_classicalCorrState (ι := M))
    rw [← hEq]
    exact (traceDistance_partialTraceLeft_le code.GammaBar code.GammaBarIdeal).trans hε
  refine ⟨?_, ?_, ?_⟩
  · have hEq : Cslib.Quantum.partialTraceRight code.GammaBarIdeal = classicalCorrState M :=
      partialTraceRight_kronecker
        (isDensityMatrix_kronecker (isDensityMatrix_maxEntangledState (ι := X))
          (isDensityMatrix_pureState code.phiFinal_norm))
    rw [← hEq]
    exact (traceDistance_partialTraceRight_le code.GammaBar code.GammaBarIdeal).trans hε
  · have hEq : Cslib.Quantum.partialTraceRight (maxEntangledState X ⊗ₖ pureState code.phiFinal) =
        maxEntangledState X :=
      partialTraceRight_kronecker (isDensityMatrix_pureState code.phiFinal_norm)
    rw [← hEq]
    exact (traceDistance_partialTraceRight_le _ _).trans hL
  · have hEq : Cslib.Quantum.partialTraceLeft (maxEntangledState X ⊗ₖ pureState code.phiFinal) =
        pureState code.phiFinal :=
      partialTraceLeft_kronecker (isDensityMatrix_maxEntangledState (ι := X))
    rw [← hEq]
    exact (traceDistance_partialTraceLeft_le _ _).trans hL

/-- The `(M × R) × T_B` marginal of `Ω̄` equals `(π^M ⊗ π^R) ⊗ φ_i^{T_B}`. -/
theorem OmegaBar_marginal_MRTB
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) :
    let e : (((M × V) × (X × TA' × W × TB)) × ιB) ≃
        (((M × X) × TB) × (V × TA' × W × ιB)) :=
      { toFun := fun ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩ => ⟨⟨⟨m, r⟩, tb⟩, ⟨v, ta', w, b⟩⟩
        invFun := fun ⟨⟨⟨m, r⟩, tb⟩, ⟨v, ta', w, b⟩⟩ => ⟨⟨⟨m, v⟩, ⟨r, ta', w, tb⟩⟩, b⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
    Cslib.Quantum.partialTraceRight (Matrix.reindex e e code.OmegaBar) =
      (maximallyMixed M ⊗ₖ maximallyMixed X) ⊗ₖ
        Cslib.Quantum.partialTraceLeft (pureState code.phiInit) := by
  intro e
  ext ⟨⟨m₁, r₁⟩, tb₁⟩ ⟨⟨m₂, r₂⟩, tb₂⟩
  rw [Cslib.Quantum.partialTraceRight_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk]
  have hsumB : ∑ x : V × TA' × W × ιB,
      code.OmegaBar (((m₁, x.1), (r₁, x.2.1, x.2.2.1, tb₁)), x.2.2.2)
        (((m₂, x.1), (r₂, x.2.1, x.2.2.1, tb₂)), x.2.2.2) =
      ∑ x : V × TA' × W × ιA,
        code.Omega (((m₁, x.1), (r₁, x.2.1, x.2.2.1, tb₁)), x.2.2.2)
          (((m₂, x.1), (r₂, x.2.1, x.2.2.1, tb₂)), x.2.2.2) := by
    simp_rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => sum_congr rfl fun ta' _ => sum_congr rfl fun w _ => ?_
    have := congrFun (congrFun (N.partialTraceRight_tensorIdLeft code.Omega)
      ((m₁, v), (r₁, ta', w, tb₁))) ((m₂, v), (r₂, ta', w, tb₂))
    simpa [OmegaBar, Cslib.Quantum.partialTraceRight_apply] using this
  rw [hsumB]
  simp_rw [Fintype.sum_prod_type]
  by_cases hm : m₁ = m₂
  · subst hm
    have hstep :
        ∑ v : V, ∑ ta' : TA', ∑ w : W, ∑ a : ιA,
          code.Omega (((m₁, v), (r₁, ta', w, tb₁)), a) (((m₁, v), (r₂, ta', w, tb₂)), a) =
        ((Fintype.card M : ℝ)⁻¹ : ℂ) *
          ∑ v : V, ∑ y : TA' × (ιA × W),
            tensorIdMap (X × TB) ((code.encode m₁).branch v)
              (Matrix.reindex eInitGroup eInitGroup code.gammaInit)
              ((r₁, tb₁), y) ((r₂, tb₂), y) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine sum_congr rfl fun ta' _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun w _ => ?_
      have hOm : code.Omega (((m₁, v), (r₁, ta', w, tb₁)), a)
          (((m₁, v), (r₂, ta', w, tb₂)), a) =
          ((Fintype.card M : ℝ)⁻¹ : ℂ) *
            code.encUnnorm m₁ v ((r₁, ta', w, tb₁), a) ((r₂, ta', w, tb₂), a) := by
        have h1 := congrFun (congrFun (code.encProb_smul_encState m₁ v)
          ((r₁, ta', w, tb₁), a)) ((r₂, ta', w, tb₂), a)
        simp only [Matrix.smul_apply, Complex.real_smul] at h1
        simp only [Omega, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.prodAssoc_apply, blockDiagState_apply, ite_true, mvProb, Complex.ofReal_mul]
        rw [mul_assoc, h1]
        simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [hOm]; rfl
    rw [hstep]
    have htp :
        ∑ v : V, ∑ y : TA' × (ιA × W),
          tensorIdMap (X × TB) ((code.encode m₁).branch v)
            (Matrix.reindex eInitGroup eInitGroup code.gammaInit)
            ((r₁, tb₁), y) ((r₂, tb₂), y) =
        (matrixBlock (Matrix.reindex eInitGroup eInitGroup code.gammaInit)
          (r₁, tb₁) (r₂, tb₂)).trace := by
      have hlin : ∑ v : V, ∑ y : TA' × (ιA × W),
          tensorIdMap (X × TB) ((code.encode m₁).branch v)
            (Matrix.reindex eInitGroup eInitGroup code.gammaInit)
            ((r₁, tb₁), y) ((r₂, tb₂), y) =
          ((∑ v : V, (code.encode m₁).branch v)
            (matrixBlock (Matrix.reindex eInitGroup eInitGroup code.gammaInit)
              (r₁, tb₁) (r₂, tb₂))).trace := by
        rw [LinearMap.coe_sum, Finset.sum_apply, Matrix.trace_sum]
        refine sum_congr rfl fun v _ => ?_
        simp [Matrix.trace, diag_apply]
      rw [hlin]
      exact (code.encode m₁).sum_isTP _
    rw [htp, Matrix.trace, Fintype.sum_prod_type]
    simp only [diag_apply, matrixBlock_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      eInitGroup, Equiv.coe_fn_symm_mk, gammaInit, kroneckerMap_apply, maximallyMixed_apply,
      ite_true, Cslib.Quantum.partialTraceLeft_apply]
    simp_rw [← Finset.mul_sum]
    have hX : ∑ x : X, maxEntangledState X (r₁, x) (r₂, x) =
        (if r₁ = r₂ then (Fintype.card X : ℂ)⁻¹ else 0) := by
      have := congrFun (congrFun (partialTraceRight_maxEntangledState (ι := X)) r₁) r₂
      simpa [Cslib.Quantum.partialTraceRight_apply, Matrix.smul_apply, Matrix.one_apply] using this
    rw [← Finset.sum_mul, hX]
    by_cases hr : r₁ = r₂
    · subst hr; simp [mul_assoc]
    · simp [hr]
  · have h0 : ∀ (v : V) (ta' : TA') (w : W) (a : ιA),
        code.Omega (((m₁, v), (r₁, ta', w, tb₁)), a) (((m₂, v), (r₂, ta', w, tb₂)), a) = 0 := by
      intro v ta' w a
      simp [Omega, blockDiagState_apply, hm]
    simp_rw [h0, Finset.sum_const_zero]
    simp [kroneckerMap_apply, hm]

/-- The `M × R` marginal of `Γ̄` equals `π^M ⊗ π^R`, matching `Γ̄_ideal^{M R}`. -/
theorem GammaBar_marginal_MR
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N) :
    let e : ((M × M) × ((X × X) × (TA' × TB'))) ≃ ((M × X) × ((M × X) × (TA' × TB'))) :=
      { toFun := fun ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩ => ⟨⟨m, r⟩, ⟨⟨m', x'⟩, ⟨ta', tb'⟩⟩⟩
        invFun := fun ⟨⟨m, r⟩, ⟨⟨m', x'⟩, ⟨ta', tb'⟩⟩⟩ => ⟨⟨m, m'⟩, ⟨⟨r, x'⟩, ⟨ta', tb'⟩⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
    Cslib.Quantum.partialTraceRight (Matrix.reindex e e code.GammaBar) =
      maximallyMixed M ⊗ₖ maximallyMixed X := by
  intro e
  ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
  have htr : Cslib.Quantum.partialTraceRight (Matrix.reindex e e code.GammaBar) (m₁, r₁) (m₂, r₂) =
      ∑ v : V, ∑ ta' : TA',
        Cslib.Quantum.partialTraceRight
          (code.decodeChannel.tensorIdLeft ((M × V) × (X × TA')) code.OmegaBarCopy)
          ((m₁, v), (r₁, ta')) ((m₂, v), (r₂, ta')) := by
    rw [Cslib.Quantum.partialTraceRight_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, GammaBar,
      Cslib.Quantum.partialTraceLeft_apply, e, Equiv.coe_fn_symm_mk]
    let eSwap : (((M × X) × (TA' × TB')) × V) ≃ ((V × TA') × (M × (X × TB'))) :=
      { toFun := fun ⟨⟨⟨m', x'⟩, ⟨ta', tb'⟩⟩, v⟩ => ⟨⟨v, ta'⟩, ⟨m', ⟨x', tb'⟩⟩⟩
        invFun := fun ⟨⟨v, ta'⟩, ⟨m', ⟨x', tb'⟩⟩⟩ => ⟨⟨⟨m', x'⟩, ⟨ta', tb'⟩⟩, v⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
    let f : ((M × X) × (TA' × TB')) × V → ℂ := fun p =>
      code.decodeChannel.tensorIdLeft ((M × V) × (X × TA')) code.OmegaBarCopy
        (((m₁, p.2), (r₁, p.1.2.1)), (p.1.1.1, (p.1.1.2, p.1.2.2)))
        (((m₂, p.2), (r₂, p.1.2.1)), (p.1.1.1, (p.1.1.2, p.1.2.2)))
    have hL : ∑ k : (M × X) × (TA' × TB'), ∑ i : V,
        code.GammaBarFull (i, ((m₁, k.1.1), ((r₁, k.1.2), (k.2.1, k.2.2))))
          (i, ((m₂, k.1.1), ((r₂, k.1.2), (k.2.1, k.2.2)))) =
        ∑ p : ((M × X) × (TA' × TB')) × V, f p := by
      rw [Fintype.sum_prod_type f]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
      exact code.GammaBarFull_apply i i m₁ m₂ k.1.1 k.1.1 r₁ r₂ k.1.2 k.1.2 k.2.1 k.2.1 k.2.2 k.2.2
    rw [hL]
    calc
      ∑ p : ((M × X) × (TA' × TB')) × V, f p
          = ∑ q : (V × TA') × (M × (X × TB')),
              code.decodeChannel.tensorIdLeft ((M × V) × (X × TA')) code.OmegaBarCopy
                (((m₁, q.1.1), (r₁, q.1.2)), q.2) (((m₂, q.1.1), (r₂, q.1.2)), q.2) :=
            Fintype.sum_equiv eSwap _ _ fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
      _ = _ := by
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            refine sum_congr rfl fun v _ => sum_congr rfl fun ta' _ => ?_
            rw [Cslib.Quantum.partialTraceRight_apply]
  rw [htr]
  simp_rw [code.decodeChannel.partialTraceRight_tensorIdLeft]
  have hcopy (v : V) (ta' : TA') :
      Cslib.Quantum.partialTraceRight code.OmegaBarCopy ((m₁, v), (r₁, ta')) ((m₂, v), (r₂, ta')) =
        ∑ w : W, ∑ tb : TB, ∑ b : ιB,
          code.OmegaBar (((m₁, v), (r₁, ta', w, tb)), b) (((m₂, v), (r₂, ta', w, tb)), b) := by
    rw [Cslib.Quantum.partialTraceRight_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
    · let eBWT : (ιB × (W × TB)) ≃ ((W × TB) × ιB) :=
        { toFun := fun ⟨b, ⟨w, tb⟩⟩ => ⟨⟨w, tb⟩, b⟩
          invFun := fun ⟨⟨w, tb⟩, b⟩ => ⟨b, ⟨w, tb⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [← eBWT.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl fun w _ => sum_congr rfl fun tb _ => sum_congr rfl fun b _ => ?_
      simp [eBWT, OmegaBarCopy_apply]
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun ⟨b, w, tb⟩ _ => ?_
      simp [OmegaBarCopy_apply, hv']
    · simp
  simp_rw [hcopy]
  have hmrtb := code.OmegaBar_marginal_MRTB
  have htrTB :=
    congrFun (congrFun (congrArg Cslib.Quantum.partialTraceRight hmrtb) (m₁, r₁)) (m₂, r₂)
  rw [partialTraceRight_kronecker (isDensityMatrix_pureState code.phiInit_norm).partialTraceLeft]
    at htrTB
  rw [← htrTB]
  simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.coe_fn_symm_mk]
  let eSum : ((V × TA') × ((W × TB) × ιB)) ≃ (TB × (V × TA' × W × ιB)) :=
    { toFun := fun ⟨⟨v, ta'⟩, ⟨⟨w, tb⟩, b⟩⟩ => ⟨tb, ⟨v, ta', w, b⟩⟩
      invFun := fun ⟨tb, ⟨v, ta', w, b⟩⟩ => ⟨⟨v, ta'⟩, ⟨⟨w, tb⟩, b⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ => rfl }
  have hEq := Fintype.sum_equiv eSum
    (fun p : (V × TA') × ((W × TB) × ιB) =>
      code.OmegaBar (((m₁, p.1.1), (r₁, p.1.2, p.2.1.1, p.2.1.2)), p.2.2)
        (((m₂, p.1.1), (r₂, p.1.2, p.2.1.1, p.2.1.2)), p.2.2))
    (fun q : TB × (V × TA' × W × ιB) =>
      code.OmegaBar (((m₁, q.2.1), (r₁, q.2.2.1, q.2.2.2.1, q.1)), q.2.2.2.2)
        (((m₂, q.2.1), (r₂, q.2.2.1, q.2.2.2.1, q.1)), q.2.2.2.2))
    (fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl)
  simpa [Fintype.sum_prod_type] using hEq

/-- Closed-form entrywise evaluation of the post-decoding output state `Γ̄^{M M̂ R X̂ T_A' T_B'}`
directly in terms of `code.encode`, `N`, `code.decode`, `maxEntangledState X`, and
`code.phiInit`. -/
theorem GammaBar_apply
    (code : EACQCode (M := M) (X := X) (TA := TA) (TB := TB) (TA' := TA') (TB' := TB')
      (V := V) (W := W) N)
    (m₁ m₂ m'₁ m'₂ : M) (r₁ r₂ x'₁ x'₂ : X) (ta'₁ ta'₂ : TA') (tb'₁ tb'₂ : TB') :
    code.GammaBar ((m₁, m'₁), ((r₁, x'₁), (ta'₁, tb'₁)))
        ((m₂, m'₂), ((r₂, x'₂), (ta'₂, tb'₂))) =
      if m₁ = m₂ ∧ m'₁ = m'₂ then
        ((Fintype.card M : ℝ)⁻¹ : ℂ) * ∑ v : V,
          ((code.decode v).branch m'₁
            (Matrix.of fun p₁ p₂ : ιB × (W × TB) =>
              N (Matrix.of fun a₁ a₂ : ιA =>
                ((code.encode m₁).branch v
                  (Matrix.of fun q₁ q₂ : X × TA =>
                    maxEntangledState X (r₁, q₁.1) (r₂, q₂.1) *
                      pureState code.phiInit (q₁.2, p₁.2.2) (q₂.2, p₂.2.2)))
                  (ta'₁, (a₁, p₁.2.1)) (ta'₂, (a₂, p₂.2.1))) p₁.1 p₂.1))
            (x'₁, tb'₁) (x'₂, tb'₂)
      else 0 := by
  rw [GammaBar, Cslib.Quantum.partialTraceLeft_apply]
  have hterm (v : V) :
      code.GammaBarFull (v, ((m₁, m'₁), ((r₁, x'₁), (ta'₁, tb'₁))))
          (v, ((m₂, m'₂), ((r₂, x'₂), (ta'₂, tb'₂)))) =
        if m₁ = m₂ ∧ m'₁ = m'₂ then
          ((Fintype.card M : ℝ)⁻¹ : ℂ) *
            ((code.decode v).branch m'₁
              (Matrix.of fun p₁ p₂ : ιB × (W × TB) =>
                N (Matrix.of fun a₁ a₂ : ιA =>
                  ((code.encode m₁).branch v
                    (Matrix.of fun q₁ q₂ : X × TA =>
                      maxEntangledState X (r₁, q₁.1) (r₂, q₂.1) *
                        pureState code.phiInit (q₁.2, p₁.2.2) (q₂.2, p₂.2.2)))
                    (ta'₁, (a₁, p₁.2.1)) (ta'₂, (a₂, p₂.2.1))) p₁.1 p₂.1))
              (x'₁, tb'₁) (x'₂, tb'₂)
        else 0 := by
    rw [code.GammaBarFull_apply, QuantumChannel.tensorIdLeft_apply]
    change (∑ v' : V, (code.decode v').toChannel
        (matrixBlock (matrixBlock code.OmegaBarCopy ((m₁, v), (r₁, ta'₁)) ((m₂, v), (r₂, ta'₂)))
          v' v')) (m'₁, (x'₁, tb'₁)) (m'₂, (x'₂, tb'₂)) = _
    rw [Matrix.sum_apply, Finset.sum_eq_single v]
    · rw [QuantumInstrument.toChannel_apply]
      by_cases hm' : m'₁ = m'₂
      · subst hm'
        simp only [ite_true]
        by_cases hm : m₁ = m₂
        · subst hm
          simp only [and_self, ite_true]
          have hY :
              matrixBlock (matrixBlock code.OmegaBarCopy ((m₁, v), (r₁, ta'₁))
                ((m₁, v), (r₂, ta'₂))) v v =
              ((Fintype.card M : ℝ)⁻¹ : ℂ) •
                Matrix.of fun p₁ p₂ : ιB × (W × TB) =>
                  N (Matrix.of fun a₁ a₂ : ιA =>
                    ((code.encode m₁).branch v
                      (Matrix.of fun q₁ q₂ : X × TA =>
                        maxEntangledState X (r₁, q₁.1) (r₂, q₂.1) *
                          pureState code.phiInit (q₁.2, p₁.2.2) (q₂.2, p₂.2.2)))
                      (ta'₁, (a₁, p₁.2.1)) (ta'₂, (a₂, p₂.2.1))) p₁.1 p₂.1 := by
            ext ⟨b₁, ⟨w₁, tb₁⟩⟩ ⟨b₂, ⟨w₂, tb₂⟩⟩
            simp only [matrixBlock_apply, OmegaBarCopy_apply, and_self, ite_true,
              Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
            rw [code.OmegaBar_eq_blockDiag]
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Equiv.prodAssoc_apply, blockDiagState_apply, ite_true, mvProb, Complex.ofReal_mul,
              QuantumChannel.tensorIdLeft_apply]
            rw [mul_assoc]
            refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
            have hsc : (code.encProb m₁ v : ℂ) •
                matrixBlock (code.encState m₁ v) (r₁, ta'₁, w₁, tb₁) (r₂, ta'₂, w₂, tb₂) =
                Matrix.of fun a₁ a₂ : ιA =>
                  ((code.encode m₁).branch v
                    (Matrix.of fun q₁ q₂ : X × TA =>
                      maxEntangledState X (r₁, q₁.1) (r₂, q₂.1) *
                        pureState code.phiInit (q₁.2, tb₁) (q₂.2, tb₂)))
                    (ta'₁, (a₁, w₁)) (ta'₂, (a₂, w₂)) := by
              ext a₁ a₂
              have h1 := congrFun (congrFun (code.encProb_smul_encState m₁ v)
                ((r₁, ta'₁, w₁, tb₁), a₁)) ((r₂, ta'₂, w₂, tb₂), a₂)
              simp only [Matrix.smul_apply, Complex.real_smul] at h1
              simp only [Matrix.smul_apply, smul_eq_mul, matrixBlock_apply, Matrix.of_apply]
              rw [h1, encUnnorm]
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eEncOut,
                Equiv.coe_fn_symm_mk, tensorIdMap_apply]
              refine congrArg (fun M => ((code.encode m₁).branch v M)
                (ta'₁, (a₁, w₁)) (ta'₂, (a₂, w₂))) ?_
              ext ⟨x₁, ta₁⟩ ⟨x₂, ta₂⟩
              simp [matrixBlock_apply, eInitGroup, gammaInit, kroneckerMap_apply]
            rw [← hsc, map_smul, Matrix.smul_apply, smul_eq_mul]
          rw [hY, map_smul, Matrix.smul_apply, smul_eq_mul]
        · simp only [hm, false_and, ite_false]
          have hY0 : matrixBlock (matrixBlock code.OmegaBarCopy ((m₁, v), (r₁, ta'₁))
              ((m₂, v), (r₂, ta'₂))) v v = 0 := by
            ext ⟨b₁, ⟨w₁, tb₁⟩⟩ ⟨b₂, ⟨w₂, tb₂⟩⟩
            simp only [matrixBlock_apply, OmegaBarCopy_apply, and_self, ite_true, Matrix.zero_apply]
            exact code.OmegaBar_apply_ne_mv (fun h => hm (congrArg Prod.fst h)) _ _ _ _
          rw [hY0, map_zero, Matrix.zero_apply]
      · simp [hm']
    · intro v' _ hv'
      have hY0 : matrixBlock (matrixBlock code.OmegaBarCopy ((m₁, v), (r₁, ta'₁))
          ((m₂, v), (r₂, ta'₂))) v' v' = 0 := by
        ext ⟨b₁, ⟨w₁, tb₁⟩⟩ ⟨b₂, ⟨w₂, tb₂⟩⟩
        simp [matrixBlock_apply, OmegaBarCopy_apply, hv']
      rw [hY0]
      dsimp only
      rw [map_zero, Matrix.zero_apply]
    · simp
  simp_rw [hterm]
  split_ifs
  · rw [Finset.mul_sum]
  · simp

end EACQCode

end EACQSetup

end Papers.arxiv_2202_02184
