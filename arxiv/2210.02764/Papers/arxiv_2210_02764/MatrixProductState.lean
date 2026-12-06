module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojun Dong, Fengyu Le, Meng Zhang,
   Si-Jing Tao, Chao Wang, Yong-Jian Han, Guo-Ping Guo, "Generalization to the Natural Gradient
   Descent", arXiv:2210.02764, https://arxiv.org/abs/2210.02764. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.SpinChain.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Matrix.PosDef

/-!
# Pure Quantum States, Reduced Density Matrices, and 1D Heisenberg Chain

Foundational quantum-state, reduced-density-matrix, and spin-chain Hamiltonian constructions for
Section 4.1 of Dong, Le, Zhang, Tao, Wang, Han, and Guo,
*Generalization to the Natural Gradient Descent* (`arXiv:2210.02764`):

1. **Pure Quantum States & Two-Site Reduced Density Matrices** (Section 4.1, Eq. (17)):
   `SpinConfig L`, `replaceTwoSites`, `stateNormSq` ($Z^2 = \sum_s W_s^2$),
   `reducedDensityMatrix` ($D_{i, i+1}$), symmetry (`reducedDensityMatrix_isSymm`), Gram
   quadratic-form identity (`dotProduct_mulVec_reducedDensityMatrix`), positive semidefiniteness
   (`reducedDensityMatrix_posSemidef`), unit trace (`reducedDensityMatrix_trace`), and
   `unnormReducedDensityMatrix_smul_inv_sqrt`.
2. **Density-Matrix, Partial-Trace, and Marginal Bridges**:
   `pureStateDensityMatrix`, `pureStateDensityMatrix_isDensityMatrix`,
   `reducedDensityMatrix_isDensityMatrix`, `twoSiteEnvEquiv`,
   `unnormReducedDensityMatrix_eq_partialTraceLeft`,
   `reducedDensityMatrix_eq_partialTraceLeft`,
   `partialTraceRight_reducedDensityMatrix_eq_marginal`, and `reducedDensityMatrix_smul`.
3. **1D Antiferromagnetic Heisenberg Chain** (`NG.tex:285-290`, Eq. (15)):
   `pureSpinChainState`, `norm_sq_pureSpinChainState`, `heisenbergBondOp`, `heisenbergChainOp`,
   Hermiticity (`isSelfAdjoint_heisenbergChainOp`), reality in the computational basis
   (`matrixElem_heisenbergChainOp_im_eq_zero`), quadratic-form expectation value
   (`expectationValue_heisenbergChainOp_pureSpinChainState`), exact $L = 2$ singlet ground state
   (`heisenbergChainOp_fin_two_singlet`), on-site Pauli-square identity
   (`literalOnSiteHeisenberg_eq_smul_one`), and real-Hilbert-space ground-state reduction
   (`heisenbergChainOp_pureSpinChainState_im_eq_zero`, `heisenbergChainOp_real_imag_decomp`,
   `exists_real_eigenvector_of_heisenbergChainOp`, `exists_real_rayleigh_le_heisenbergChainOp`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_02764

open PaperLib
open scoped InnerProductSpace Matrix


private lemma sum_swap_univ {α β : Type*} [Fintype β] (s : Finset α) (f : α → β → ℝ) :
    (∑ x ∈ s, ∑ y : β, f x y) = ∑ y : β, ∑ x ∈ s, f x y := Finset.sum_comm

private lemma sum_swap_univ_left {α β : Type*} [Fintype α] (t : Finset β) (f : α → β → ℝ) :
    (∑ x : α, ∑ y ∈ t, f x y) = ∑ y ∈ t, ∑ x : α, f x y := Finset.sum_comm

/-! ### 1. Pure Quantum States and Two-Site Reduced Density Matrices -/

section ReducedDensityMatrix

/-- Computational-basis spin configuration $s = (s_1, \dots, s_L) \in \{0, 1\}^L$. -/
@[nolint defsWithUnderscore]
abbrev SpinConfig (L : ℕ) : Type := Fin L → Fin 2

/-- Cardinality of `SpinConfig L` is $2^L$. -/
theorem card_spinConfig (L : ℕ) : Fintype.card (SpinConfig L) = 2 ^ L := by simp

/-- Configuration $\tilde{s}$ replacing spins at adjacent sites `i` and `i + 1` with `a, b`. -/
@[nolint defsWithUnderscore]
def replaceTwoSites {L : ℕ} (s : SpinConfig L) (i : ℕ) (a b : Fin 2) : SpinConfig L :=
  fun k ↦ if k.1 = i then a else if k.1 = i + 1 then b else s k

/-- Definitional unfolding of `replaceTwoSites`. -/
theorem replaceTwoSites_def {L : ℕ} (s : SpinConfig L) (i : ℕ) (a b : Fin 2) :
    replaceTwoSites s i a b =
      fun k ↦ if k.1 = i then a else if k.1 = i + 1 then b else s k := by
  funext k; rw [replaceTwoSites]

/-- Evaluation of `replaceTwoSites s i a b` at site `i`. -/
@[simp] theorem replaceTwoSites_apply_left {L : ℕ} (s : SpinConfig L) (i : ℕ) (hi : i < L)
    (a b : Fin 2) : replaceTwoSites s i a b ⟨i, hi⟩ = a := by simp [replaceTwoSites]

/-- Evaluation of `replaceTwoSites s i a b` at site `i + 1`. -/
@[simp] theorem replaceTwoSites_apply_right {L : ℕ} (s : SpinConfig L) (i : ℕ) (hi : i + 1 < L)
    (a b : Fin 2) : replaceTwoSites s i a b ⟨i + 1, hi⟩ = b := by simp [replaceTwoSites]

/-- Evaluation of `replaceTwoSites s i a b` at any site `k` distinct from `i` and `i + 1`. -/
@[simp] theorem replaceTwoSites_apply_of_ne {L : ℕ} (s : SpinConfig L) (i : ℕ) (a b : Fin 2)
    {k : Fin L} (hk0 : k.1 ≠ i) (hk1 : k.1 ≠ i + 1) : replaceTwoSites s i a b k = s k := by
  rw [replaceTwoSites, ite_eq_right hk0, ite_eq_right hk1]

/-- Repeated two-site replacement at the same bond overwrites the earlier replacement. -/
@[simp] theorem replaceTwoSites_replaceTwoSites {L : ℕ} (s : SpinConfig L) (i : ℕ)
    (a b c d : Fin 2) :
    replaceTwoSites (replaceTwoSites s i a b) i c d = replaceTwoSites s i c d := by
  funext k; by_cases hk0 : k.1 = i
  · simp [replaceTwoSites, hk0]
  · by_cases hk1 : k.1 = i + 1
    · simp [replaceTwoSites, hk1]
    · rw [replaceTwoSites_apply_of_ne _ i c d hk0 hk1,
        replaceTwoSites_apply_of_ne s i a b hk0 hk1, replaceTwoSites_apply_of_ne s i c d hk0 hk1]

/-- Replacing sites `i` and `i + 1` of `s` with their existing values recovers `s`. -/
theorem replaceTwoSites_self {L : ℕ} (s : SpinConfig L) (i : ℕ) (hi : i + 1 < L) :
    replaceTwoSites s i (s ⟨i, by omega⟩) (s ⟨i + 1, hi⟩) = s := by
  funext k; by_cases hk0 : k.1 = i
  · have hk : k = ⟨i, by omega⟩ := Fin.ext hk0; rw [hk, replaceTwoSites_apply_left]
  · by_cases hk1 : k.1 = i + 1
    · have hk : k = ⟨i + 1, hi⟩ := Fin.ext hk1; rw [hk, replaceTwoSites_apply_right]
    · exact replaceTwoSites_apply_of_ne s i _ _ hk0 hk1

/-- Squared norm $Z^2 = \sum_s W_s^2$ of an unnormalized real pure quantum state `W`. -/
@[nolint defsWithUnderscore]
def stateNormSq {L : ℕ} (W : SpinConfig L → ℝ) : ℝ := ∑ s : SpinConfig L, (W s) ^ 2

/-- Definitional unfolding of `stateNormSq`. -/
theorem stateNormSq_def {L : ℕ} (W : SpinConfig L → ℝ) :
    stateNormSq W = ∑ s : SpinConfig L, (W s) ^ 2 := by rw [stateNormSq]

/-- `stateNormSq W` is always nonnegative. -/
theorem stateNormSq_nonneg {L : ℕ} (W : SpinConfig L → ℝ) : 0 ≤ stateNormSq W :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `stateNormSq W = 0` if and only if `W = 0`. -/
theorem stateNormSq_eq_zero_iff {L : ℕ} (W : SpinConfig L → ℝ) : stateNormSq W = 0 ↔ W = 0 := by
  rw [stateNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg (W s)]
  simp [funext_iff]

/-- `0 < stateNormSq W` if and only if `W ≠ 0`. -/
theorem stateNormSq_pos_iff {L : ℕ} (W : SpinConfig L → ℝ) : 0 < stateNormSq W ↔ W ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]; simp [stateNormSq_eq_zero_iff, stateNormSq_nonneg]

/-- Unnormalized two-site reduced density matrix numerator for adjacent sites `(i, i + 1)`. -/
@[nolint defsWithUnderscore]
def unnormReducedDensityMatrix {L : ℕ} (W : SpinConfig L → ℝ) (i : ℕ) (hi : i + 1 < L) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ ∑ s : SpinConfig L,
    if s ⟨i, by omega⟩ = p.1 ∧ s ⟨i + 1, hi⟩ = p.2
    then W s * W (replaceTwoSites s i q.1 q.2) else 0

/-- Entrywise coordinate formula for `unnormReducedDensityMatrix`. -/
@[simp, grind =] theorem unnormReducedDensityMatrix_apply {L : ℕ} (W : SpinConfig L → ℝ)
    (i : ℕ) (hi : i + 1 < L) (p q : Fin 2 × Fin 2) :
    unnormReducedDensityMatrix W i hi p q = ∑ s : SpinConfig L, if s ⟨i, by omega⟩ = p.1 ∧
      s ⟨i + 1, hi⟩ = p.2 then W s * W (replaceTwoSites s i q.1 q.2) else 0 := by
  rw [unnormReducedDensityMatrix]; rfl

/-- Two-site reduced density matrix $D_{i, i+1}$ for adjacent sites `i` and `i + 1`. -/
@[nolint defsWithUnderscore]
def reducedDensityMatrix {L : ℕ} (W : SpinConfig L → ℝ) (i : ℕ) (hi : i + 1 < L) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ (∑ s : SpinConfig L,
    if s ⟨i, by omega⟩ = p.1 ∧ s ⟨i + 1, hi⟩ = p.2
    then W s * W (replaceTwoSites s i q.1 q.2) else 0) / stateNormSq W

/-- Definitional unfolding of `reducedDensityMatrix`. -/
theorem reducedDensityMatrix_def {L : ℕ} (W : SpinConfig L → ℝ) (i : ℕ) (hi : i + 1 < L) :
    reducedDensityMatrix W i hi = Matrix.of fun p q ↦ (∑ s : SpinConfig L,
      if s ⟨i, by omega⟩ = p.1 ∧ s ⟨i + 1, hi⟩ = p.2 then
        W s * W (replaceTwoSites s i q.1 q.2) else 0) / stateNormSq W := by
  rw [reducedDensityMatrix]

/-- Entrywise coordinate formula for `reducedDensityMatrix`. -/
@[simp, grind =] theorem reducedDensityMatrix_apply {L : ℕ} (W : SpinConfig L → ℝ) (i : ℕ)
    (hi : i + 1 < L) (p q : Fin 2 × Fin 2) :
    reducedDensityMatrix W i hi p q = (∑ s : SpinConfig L, if s ⟨i, by omega⟩ = p.1 ∧
      s ⟨i + 1, hi⟩ = p.2 then W s * W (replaceTwoSites s i q.1 q.2) else 0) /
      stateNormSq W := by rw [reducedDensityMatrix_def]; rfl

/-- Environment configurations obtained by fixing sites `i` and `i + 1` to `0`. -/
@[nolint defsWithUnderscore]
def twoSiteEnvFinset (L i : ℕ) (hi : i + 1 < L) : Finset (SpinConfig L) :=
  Finset.univ.filter fun u ↦ u ⟨i, by omega⟩ = 0 ∧ u ⟨i + 1, hi⟩ = 0

/-- Definitional unfolding of `twoSiteEnvFinset`. -/
theorem twoSiteEnvFinset_def (L i : ℕ) (hi : i + 1 < L) :
    twoSiteEnvFinset L i hi =
      Finset.univ.filter fun u ↦ u ⟨i, by omega⟩ = 0 ∧ u ⟨i + 1, hi⟩ = 0 := by
  rw [twoSiteEnvFinset]

/-- Membership characterization for `twoSiteEnvFinset`. -/
@[simp] theorem mem_twoSiteEnvFinset {L i : ℕ} {hi : i + 1 < L} {u : SpinConfig L} :
    u ∈ twoSiteEnvFinset L i hi ↔ u ⟨i, by omega⟩ = 0 ∧ u ⟨i + 1, hi⟩ = 0 := by
  simp [twoSiteEnvFinset]

/-- Gram-type environment sum representation of `unnormReducedDensityMatrix`. -/
theorem unnormReducedDensityMatrix_eq_sum_env {L : ℕ} (W : SpinConfig L → ℝ)
    (i : ℕ) (hi : i + 1 < L) (p q : Fin 2 × Fin 2) :
    unnormReducedDensityMatrix W i hi p q = ∑ u ∈ twoSiteEnvFinset L i hi,
      W (replaceTwoSites u i p.1 p.2) * W (replaceTwoSites u i q.1 q.2) := by
  rw [unnormReducedDensityMatrix_apply, ← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ ↦ replaceTwoSites s i 0 0)
    (fun _ _ ↦ by simp [twoSiteEnvFinset])
    (fun s₁ hs₁ s₂ hs₂ h_eq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      calc s₁ = replaceTwoSites s₁ i (s₁ ⟨i, by omega⟩) (s₁ ⟨i + 1, hi⟩) :=
            (replaceTwoSites_self s₁ i hi).symm
        _ = replaceTwoSites (replaceTwoSites s₁ i 0 0) i p.1 p.2 := by
            rw [hs₁.1, hs₁.2, replaceTwoSites_replaceTwoSites]
        _ = replaceTwoSites (replaceTwoSites s₂ i 0 0) i p.1 p.2 := by rw [h_eq]
        _ = replaceTwoSites s₂ i (s₂ ⟨i, by omega⟩) (s₂ ⟨i + 1, hi⟩) := by
            rw [replaceTwoSites_replaceTwoSites, hs₂.1, hs₂.2]
        _ = s₂ := replaceTwoSites_self s₂ i hi)
    (fun u hu ↦ by
      simp only [twoSiteEnvFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨replaceTwoSites u i p.1 p.2, by simp, ?_⟩
      rw [replaceTwoSites_replaceTwoSites]
      conv_rhs => rw [← replaceTwoSites_self u i hi, hu.1, hu.2])
    (fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [replaceTwoSites_replaceTwoSites, replaceTwoSites_replaceTwoSites,
        ← hs.1, ← hs.2, replaceTwoSites_self s i hi])

/-- Symmetry of the two-site reduced density matrix `reducedDensityMatrix W i hi`. -/
theorem reducedDensityMatrix_isSymm {L : ℕ} (W : SpinConfig L → ℝ) (i : ℕ) (hi : i + 1 < L) :
    (reducedDensityMatrix W i hi).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, reducedDensityMatrix_apply,
    ← unnormReducedDensityMatrix_apply, unnormReducedDensityMatrix_eq_sum_env]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Explicit sum-of-squares Gram identity for the quadratic form of
`reducedDensityMatrix W i hi`. -/
theorem dotProduct_mulVec_reducedDensityMatrix {L : ℕ} (W : SpinConfig L → ℝ)
    (i : ℕ) (hi : i + 1 < L) (v : Fin 2 × Fin 2 → ℝ) :
    v ⬝ᵥ (reducedDensityMatrix W i hi *ᵥ v) =
      (∑ u ∈ twoSiteEnvFinset L i hi,
        (∑ p : Fin 2 × Fin 2, v p * W (replaceTwoSites u i p.1 p.2)) ^ 2) /
        stateNormSq W := by
  simp only [dotProduct, Matrix.mulVec, reducedDensityMatrix_apply,
    ← unnormReducedDensityMatrix_apply, unnormReducedDensityMatrix_eq_sum_env,
    div_eq_mul_inv, Finset.mul_sum]
  have hrew : ∀ x y : Fin 2 × Fin 2,
      v x * ((∑ u ∈ twoSiteEnvFinset L i hi,
        W (replaceTwoSites u i x.1 x.2) * W (replaceTwoSites u i y.1 y.2)) *
        (stateNormSq W)⁻¹ * v y) =
      (∑ u ∈ twoSiteEnvFinset L i hi,
        (v x * W (replaceTwoSites u i x.1 x.2)) * (v y * W (replaceTwoSites u i y.1 y.2))) *
        (stateNormSq W)⁻¹ := fun x y ↦ by
    simp_rw [Finset.sum_mul (R := ℝ) (s := twoSiteEnvFinset L i hi),
      Finset.mul_sum (R := ℝ) (s := twoSiteEnvFinset L i hi)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpull : (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
      (∑ u ∈ twoSiteEnvFinset L i hi,
        (v x * W (replaceTwoSites u i x.1 x.2)) * (v y * W (replaceTwoSites u i y.1 y.2))) *
        (stateNormSq W)⁻¹) =
      (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, ∑ u ∈ twoSiteEnvFinset L i hi,
        (v x * W (replaceTwoSites u i x.1 x.2)) * (v y * W (replaceTwoSites u i y.1 y.2))) *
        (stateNormSq W)⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
  simp_rw [hrew]; rw [hpull]; congr 1
  conv_lhs => arg 2; ext x; rw [sum_swap_univ_left]
  rw [sum_swap_univ_left]
  exact Finset.sum_congr rfl fun u _ ↦ by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `reducedDensityMatrix W i hi`. -/
theorem reducedDensityMatrix_posSemidef {L : ℕ} (W : SpinConfig L → ℝ) (i : ℕ) (hi : i + 1 < L) :
    (reducedDensityMatrix W i hi).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (reducedDensityMatrix_isSymm W i hi) fun v ↦ ?_
  change 0 ≤ v ⬝ᵥ (reducedDensityMatrix W i hi *ᵥ v)
  rw [dotProduct_mulVec_reducedDensityMatrix]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (stateNormSq_nonneg W)

/-- Unit-trace identity `Matrix.trace (reducedDensityMatrix W i hi) = 1` when
`stateNormSq W ≠ 0`. -/
theorem reducedDensityMatrix_trace {L : ℕ} {W : SpinConfig L → ℝ}
    (hW : stateNormSq W ≠ 0) (i : ℕ) (hi : i + 1 < L) :
    Matrix.trace (reducedDensityMatrix W i hi) = 1 := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, reducedDensityMatrix_apply, ← Finset.sum_div]
  have hnum : ∑ p : Fin 2 × Fin 2, unnormReducedDensityMatrix W i hi p p = stateNormSq W := by
    simp only [unnormReducedDensityMatrix_apply]; rw [sum_swap_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (s ⟨i, by omega⟩, s ⟨i + 1, hi⟩)]
    · simp [replaceTwoSites_self s i hi, sq]
    · intro p _ hp; exact ite_eq_right fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [unnormReducedDensityMatrix_apply] at hnum; rw [hnum, div_self hW]

/-- Rescaling `W` by `(Real.sqrt (stateNormSq W))⁻¹` turns `unnormReducedDensityMatrix` into
`reducedDensityMatrix W`. -/
theorem unnormReducedDensityMatrix_smul_inv_sqrt {L : ℕ} (W : SpinConfig L → ℝ)
    (i : ℕ) (hi : i + 1 < L) :
    unnormReducedDensityMatrix (fun s ↦ (Real.sqrt (stateNormSq W))⁻¹ * W s) i hi =
      reducedDensityMatrix W i hi := by
  ext p q; rw [unnormReducedDensityMatrix_apply, reducedDensityMatrix_apply, div_eq_mul_inv]
  have hsq : ((Real.sqrt (stateNormSq W))⁻¹) ^ 2 = (stateNormSq W)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (stateNormSq_nonneg W)]
  calc (∑ s : SpinConfig L, if s ⟨i, by omega⟩ = p.1 ∧ s ⟨i + 1, hi⟩ = p.2
        then ((Real.sqrt (stateNormSq W))⁻¹ * W s) *
          ((Real.sqrt (stateNormSq W))⁻¹ * W (replaceTwoSites s i q.1 q.2)) else 0)
      = ∑ s : SpinConfig L, ((Real.sqrt (stateNormSq W))⁻¹) ^ 2 *
          (if s ⟨i, by omega⟩ = p.1 ∧ s ⟨i + 1, hi⟩ = p.2
          then W s * W (replaceTwoSites s i q.1 q.2) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = (∑ s : SpinConfig L, if s ⟨i, by omega⟩ = p.1 ∧ s ⟨i + 1, hi⟩ = p.2
          then W s * W (replaceTwoSites s i q.1 q.2) else 0) * (stateNormSq W)⁻¹ := by
          rw [← Finset.mul_sum, hsq, mul_comm]

end ReducedDensityMatrix

/-! ### 2. Canonical Density-Matrix, Partial-Trace, and Marginal Bridges -/

section DensityMatrixAndPartialTrace

/-- Normalized pure-state density matrix $\rho_W = Z^{-2} |W\rangle\langle W|$ on `SpinConfig L`. -/
@[nolint defsWithUnderscore]
def pureStateDensityMatrix {L : ℕ} (W : SpinConfig L → ℝ) :
    Matrix (SpinConfig L) (SpinConfig L) ℝ :=
  (stateNormSq W)⁻¹ • Matrix.pureVecDensity W

/-- Definitional unfolding of `pureStateDensityMatrix`. -/
theorem pureStateDensityMatrix_def {L : ℕ} (W : SpinConfig L → ℝ) :
    pureStateDensityMatrix W = (stateNormSq W)⁻¹ • Matrix.pureVecDensity W := by
  rw [pureStateDensityMatrix]

/-- Entrywise coordinate formula for `pureStateDensityMatrix`. -/
@[simp, grind =] theorem pureStateDensityMatrix_apply {L : ℕ} (W : SpinConfig L → ℝ)
    (s s' : SpinConfig L) :
    pureStateDensityMatrix W s s' = (stateNormSq W)⁻¹ * (W s * W s') := by
  simp [pureStateDensityMatrix_def, Matrix.pureVecDensity_apply]

/-- `pureStateDensityMatrix W` is a `Matrix.IsDensityMatrix` whenever `stateNormSq W ≠ 0`. -/
theorem pureStateDensityMatrix_isDensityMatrix {L : ℕ} {W : SpinConfig L → ℝ}
    (hW : stateNormSq W ≠ 0) : (pureStateDensityMatrix W).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, pureStateDensityMatrix_def]
  refine ⟨(Matrix.pureVecDensity_posSemidef W).smul (inv_nonneg.mpr (stateNormSq_nonneg W)), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_pureVecDensity]
  simp only [Real.norm_eq_abs, sq_abs, ← stateNormSq_def, smul_eq_mul]
  exact inv_mul_cancel₀ hW

/-- `reducedDensityMatrix W i hi` is a `Matrix.IsDensityMatrix` whenever `stateNormSq W ≠ 0`. -/
theorem reducedDensityMatrix_isDensityMatrix {L : ℕ} {W : SpinConfig L → ℝ}
    (hW : stateNormSq W ≠ 0) (i : ℕ) (hi : i + 1 < L) :
    (reducedDensityMatrix W i hi).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨reducedDensityMatrix_posSemidef W i hi, reducedDensityMatrix_trace hW i hi⟩

/-- Equivalence splitting `SpinConfig L` into environment spins outside `{i, i + 1}` and
`(s i, s (i + 1))`. -/
@[nolint defsWithUnderscore]
def twoSiteEnvEquiv (L i : ℕ) (hi : i + 1 < L) :
    SpinConfig L ≃ ({k : Fin L // k.1 ≠ i ∧ k.1 ≠ i + 1} → Fin 2) × (Fin 2 × Fin 2) where
  toFun s := (fun k ↦ s k.1, (s ⟨i, by omega⟩, s ⟨i + 1, hi⟩))
  invFun p k :=
    if hk0 : k.1 = i then p.2.1
    else if hk1 : k.1 = i + 1 then p.2.2
    else p.1 ⟨k, ⟨hk0, hk1⟩⟩
  left_inv s := by
    funext k; dsimp only; split_ifs with hk0 hk1
    · have hk : k = ⟨i, by omega⟩ := Fin.ext hk0; rw [hk]
    · have hk : k = ⟨i + 1, hi⟩ := Fin.ext hk1; rw [hk]
    · rfl
  right_inv p := by
    ext1
    · funext k; dsimp only; rw [dite_eq_right k.2.1, dite_eq_right k.2.2]
    · ext1
      · dsimp only; rw [dite_eq_left rfl]
      · dsimp only; rw [dite_eq_right (by omega), dite_eq_left rfl]

private lemma twoSiteEnvEquiv_symm_eq_replaceTwoSites (L i : ℕ) (hi : i + 1 < L)
    (u : {k : Fin L // k.1 ≠ i ∧ k.1 ≠ i + 1} → Fin 2) (a b : Fin 2) :
    (twoSiteEnvEquiv L i hi).symm (u, (a, b)) =
      replaceTwoSites ((twoSiteEnvEquiv L i hi).symm (u, (0, 0))) i a b := by
  funext k; by_cases hk0 : k.1 = i <;> by_cases hk1 : k.1 = i + 1 <;>
    simp [twoSiteEnvEquiv, replaceTwoSites, hk0, hk1]

/-- Unnormalized two-site reduced density matrix as the left partial trace of
`Matrix.pureVecDensity W`. -/
theorem unnormReducedDensityMatrix_eq_partialTraceLeft {L : ℕ} (W : SpinConfig L → ℝ)
    (i : ℕ) (hi : i + 1 < L) :
    unnormReducedDensityMatrix W i hi =
      ((Matrix.pureVecDensity W).submatrix
        (twoSiteEnvEquiv L i hi).symm (twoSiteEnvEquiv L i hi).symm).partialTraceLeft := by
  ext p q; rw [unnormReducedDensityMatrix_eq_sum_env, Matrix.partialTraceLeft_apply]
  simp only [Matrix.submatrix_apply, Matrix.pureVecDensity_apply, star_trivial]; symm
  refine Finset.sum_bij (fun u _ ↦ (twoSiteEnvEquiv L i hi).symm (u, (0, 0)))
    (fun _ _ ↦ by simp [twoSiteEnvFinset, twoSiteEnvEquiv])
    (fun _ _ _ _ h ↦ by
      simpa only [Equiv.apply_symm_apply] using congrArg (fun s ↦ (twoSiteEnvEquiv L i hi s).1) h)
    (fun v hv ↦ by
      simp only [twoSiteEnvFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨(twoSiteEnvEquiv L i hi v).1, Finset.mem_univ _, ?_⟩
      have hp : twoSiteEnvEquiv L i hi v = ((twoSiteEnvEquiv L i hi v).1, (0, 0)) :=
        Prod.ext rfl (Prod.ext hv.1 hv.2)
      rw [← hp, Equiv.symm_apply_apply])
    (fun u _ ↦ by
      rw [twoSiteEnvEquiv_symm_eq_replaceTwoSites L i hi u p.1 p.2,
        twoSiteEnvEquiv_symm_eq_replaceTwoSites L i hi u q.1 q.2])

/-- Two-site reduced density matrix $D_{i, i+1}$ as the left partial trace of
`pureStateDensityMatrix W`. -/
theorem reducedDensityMatrix_eq_partialTraceLeft {L : ℕ} (W : SpinConfig L → ℝ)
    (i : ℕ) (hi : i + 1 < L) :
    reducedDensityMatrix W i hi =
      ((pureStateDensityMatrix W).submatrix
        (twoSiteEnvEquiv L i hi).symm (twoSiteEnvEquiv L i hi).symm).partialTraceLeft := by
  ext p q; simp only [reducedDensityMatrix_apply, ← unnormReducedDensityMatrix_apply,
    unnormReducedDensityMatrix_eq_partialTraceLeft, Matrix.partialTraceLeft_apply,
    Matrix.submatrix_apply, pureStateDensityMatrix_apply, Matrix.pureVecDensity_apply,
    star_trivial, div_eq_inv_mul, Finset.mul_sum]

/-- Tracing out site `i + 1` of `reducedDensityMatrix W i hi` recovers
`Matrix.marginal ⟨i, _⟩ (pureStateDensityMatrix W)`. -/
theorem partialTraceRight_reducedDensityMatrix_eq_marginal {L : ℕ} (W : SpinConfig L → ℝ)
    (i : ℕ) (hi : i + 1 < L) :
    (reducedDensityMatrix W i hi).partialTraceRight =
      Matrix.marginal ⟨i, by omega⟩ (pureStateDensityMatrix W) := by
  ext a b; rw [Matrix.partialTraceRight_apply, Matrix.marginal_apply]
  simp only [reducedDensityMatrix_apply, pureStateDensityMatrix_apply, div_eq_inv_mul,
    ← Finset.mul_sum]
  congr 1; rw [sum_swap_univ]
  have hsingle : ∀ s : SpinConfig L,
      (∑ c : Fin 2, if s ⟨i, by omega⟩ = a ∧ s ⟨i + 1, hi⟩ = c
        then W s * W (replaceTwoSites s i b c) else 0) =
      if s ⟨i, by omega⟩ = a then W s * W (Function.update s ⟨i, by omega⟩ b) else 0 := by
    intro s; by_cases hsa : s ⟨i, by omega⟩ = a
    · rw [ite_eq_left hsa, Finset.sum_eq_single (s ⟨i + 1, hi⟩)]
      · rw [ite_eq_left ⟨hsa, rfl⟩]; congr 2; funext k; by_cases hk0 : k.1 = i
        · have hk : k = ⟨i, by omega⟩ := Fin.ext hk0; rw [hk]; simp
        · by_cases hk1 : k.1 = i + 1
          · have hk : k = ⟨i + 1, hi⟩ := Fin.ext hk1; rw [hk]; simp
          · rw [replaceTwoSites_apply_of_ne s i b _ hk0 hk1,
              Function.update_of_ne (fun h ↦ hk0 (congrArg Fin.val h))]
      · intro c _ hc; exact ite_eq_right fun h ↦ hc h.2.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hsa]; exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hsa h.1
  simp_rw [hsingle, ← Finset.sum_filter]
  let π := Matrix.piSplitRight ⟨i, by omega⟩ (fun _ : Fin L ↦ Fin 2)
  refine Finset.sum_bij (fun s _ ↦ (π s).1) (fun _ _ ↦ Finset.mem_univ _)
    (fun s₁ hs₁ s₂ hs₂ h_eq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      exact π.injective (Prod.ext h_eq (by simp [π, Matrix.piSplitRight_apply_snd, hs₁, hs₂])))
    (fun τ _ ↦ ⟨π.symm (τ, a), by simp [π, Matrix.piSplitRight_symm_apply_self], by simp⟩)
    (fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hs_eq : π.symm ((π s).1, a) = s := by
        have hp : π s = ((π s).1, a) :=
          Prod.ext rfl (by simp [π, Matrix.piSplitRight_apply_snd, hs])
        rw [← hp, Equiv.symm_apply_apply]
      have hb_eq : π.symm ((π s).1, b) = Function.update s ⟨i, by omega⟩ b := by
        funext k; by_cases hk : k = ⟨i, by omega⟩
        · subst hk; simp [π, Matrix.piSplitRight_symm_apply_self]
        · rw [Matrix.piSplitRight_symm_apply_ne hk, Matrix.piSplitRight_apply_fst,
            Function.update_of_ne hk]
      rw [hs_eq, hb_eq])

/-- Nonzero scalar rescaling invariance of `reducedDensityMatrix`. -/
theorem reducedDensityMatrix_smul {L : ℕ} {c : ℝ} (hc : c ≠ 0) (W : SpinConfig L → ℝ)
    (i : ℕ) (hi : i + 1 < L) :
    reducedDensityMatrix (c • W) i hi = reducedDensityMatrix W i hi := by
  have hnorm : stateNormSq (c • W) = c ^ 2 * stateNormSq W := by
    simp only [stateNormSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ext p q; rw [reducedDensityMatrix_apply, reducedDensityMatrix_apply, hnorm]
  have hnum : (∑ s : SpinConfig L, if s ⟨i, by omega⟩ = p.1 ∧ s ⟨i + 1, hi⟩ = p.2
      then (c • W) s * (c • W) (replaceTwoSites s i q.1 q.2) else 0) =
      c ^ 2 * ∑ s : SpinConfig L, if s ⟨i, by omega⟩ = p.1 ∧ s ⟨i + 1, hi⟩ = p.2
      then W s * W (replaceTwoSites s i q.1 q.2) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

end DensityMatrixAndPartialTrace

/-! ### 3. 1D Quantum Antiferromagnetic Heisenberg Model (`NG.tex` lines 285–290) -/

section HeisenbergChain

/-- Embedding of `W : SpinConfig L → ℝ` into `QuantumInformation.SpinChainSpace L 2`. -/
@[nolint defsWithUnderscore]
def pureSpinChainState {L : ℕ} (W : SpinConfig L → ℝ) : QuantumInformation.SpinChainSpace L 2 :=
  WithLp.toLp 2 (fun s ↦ (W s : ℂ))

/-- Definitional unfolding of `pureSpinChainState`. -/
theorem pureSpinChainState_def {L : ℕ} (W : SpinConfig L → ℝ) :
    pureSpinChainState W = WithLp.toLp 2 (fun s ↦ (W s : ℂ)) := by rw [pureSpinChainState]

/-- Coordinate evaluation of `pureSpinChainState`. -/
@[simp, grind =] theorem pureSpinChainState_apply {L : ℕ} (W : SpinConfig L → ℝ)
    (s : SpinConfig L) :
    (pureSpinChainState W).ofLp s = (W s : ℂ) := by rw [pureSpinChainState_def]

/-- Squared Hilbert norm of `pureSpinChainState W` equals `stateNormSq W`. -/
theorem norm_sq_pureSpinChainState {L : ℕ} (W : SpinConfig L → ℝ) :
    ‖pureSpinChainState W‖ ^ 2 = stateNormSq W := by
  rw [EuclideanSpace.norm_sq_eq, stateNormSq_def]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [pureSpinChainState_apply]

private def localOpOfMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) : QuantumInformation.LocalOp 2 :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

private lemma inner_single_localOpOfMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    ⟪EuclideanSpace.single a (1 : ℂ),
      localOpOfMatrix M (EuclideanSpace.single b (1 : ℂ))⟫_ℂ = M a b := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  fin_cases b <;>
    simp [localOpOfMatrix, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma localOpOfMatrix_adjoint (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (localOpOfMatrix M).adjoint = localOpOfMatrix Mᴴ := by
  refine ContinuousLinearMap.ext fun v ↦
    ext_inner_left ℂ (E := QuantumInformation.LocalSpace 2) fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(Matrix.toEuclideanLin M) u, v⟫_ℂ = ⟪u, (Matrix.toEuclideanLin Mᴴ) v⟫_ℂ
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma localOpOfMatrix_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    localOpOfMatrix M * localOpOfMatrix N = localOpOfMatrix (M * N) := by
  ext v i; fin_cases i <;>
    simp [localOpOfMatrix, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma localOpOfMatrix_one : localOpOfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext v i; fin_cases i <;> simp [localOpOfMatrix, Matrix.toEuclideanLin]

/-- Single-site Pauli-$X$ operator on `SpinChainSpace L 2` via `pauliXMat` and
`Matrix.toEuclideanLin`. -/
@[nolint defsWithUnderscore]
def heisenbergSiteX {L : ℕ} (i : Fin L) : QuantumInformation.SpinChainOp L 2 :=
  QuantumInformation.embedSiteOp i
    (Matrix.toEuclideanLin (QuantumInformation.pauliXMat.map Complex.ofReal)).toContinuousLinearMap

/-- Single-site Pauli-$Y$ operator on `SpinChainSpace L 2` via `pauliYMat` and
`Matrix.toEuclideanLin`. -/
@[nolint defsWithUnderscore]
def heisenbergSiteY {L : ℕ} (i : Fin L) : QuantumInformation.SpinChainOp L 2 :=
  QuantumInformation.embedSiteOp i
    (Matrix.toEuclideanLin QuantumInformation.pauliYMat).toContinuousLinearMap

/-- Single-site Pauli-$Z$ operator on `SpinChainSpace L 2` via `pauliZMat` and
`Matrix.toEuclideanLin`. -/
@[nolint defsWithUnderscore]
def heisenbergSiteZ {L : ℕ} (i : Fin L) : QuantumInformation.SpinChainOp L 2 :=
  QuantumInformation.embedSiteOp i
    (Matrix.toEuclideanLin (QuantumInformation.pauliZMat.map Complex.ofReal)).toContinuousLinearMap

/-- Nearest-neighbor two-site antiferromagnetic Heisenberg bond interaction
$\sigma_i^x \sigma_{i+1}^x + \sigma_i^y \sigma_{i+1}^y + \sigma_i^z \sigma_{i+1}^z$. -/
@[nolint defsWithUnderscore]
def heisenbergBondOp (L i : ℕ) (hi : i + 1 < L) : QuantumInformation.SpinChainOp L 2 :=
  heisenbergSiteX ⟨i, by omega⟩ * heisenbergSiteX ⟨i + 1, hi⟩ +
    heisenbergSiteY ⟨i, by omega⟩ * heisenbergSiteY ⟨i + 1, hi⟩ +
    heisenbergSiteZ ⟨i, by omega⟩ * heisenbergSiteZ ⟨i + 1, hi⟩

/-- Total 1D open-boundary antiferromagnetic Heisenberg chain Hamiltonian (`NG.tex` Eq. (15)). -/
@[nolint defsWithUnderscore]
def heisenbergChainOp (L : ℕ) : QuantumInformation.SpinChainOp L 2 :=
  ∑ i : Fin L, if hi : i.1 + 1 < L then heisenbergBondOp L i.1 hi else 0

private lemma isSelfAdjoint_embedLocal {L : ℕ} (i : Fin L) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Mᴴ = M) :
    IsSelfAdjoint (QuantumInformation.embedSiteOp i (localOpOfMatrix M)) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ← QuantumInformation.embedSiteOp_adjoint,
    localOpOfMatrix_adjoint, hM]

private lemma isSelfAdjoint_mul_of_disjoint {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    {T₁ T₂ : QuantumInformation.LocalOp 2}
    (h1 : IsSelfAdjoint (QuantumInformation.embedSiteOp i T₁))
    (h2 : IsSelfAdjoint (QuantumInformation.embedSiteOp j T₂)) :
    IsSelfAdjoint (QuantumInformation.embedSiteOp i T₁ * QuantumInformation.embedSiteOp j T₂) := by
  have hcomm : QuantumInformation.embedSiteOp i T₁ * QuantumInformation.embedSiteOp j T₂ =
      QuantumInformation.embedSiteOp j T₂ * QuantumInformation.embedSiteOp i T₁ :=
    QuantumInformation.IsSupportedOn.commute_of_disjoint
      (Finset.disjoint_singleton.mpr hij)
      (QuantumInformation.isSupportedOn_embedSiteOp i T₁)
      (QuantumInformation.isSupportedOn_embedSiteOp j T₂)
  rw [IsSelfAdjoint, star_mul, h1, h2, hcomm]

/-- Hermiticity (`IsSelfAdjoint`) of the 1D Heisenberg chain Hamiltonian `heisenbergChainOp L`. -/
theorem isSelfAdjoint_heisenbergChainOp {L : ℕ} : IsSelfAdjoint (heisenbergChainOp L) := by
  have hXh : (QuantumInformation.pauliXMat.map Complex.ofReal)ᴴ =
      QuantumInformation.pauliXMat.map Complex.ofReal := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hYh : QuantumInformation.pauliYMatᴴ = QuantumInformation.pauliYMat := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hZh : (QuantumInformation.pauliZMat.map Complex.ofReal)ᴴ =
      QuantumInformation.pauliZMat.map Complex.ofReal := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [IsSelfAdjoint, heisenbergChainOp, star_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · have hne : (⟨i.1, by omega⟩ : Fin L) ≠ ⟨i.1 + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp only [heisenbergBondOp, star_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (isSelfAdjoint_mul_of_disjoint hne
        (isSelfAdjoint_embedLocal _ hXh) (isSelfAdjoint_embedLocal _ hXh))
      (isSelfAdjoint_mul_of_disjoint hne
        (isSelfAdjoint_embedLocal _ hYh) (isSelfAdjoint_embedLocal _ hYh)))
      (isSelfAdjoint_mul_of_disjoint hne
        (isSelfAdjoint_embedLocal _ hZh) (isSelfAdjoint_embedLocal _ hZh))
  · exact star_zero _

private lemma matrixElem_twoSite {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) (s s' : SpinConfig L) :
    ⟪QuantumInformation.chainKet s,
      (QuantumInformation.embedSiteOp i (localOpOfMatrix M) *
        QuantumInformation.embedSiteOp j (localOpOfMatrix N)) (QuantumInformation.chainKet s')⟫_ℂ =
    if ∀ k : Fin L, k ≠ i → k ≠ j → s k = s' k then M (s i) (s' i) * N (s j) (s' j) else 0 := by
  rw [QuantumInformation.matrixElem_mul]
  simp only [QuantumInformation.matrixElem_embedSiteOp, inner_single_localOpOfMatrix]
  by_cases hout : ∀ k : Fin L, k ≠ i → k ≠ j → s k = s' k
  · rw [ite_eq_left hout]; let z₀ : SpinConfig L := Function.update s i (s' i)
    rw [Finset.sum_eq_single z₀]
    · rw [ite_eq_left fun k hk ↦ by simp [z₀, hk], ite_eq_left fun k hk ↦ by
        by_cases hki : k = i
        · subst hki; simp [z₀]
        · simp [z₀, hki, hout k hki hk]]
      simp [z₀, hij.symm]
    · intro z _ hz; by_cases hi_out : ∀ k ≠ i, s k = z k
      · rw [ite_eq_left hi_out, ite_eq_right fun hj_out ↦ hz (funext fun k ↦ by
          by_cases hki : k = i
          · subst hki; have hzi := hj_out k hij; simp [z₀, hzi]
          · simp [z₀, hki, hi_out k hki]), mul_zero]
      · rw [ite_eq_right hi_out, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hout]; refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hi_out : ∀ k ≠ i, s k = z k
    · have hj_not : ¬ ∀ k ≠ j, z k = s' k := fun hj_out ↦
        hout fun k hki hkj ↦ (hi_out k hki).trans (hj_out k hkj)
      rw [ite_eq_right hj_not, mul_zero]
    · rw [ite_eq_right hi_out, zero_mul]

private lemma matrixElem_heisenbergBondOp {L i : ℕ} (hi : i + 1 < L) (s s' : SpinConfig L) :
    ⟪QuantumInformation.chainKet s, heisenbergBondOp L i hi (QuantumInformation.chainKet s')⟫_ℂ =
    if ∀ k : Fin L, k.1 ≠ i → k.1 ≠ i + 1 → s k = s' k then
      ((QuantumInformation.pauliXMat (s ⟨i, by omega⟩) (s' ⟨i, by omega⟩) : ℂ) *
          (QuantumInformation.pauliXMat (s ⟨i + 1, hi⟩) (s' ⟨i + 1, hi⟩) : ℂ) +
        QuantumInformation.pauliYMat (s ⟨i, by omega⟩) (s' ⟨i, by omega⟩) *
          QuantumInformation.pauliYMat (s ⟨i + 1, hi⟩) (s' ⟨i + 1, hi⟩) +
        (QuantumInformation.pauliZMat (s ⟨i, by omega⟩) (s' ⟨i, by omega⟩) : ℂ) *
          (QuantumInformation.pauliZMat (s ⟨i + 1, hi⟩) (s' ⟨i + 1, hi⟩) : ℂ)) else 0 := by
  have hne : (⟨i, by omega⟩ : Fin L) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hcond : (∀ k : Fin L, k ≠ ⟨i, by omega⟩ → k ≠ ⟨i + 1, hi⟩ → s k = s' k) ↔
      (∀ k : Fin L, k.1 ≠ i → k.1 ≠ i + 1 → s k = s' k) :=
    ⟨fun h k hk0 hk1 ↦ h k (fun hk ↦ hk0 (congrArg Fin.val hk))
      (fun hk ↦ hk1 (congrArg Fin.val hk)),
     fun h k hk0 hk1 ↦ h k (fun hk ↦ hk0 (Fin.ext hk)) (fun hk ↦ hk1 (Fin.ext hk))⟩
  have hX (j : Fin L) : heisenbergSiteX j = QuantumInformation.embedSiteOp j
      (localOpOfMatrix (QuantumInformation.pauliXMat.map Complex.ofReal)) := rfl
  have hY (j : Fin L) : heisenbergSiteY j =
      QuantumInformation.embedSiteOp j (localOpOfMatrix QuantumInformation.pauliYMat) := rfl
  have hZ (j : Fin L) : heisenbergSiteZ j = QuantumInformation.embedSiteOp j
      (localOpOfMatrix (QuantumInformation.pauliZMat.map Complex.ofReal)) := rfl
  simp only [heisenbergBondOp, add_apply, inner_add_right, hX, hY, hZ]
  rw [matrixElem_twoSite hne (QuantumInformation.pauliXMat.map Complex.ofReal)
      (QuantumInformation.pauliXMat.map Complex.ofReal),
    matrixElem_twoSite hne QuantumInformation.pauliYMat QuantumInformation.pauliYMat,
    matrixElem_twoSite hne (QuantumInformation.pauliZMat.map Complex.ofReal)
      (QuantumInformation.pauliZMat.map Complex.ofReal)]
  simp only [hcond]; split_ifs <;> simp

/-- Every computational-basis matrix element of `heisenbergChainOp L` is purely real (`im = 0`). -/
theorem matrixElem_heisenbergChainOp_im_eq_zero {L : ℕ} (s s' : SpinConfig L) :
    (⟪QuantumInformation.chainKet s, heisenbergChainOp L (QuantumInformation.chainKet s')⟫_ℂ).im =
      0 := by
  rw [heisenbergChainOp, sum_apply, inner_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; split_ifs with hi
  · rw [matrixElem_heisenbergBondOp hi]; split_ifs
    · generalize s ⟨i.1, by omega⟩ = a, s' ⟨i.1, by omega⟩ = b,
        s ⟨i.1 + 1, hi⟩ = c, s' ⟨i.1 + 1, hi⟩ = d
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
    · simp
  · simp

/-- Real energy expectation value of `heisenbergChainOp L` on `pureSpinChainState W` as a real
quadratic form. -/
theorem expectationValue_heisenbergChainOp_pureSpinChainState {L : ℕ} (W : SpinConfig L → ℝ) :
    (⟪pureSpinChainState W, heisenbergChainOp L (pureSpinChainState W)⟫_ℂ).re =
      ∑ s : SpinConfig L, ∑ s' : SpinConfig L,
        W s * (⟪QuantumInformation.chainKet s,
          heisenbergChainOp L (QuantumInformation.chainKet s')⟫_ℂ).re * W s' := by
  have hexp : pureSpinChainState W =
      ∑ s : SpinConfig L, (W s : ℂ) • QuantumInformation.chainKet s := by
    simpa [pureSpinChainState_apply] using
      (QuantumInformation.sum_ofLp_smul_chainKet (pureSpinChainState W)).symm
  conv_lhs => rw [hexp, sum_inner]
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_left, map_sum, inner_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [map_smul, inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
  have hmul : (W s : ℂ) * (W s' : ℂ) = ((W s * W s' : ℝ) : ℂ) := by push_cast; rfl
  rw [hmul, Complex.re_ofReal_mul]; ring

/-- Unnormalized two-qubit singlet amplitude $W_{\mathrm{singlet}}(0,1) = 1,
W_{\mathrm{singlet}}(1,0) = -1$. -/
@[nolint defsWithUnderscore]
def singletState2 (s : SpinConfig 2) : ℝ :=
  if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then -1 else 0

private lemma matrixElem_heisenbergChainOp_two (s s' : SpinConfig 2) :
    ⟪QuantumInformation.chainKet s, heisenbergChainOp 2 (QuantumInformation.chainKet s')⟫_ℂ =
      (QuantumInformation.pauliXMat (s 0) (s' 0) : ℂ) *
        (QuantumInformation.pauliXMat (s 1) (s' 1) : ℂ) +
      QuantumInformation.pauliYMat (s 0) (s' 0) *
        QuantumInformation.pauliYMat (s 1) (s' 1) +
      (QuantumInformation.pauliZMat (s 0) (s' 0) : ℂ) *
        (QuantumInformation.pauliZMat (s 1) (s' 1) : ℂ) := by
  have hsum : heisenbergChainOp 2 = heisenbergBondOp 2 0 (by omega) + 0 := by
    rw [heisenbergChainOp, Fin.sum_univ_two]; simp
  rw [hsum, add_zero, matrixElem_heisenbergBondOp,
    ite_eq_left fun k hk0 hk1 ↦ by fin_cases k <;> simp at hk0 hk1]; rfl

/-- For $L = 2$, the real singlet `singletState2` is an exact ground eigenstate of
`heisenbergChainOp 2` with eigenvalue $-3$, saturating
$-3 \|\psi\|^2 \le \mathrm{Re}\,\langle\psi, H_2 \psi\rangle$. -/
theorem heisenbergChainOp_fin_two_singlet :
    heisenbergChainOp 2 (pureSpinChainState singletState2) =
      (-3 : ℂ) • pureSpinChainState singletState2 ∧
    ∀ ψ : QuantumInformation.SpinChainSpace 2 2,
      -3 * ‖ψ‖ ^ 2 ≤ (⟪ψ, heisenbergChainOp 2 ψ⟫_ℂ).re := by
  let e := (piFinTwoEquiv (fun _ ↦ Fin 2)).symm
  refine ⟨?_, ?_⟩
  · have hexp : pureSpinChainState singletState2 =
        ∑ s' : SpinConfig 2, (singletState2 s' : ℂ) • QuantumInformation.chainKet s' := by
      simpa [pureSpinChainState_apply] using
        (QuantumInformation.sum_ofLp_smul_chainKet (pureSpinChainState singletState2)).symm
    ext s
    rw [← QuantumInformation.inner_chainKet_left s]
    conv_lhs => rw [hexp, map_sum, inner_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [e, piFinTwoEquiv_symm_apply, map_smul, inner_smul_right,
      matrixElem_heisenbergChainOp_two, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      pureSpinChainState_apply, singletState2, Fin.sum_univ_two]
    have hs : s = Fin.cons (s 0) (Fin.cons (s 1) finZeroElim) := by ext i; fin_cases i <;> rfl
    rw [hs]; generalize s 0 = a, s 1 = b; fin_cases a <;> fin_cases b <;> simp <;> ring
  · intro ψ
    have hexp : (⟪ψ, heisenbergChainOp 2 ψ⟫_ℂ).re =
        (∑ s : SpinConfig 2, ∑ s' : SpinConfig 2, starRingEnd ℂ (ψ.ofLp s) * ψ.ofLp s' *
          ⟪QuantumInformation.chainKet s,
            heisenbergChainOp 2 (QuantumInformation.chainKet s')⟫_ℂ).re := by
      congr 1; conv_lhs => rw [← QuantumInformation.sum_ofLp_smul_chainKet ψ, sum_inner]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_; rw [map_smul, inner_smul_right]; ring
    rw [hexp, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e]
    simp only [e, piFinTwoEquiv_symm_apply, Fintype.sum_prod_type,
      matrixElem_heisenbergChainOp_two, ← Complex.normSq_eq_norm_sq, Fin.cons_zero, Fin.cons_one]
    let c00 : ℂ := ψ.ofLp (Fin.cons 0 (Fin.cons 0 finZeroElim))
    let c01 : ℂ := ψ.ofLp (Fin.cons 0 (Fin.cons 1 finZeroElim))
    let c10 : ℂ := ψ.ofLp (Fin.cons 1 (Fin.cons 0 finZeroElim))
    let c11 : ℂ := ψ.ofLp (Fin.cons 1 (Fin.cons 1 finZeroElim))
    have hdiff : (∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s'0 : Fin 2, ∑ s'1 : Fin 2,
        starRingEnd ℂ (ψ.ofLp (Fin.cons s0 (Fin.cons s1 finZeroElim))) *
          ψ.ofLp (Fin.cons s'0 (Fin.cons s'1 finZeroElim)) *
          ((QuantumInformation.pauliXMat s0 s'0 : ℂ) *
            (QuantumInformation.pauliXMat s1 s'1 : ℂ) +
            QuantumInformation.pauliYMat s0 s'0 * QuantumInformation.pauliYMat s1 s'1 +
            (QuantumInformation.pauliZMat s0 s'0 : ℂ) *
              (QuantumInformation.pauliZMat s1 s'1 : ℂ))).re -
        (-3 * ∑ s0 : Fin 2, ∑ s1 : Fin 2,
          Complex.normSq (ψ.ofLp (Fin.cons s0 (Fin.cons s1 finZeroElim)))) =
        4 * Complex.normSq c00 + 2 * Complex.normSq (c01 + c10) + 4 * Complex.normSq c11 := by
      dsimp only [c00, c01, c10, c11]
      simp only [Fin.sum_univ_two, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      norm_num; ring
    rw [← sub_nonneg, hdiff]
    linarith [Complex.normSq_nonneg c00, Complex.normSq_nonneg (c01 + c10),
      Complex.normSq_nonneg c11]

private lemma embedLocal_sq_eq_one {L : ℕ} (i : Fin L) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M * M = 1) :
    QuantumInformation.embedSiteOp i (localOpOfMatrix M) ^ 2 = 1 := by
  rw [sq, ← QuantumInformation.embedSiteOp_mul, localOpOfMatrix_mul, hM,
    localOpOfMatrix_one, QuantumInformation.embedSiteOp_one]

/-- The literal on-site sum $\sum_{i=0}^{L-1} ((\sigma_i^x)^2 + (\sigma_i^y)^2 + (\sigma_i^z)^2)$
in `NG.tex` Eq. (15) equals $(3 L) \cdot I$, confirming the missing $i + 1$ subscript on the
second factor. -/
theorem literalOnSiteHeisenberg_eq_smul_one (L : ℕ) :
    (∑ i : Fin L, (heisenbergSiteX i ^ 2 + heisenbergSiteY i ^ 2 + heisenbergSiteZ i ^ 2)) =
      (3 * (L : ℂ)) • (1 : QuantumInformation.SpinChainOp L 2) := by
  have hx : ∀ i : Fin L, heisenbergSiteX i ^ 2 = 1 := fun i ↦ embedLocal_sq_eq_one i (by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hy : ∀ i : Fin L, heisenbergSiteY i ^ 2 = 1 := fun i ↦ embedLocal_sq_eq_one i (by
    rw [← sq, QuantumInformation.pauliYMat_sq])
  have hz : ∀ i : Fin L, heisenbergSiteZ i ^ 2 = 1 := fun i ↦ embedLocal_sq_eq_one i (by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  simp_rw [hx, hy, hz]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hthree : (1 : QuantumInformation.SpinChainOp L 2) + 1 + 1 = (3 : ℂ) • 1 := by
    rw [← one_smul ℂ (1 : QuantumInformation.SpinChainOp L 2), ← add_smul, ← add_smul]; norm_num
  rw [hthree, ← Nat.cast_smul_eq_nsmul ℂ L, smul_smul, mul_comm (L : ℂ) (3 : ℂ)]

private lemma heisenbergChainOp_pureSpinChainState_apply {L : ℕ} (W : SpinConfig L → ℝ)
    (s : SpinConfig L) :
    (heisenbergChainOp L (pureSpinChainState W)).ofLp s =
      ∑ s' : SpinConfig L, (W s' : ℂ) *
        ⟪QuantumInformation.chainKet s,
          heisenbergChainOp L (QuantumInformation.chainKet s')⟫_ℂ := by
  have hexp : pureSpinChainState W =
      ∑ s' : SpinConfig L, (W s' : ℂ) • QuantumInformation.chainKet s' := by
    simpa [pureSpinChainState_apply] using
      (QuantumInformation.sum_ofLp_smul_chainKet (pureSpinChainState W)).symm
  rw [← QuantumInformation.inner_chainKet_left s]
  conv_lhs => rw [hexp, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [map_smul, inner_smul_right]

/-- Action of `heisenbergChainOp L` preserves computational-basis reality: for any real amplitude
`W : SpinConfig L → ℝ`, every coordinate of `heisenbergChainOp L (pureSpinChainState W)` has zero
imaginary part. -/
theorem heisenbergChainOp_pureSpinChainState_im_eq_zero {L : ℕ} (W : SpinConfig L → ℝ)
    (s : SpinConfig L) :
    ((heisenbergChainOp L (pureSpinChainState W)).ofLp s).im = 0 := by
  rw [heisenbergChainOp_pureSpinChainState_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun s' _ ↦ ?_
  rw [Complex.im_ofReal_mul, matrixElem_heisenbergChainOp_im_eq_zero, mul_zero]

private lemma inner_pureSpinChainState_heisenberg_im_eq_zero {L : ℕ} (U V : SpinConfig L → ℝ) :
    (⟪pureSpinChainState U, heisenbergChainOp L (pureSpinChainState V)⟫_ℂ).im = 0 := by
  rw [PiLp.inner_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  simp only [RCLike.inner_apply, pureSpinChainState_apply, Complex.conj_ofReal]
  rw [mul_comm _ (U s : ℂ), Complex.im_ofReal_mul,
    heisenbergChainOp_pureSpinChainState_im_eq_zero, mul_zero]

/-- Real-imaginary decomposition of any spin-chain state `ψ`, its squared norm, and its real
Heisenberg energy expectation value (`NG.tex` line 289), with cross terms cancelling by Hermiticity
(`isSelfAdjoint_heisenbergChainOp`) and computational-basis reality
(`matrixElem_heisenbergChainOp_im_eq_zero`). -/
theorem heisenbergChainOp_real_imag_decomp {L : ℕ}
    (ψ : QuantumInformation.SpinChainSpace L 2) :
    let W_re : SpinConfig L → ℝ := fun s ↦ (ψ.ofLp s).re
    let W_im : SpinConfig L → ℝ := fun s ↦ (ψ.ofLp s).im
    ψ = pureSpinChainState W_re + Complex.I • pureSpinChainState W_im ∧
    ‖ψ‖ ^ 2 = stateNormSq W_re + stateNormSq W_im ∧
    (⟪ψ, heisenbergChainOp L ψ⟫_ℂ).re =
      (⟪pureSpinChainState W_re, heisenbergChainOp L (pureSpinChainState W_re)⟫_ℂ).re +
      (⟪pureSpinChainState W_im, heisenbergChainOp L (pureSpinChainState W_im)⟫_ℂ).re := by
  intro W_re W_im
  have hdecomp : ψ = pureSpinChainState W_re + Complex.I • pureSpinChainState W_im := by
    ext s; apply Complex.ext <;> simp [pureSpinChainState_apply, W_re, W_im]
  refine ⟨hdecomp, ?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, stateNormSq_def, stateNormSq_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  · set u : QuantumInformation.SpinChainSpace L 2 := pureSpinChainState W_re
    set v : QuantumInformation.SpinChainSpace L 2 := pureSpinChainState W_im
    set H := heisenbergChainOp L
    have hadj : H.adjoint = H := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact isSelfAdjoint_heisenbergChainOp
    have hcross : ⟪v, H u⟫_ℂ = ⟪u, H v⟫_ℂ := by
      calc ⟪v, H u⟫_ℂ = ⟪H.adjoint v, u⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left H u v).symm
        _ = ⟪H v, u⟫_ℂ := by rw [hadj]
        _ = starRingEnd ℂ ⟪u, H v⟫_ℂ := (inner_conj_symm (H v) u).symm
        _ = ⟪u, H v⟫_ℂ :=
            Complex.conj_eq_iff_im.mpr (inner_pureSpinChainState_heisenberg_im_eq_zero W_re W_im)
    have hinner : ⟪ψ, H ψ⟫_ℂ = ⟪u, H u⟫_ℂ + ⟪v, H v⟫_ℂ := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_left, inner_smul_left, inner_smul_right, Complex.conj_I, hcross]
      ring_nf; simp [Complex.I_sq]
    rw [hinner, Complex.add_re]

/-- Any real-eigenvalue eigenvector of `heisenbergChainOp L` yields a nonzero real eigenvector
`pureSpinChainState W` with the same eigenvalue (`NG.tex` line 289). -/
theorem exists_real_eigenvector_of_heisenbergChainOp {L : ℕ}
    {ψ : QuantumInformation.SpinChainSpace L 2} {lam : ℝ}
    (heig : heisenbergChainOp L ψ = (lam : ℂ) • ψ) (hψ : ψ ≠ 0) :
    ∃ W : SpinConfig L → ℝ, W ≠ 0 ∧
      heisenbergChainOp L (pureSpinChainState W) = (lam : ℂ) • pureSpinChainState W := by
  let W_re : SpinConfig L → ℝ := fun s ↦ (ψ.ofLp s).re
  let W_im : SpinConfig L → ℝ := fun s ↦ (ψ.ofLp s).im
  obtain ⟨hdecomp, -, -⟩ := heisenbergChainOp_real_imag_decomp ψ
  have hact : heisenbergChainOp L (pureSpinChainState W_re) +
      Complex.I • heisenbergChainOp L (pureSpinChainState W_im) =
      (lam : ℂ) • pureSpinChainState W_re +
        Complex.I • ((lam : ℂ) • pureSpinChainState W_im) := by
    calc heisenbergChainOp L (pureSpinChainState W_re) +
          Complex.I • heisenbergChainOp L (pureSpinChainState W_im)
        = heisenbergChainOp L (pureSpinChainState W_re +
            Complex.I • pureSpinChainState W_im) := by rw [map_add, map_smul]
      _ = heisenbergChainOp L ψ := by rw [← hdecomp]
      _ = (lam : ℂ) • (pureSpinChainState W_re + Complex.I • pureSpinChainState W_im) := by
            rw [heig, hdecomp]
      _ = (lam : ℂ) • pureSpinChainState W_re +
            Complex.I • ((lam : ℂ) • pureSpinChainState W_im) := by
            rw [smul_add, smul_smul, smul_smul, mul_comm (lam : ℂ) Complex.I]
  have heig_re : heisenbergChainOp L (pureSpinChainState W_re) =
      (lam : ℂ) • pureSpinChainState W_re := by
    ext s
    have hs := congrArg (fun φ : QuantumInformation.SpinChainSpace L 2 ↦ (φ.ofLp s).re) hact
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
      heisenbergChainOp_pureSpinChainState_im_eq_zero, pureSpinChainState_apply,
      Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, add_zero] at hs
    apply Complex.ext
    · simpa [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pureSpinChainState_apply] using hs
    · simp [heisenbergChainOp_pureSpinChainState_im_eq_zero, pureSpinChainState_apply]
  have heig_im : heisenbergChainOp L (pureSpinChainState W_im) =
      (lam : ℂ) • pureSpinChainState W_im := by
    ext s
    have hs := congrArg (fun φ : QuantumInformation.SpinChainSpace L 2 ↦ (φ.ofLp s).im) hact
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, add_zero,
      zero_add, heisenbergChainOp_pureSpinChainState_im_eq_zero, pureSpinChainState_apply,
      Complex.ofReal_im, mul_zero] at hs
    apply Complex.ext
    · simpa [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pureSpinChainState_apply] using hs
    · simp [heisenbergChainOp_pureSpinChainState_im_eq_zero, pureSpinChainState_apply]
  by_cases hre : W_re = 0
  · refine ⟨W_im, ?_, heig_im⟩
    intro him
    apply hψ
    rw [hdecomp]
    have hu : pureSpinChainState W_re = 0 := by ext s; simp [pureSpinChainState_apply, hre]
    have hv : pureSpinChainState W_im = 0 := by ext s; simp [pureSpinChainState_apply, him]
    rw [hu, hv, smul_zero, add_zero]
  · exact ⟨W_re, hre, heig_re⟩

/-- Variational real-Hilbert-space reduction for `heisenbergChainOp L` (`NG.tex` line 289): every
nonzero complex state `ψ` has Rayleigh quotient bounded below by that of a nonzero real state
`pureSpinChainState W`. -/
theorem exists_real_rayleigh_le_heisenbergChainOp {L : ℕ}
    {ψ : QuantumInformation.SpinChainSpace L 2} (hψ : ψ ≠ 0) :
    ∃ W : SpinConfig L → ℝ, W ≠ 0 ∧
      (⟪pureSpinChainState W, heisenbergChainOp L (pureSpinChainState W)⟫_ℂ).re / stateNormSq W ≤
        (⟪ψ, heisenbergChainOp L ψ⟫_ℂ).re / ‖ψ‖ ^ 2 := by
  let W_re : SpinConfig L → ℝ := fun s ↦ (ψ.ofLp s).re
  let W_im : SpinConfig L → ℝ := fun s ↦ (ψ.ofLp s).im
  obtain ⟨-, hnorm, hexp⟩ := heisenbergChainOp_real_imag_decomp ψ
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  by_cases hre : W_re = 0
  · have ha : stateNormSq W_re = 0 := (stateNormSq_eq_zero_iff W_re).mpr hre
    have hu : pureSpinChainState W_re = 0 := by ext s; simp [pureSpinChainState_apply, hre]
    have him : W_im ≠ 0 := by
      intro h0
      have hb : stateNormSq W_im = 0 := (stateNormSq_eq_zero_iff W_im).mpr h0
      linarith [hnorm]
    refine ⟨W_im, him, ?_⟩
    rw [hexp, hnorm, hu, inner_zero_left, Complex.zero_re, zero_add, ha, zero_add]
  · have ha : 0 < stateNormSq W_re := (stateNormSq_pos_iff W_re).mpr hre
    by_cases him : W_im = 0
    · have hb : stateNormSq W_im = 0 := (stateNormSq_eq_zero_iff W_im).mpr him
      have hv : pureSpinChainState W_im = 0 := by ext s; simp [pureSpinChainState_apply, him]
      refine ⟨W_re, hre, ?_⟩
      rw [hexp, hnorm, hv, map_zero, inner_zero_right, Complex.zero_re, add_zero, hb, add_zero]
    · have hb : 0 < stateNormSq W_im := (stateNormSq_pos_iff W_im).mpr him
      set a := stateNormSq W_re
      set b := stateNormSq W_im
      set e₁ := (⟪pureSpinChainState W_re, heisenbergChainOp L (pureSpinChainState W_re)⟫_ℂ).re
      set e₂ := (⟪pureSpinChainState W_im, heisenbergChainOp L (pureSpinChainState W_im)⟫_ℂ).re
      by_cases hcmp : e₁ / a ≤ e₂ / b
      · refine ⟨W_re, hre, ?_⟩
        rw [hexp, hnorm, div_le_div_iff₀ ha (add_pos ha hb)]
        have hcross : e₁ * b ≤ e₂ * a := (div_le_div_iff₀ ha hb).mp hcmp
        linarith
      · refine ⟨W_im, him, ?_⟩
        rw [hexp, hnorm, div_le_div_iff₀ hb (add_pos ha hb)]
        have hcross : e₂ * a ≤ e₁ * b := (div_le_div_iff₀ hb ha).mp (le_of_not_ge hcmp)
        linarith

end HeisenbergChain

end Papers.arxiv_2210_02764

end

end
