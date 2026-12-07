module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Follow the Math!: The
   mathematics of quantum mechanics as the mathematics of set partitions linearized to (Hilbert)
   vector spaces", arXiv:2208.00384 (v1), https://arxiv.org/abs/2208.00384v1, DOI:
   https://doi.org/10.1007/s10701-022-00608-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2208_00384.Linearization
public import Papers.arxiv_2208_00384.LogicalEntropy
public import Papers.arxiv_2208_00384.Partitions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Measurement with Quantum Logical Entropy

Formalization of Section 7.5 ("Measurement with quantum logical entropy", Tables 9–10,
Proposition 2, the Quantum Measuring Measurement Theorem, and the worked spin-1/2 example) of
`arXiv:2208.00384v1`.

## Main declarations

- `Papers.arxiv_2208_00384.quditSet`, `Papers.arxiv_2208_00384.quditSubspace`,
  `Papers.arxiv_2208_00384.quditSubspace_sup`, `Papers.arxiv_2208_00384.quditSubspace_inf`:
  qudits `u_i ⊗ u_k` of a diagonalizable observable, the generated qudit subspace
  `[\mathrm{qudit}(F)] \subseteq V \otimes V`, and Table 9 lattice identities.
- `Papers.arxiv_2208_00384.quantumLogicalEntropy`,
  `Papers.arxiv_2208_00384.quantumLogicalEntropy_eq_zero_of_idempotent_trace_one`,
  `Papers.arxiv_2208_00384.pureStateMatrix`,
  `Papers.arxiv_2208_00384.quantumLogicalEntropy_pureStateMatrix`:
  quantum logical entropy `h(\rho) = 1 - \mathrm{tr}(\rho^2)` of a density matrix and its
  vanishing on pure states.
- `Papers.arxiv_2208_00384.obsQuantumLogicalEntropy`,
  `Papers.arxiv_2208_00384.jointObsQuantumLogicalEntropy`,
  `Papers.arxiv_2208_00384.condObsQuantumLogicalEntropy`,
  `Papers.arxiv_2208_00384.mutualObsQuantumLogicalEntropy`,
  `Papers.arxiv_2208_00384.obsQuantumLogicalEntropy_eq_cond_add_mutual`,
  `Papers.arxiv_2208_00384.jointObsQuantumLogicalEntropy_eq_add_sub_mutual`,
  `Papers.arxiv_2208_00384.quantumBornProb`:
  observable quantum logical entropy `h(F : \psi) = \mathrm{tr}(P_{[\mathrm{qudit}(F)]}
  (\rho \otimes \rho))`, compound quantum logical entropies, and the quantum Born rule (Table 10).
- `Papers.arxiv_2208_00384.trace_sq_eq_sum_norm_sq_of_isHermitian`:
  Proposition 2 (`\mathrm{tr}(\rho^2) = \sum_{i, j} \Vert \rho_{ij} \Vert^2` for Hermitian
  density matrices).
- `Papers.arxiv_2208_00384.quantumLuders`,
  `Papers.arxiv_2208_00384.quantumLogicalEntropy_quantumLuders_sub`,
  `Papers.arxiv_2208_00384.obsQuantumLogicalEntropy_eq_quantumLogicalEntropy_quantumLuders`:
  the quantum Lüders mixture operation and the Measuring Measurement Theorem equating the
  post-measurement increase in quantum logical entropy to the sum of squared moduli of zeroed
  off-diagonal coherences.
- `Papers.arxiv_2208_00384.spinHalfVec`, `Papers.arxiv_2208_00384.spinHalfDensity`,
  `Papers.arxiv_2208_00384.spinZAttr`,
  `Papers.arxiv_2208_00384.obsQuantumLogicalEntropy_spinHalf`,
  `Papers.arxiv_2208_00384.quantumLuders_spinHalf`,
  `Papers.arxiv_2208_00384.quantumLogicalEntropy_quantumLuders_spinHalf`:
  worked spin-1/2 example verifying `h(F : \psi) = h(\hat{\rho}(\psi)) = 2 p_\uparrow p_\downarrow`.

## Source correspondence

- `FollowTheMathPaper2.tex` (`arXiv:2208.00384v1`):
  - Section 7.5 (`\subsection{Measurement with quantum logical entropy}`, lines 1778–2325),
    Tables 9–10, Proposition 2 (line 1990), Measuring Measurement Theorem (line 2024), and the
    worked spin-1/2 example (lines 2058–2291).

## Formalization Notes

None.
-/

public section

open Finset
open scoped Kronecker Matrix TensorProduct

namespace Papers.arxiv_2208_00384

/-! ### 1. Qudits and Qudit Subspaces without Probabilities (Table 9) -/

section QuditSubspaces

/-- The set of qudit index pairs `(u_i, u_k) ∈ U × U` of a diagonalizable observable with
eigenvalue function `f : U → Y`, consisting of all pairs with `f u_i ≠ f u_k` (Section 7.5 and
Table 9 of the source paper). -/
def quditSet {U Y : Type*} [Fintype U] [DecidableEq U] [DecidableEq Y] (f : U → Y) :
    Finset (U × U) :=
  ditSet (Finpartition.ker f)

/-- Definitional unfolding of `quditSet`. -/
theorem quditSet_def {U Y : Type*} [Fintype U] [DecidableEq U] [DecidableEq Y] (f : U → Y) :
    quditSet f = ditSet (Finpartition.ker f) := by
  unfold quditSet; rfl

/-- An ordered pair `(u₁, u₂)` belongs to `quditSet f` iff `f u₁ ≠ f u₂`. -/
@[simp, grind =]
theorem mem_quditSet_iff {U Y : Type*} [Fintype U] [DecidableEq U] [DecidableEq Y]
    (f : U → Y) {u₁ u₂ : U} :
    (u₁, u₂) ∈ quditSet f ↔ f u₁ ≠ f u₂ :=
  mem_ditSet_ker_iff f

/-- The qudit subspace `[\mathrm{qudit}(F)] \subseteq V \otimes_{\mathbb{C}} V` generated by all
qudit basis tensors `b u₁ ⊗ₜ b u₂` with `(u₁, u₂) ∈ quditSet f` (Table 9 of the source paper). -/
noncomputable def quditSubspace {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype U] [DecidableEq U] (b : Module.Basis U ℂ V) (f : U → ℝ) :
    Submodule ℂ (V ⊗[ℂ] V) :=
  setSubspace (b.tensorProduct b) (quditSet f)

/-- Definitional unfolding of `quditSubspace`. -/
theorem quditSubspace_def {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype U] [DecidableEq U] (b : Module.Basis U ℂ V) (f : U → ℝ) :
    quditSubspace b f = setSubspace (b.tensorProduct b) (quditSet f) := by
  unfold quditSubspace; rfl

/-- The union of two qudit sets generates the sum of their qudit subspaces (Table 9). -/
theorem quditSubspace_sup {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype U] [DecidableEq U] (b : Module.Basis U ℂ V) (f g : U → ℝ) :
    quditSubspace b f ⊔ quditSubspace b g =
      setSubspace (b.tensorProduct b) (quditSet f ∪ quditSet g) :=
  (setSubspace_union (b.tensorProduct b) (quditSet f) (quditSet g)).symm

/-- The intersection of two qudit sets generates the intersection of their qudit subspaces
(Table 9). -/
theorem quditSubspace_inf {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype U] [DecidableEq U] (b : Module.Basis U ℂ V) (f g : U → ℝ) :
    quditSubspace b f ⊓ quditSubspace b g =
      setSubspace (b.tensorProduct b) (quditSet f ∩ quditSet g) := by
  classical
  let bt := b.tensorProduct b
  refine le_antisymm (fun v hv ↦ ?_)
    (le_inf (setSubspace_mono bt Finset.inter_subset_left)
      (setSubspace_mono bt Finset.inter_subset_right))
  rw [Submodule.mem_inf, quditSubspace_def, quditSubspace_def] at hv
  have hsupp : ∀ (S : Finset (U × U)) (w : V ⊗[ℂ] V), w ∈ setSubspace bt S →
      ∀ q : U × U, bt.repr w q ≠ 0 → q ∈ S := by
    intro S w hw q hq
    by_contra hqS
    have hcoeff : bt.repr w q = 0 := by
      have himg :
          bt '' (S : Set (U × U)) = ((S.image bt : Finset (V ⊗[ℂ] V)) : Set (V ⊗[ℂ] V)) := by
        ext x
        simp
      rw [setSubspace_def, himg, Submodule.mem_span_finset] at hw
      obtain ⟨c, hc⟩ := hw
      rw [← hc.2, map_sum, Finset.sum_image (fun x _ y _ hxy ↦ bt.injective hxy)]
      refine Finset.sum_induction _ (fun g : (U × U) →₀ ℂ ↦ g q = 0)
        (fun a b ha hb ↦ by simp [ha, hb]) rfl fun x hx ↦ ?_
      have hxq : x ≠ q := fun h ↦ hqS (h ▸ hx)
      simp [hxq]
    exact hq hcoeff
  have hv_sum : v = ∑ q ∈ (bt.repr v).support, bt.repr v q • bt q := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (bt.linearCombination_repr v).symm
  rw [hv_sum]
  refine Submodule.sum_mem _ fun q hq ↦ Submodule.smul_mem _ _ ?_
  have hq_ne : bt.repr v q ≠ 0 := Finsupp.mem_support_iff.1 hq
  have hq_inter : q ∈ quditSet f ∩ quditSet g :=
    Finset.mem_inter.2 ⟨hsupp (quditSet f) v hv.1 q hq_ne, hsupp (quditSet g) v hv.2 q hq_ne⟩
  exact (basis_mem_setSubspace_iff bt (quditSet f ∩ quditSet g) q).2 hq_inter

end QuditSubspaces

/-! ### 2. Quantum Logical Entropy of Density Matrices and Pure States (Section 7.5) -/

section DensityMatrixEntropy

/-- The quantum logical entropy `h(\rho) = 1 - \mathrm{tr}(\rho^2)` of a complex density
matrix `\rho : Matrix U U ℂ` (Section 7.5 of the source paper). -/
def quantumLogicalEntropy {U : Type*} [Fintype U] [DecidableEq U] (ρ : Matrix U U ℂ) : ℝ :=
  1 - (Matrix.trace (ρ ^ 2)).re

/-- Definitional unfolding of `quantumLogicalEntropy`. -/
theorem quantumLogicalEntropy_def {U : Type*} [Fintype U] [DecidableEq U] (ρ : Matrix U U ℂ) :
    quantumLogicalEntropy ρ = 1 - (Matrix.trace (ρ ^ 2)).re := by
  unfold quantumLogicalEntropy; rfl

/-- Every pure-state density matrix (`\rho^2 = \rho` and `\mathrm{tr}(\rho) = 1`) has zero
quantum logical entropy (Section 7.5 and Table 10 of the source paper). -/
theorem quantumLogicalEntropy_eq_zero_of_idempotent_trace_one {U : Type*} [Fintype U]
    [DecidableEq U] {ρ : Matrix U U ℂ} (hidem : ρ ^ 2 = ρ) (htr : Matrix.trace ρ = 1) :
    quantumLogicalEntropy ρ = 0 := by
  rw [quantumLogicalEntropy_def, hidem, htr, Complex.one_re, sub_self]

/-- The rank-one density matrix `\rho(\psi) = |\psi\rangle\langle\psi|` of a state vector
`\psi : U → ℂ` with entries `\psi_i \psi_j^*`. -/
def pureStateMatrix {U : Type*} (ψ : U → ℂ) : Matrix U U ℂ :=
  Matrix.of fun i j ↦ ψ i * star (ψ j)

/-- Definitional unfolding of `pureStateMatrix`. -/
theorem pureStateMatrix_def {U : Type*} (ψ : U → ℂ) :
    pureStateMatrix ψ = Matrix.of fun i j ↦ ψ i * star (ψ j) := by
  unfold pureStateMatrix; rfl

/-- Entry evaluation of `pureStateMatrix ψ`. -/
@[simp]
theorem pureStateMatrix_apply {U : Type*} (ψ : U → ℂ) (i j : U) :
    pureStateMatrix ψ i j = ψ i * star (ψ j) := by
  unfold pureStateMatrix; rfl

/-- `pureStateMatrix ψ` is Hermitian for every vector `ψ : U → ℂ`. -/
theorem pureStateMatrix_isHermitian {U : Type*} (ψ : U → ℂ) :
    (pureStateMatrix ψ).IsHermitian := by
  ext i j
  simp [mul_comm]

private theorem complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- For a normalized state vector (`∑ u, ‖ψ u‖ ^ 2 = 1`), `pureStateMatrix ψ` has trace `1`. -/
theorem trace_pureStateMatrix {U : Type*} [Fintype U] {ψ : U → ℂ}
    (hnorm : ∑ u : U, ‖ψ u‖ ^ 2 = 1) :
    Matrix.trace (pureStateMatrix ψ) = 1 := by
  simp only [Matrix.trace, Matrix.diag, pureStateMatrix_apply, complex_mul_star_self,
    ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]

/-- For a normalized state vector (`∑ u, ‖ψ u‖ ^ 2 = 1`), `pureStateMatrix ψ` is idempotent
(`\rho(\psi)^2 = \rho(\psi)`). -/
theorem pureStateMatrix_sq {U : Type*} [Fintype U] [DecidableEq U] {ψ : U → ℂ}
    (hnorm : ∑ u : U, ‖ψ u‖ ^ 2 = 1) :
    pureStateMatrix ψ ^ 2 = pureStateMatrix ψ := by
  ext i j
  rw [sq, Matrix.mul_apply]
  have hterm : ∀ k : U, pureStateMatrix ψ i k * pureStateMatrix ψ k j =
      (ψ i * star (ψ j)) * ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    calc
      pureStateMatrix ψ i k * pureStateMatrix ψ k j =
          ψ i * (star (ψ k) * ψ k) * star (ψ j) := by simp only [pureStateMatrix_apply]; ring
      _ = (ψ i * star (ψ j)) * ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm (star (ψ k)) (ψ k), complex_mul_star_self]; ring
  simp_rw [hterm]
  simp only [← Finset.mul_sum, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one, mul_one,
    pureStateMatrix_apply]

/-- The pure-state density matrix `pureStateMatrix ψ` of any normalized vector `ψ` has zero
quantum logical entropy (Section 7.5 of the source paper). -/
theorem quantumLogicalEntropy_pureStateMatrix {U : Type*} [Fintype U] [DecidableEq U]
    {ψ : U → ℂ} (hnorm : ∑ u : U, ‖ψ u‖ ^ 2 = 1) :
    quantumLogicalEntropy (pureStateMatrix ψ) = 0 :=
  quantumLogicalEntropy_eq_zero_of_idempotent_trace_one (pureStateMatrix_sq hnorm)
    (trace_pureStateMatrix hnorm)

end DensityMatrixEntropy

/-! ### 3. Observable Quantum Logical Entropy, Compound Entropies & Born Rule (Table 10) -/

section ObservableQuantumEntropy

/-- Complex diagonal projection matrix `P_S` onto a subset `S : Finset α`. -/
def projMatrixC {α : Type*} [DecidableEq α] (S : Finset α) : Matrix α α ℂ :=
  Matrix.diagonal fun a ↦ if a ∈ S then 1 else 0

/-- Definitional unfolding of `projMatrixC`. -/
theorem projMatrixC_def {α : Type*} [DecidableEq α] (S : Finset α) :
    projMatrixC S = Matrix.diagonal fun a ↦ if a ∈ S then 1 else 0 := by
  unfold projMatrixC; rfl

/-- Entry evaluation of `projMatrixC S`. -/
@[simp]
theorem projMatrixC_apply {α : Type*} [DecidableEq α] (S : Finset α) (i k : α) :
    projMatrixC S i k = if i = k ∧ i ∈ S then 1 else 0 := by
  simp only [projMatrixC_def, Matrix.diagonal_apply]
  by_cases hik : i = k <;> by_cases hi : i ∈ S <;> simp [hik, hi]

/-- Pre- and post-multiplying a complex matrix `M` by `projMatrixC S` preserves entries `(i, k)`
with `i ∈ S ∧ k ∈ S` and zeroes all other entries. -/
theorem projMatrixC_mul_apply_mul_projMatrixC {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (M : Matrix α α ℂ) (i k : α) :
    (projMatrixC S * M * projMatrixC S) i k = if i ∈ S ∧ k ∈ S then M i k else 0 := by
  simp only [Matrix.mul_apply, projMatrixC_apply, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  · simp [hk]

/-- The trace of `projMatrixC S * M` is the sum of diagonal entries `M a a` for `a ∈ S`. -/
theorem trace_projMatrixC_mul {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (M : Matrix α α ℂ) :
    Matrix.trace (projMatrixC S * M) = ∑ a ∈ S, M a a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projMatrixC_apply, ite_and, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The quantum logical entropy `h(F : \psi) = \mathrm{tr}[P_{[\mathrm{qudit}(F)]}
(\rho \otimes \rho)]` of an observable with eigenvalue function `f : U → ℝ` in a state `\rho`
(Section 7.5 and Table 10 of the source paper). -/
noncomputable def obsQuantumLogicalEntropy {U : Type*} [Fintype U] [DecidableEq U]
    (f : U → ℝ) (ρ : Matrix U U ℂ) : ℝ :=
  (Matrix.trace (projMatrixC (quditSet f) * (ρ ⊗ₖ ρ))).re

/-- Definitional unfolding of `obsQuantumLogicalEntropy`. -/
theorem obsQuantumLogicalEntropy_def {U : Type*} [Fintype U] [DecidableEq U]
    (f : U → ℝ) (ρ : Matrix U U ℂ) :
    obsQuantumLogicalEntropy f ρ = (Matrix.trace (projMatrixC (quditSet f) * (ρ ⊗ₖ ρ))).re := by
  unfold obsQuantumLogicalEntropy; rfl

/-- Joint quantum logical entropy `h(F, G : \psi)` of two commuting observables with simultaneous
eigenvalue functions `f, g : U → ℝ` (Table 10 of the source paper). -/
noncomputable def jointObsQuantumLogicalEntropy {U : Type*} [Fintype U] [DecidableEq U]
    (f g : U → ℝ) (ρ : Matrix U U ℂ) : ℝ :=
  (Matrix.trace (projMatrixC (quditSet f ∪ quditSet g) * (ρ ⊗ₖ ρ))).re

/-- Conditional quantum logical entropy `h(F | G : \psi)` (Table 10 of the source paper). -/
noncomputable def condObsQuantumLogicalEntropy {U : Type*} [Fintype U] [DecidableEq U]
    (f g : U → ℝ) (ρ : Matrix U U ℂ) : ℝ :=
  (Matrix.trace (projMatrixC (quditSet f \ quditSet g) * (ρ ⊗ₖ ρ))).re

/-- Mutual quantum logical information `m(F, G : \psi)` (Table 10 of the source paper). -/
noncomputable def mutualObsQuantumLogicalEntropy {U : Type*} [Fintype U] [DecidableEq U]
    (f g : U → ℝ) (ρ : Matrix U U ℂ) : ℝ :=
  (Matrix.trace (projMatrixC (quditSet f ∩ quditSet g) * (ρ ⊗ₖ ρ))).re

/-- When diagonal entries of `\rho` are real (`(ρ u u).im = 0`, as holds for every Hermitian
density matrix), `obsQuantumLogicalEntropy f ρ` equals the classical logical entropy
`logicalEntropy (fun u ↦ (ρ u u).re) (Finpartition.ker f)` (Section 7.5 of the source paper). -/
theorem obsQuantumLogicalEntropy_eq_logicalEntropy {U : Type*} [Fintype U] [DecidableEq U]
    (f : U → ℝ) {ρ : Matrix U U ℂ} (him : ∀ u : U, (ρ u u).im = 0) :
    obsQuantumLogicalEntropy f ρ = logicalEntropy (fun u ↦ (ρ u u).re) (Finpartition.ker f) := by
  rw [obsQuantumLogicalEntropy_def, trace_projMatrixC_mul, logicalEntropy_def, prodProb_def,
    quditSet_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [Complex.mul_re, him q.1, him q.2]

/-- Chain-rule identity for quantum logical entropy:
`h(F : \psi) = h(F | G : \psi) + m(F, G : \psi)` (Table 10 of the source paper). -/
theorem obsQuantumLogicalEntropy_eq_cond_add_mutual {U : Type*} [Fintype U] [DecidableEq U]
    (f g : U → ℝ) (ρ : Matrix U U ℂ) :
    obsQuantumLogicalEntropy f ρ =
      condObsQuantumLogicalEntropy f g ρ + mutualObsQuantumLogicalEntropy f g ρ := by
  have hsum :
      (∑ a ∈ quditSet f \ quditSet g, (ρ ⊗ₖ ρ) a a) +
        ∑ a ∈ quditSet f ∩ quditSet g, (ρ ⊗ₖ ρ) a a =
      ∑ a ∈ quditSet f, (ρ ⊗ₖ ρ) a a := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [obsQuantumLogicalEntropy_def, condObsQuantumLogicalEntropy, mutualObsQuantumLogicalEntropy,
    trace_projMatrixC_mul, trace_projMatrixC_mul, trace_projMatrixC_mul, ← hsum, Complex.add_re]

/-- Inclusion-exclusion identity for joint quantum logical entropy:
`h(F, G : \psi) = h(F : \psi) + h(G : \psi) - m(F, G : \psi)` (Table 10 of the source paper). -/
theorem jointObsQuantumLogicalEntropy_eq_add_sub_mutual {U : Type*} [Fintype U] [DecidableEq U]
    (f g : U → ℝ) (ρ : Matrix U U ℂ) :
    jointObsQuantumLogicalEntropy f g ρ =
      obsQuantumLogicalEntropy f ρ + obsQuantumLogicalEntropy g ρ -
        mutualObsQuantumLogicalEntropy f g ρ := by
  rw [jointObsQuantumLogicalEntropy, obsQuantumLogicalEntropy_def, obsQuantumLogicalEntropy_def,
    mutualObsQuantumLogicalEntropy, trace_projMatrixC_mul, trace_projMatrixC_mul,
    trace_projMatrixC_mul, trace_projMatrixC_mul]
  have hunion :
      (∑ a ∈ quditSet f ∪ quditSet g, (ρ ⊗ₖ ρ) a a) +
        ∑ a ∈ quditSet f ∩ quditSet g, (ρ ⊗ₖ ρ) a a =
      (∑ a ∈ quditSet f, (ρ ⊗ₖ ρ) a a) + ∑ a ∈ quditSet g, (ρ ⊗ₖ ρ) a a :=
    Finset.sum_union_inter
  have hre := congrArg Complex.re hunion
  simp only [Complex.add_re] at hre
  linarith

/-- Quantum Born rule probability `\Pr(\phi) = \mathrm{tr}[P_\phi \rho]` of obtaining
eigenvalue `\phi` of an observable with eigenvalue function `f : U → ℝ` (Table 10). -/
noncomputable def quantumBornProb {U : Type*} [Fintype U] [DecidableEq U]
    (f : U → ℝ) (φ : ℝ) (ρ : Matrix U U ℂ) : ℝ :=
  (Matrix.trace (projMatrixC (univ.filter fun u ↦ f u = φ) * ρ)).re

/-- Evaluation of `quantumBornProb` as the sum of diagonal probabilities over the `\phi`-fiber. -/
theorem quantumBornProb_eq_sum {U : Type*} [Fintype U] [DecidableEq U]
    (f : U → ℝ) (φ : ℝ) (ρ : Matrix U U ℂ) :
    quantumBornProb f φ ρ = ∑ u ∈ univ.filter (fun u ↦ f u = φ), (ρ u u).re := by
  rw [quantumBornProb, trace_projMatrixC_mul, Complex.re_sum]

end ObservableQuantumEntropy

/-! ### 4. Proposition 2 and Quantum Measuring Measurement Theorem (Section 7.5) -/

section MeasuringMeasurement

/-- **Proposition 2 (Section 7.5, line 1990 of the source paper)**: for any Hermitian density matrix
`\rho : Matrix U U ℂ`, `\mathrm{tr}(\rho^2) = \sum_{i, j} \Vert \rho_{ij} \Vert^2`. -/
theorem trace_sq_eq_sum_norm_sq_of_isHermitian {U : Type*} [Fintype U] [DecidableEq U]
    {ρ : Matrix U U ℂ} (hρ : ρ.IsHermitian) :
    (Matrix.trace (ρ ^ 2)).re = ∑ i : U, ∑ j : U, ‖ρ i j‖ ^ 2 := by
  have hterm : ∀ i j : U, ρ i j * ρ j i = ((‖ρ i j‖ ^ 2 : ℝ) : ℂ) := by
    intro i j
    have hji : ρ j i = star (ρ i j) := by
      simpa using (congrFun (congrFun hρ j) i).symm
    rw [hji, complex_mul_star_self]
  rw [sq, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, hterm, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- The quantum Lüders mixture operation `\hat{\rho} = \sum_i P_{V_i} \rho P_{V_i}` for a
projective measurement of an observable with eigenvalue function `f : U → ℝ` in its eigenbasis
(Section 7.5 of the source paper). -/
noncomputable def quantumLuders {U : Type*} [Fintype U] [DecidableEq U]
    (f : U → ℝ) (ρ : Matrix U U ℂ) : Matrix U U ℂ :=
  ∑ φ ∈ univ.image f,
    projMatrixC (univ.filter fun u ↦ f u = φ) * ρ * projMatrixC (univ.filter fun u ↦ f u = φ)

/-- Definitional unfolding of `quantumLuders`. -/
theorem quantumLuders_def {U : Type*} [Fintype U] [DecidableEq U]
    (f : U → ℝ) (ρ : Matrix U U ℂ) :
    quantumLuders f ρ =
      ∑ φ ∈ univ.image f,
        projMatrixC (univ.filter fun u ↦ f u = φ) * ρ *
          projMatrixC (univ.filter fun u ↦ f u = φ) := by
  unfold quantumLuders; rfl

/-- Entrywise characterization of `quantumLuders f ρ`: entries with `f j = f k` are preserved
and off-diagonal qudit entries (`f j ≠ f k`) are zeroed (decohered). -/
theorem quantumLuders_apply {U : Type*} [Fintype U] [DecidableEq U]
    (f : U → ℝ) (ρ : Matrix U U ℂ) (j k : U) :
    quantumLuders f ρ j k = if f j = f k then ρ j k else 0 := by
  simp only [quantumLuders_def, Matrix.sum_apply, projMatrixC_mul_apply_mul_projMatrixC,
    mem_filter, mem_univ, true_and]
  by_cases hjk : f j = f k
  · simp only [hjk, ↓reduceIte]
    rw [Finset.sum_eq_single (f k)]
    · simp
    · intro φ _ hne
      simp only [ite_eq_right_iff, and_imp]
      intro _ hfk
      exact (hne hfk.symm).elim
    · intro hnot
      exact (hnot (mem_image_of_mem f (mem_univ k))).elim
  · simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    have hnot : ¬ (f j = φ ∧ f k = φ) := fun ⟨h1, h2⟩ ↦ hjk (h1.trans h2.symm)
    simp [hnot]

/-- `quantumLuders f ρ` preserves Hermiticity. -/
theorem quantumLuders_isHermitian {U : Type*} [Fintype U] [DecidableEq U]
    (f : U → ℝ) {ρ : Matrix U U ℂ} (hρ : ρ.IsHermitian) :
    (quantumLuders f ρ).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, quantumLuders_apply, eq_comm (a := f k)]
  split_ifs with h
  · simpa using congrFun (congrFun hρ j) k
  · simp

/-- **Measuring Measurement Theorem (Section 7.5, line 2024 of the source paper, general Hermitian
state)**: the increase in quantum logical entropy `h(\hat{\rho}) - h(\rho)` due to a projective
`F`-measurement equals the sum of squared moduli `\Vert \rho_{jk} \Vert^2` of the off-diagonal
coherences on `quditSet f` that are decohered in `\hat{\rho}`. -/
theorem quantumLogicalEntropy_quantumLuders_sub {U : Type*} [Fintype U] [DecidableEq U]
    (f : U → ℝ) {ρ : Matrix U U ℂ} (hρ : ρ.IsHermitian) :
    quantumLogicalEntropy (quantumLuders f ρ) - quantumLogicalEntropy ρ =
      ∑ q ∈ quditSet f, ‖ρ q.1 q.2‖ ^ 2 := by
  rw [quantumLogicalEntropy_def, quantumLogicalEntropy_def,
    trace_sq_eq_sum_norm_sq_of_isHermitian (quantumLuders_isHermitian f hρ),
    trace_sq_eq_sum_norm_sq_of_isHermitian hρ]
  have hsub :
      (1 - ∑ j : U, ∑ k : U, ‖quantumLuders f ρ j k‖ ^ 2) -
        (1 - ∑ j : U, ∑ k : U, ‖ρ j k‖ ^ 2) =
      ∑ j : U, ∑ k : U, (‖ρ j k‖ ^ 2 - ‖quantumLuders f ρ j k‖ ^ 2) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  have hterm : ∀ j k : U,
      ‖ρ j k‖ ^ 2 - ‖quantumLuders f ρ j k‖ ^ 2 =
        if (j, k) ∈ quditSet f then ‖ρ j k‖ ^ 2 else 0 := by
    intro j k
    simp only [quantumLuders_apply, mem_quditSet_iff]
    by_cases hjk : f j = f k <;> simp [hjk]
  simp only [hterm]
  rw [← Fintype.sum_prod_type' (fun j k ↦ if (j, k) ∈ quditSet f then ‖ρ j k‖ ^ 2 else 0)]
  simp only [← Finset.sum_filter, Prod.mk.eta, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Measuring Measurement Theorem (pure-state identity, Section 7.5, line 2050)**: for a pure
state density matrix `\rho(\psi)` (`hρ`, `hidem`, `htr`), the observable quantum logical entropy
`h(F : \psi)` equals the post-measurement quantum logical entropy `h(\hat{\rho}(\psi))` and the
sum of squared moduli of the zeroed off-diagonal coherences. -/
theorem obsQuantumLogicalEntropy_eq_quantumLogicalEntropy_quantumLuders {U : Type*} [Fintype U]
    [DecidableEq U] (f : U → ℝ) {ρ : Matrix U U ℂ} (hρ : ρ.IsHermitian)
    (hidem : ρ ^ 2 = ρ) (htr : Matrix.trace ρ = 1) :
    obsQuantumLogicalEntropy f ρ = quantumLogicalEntropy (quantumLuders f ρ) ∧
      quantumLogicalEntropy (quantumLuders f ρ) = ∑ q ∈ quditSet f, ‖ρ q.1 q.2‖ ^ 2 := by
  have h0 : quantumLogicalEntropy ρ = 0 :=
    quantumLogicalEntropy_eq_zero_of_idempotent_trace_one hidem htr
  have hdiff := quantumLogicalEntropy_quantumLuders_sub f hρ
  rw [h0, sub_zero] at hdiff
  have him : ∀ u : U, (ρ u u).im = 0 := fun u ↦ by
    have hdiag := congrFun (congrFun hρ u) u
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im]
      at hdiag
    linarith
  have hrow_norm : ∀ i : U, ∑ k : U, ‖ρ i k‖ ^ 2 = (ρ i i).re := fun i ↦ by
    have hii := congrArg Complex.re (congrFun (congrFun hidem i) i)
    have hterm : ∀ k : U, ρ i k * ρ k i = ((‖ρ i k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
      have hki : ρ k i = star (ρ i k) := by simpa using (congrFun (congrFun hρ k) i).symm
      rw [hki, complex_mul_star_self]
    rw [sq, Matrix.mul_apply] at hii
    simp only [hterm, ← Complex.ofReal_sum, Complex.ofReal_re] at hii
    exact hii
  have hrow_inner : ∀ i j : U, ∑ k : U, ρ i k * star (ρ j k) = ρ i j := fun i j ↦ by
    have hij := congrFun (congrFun hidem i) j
    have hterm : ∀ k : U, ρ i k * star (ρ j k) = ρ i k * ρ k j := fun k ↦ by
      have hkj : ρ k j = star (ρ j k) := by simpa using (congrFun (congrFun hρ k) j).symm
      rw [hkj]
    rw [sq, Matrix.mul_apply] at hij
    simpa only [hterm] using hij
  have hcs : ∀ i j : U, ‖ρ i j‖ ^ 2 ≤ (ρ i i).re * (ρ j j).re := fun i j ↦ by
    by_cases hj : (ρ j j).re = 0
    · have hzero : ∀ k ∈ (univ : Finset U), ‖ρ j k‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).1
          ((hrow_norm j).trans hj)
      have hji0 : ρ j i = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (hzero i (mem_univ i)))
      have hij0 : ρ i j = 0 := by
        have h := congrFun (congrFun hρ j) i
        simp only [Matrix.conjTranspose_apply, hji0] at h
        exact star_eq_zero.1 h
      simp [hij0, hj]
    · have hj_pos : 0 < (ρ j j).re := by
        rw [← hrow_norm j] at hj ⊢
        exact lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Ne.symm hj)
      let c : ℂ := ρ i j / ((ρ j j).re : ℂ)
      have hnonneg : 0 ≤ ∑ k : U, ‖ρ i k - c * ρ j k‖ ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      have hexp : ∀ k : U, ‖ρ i k - c * ρ j k‖ ^ 2 =
          ‖ρ i k‖ ^ 2 - 2 * (c * (ρ j k * star (ρ i k))).re +
            (‖ρ i j‖ ^ 2 / ((ρ j j).re ^ 2)) * ‖ρ j k‖ ^ 2 := fun k ↦ by
        have hnorm_c : ‖c‖ ^ 2 = ‖ρ i j‖ ^ 2 / ((ρ j j).re ^ 2) := by
          simp [c, div_pow, Real.norm_eq_abs, sq_abs]
        calc
          ‖ρ i k - c * ρ j k‖ ^ 2 =
              ((ρ i k - c * ρ j k) * star (ρ i k - c * ρ j k)).re := by
            rw [complex_mul_star_self, Complex.ofReal_re]
          _ = (ρ i k * star (ρ i k) - c * (ρ j k * star (ρ i k)) -
                star (c * (ρ j k * star (ρ i k))) +
                (c * star c) * (ρ j k * star (ρ j k))).re := by
            congr 1
            simp only [star_sub, star_mul, star_star]
            ring
          _ = ‖ρ i k‖ ^ 2 - 2 * (c * (ρ j k * star (ρ i k))).re +
                ‖c‖ ^ 2 * ‖ρ j k‖ ^ 2 := by
            rw [complex_mul_star_self, complex_mul_star_self, complex_mul_star_self,
              Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.ofReal_re,
              ← Complex.ofReal_mul, Complex.ofReal_re, Complex.star_def, Complex.conj_re]
            ring
          _ = _ := by rw [hnorm_c]
      have hsum_exp : ∑ k : U, ‖ρ i k - c * ρ j k‖ ^ 2 =
          (ρ i i).re - 2 * (c * ρ j i).re + (‖ρ i j‖ ^ 2 / ((ρ j j).re ^ 2)) * (ρ j j).re := by
        calc
          ∑ k : U, ‖ρ i k - c * ρ j k‖ ^ 2 =
              ∑ k : U, (‖ρ i k‖ ^ 2 - 2 * (c * (ρ j k * star (ρ i k))).re +
                (‖ρ i j‖ ^ 2 / ((ρ j j).re ^ 2)) * ‖ρ j k‖ ^ 2) :=
            Finset.sum_congr rfl fun k _ ↦ hexp k
          _ = (∑ k : U, ‖ρ i k‖ ^ 2) - 2 * (c * ∑ k : U, ρ j k * star (ρ i k)).re +
                (‖ρ i j‖ ^ 2 / ((ρ j j).re ^ 2)) * (∑ k : U, ‖ρ j k‖ ^ 2) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Complex.re_sum]
          _ = (ρ i i).re - 2 * (c * ρ j i).re +
                (‖ρ i j‖ ^ 2 / ((ρ j j).re ^ 2)) * (ρ j j).re := by
            rw [hrow_norm i, hrow_norm j, hrow_inner j i]
      rw [hsum_exp] at hnonneg
      have hterm_c : (c * ρ j i).re = ‖ρ i j‖ ^ 2 / (ρ j j).re := by
        have hji : ρ j i = star (ρ i j) := by simpa using (congrFun (congrFun hρ j) i).symm
        have hc_eq : c * ρ j i = (((‖ρ i j‖ ^ 2 / (ρ j j).re : ℝ)) : ℂ) := by
          simp only [c, hji, div_mul_eq_mul_div, complex_mul_star_self, Complex.ofReal_div]
        rw [hc_eq, Complex.ofReal_re]
      rw [hterm_c] at hnonneg
      have hquot : ‖ρ i j‖ ^ 2 / (ρ j j).re ≤ (ρ i i).re := by
        have hcancel : (‖ρ i j‖ ^ 2 / (ρ j j).re ^ 2) * (ρ j j).re =
            ‖ρ i j‖ ^ 2 / (ρ j j).re := by
          field_simp [ne_of_gt hj_pos]
        linarith
      exact (div_le_iff₀ hj_pos).1 hquot
  have hsum_zero :
      ∑ i : U, ∑ j : U, ((ρ i i).re * (ρ j j).re - ‖ρ i j‖ ^ 2) = 0 := by
    have htr_re : ∑ i : U, (ρ i i).re = 1 := by
      have := congrArg Complex.re htr
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
    have hsq_re : ∑ i : U, ∑ j : U, ‖ρ i j‖ ^ 2 = 1 := by
      rw [← trace_sq_eq_sum_norm_sq_of_isHermitian hρ, hidem, htr, Complex.one_re]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htr_re, hsq_re]
    ring
  have houter :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (hcs i j))).1 hsum_zero
  have hobs : obsQuantumLogicalEntropy f ρ = ∑ q ∈ quditSet f, ‖ρ q.1 q.2‖ ^ 2 := by
    rw [obsQuantumLogicalEntropy_eq_logicalEntropy f him, logicalEntropy_def, prodProb_def,
      quditSet_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hinner :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.2 (hcs q.1 j))).1
        (houter q.1 (mem_univ q.1))
    exact sub_eq_zero.1 (hinner q.2 (mem_univ q.2))
  exact ⟨hobs.trans hdiff.symm, hdiff⟩

end MeasuringMeasurement

/-! ### 5. Worked Spin-1/2 Example (Section 7.5, lines 2058–2291) -/

section SpinHalfExample

/-- Spin-1/2 superposition state `|\psi\rangle = \alpha_\uparrow |\uparrow\rangle +
\alpha_\downarrow |\downarrow\rangle` in `\mathbb{C}^2`. -/
def spinHalfVec (α₀ α₁ : ℂ) : Fin 2 → ℂ :=
  ![α₀, α₁]

/-- Density matrix `\rho(\psi)` of the spin-1/2 superposition state (Section 7.5). -/
def spinHalfDensity (α₀ α₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pureStateMatrix (spinHalfVec α₀ α₁)

/-- Eigenvalue function `f(|\uparrow\rangle) = +1`, `f(|\downarrow\rangle) = -1` for the
`z`-axis spin observable `F = \mathrm{diag}(1, -1)` (Section 7.5). -/
def spinZAttr : Fin 2 → ℝ :=
  ![1, -1]

/-- The qudits of `spinZAttr` are `(0, 1)` and `(1, 0)` (Section 7.5). -/
theorem quditSet_spinZAttr : quditSet spinZAttr = {(0, 1), (1, 0)} := by
  ext ⟨i, k⟩
  simp only [mem_quditSet_iff, spinZAttr, mem_insert, mem_singleton, Prod.mk.injEq]
  fin_cases i <;> fin_cases k <;> norm_num

/-- For any spin-1/2 superposition state, `h(F : \psi) = 2 p_\uparrow p_\downarrow` where
`p_\uparrow = \Vert \alpha_\uparrow \Vert^2` and `p_\downarrow = \Vert \alpha_\downarrow \Vert^2`
(Section 7.5, line 2193). -/
theorem obsQuantumLogicalEntropy_spinHalf (α₀ α₁ : ℂ) :
    obsQuantumLogicalEntropy spinZAttr (spinHalfDensity α₀ α₁) = 2 * ‖α₀‖ ^ 2 * ‖α₁‖ ^ 2 := by
  rw [obsQuantumLogicalEntropy_def, trace_projMatrixC_mul, quditSet_spinZAttr,
    Finset.sum_pair (by decide)]
  simp only [Matrix.kronecker_apply, spinHalfDensity, pureStateMatrix_apply, spinHalfVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, complex_mul_star_self, Complex.add_re,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- The post-measurement Lüders mixture density matrix `\hat{\rho}(\psi)` for `z`-axis spin is
`\mathrm{diag}(p_\uparrow, p_\downarrow)` (Section 7.5, line 2235). -/
theorem quantumLuders_spinHalf (α₀ α₁ : ℂ) :
    quantumLuders spinZAttr (spinHalfDensity α₀ α₁) =
      Matrix.diagonal ![(‖α₀‖ ^ 2 : ℂ), (‖α₁‖ ^ 2 : ℂ)] := by
  ext i k
  rw [quantumLuders_apply]
  fin_cases i <;> fin_cases k <;>
    simp [spinZAttr, spinHalfDensity, pureStateMatrix_apply, spinHalfVec, Complex.mul_conj,
      Complex.normSq_eq_norm_sq] <;>
    norm_num

/-- For a normalized spin-1/2 superposition (`p_\uparrow + p_\downarrow = 1`), the post-measurement
quantum logical entropy `h(\hat{\rho}(\psi))` equals `2 p_\uparrow p_\downarrow` (Section 7.5,
line 2244). -/
theorem quantumLogicalEntropy_quantumLuders_spinHalf {α₀ α₁ : ℂ}
    (hnorm : ‖α₀‖ ^ 2 + ‖α₁‖ ^ 2 = 1) :
    quantumLogicalEntropy (quantumLuders spinZAttr (spinHalfDensity α₀ α₁)) =
      2 * ‖α₀‖ ^ 2 * ‖α₁‖ ^ 2 := by
  rw [quantumLuders_spinHalf, quantumLogicalEntropy_def, sq, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  nlinarith

/-- The sum of squared moduli of the zeroed off-diagonal coherences in `spinHalfDensity α₀ α₁`
equals `2 p_\uparrow p_\downarrow` (Section 7.5, line 2272). -/
theorem zeroed_coherence_spinHalf (α₀ α₁ : ℂ) :
    ∑ q ∈ quditSet spinZAttr, ‖spinHalfDensity α₀ α₁ q.1 q.2‖ ^ 2 =
      2 * ‖α₀‖ ^ 2 * ‖α₁‖ ^ 2 := by
  rw [quditSet_spinZAttr, Finset.sum_pair (by decide)]
  simp only [spinHalfDensity, pureStateMatrix_apply, spinHalfVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_mul, norm_star]
  ring

/-- Born rule for spin-up in `spinHalfDensity α₀ α₁`: `\Pr(|\uparrow\rangle) = p_\uparrow`
(Section 7.5, line 2290). -/
theorem quantumBornProb_spinHalf_up (α₀ α₁ : ℂ) :
    quantumBornProb spinZAttr 1 (spinHalfDensity α₀ α₁) = ‖α₀‖ ^ 2 := by
  rw [quantumBornProb_eq_sum]
  have hfilt : (univ.filter fun u : Fin 2 ↦ spinZAttr u = 1) = {0} := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    fin_cases u <;> simp [spinZAttr]
    norm_num
  rw [hfilt, Finset.sum_singleton]
  simp [spinHalfDensity, pureStateMatrix_apply, spinHalfVec, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  norm_cast

end SpinHalfExample

end Papers.arxiv_2208_00384
