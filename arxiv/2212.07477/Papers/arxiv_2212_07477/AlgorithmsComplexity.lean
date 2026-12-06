module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadim Saad, Gaurav Gupta, Shima Alizadeh,
   Danielle C. Maddix, "Guiding continuous operator learning through Physics-based boundary
   constraints", arXiv:2212.07477 (v1), https://arxiv.org/abs/2212.07477. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2212_07477.KernelMatrices

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix-Free BOON Algorithms, Complexity, and Multi-Layer Architecture

Formalization under standard Lean axioms of the matrix-free Boundary enforcing Operator Network
(BOON) algorithms, complexity bounds, and multi-layer nonlinear architecture from Saad, Gupta,
Alizadeh, and Maddix, *Guiding continuous operator learning through Physics-based boundary
constraints* (`arXiv:2212.07477v1`).

## Main declarations

- **Matrix-free algorithms & BCs**: `dirichletAlgo`, `neumannAlgo`, `periodicAlgo`,
  `dirichletAlgo_eq_mulVec`, `neumannAlgo_eq_mulVec`, `periodicAlgo_eq_mulVec`,
  `dirichletAlgo_bc`, `neumannAlgo_bc`, `periodicAlgo_bc`, `dirichletAlgo_corner_zero`,
  `neumannAlgo_corner_zero`, `algorithms_resolution_independent`.
- **General operator existence**: `theorem_existence_operator_general`,
  `theorem_existence_operator_general_boundaryError`.
- **Kernel-oracle AST & complexity**: `OracleScalarExpr`, `evalScalarExpr`,
  `OracleScalarExpr.opCount`, `OracleVecArg`, `OracleInstr`, `KernelOracleProgram`, `OracleState`,
  `evalVecArg`, `execInstr`, `evalOracleProgram`, `OracleInstr.kernelCalls`,
  `OracleInstr.scalarOps`, `OracleInstr.auxStorage`, `KernelOracleProgram.kernelCallCount`,
  `KernelOracleProgram.scalarOpCount`, `KernelOracleProgram.auxStorageCount`,
  `KernelOracleProgram.totalOpCost`, `dirichletOracleProgram`, `neumannOracleProgram`,
  `periodicOracleProgram`, `dirichletOracleProgram_eval`, `neumannOracleProgram_eval`,
  `periodicOracleProgram_eval`, `theorem_alg_complexity`.
- **Multi-layer BOON architecture**: `BOONLayerMode`, `BOONLayer`, `evalBOONLayer`,
  `evalBOONStack`, `BOONLayerMode.SatisfiesBC`, `boonStack_satisfies_bc`,
  `boonStack_dirichlet_bc`, `boonStack_neumann_bc`, `boonStack_periodic_bc`.
- **Counterexample & witness**: `neumann_appendix_display_counterexample`,
  `benchmark_nondegenerate_witness`.

## Source correspondence

- Section 3.2 (`src/methods.tex:46-108`): Algorithms 1–3, resolution independence note, and
  Theorem 2.
- Appendix C.2 (`src/appendix.tex:267-435`): arithmetic expansions, corner-case remarks
  ($\alpha_D(x_0, 0) = 0$, $\mathbf{u}_0[0] = 0$), and proof of Theorem 2.
- Appendix C.2.4 (`src/appendix.tex:437-447`): concatenated BOON stack with pointwise
  nonlinearities $\sigma$.

## Formalization notes

- In `arXiv:2212.07477v1` (Appendix C.2.2, `src/appendix.tex:401`), the final display in the
  Neumann algorithm derivation retains an extraneous `\hat{\mathbf{y}}[0]` factor in
  `(\alpha_N(x_0,t)/c_0)\hat{\mathbf{y}}[0] - \sum_{k>0} (c_k/c_0)\hat{\mathbf{y}}[k]`, whereas
  Algorithm 2 (`src/methods.tex:84`) gives
  `\alpha_N(x_0,t)/c_0 - \sum_{k>0} (c_k/c_0)\mathbf{u}[k]`. See
  `neumann_appendix_display_counterexample`.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_07477
open Finset Matrix

private theorem sum_ite_eq_single {N : ℕ} (p : Fin N) (f : Fin N → ℝ) :
    (∑ k : Fin N, (if k = p then (1 : ℝ) else 0) * f k) = f p := by
  simp [ite_mul, one_mul, zero_mul]

/-! ### 1. Matrix-Free Algorithms and Vector Equivalences -/

/-- Matrix-free Dirichlet kernel correction using three evaluations of `K_op`. -/
def dirichletAlgo {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (αD : ℝ) : Fin N → ℝ :=
  let yHat := K_op (fun i ↦ if i = 0 then 2 * u₀ 0 - K_op u₀ 0 / K_op (Pi.single 0 1) 0
    else u₀ i)
  fun i ↦ if i = 0 then αD else yHat i

/-- Unfolding lemma for `dirichletAlgo`. -/
theorem dirichletAlgo_def {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (αD : ℝ) :
    dirichletAlgo K_op u₀ αD = fun i ↦ if i = 0 then αD
      else K_op (fun m ↦ if m = 0 then 2 * u₀ 0 - K_op u₀ 0 / K_op (Pi.single 0 1) 0
        else u₀ m) i := by rfl

@[simp, grind =] theorem dirichletAlgo_apply {N : ℕ} [NeZero N]
    (K_op : (Fin N → ℝ) → (Fin N → ℝ)) (u₀ : Fin N → ℝ) (αD : ℝ) (i : Fin N) :
    dirichletAlgo K_op u₀ αD i = if i = 0 then αD
      else K_op (fun m ↦ if m = 0 then 2 * u₀ 0 - K_op u₀ 0 / K_op (Pi.single 0 1) 0
        else u₀ m) i := by rfl

/-- Matrix-free Neumann kernel correction using three evaluations of `K_op`. -/
def neumannAlgo {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (αN : ℝ) (c : Fin N → ℝ) : Fin N → ℝ :=
  let yHat := K_op (fun i ↦ if i = 0 then 2 * u₀ 0 - K_op u₀ 0 / K_op (Pi.single 0 1) 0
    else u₀ i)
  fun i ↦ if i = 0 then αN / c 0 - ∑ k ∈ Finset.univ.erase 0, (c k / c 0) * yHat k else yHat i

/-- Unfolding lemma for `neumannAlgo`. -/
theorem neumannAlgo_def {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (αN : ℝ) (c : Fin N → ℝ) :
    neumannAlgo K_op u₀ αN c =
      let yHat := K_op (fun m ↦ if m = 0 then 2 * u₀ 0 - K_op u₀ 0 / K_op (Pi.single 0 1) 0
        else u₀ m)
      fun i ↦ if i = 0 then αN / c 0 - ∑ k ∈ Finset.univ.erase 0, (c k / c 0) * yHat k
        else yHat i := by rfl

@[simp, grind =] theorem neumannAlgo_apply {N : ℕ} [NeZero N]
    (K_op : (Fin N → ℝ) → (Fin N → ℝ)) (u₀ : Fin N → ℝ) (αN : ℝ) (c : Fin N → ℝ) (i : Fin N) :
    neumannAlgo K_op u₀ αN c i =
      let yHat := K_op (fun m ↦ if m = 0 then 2 * u₀ 0 - K_op u₀ 0 / K_op (Pi.single 0 1) 0
        else u₀ m)
      if i = 0 then αN / c 0 - ∑ k ∈ Finset.univ.erase 0, (c k / c 0) * yHat k else yHat i := by
  rfl

/-- Matrix-free periodic kernel correction using one evaluation of `K_op`. -/
def periodicAlgo {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (α β : ℝ) : Fin N → ℝ :=
  let u := K_op u₀
  let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  fun i ↦ if i = 0 ∨ i = lastIdx then α * u 0 + β * u lastIdx else u i

/-- Unfolding lemma for `periodicAlgo`. -/
theorem periodicAlgo_def {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (α β : ℝ) :
    periodicAlgo K_op u₀ α β =
      let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
      fun i ↦ if i = 0 ∨ i = lastIdx then α * K_op u₀ 0 + β * K_op u₀ lastIdx
        else K_op u₀ i := by rfl

@[simp, grind =] theorem periodicAlgo_apply {N : ℕ} [NeZero N]
    (K_op : (Fin N → ℝ) → (Fin N → ℝ)) (u₀ : Fin N → ℝ) (α β : ℝ) (i : Fin N) :
    periodicAlgo K_op u₀ α β i =
      if i = 0 ∨ i = ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ then
        α * K_op u₀ 0 + β * K_op u₀ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
      else K_op u₀ i := by rfl

/-- Exact equivalence between `dirichletAlgo (K *ᵥ ·)` and `dirichletCorrectedKernel`. -/
theorem dirichletAlgo_eq_mulVec {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (u₀ : Fin N → ℝ) (α₀ αt : ℝ) (hK : K 0 0 ≠ 0) (hα : α₀ ≠ 0) (hu : u₀ 0 = α₀) :
    dirichletAlgo (K *ᵥ ·) u₀ αt = (dirichletCorrectedKernel K (αt / α₀)) *ᵥ u₀ := by
  rw [dirichletCorrectedKernel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, dirichletRightMat_mulVec K u₀ hK]
  ext i; rw [dirichletAlgo_apply, mulVec_single_zero]
  let yHat : Fin N → ℝ := K *ᵥ fun k ↦ if k = 0 then 2 * u₀ 0 - (K *ᵥ u₀) 0 / K 0 0 else u₀ k
  change (if i = 0 then αt else yHat i) = (dirichletLeftMat K (αt / α₀) *ᵥ yHat) i
  rw [Matrix.mulVec, dotProduct]
  have hfn : (fun j ↦ dirichletLeftMat K (αt / α₀) i j * yHat j) =
      fun j ↦ (if j = i then (1 : ℝ) else 0) *
        ((if i = 0 then (αt / α₀) / K 0 0 else 1) * yHat j) := by
    ext j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  rw [hfn, sum_ite_eq_single]
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte]
    have hy0 : yHat 0 = K 0 0 * u₀ 0 := by
      dsimp [yHat]; rw [← dirichletRightMat_mulVec K u₀ hK]; exact dirichlet_yHat_zero K u₀ hK
    rw [hy0, hu]; field_simp
  · simp [hi]

/-- Exact equivalence between `neumannAlgo (K *ᵥ ·)` and `neumannCorrectedKernel`. -/
theorem neumannAlgo_eq_mulVec {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (u₀ : Fin N → ℝ) (αN : ℝ) (c : Fin N → ℝ)
    (hK : K 0 0 ≠ 0) (hc0 : c 0 ≠ 0) (hu0 : u₀ 0 ≠ 0) :
    neumannAlgo (K *ᵥ ·) u₀ αN c =
      (neumannCorrectedKernel K (αN / (c 0 * u₀ 0)) c) *ᵥ u₀ := by
  rw [neumannCorrectedKernel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, dirichletRightMat_mulVec K u₀ hK]
  ext i; rw [neumannAlgo_apply, mulVec_single_zero]
  let yHat : Fin N → ℝ := K *ᵥ fun k ↦ if k = 0 then 2 * u₀ 0 - (K *ᵥ u₀) 0 / K 0 0 else u₀ k
  let β := αN / (c 0 * u₀ 0)
  change (if i = 0 then αN / c 0 - ∑ k ∈ Finset.univ.erase 0, (c k / c 0) * yHat k
    else yHat i) = (neumannLeftMat K β c *ᵥ yHat) i
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte, Matrix.mulVec, dotProduct]
    rw [sum_eq_add_erase _ 0]; simp only [neumannLeftMat_apply, ↓reduceIte]
    have hy0 : yHat 0 = K 0 0 * u₀ 0 := by
      dsimp [yHat]; rw [← dirichletRightMat_mulVec K u₀ hK]; exact dirichlet_yHat_zero K u₀ hK
    have h0 : (β / K 0 0) * yHat 0 = αN / c 0 := by rw [hy0]; dsimp [β]; field_simp
    have hrest : (∑ k ∈ Finset.univ.erase 0,
        (if k = 0 then β / K 0 0 else -(c k / c 0)) * yHat k) =
        -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * yHat k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
    rw [h0, hrest, sub_eq_add_neg]
  · simp only [hi, ↓reduceIte, Matrix.mulVec, dotProduct]
    have hfn : (fun k ↦ neumannLeftMat K β c i k * yHat k) =
        fun k ↦ (if k = i then (1 : ℝ) else 0) * yHat k := by ext k; simp [hi, eq_comm]
    rw [hfn, sum_ite_eq_single]

/-- Exact equivalence between `periodicAlgo (K *ᵥ ·)` and `periodicCorrectedKernel`. -/
theorem periodicAlgo_eq_mulVec {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ) (α β : ℝ) :
    periodicAlgo (K *ᵥ ·) u₀ α β = (periodicCorrectedKernel K α β) *ᵥ u₀ := by
  ext i; rw [periodicAlgo_apply]; split_ifs with hi
  · rcases hi with rfl | rfl <;> simp only [Matrix.mulVec, dotProduct]
    · simp_rw [periodicCorrectedKernel_zero hN K α β, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
    · simp_rw [periodicCorrectedKernel_last hN K α β, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
  · push Not at hi; simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [periodicCorrectedKernel_interior K α β hi.1 hi.2 j]

/-- Unconditional Dirichlet boundary satisfaction for `dirichletAlgo`, including `u₀ 0 = 0`. -/
theorem dirichletAlgo_bc {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (αD : ℝ) : dirichletAlgo K_op u₀ αD 0 = αD := by simp

/-- Unconditional Neumann boundary satisfaction for `neumannAlgo`, including `u₀ 0 = 0`. -/
theorem neumannAlgo_bc {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (αN : ℝ) (c : Fin N → ℝ) (hc0 : c 0 ≠ 0) :
    discreteNeumannOp c (neumannAlgo K_op u₀ αN c) = αN := by
  rw [discreteNeumannOp_eq_add_erase, neumannAlgo_def]; dsimp only; simp only [↓reduceIte]
  set yHat := K_op (fun m ↦ if m = 0 then 2 * u₀ 0 - K_op u₀ 0 / K_op (Pi.single 0 1) 0
    else u₀ m)
  have hrest : (∑ k ∈ Finset.univ.erase 0,
      c k * (if k = 0 then αN / c 0 - ∑ j ∈ Finset.univ.erase 0, (c j / c 0) * yHat j
        else yHat k)) = ∑ k ∈ Finset.univ.erase 0, c k * yHat k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  rw [hrest, mul_sub]
  have h1 : c 0 * (αN / c 0) = αN := by field_simp
  have h2 : c 0 * (∑ k ∈ Finset.univ.erase 0, (c k / c 0) * yHat k) =
      ∑ k ∈ Finset.univ.erase 0, c k * yHat k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by field_simp
  rw [h1, h2]; ring

/-- Unconditional periodic boundary satisfaction for `periodicAlgo` across all `u₀`. -/
theorem periodicAlgo_bc {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (α β : ℝ) :
    periodicAlgo K_op u₀ α β 0 =
      periodicAlgo K_op u₀ α β ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by simp

/-- Corner case `u₀ 0 = 0` for Dirichlet: `dirichletAlgo` avoids dividing by `u₀ 0` and
enforces `αD` at `0`, while for `K 0 0 ≠ 0` the intermediate response vanishes at `0`. -/
theorem dirichletAlgo_corner_zero {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (u₀ : Fin N → ℝ) (αD : ℝ) (hK : K 0 0 ≠ 0) (hu0 : u₀ 0 = 0) :
    dirichletAlgo (K *ᵥ ·) u₀ αD 0 = αD ∧
    (K *ᵥ (fun i ↦ if i = 0 then 2 * u₀ 0 - (K *ᵥ u₀) 0 / (K *ᵥ Pi.single 0 1) 0
      else u₀ i)) 0 = 0 := by
  refine ⟨dirichletAlgo_bc _ u₀ αD, ?_⟩
  rw [mulVec_single_zero, ← dirichletRightMat_mulVec K u₀ hK,
    dirichlet_yHat_zero K u₀ hK, hu0, mul_zero]

/-- Corner case `u₀ 0 = 0` for Neumann: `neumannAlgo` avoids dividing by `u₀ 0` and enforces
`discreteNeumannOp c ... = αN`, while for `K 0 0 ≠ 0` the intermediate response vanishes at `0`. -/
theorem neumannAlgo_corner_zero {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (u₀ : Fin N → ℝ) (αN : ℝ) (c : Fin N → ℝ)
    (hK : K 0 0 ≠ 0) (hc0 : c 0 ≠ 0) (hu0 : u₀ 0 = 0) :
    discreteNeumannOp c (neumannAlgo (K *ᵥ ·) u₀ αN c) = αN ∧
    (K *ᵥ (fun i ↦ if i = 0 then 2 * u₀ 0 - (K *ᵥ u₀) 0 / (K *ᵥ Pi.single 0 1) 0
      else u₀ i)) 0 = 0 := by
  refine ⟨neumannAlgo_bc _ u₀ αN c hc0, ?_⟩
  rw [mulVec_single_zero, ← dirichletRightMat_mulVec K u₀ hK,
    dirichlet_yHat_zero K u₀ hK, hu0, mul_zero]

/-! ### 2. General Operator-Level Refinement Existence -/

/-- General operator-level existence: for every `DiscreteBoundaryCondition N` and operator
`K_op` (without `α₀ ≠ 0`, `K 0 0 ≠ 0`, or `u₀ 0 = α₀`, covering `u₀ 0 = 0`), there exists `T_bdy`
enforcing `bc.linearBCOp (T_bdy u₀) = bc.target` everywhere and `discreteBdyError = 0`. -/
theorem theorem_existence_operator_general {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (hbc : match bc with | .neumann _ _ c => c 0 ≠ 0 | _ => True)
    (dataset : List (Fin N → ℝ)) :
    ∃ T_bdy : (Fin N → ℝ) → (Fin N → ℝ),
      (∀ u₀ : Fin N → ℝ, bc.linearBCOp (T_bdy u₀) = bc.target) ∧
      discreteBdyError bc T_bdy dataset = 0 := by
  have hwrap : ∀ T : (Fin N → ℝ) → (Fin N → ℝ), (∀ u₀, bc.linearBCOp (T u₀) = bc.target) →
      (∀ u₀, bc.linearBCOp (T u₀) = bc.target) ∧ discreteBdyError bc T dataset = 0 :=
    fun T hT ↦ ⟨hT, discreteBdyError_eq_zero_of_forall bc T dataset
      fun u₀ _ ↦ (bdyResidual_eq_zero_iff bc (T u₀)).mpr (hT u₀)⟩
  cases bc with
  | dirichlet _ αt =>
    exact ⟨fun u₀ ↦ dirichletAlgo K_op u₀ αt, hwrap _ fun u₀ ↦ by
      rw [DiscreteBoundaryCondition.linearBCOp_apply, DiscreteBoundaryCondition.target_def]
      exact dirichletAlgo_bc K_op u₀ αt⟩
  | neumann _ αN c =>
    exact ⟨fun u₀ ↦ neumannAlgo K_op u₀ αN c, hwrap _ fun u₀ ↦ by
      rw [DiscreteBoundaryCondition.linearBCOp_apply, DiscreteBoundaryCondition.target_def]
      exact neumannAlgo_bc K_op u₀ αN c hbc⟩
  | periodic α β =>
    exact ⟨fun u₀ ↦ periodicAlgo K_op u₀ α β, hwrap _ fun u₀ ↦ by
      rw [DiscreteBoundaryCondition.linearBCOp_apply, DiscreteBoundaryCondition.target_def,
        sub_eq_zero]
      exact periodicAlgo_bc K_op u₀ α β⟩

/-- Dataset `discreteBoundaryError` companion to `theorem_existence_operator_general`. -/
theorem theorem_existence_operator_general_boundaryError {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (hbc : match bc with | .neumann _ _ c => c 0 ≠ 0 | _ => True) {m : ℕ}
    (P : (Fin N → ℝ) → (Fin N → ℝ)) (D : Fin m → (Fin N → ℝ) × (Fin N → ℝ))
    (hP : ∀ k : Fin m, bc.linearBCOp (P (D k).1) = bc.target) :
    ∃ T_bdy : (Fin N → ℝ) → (Fin N → ℝ),
      discreteBoundaryError bc.linearBCOp P D T_bdy = 0 ∧
      ∀ ε : ℝ, 0 < ε → discreteBoundaryError bc.linearBCOp P D T_bdy < ε := by
  obtain ⟨T_bdy, hExact, _⟩ := theorem_existence_operator_general bc K_op hbc []
  have hMatch : ∀ k : Fin m, bc.linearBCOp (T_bdy (D k).1) = bc.linearBCOp (P (D k).1) :=
    fun k ↦ by rw [hExact (D k).1, hP k]
  exact ⟨T_bdy, discreteBoundaryError_eq_zero_of_exact bc.linearBCOp P D T_bdy hMatch,
    fun ε hε ↦ discreteBoundaryError_lt_of_exact bc.linearBCOp P D T_bdy hMatch hε⟩

/-! ### 3. Straight-Line Kernel-Oracle AST and Complexity Theorem -/

/-- Scalar arithmetic expression AST over vector registers in `Fin N → ℝ`. -/
inductive OracleScalarExpr (N : ℕ) where
  | const (val : ℝ) : OracleScalarExpr N | get (reg : ℕ) (idx : Fin N) : OracleScalarExpr N
  | add (a b : OracleScalarExpr N) : OracleScalarExpr N
  | sub (a b : OracleScalarExpr N) : OracleScalarExpr N
  | mul (a b : OracleScalarExpr N) : OracleScalarExpr N
  | div (a b : OracleScalarExpr N) : OracleScalarExpr N
  | finsetSum (s : Finset (Fin N)) (f : Fin N → OracleScalarExpr N) : OracleScalarExpr N

/-- Evaluates a scalar expression AST against a register file `mem : ℕ → (Fin N → ℝ)`. -/
def evalScalarExpr {N : ℕ} (mem : ℕ → (Fin N → ℝ)) : OracleScalarExpr N → ℝ
  | .const val => val | .get reg idx => mem reg idx
  | .add a b => evalScalarExpr mem a + evalScalarExpr mem b
  | .sub a b => evalScalarExpr mem a - evalScalarExpr mem b
  | .mul a b => evalScalarExpr mem a * evalScalarExpr mem b
  | .div a b => evalScalarExpr mem a / evalScalarExpr mem b
  | .finsetSum s f => ∑ k ∈ s, evalScalarExpr mem (f k)

/-- Unfolding lemma for `evalScalarExpr`. -/
theorem evalScalarExpr_def {N : ℕ} (mem : ℕ → (Fin N → ℝ)) (e : OracleScalarExpr N) :
    evalScalarExpr mem e = match e with
      | .const val => val | .get reg idx => mem reg idx
      | .add a b => evalScalarExpr mem a + evalScalarExpr mem b
      | .sub a b => evalScalarExpr mem a - evalScalarExpr mem b
      | .mul a b => evalScalarExpr mem a * evalScalarExpr mem b
      | .div a b => evalScalarExpr mem a / evalScalarExpr mem b
      | .finsetSum s f => ∑ k ∈ s, evalScalarExpr mem (f k) := by cases e <;> rfl

@[simp, grind =] theorem evalScalarExpr_const {N : ℕ} (m : ℕ → Fin N → ℝ) (v : ℝ) :
    evalScalarExpr m (.const v) = v := by rfl
@[simp, grind =] theorem evalScalarExpr_get {N : ℕ} (m : ℕ → Fin N → ℝ) (r : ℕ) (i : Fin N) :
    evalScalarExpr m (.get r i) = m r i := by rfl
@[simp, grind =] theorem evalScalarExpr_add {N : ℕ} (m : ℕ → Fin N → ℝ)
    (a b : OracleScalarExpr N) :
    evalScalarExpr m (.add a b) = evalScalarExpr m a + evalScalarExpr m b := by rfl
@[simp, grind =] theorem evalScalarExpr_sub {N : ℕ} (m : ℕ → Fin N → ℝ)
    (a b : OracleScalarExpr N) :
    evalScalarExpr m (.sub a b) = evalScalarExpr m a - evalScalarExpr m b := by rfl
@[simp, grind =] theorem evalScalarExpr_mul {N : ℕ} (m : ℕ → Fin N → ℝ)
    (a b : OracleScalarExpr N) :
    evalScalarExpr m (.mul a b) = evalScalarExpr m a * evalScalarExpr m b := by rfl
@[simp, grind =] theorem evalScalarExpr_div {N : ℕ} (m : ℕ → Fin N → ℝ)
    (a b : OracleScalarExpr N) :
    evalScalarExpr m (.div a b) = evalScalarExpr m a / evalScalarExpr m b := by rfl
@[simp, grind =] theorem evalScalarExpr_finsetSum {N : ℕ} (m : ℕ → Fin N → ℝ)
    (s : Finset (Fin N)) (f : Fin N → OracleScalarExpr N) :
    evalScalarExpr m (.finsetSum s f) = ∑ k ∈ s, evalScalarExpr m (f k) := by rfl

/-- Exact count of scalar arithmetic operations in an `OracleScalarExpr N`. -/
def OracleScalarExpr.opCount {N : ℕ} : OracleScalarExpr N → ℕ
  | .const _ => 0 | .get _ _ => 0
  | .add a b => 1 + a.opCount + b.opCount | .sub a b => 1 + a.opCount + b.opCount
  | .mul a b => 1 + a.opCount + b.opCount | .div a b => 1 + a.opCount + b.opCount
  | .finsetSum s f => s.card + ∑ k ∈ s, (f k).opCount

/-- Unfolding lemma for `OracleScalarExpr.opCount`. -/
theorem OracleScalarExpr.opCount_def {N : ℕ} (e : OracleScalarExpr N) :
    e.opCount = match e with
      | .const _ => 0 | .get _ _ => 0
      | .add a b => 1 + a.opCount + b.opCount | .sub a b => 1 + a.opCount + b.opCount
      | .mul a b => 1 + a.opCount + b.opCount | .div a b => 1 + a.opCount + b.opCount
      | .finsetSum s f => s.card + ∑ k ∈ s, (f k).opCount := by cases e <;> rfl

@[simp, grind =] theorem OracleScalarExpr.opCount_const {N : ℕ} (v : ℝ) :
    (OracleScalarExpr.const (N := N) v).opCount = 0 := by rfl
@[simp, grind =] theorem OracleScalarExpr.opCount_get {N : ℕ} (r : ℕ) (i : Fin N) :
    (OracleScalarExpr.get (N := N) r i).opCount = 0 := by rfl
@[simp, grind =] theorem OracleScalarExpr.opCount_add {N : ℕ} (a b : OracleScalarExpr N) :
    (OracleScalarExpr.add a b).opCount = 1 + a.opCount + b.opCount := by rfl
@[simp, grind =] theorem OracleScalarExpr.opCount_sub {N : ℕ} (a b : OracleScalarExpr N) :
    (OracleScalarExpr.sub a b).opCount = 1 + a.opCount + b.opCount := by rfl
@[simp, grind =] theorem OracleScalarExpr.opCount_mul {N : ℕ} (a b : OracleScalarExpr N) :
    (OracleScalarExpr.mul a b).opCount = 1 + a.opCount + b.opCount := by rfl
@[simp, grind =] theorem OracleScalarExpr.opCount_div {N : ℕ} (a b : OracleScalarExpr N) :
    (OracleScalarExpr.div a b).opCount = 1 + a.opCount + b.opCount := by rfl
@[simp, grind =] theorem OracleScalarExpr.opCount_finsetSum {N : ℕ} (s : Finset (Fin N))
    (f : Fin N → OracleScalarExpr N) :
    (OracleScalarExpr.finsetSum s f).opCount = s.card + ∑ k ∈ s, (f k).opCount := by rfl

/-- Vector argument source for a kernel call instruction. -/
inductive OracleVecArg (N : ℕ) where
  | input : OracleVecArg N | basis0 : OracleVecArg N | reg (r : ℕ) : OracleVecArg N

/-- Straight-line instruction in a kernel-oracle program operating on `N`-vectors. -/
inductive OracleInstr (N : ℕ) where
  | allocKernelCall (arg : OracleVecArg N) : OracleInstr N
  | allocCopy (srcReg : ℕ) : OracleInstr N
  | updateEntry (targetReg : ℕ) (idx : Fin N) (val : OracleScalarExpr N) : OracleInstr N
  | kernelCallInPlace (targetReg : ℕ) : OracleInstr N

/-- Straight-line kernel-oracle computation AST returning register `outReg`. -/
structure KernelOracleProgram (N : ℕ) where
  /-- Sequence of straight-line kernel-oracle instructions. -/
  instrs : List (OracleInstr N)
  /-- Index of the output vector register. -/
  outReg : ℕ

/-- Register machine state for executing a `KernelOracleProgram N`. -/
structure OracleState (N : ℕ) where
  /-- Next fresh register index to allocate. -/
  nextReg : ℕ
  /-- Vector register file mapping register indices to `Fin N → ℝ`. -/
  mem : ℕ → (Fin N → ℝ)

/-- Resolves an `OracleVecArg N` to its vector value in `Fin N → ℝ`. -/
def evalVecArg {N : ℕ} [NeZero N] (u₀ : Fin N → ℝ) (mem : ℕ → (Fin N → ℝ)) :
    OracleVecArg N → Fin N → ℝ
  | .input => u₀ | .basis0 => Pi.single 0 1 | .reg r => mem r

/-- Unfolding lemma for `evalVecArg`. -/
theorem evalVecArg_def {N : ℕ} [NeZero N] (u₀ : Fin N → ℝ) (mem : ℕ → (Fin N → ℝ))
    (arg : OracleVecArg N) :
    evalVecArg u₀ mem arg = match arg with
      | .input => u₀ | .basis0 => Pi.single 0 1 | .reg r => mem r := by cases arg <;> rfl

@[simp, grind =] theorem evalVecArg_apply {N : ℕ} [NeZero N] (u₀ : Fin N → ℝ)
    (mem : ℕ → (Fin N → ℝ)) (arg : OracleVecArg N) (i : Fin N) :
    evalVecArg u₀ mem arg i = (match arg with
      | .input => u₀ | .basis0 => Pi.single 0 1 | .reg r => mem r) i := by cases arg <;> rfl

/-- Single-step operational semantics of `OracleInstr N`. -/
def execInstr {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (st : OracleState N) : OracleInstr N → OracleState N
  | .allocKernelCall arg =>
    ⟨st.nextReg + 1, fun k ↦ if k = st.nextReg then K_op (evalVecArg u₀ st.mem arg) else st.mem k⟩
  | .allocCopy srcReg =>
    ⟨st.nextReg + 1, fun k ↦ if k = st.nextReg then st.mem srcReg else st.mem k⟩
  | .updateEntry r idx val =>
    ⟨st.nextReg, fun k ↦ if k = r then
      (fun i ↦ if i = idx then evalScalarExpr st.mem val else st.mem k i) else st.mem k⟩
  | .kernelCallInPlace r =>
    ⟨st.nextReg, fun k ↦ if k = r then K_op (st.mem r) else st.mem k⟩

/-- Unfolding lemma for `execInstr`. -/
theorem execInstr_def {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (st : OracleState N) (instr : OracleInstr N) :
    execInstr K_op u₀ st instr = match instr with
      | .allocKernelCall arg => ⟨st.nextReg + 1,
          fun k ↦ if k = st.nextReg then K_op (evalVecArg u₀ st.mem arg) else st.mem k⟩
      | .allocCopy srcReg =>
        ⟨st.nextReg + 1, fun k ↦ if k = st.nextReg then st.mem srcReg else st.mem k⟩
      | .updateEntry r idx val => ⟨st.nextReg, fun k ↦ if k = r then
          (fun i ↦ if i = idx then evalScalarExpr st.mem val else st.mem k i) else st.mem k⟩
      | .kernelCallInPlace r =>
        ⟨st.nextReg, fun k ↦ if k = r then K_op (st.mem r) else st.mem k⟩ := by
  cases instr <;> rfl

@[simp, grind =] theorem execInstr_apply {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (st : OracleState N) (instr : OracleInstr N) :
    execInstr K_op u₀ st instr = match instr with
      | .allocKernelCall arg => ⟨st.nextReg + 1,
          fun k ↦ if k = st.nextReg then K_op (evalVecArg u₀ st.mem arg) else st.mem k⟩
      | .allocCopy srcReg =>
        ⟨st.nextReg + 1, fun k ↦ if k = st.nextReg then st.mem srcReg else st.mem k⟩
      | .updateEntry r idx val => ⟨st.nextReg, fun k ↦ if k = r then
          (fun i ↦ if i = idx then evalScalarExpr st.mem val else st.mem k i) else st.mem k⟩
      | .kernelCallInPlace r =>
        ⟨st.nextReg, fun k ↦ if k = r then K_op (st.mem r) else st.mem k⟩ := by
  cases instr <;> rfl

/-- Executes a `KernelOracleProgram N` using kernel evaluator `K_op` and input `u₀`. -/
def evalOracleProgram {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (prog : KernelOracleProgram N) : Fin N → ℝ :=
  (prog.instrs.foldl (execInstr K_op u₀) { nextReg := 1, mem := fun _ ↦ u₀ }).mem prog.outReg

/-- Unfolding lemma for `evalOracleProgram`. -/
theorem evalOracleProgram_def {N : ℕ} [NeZero N] (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (prog : KernelOracleProgram N) :
    evalOracleProgram K_op u₀ prog =
      (prog.instrs.foldl (execInstr K_op u₀) { nextReg := 1, mem := fun _ ↦ u₀ }).mem
        prog.outReg := by rfl

@[simp, grind =] theorem evalOracleProgram_apply {N : ℕ} [NeZero N]
    (K_op : (Fin N → ℝ) → (Fin N → ℝ)) (u₀ : Fin N → ℝ) (prog : KernelOracleProgram N)
    (i : Fin N) :
    evalOracleProgram K_op u₀ prog i =
      ((prog.instrs.foldl (execInstr K_op u₀) { nextReg := 1, mem := fun _ ↦ u₀ }).mem
        prog.outReg) i := by rfl

/-- Kernel call count of a single `OracleInstr N`. -/
def OracleInstr.kernelCalls {N : ℕ} : OracleInstr N → ℕ
  | .allocKernelCall _ => 1 | .allocCopy _ => 0
  | .updateEntry _ _ _ => 0 | .kernelCallInPlace _ => 1

/-- Unfolding lemma for `OracleInstr.kernelCalls`. -/
theorem OracleInstr.kernelCalls_def {N : ℕ} (instr : OracleInstr N) :
    instr.kernelCalls = match instr with
      | .allocKernelCall _ => 1 | .allocCopy _ => 0
      | .updateEntry _ _ _ => 0 | .kernelCallInPlace _ => 1 := by cases instr <;> rfl

@[simp, grind =] theorem OracleInstr.kernelCalls_apply {N : ℕ} (instr : OracleInstr N) :
    instr.kernelCalls = match instr with
      | .allocKernelCall _ => 1 | .allocCopy _ => 0
      | .updateEntry _ _ _ => 0 | .kernelCallInPlace _ => 1 := by cases instr <;> rfl

/-- Scalar arithmetic operation count of a single `OracleInstr N`. -/
def OracleInstr.scalarOps {N : ℕ} : OracleInstr N → ℕ
  | .allocKernelCall _ => 0 | .allocCopy _ => 0
  | .updateEntry _ _ val => val.opCount | .kernelCallInPlace _ => 0

/-- Unfolding lemma for `OracleInstr.scalarOps`. -/
theorem OracleInstr.scalarOps_def {N : ℕ} (instr : OracleInstr N) :
    instr.scalarOps = match instr with
      | .allocKernelCall _ => 0 | .allocCopy _ => 0
      | .updateEntry _ _ val => val.opCount | .kernelCallInPlace _ => 0 := by cases instr <;> rfl

@[simp, grind =] theorem OracleInstr.scalarOps_apply {N : ℕ} (instr : OracleInstr N) :
    instr.scalarOps = match instr with
      | .allocKernelCall _ => 0 | .allocCopy _ => 0
      | .updateEntry _ _ val => val.opCount | .kernelCallInPlace _ => 0 := by cases instr <;> rfl

/-- Auxiliary scalar storage allocated by a single `OracleInstr N`. -/
def OracleInstr.auxStorage (N : ℕ) : OracleInstr N → ℕ
  | .allocKernelCall _ => N | .allocCopy _ => N
  | .updateEntry _ _ _ => 0 | .kernelCallInPlace _ => 0

/-- Unfolding lemma for `OracleInstr.auxStorage`. -/
theorem OracleInstr.auxStorage_def (N : ℕ) (instr : OracleInstr N) :
    OracleInstr.auxStorage N instr = match instr with
      | .allocKernelCall _ => N | .allocCopy _ => N
      | .updateEntry _ _ _ => 0 | .kernelCallInPlace _ => 0 := by cases instr <;> rfl

@[simp, grind =] theorem OracleInstr.auxStorage_apply (N : ℕ) (instr : OracleInstr N) :
    OracleInstr.auxStorage N instr = match instr with
      | .allocKernelCall _ => N | .allocCopy _ => N
      | .updateEntry _ _ _ => 0 | .kernelCallInPlace _ => 0 := by cases instr <;> rfl

/-- Total number of kernel oracle evaluations performed by `prog`. -/
def KernelOracleProgram.kernelCallCount {N : ℕ} (prog : KernelOracleProgram N) : ℕ :=
  (prog.instrs.map OracleInstr.kernelCalls).sum

/-- Unfolding lemma for `KernelOracleProgram.kernelCallCount`. -/
theorem KernelOracleProgram.kernelCallCount_def {N : ℕ} (prog : KernelOracleProgram N) :
    prog.kernelCallCount = (prog.instrs.map OracleInstr.kernelCalls).sum := by rfl

@[simp, grind =] theorem KernelOracleProgram.kernelCallCount_apply {N : ℕ}
    (prog : KernelOracleProgram N) :
    prog.kernelCallCount = (prog.instrs.map OracleInstr.kernelCalls).sum := by rfl

/-- Total number of scalar arithmetic operations performed by `prog`. -/
def KernelOracleProgram.scalarOpCount {N : ℕ} (prog : KernelOracleProgram N) : ℕ :=
  (prog.instrs.map OracleInstr.scalarOps).sum

/-- Unfolding lemma for `KernelOracleProgram.scalarOpCount`. -/
theorem KernelOracleProgram.scalarOpCount_def {N : ℕ} (prog : KernelOracleProgram N) :
    prog.scalarOpCount = (prog.instrs.map OracleInstr.scalarOps).sum := by rfl

@[simp, grind =] theorem KernelOracleProgram.scalarOpCount_apply {N : ℕ}
    (prog : KernelOracleProgram N) :
    prog.scalarOpCount = (prog.instrs.map OracleInstr.scalarOps).sum := by rfl

/-- Total number of auxiliary scalar register entries allocated by `prog`. -/
def KernelOracleProgram.auxStorageCount {N : ℕ} (prog : KernelOracleProgram N) : ℕ :=
  (prog.instrs.map (OracleInstr.auxStorage N)).sum

/-- Unfolding lemma for `KernelOracleProgram.auxStorageCount`. -/
theorem KernelOracleProgram.auxStorageCount_def {N : ℕ} (prog : KernelOracleProgram N) :
    prog.auxStorageCount = (prog.instrs.map (OracleInstr.auxStorage N)).sum := by rfl

@[simp, grind =] theorem KernelOracleProgram.auxStorageCount_apply {N : ℕ}
    (prog : KernelOracleProgram N) :
    prog.auxStorageCount = (prog.instrs.map (OracleInstr.auxStorage N)).sum := by rfl

/-- Total operation cost of `prog` when each kernel evaluation takes `kernelCost` ops. -/
def KernelOracleProgram.totalOpCost {N : ℕ} (prog : KernelOracleProgram N)
    (kernelCost : ℕ) : ℕ :=
  prog.kernelCallCount * kernelCost + prog.scalarOpCount

/-- Unfolding lemma for `KernelOracleProgram.totalOpCost`. -/
theorem KernelOracleProgram.totalOpCost_def {N : ℕ} (prog : KernelOracleProgram N)
    (kernelCost : ℕ) :
    prog.totalOpCost kernelCost = prog.kernelCallCount * kernelCost + prog.scalarOpCount := by rfl

@[simp, grind =] theorem KernelOracleProgram.totalOpCost_apply {N : ℕ}
    (prog : KernelOracleProgram N) (kernelCost : ℕ) :
    prog.totalOpCost kernelCost = prog.kernelCallCount * kernelCost + prog.scalarOpCount := by rfl

/-- Straight-line kernel-oracle program implementing `dirichletAlgo`. -/
def dirichletOracleProgram {N : ℕ} [NeZero N] (αD : ℝ) : KernelOracleProgram N :=
  ⟨[.allocKernelCall .basis0, .allocKernelCall .input, .allocCopy 0,
    .updateEntry 3 0 (.sub (.mul (.const 2) (.get 0 0)) (.div (.get 2 0) (.get 1 0))),
    .kernelCallInPlace 3, .updateEntry 3 0 (.const αD)], 3⟩

/-- Unfolding lemma for `dirichletOracleProgram`. -/
theorem dirichletOracleProgram_def {N : ℕ} [NeZero N] (αD : ℝ) :
    dirichletOracleProgram (N := N) αD =
      ⟨[.allocKernelCall .basis0, .allocKernelCall .input, .allocCopy 0,
        .updateEntry 3 0 (.sub (.mul (.const 2) (.get 0 0)) (.div (.get 2 0) (.get 1 0))),
        .kernelCallInPlace 3, .updateEntry 3 0 (.const αD)], 3⟩ := by rfl

@[simp, grind =] theorem dirichletOracleProgram_instrs {N : ℕ} [NeZero N] (αD : ℝ) :
    (dirichletOracleProgram (N := N) αD).instrs =
      [.allocKernelCall .basis0, .allocKernelCall .input, .allocCopy 0,
       .updateEntry 3 0 (.sub (.mul (.const 2) (.get 0 0)) (.div (.get 2 0) (.get 1 0))),
       .kernelCallInPlace 3, .updateEntry 3 0 (.const αD)] := by rfl
@[simp, grind =] theorem dirichletOracleProgram_outReg {N : ℕ} [NeZero N] (αD : ℝ) :
    (dirichletOracleProgram (N := N) αD).outReg = 3 := by rfl

/-- Straight-line kernel-oracle program implementing `neumannAlgo`. -/
def neumannOracleProgram {N : ℕ} [NeZero N] (αN : ℝ) (c : Fin N → ℝ) :
    KernelOracleProgram N :=
  ⟨[.allocKernelCall .basis0, .allocKernelCall .input, .allocCopy 0,
    .updateEntry 3 0 (.sub (.mul (.const 2) (.get 0 0)) (.div (.get 2 0) (.get 1 0))),
    .allocKernelCall (.reg 3),
    .updateEntry 4 0 (.sub (.div (.const αN) (.const (c 0)))
      (.finsetSum (Finset.univ.erase 0)
        (fun k ↦ .mul (.div (.const (c k)) (.const (c 0))) (.get 4 k))))], 4⟩

/-- Unfolding lemma for `neumannOracleProgram`. -/
theorem neumannOracleProgram_def {N : ℕ} [NeZero N] (αN : ℝ) (c : Fin N → ℝ) :
    neumannOracleProgram αN c =
      ⟨[.allocKernelCall .basis0, .allocKernelCall .input, .allocCopy 0,
        .updateEntry 3 0 (.sub (.mul (.const 2) (.get 0 0)) (.div (.get 2 0) (.get 1 0))),
        .allocKernelCall (.reg 3),
        .updateEntry 4 0 (.sub (.div (.const αN) (.const (c 0)))
          (.finsetSum (Finset.univ.erase 0)
            (fun k ↦ .mul (.div (.const (c k)) (.const (c 0))) (.get 4 k))))], 4⟩ := by rfl

@[simp, grind =] theorem neumannOracleProgram_instrs {N : ℕ} [NeZero N] (αN : ℝ)
    (c : Fin N → ℝ) :
    (neumannOracleProgram αN c).instrs =
      [.allocKernelCall .basis0, .allocKernelCall .input, .allocCopy 0,
       .updateEntry 3 0 (.sub (.mul (.const 2) (.get 0 0)) (.div (.get 2 0) (.get 1 0))),
       .allocKernelCall (.reg 3),
       .updateEntry 4 0 (.sub (.div (.const αN) (.const (c 0)))
         (.finsetSum (Finset.univ.erase 0)
           (fun k ↦ .mul (.div (.const (c k)) (.const (c 0))) (.get 4 k))))] := by rfl
@[simp, grind =] theorem neumannOracleProgram_outReg {N : ℕ} [NeZero N] (αN : ℝ)
    (c : Fin N → ℝ) : (neumannOracleProgram αN c).outReg = 4 := by rfl

/-- Straight-line kernel-oracle program implementing `periodicAlgo`. -/
def periodicOracleProgram {N : ℕ} [NeZero N] (α β : ℝ) : KernelOracleProgram N :=
  let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  ⟨[.allocKernelCall .input,
    .updateEntry 1 0 (.add (.mul (.const α) (.get 1 0)) (.mul (.const β) (.get 1 lastIdx))),
    .updateEntry 1 lastIdx (.get 1 0)], 1⟩

/-- Unfolding lemma for `periodicOracleProgram`. -/
theorem periodicOracleProgram_def {N : ℕ} [NeZero N] (α β : ℝ) :
    periodicOracleProgram (N := N) α β =
      let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
      ⟨[.allocKernelCall .input,
        .updateEntry 1 0 (.add (.mul (.const α) (.get 1 0)) (.mul (.const β) (.get 1 lastIdx))),
        .updateEntry 1 lastIdx (.get 1 0)], 1⟩ := by rfl

@[simp, grind =] theorem periodicOracleProgram_instrs {N : ℕ} [NeZero N] (α β : ℝ) :
    (periodicOracleProgram (N := N) α β).instrs =
      let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
      [.allocKernelCall .input,
       .updateEntry 1 0 (.add (.mul (.const α) (.get 1 0)) (.mul (.const β) (.get 1 lastIdx))),
       .updateEntry 1 lastIdx (.get 1 0)] := by rfl
@[simp, grind =] theorem periodicOracleProgram_outReg {N : ℕ} [NeZero N] (α β : ℝ) :
    (periodicOracleProgram (N := N) α β).outReg = 1 := by rfl

/-- `dirichletOracleProgram` computes `dirichletAlgo` identically. -/
@[simp, grind =] theorem dirichletOracleProgram_eval {N : ℕ} [NeZero N]
    (K_op : (Fin N → ℝ) → (Fin N → ℝ)) (u₀ : Fin N → ℝ) (αD : ℝ) :
    evalOracleProgram K_op u₀ (dirichletOracleProgram αD) = dirichletAlgo K_op u₀ αD := by rfl

/-- `neumannOracleProgram` computes `neumannAlgo` identically. -/
@[simp, grind =] theorem neumannOracleProgram_eval {N : ℕ} [NeZero N]
    (K_op : (Fin N → ℝ) → (Fin N → ℝ)) (u₀ : Fin N → ℝ) (αN : ℝ) (c : Fin N → ℝ) :
    evalOracleProgram K_op u₀ (neumannOracleProgram αN c) = neumannAlgo K_op u₀ αN c := by rfl

/-- `periodicOracleProgram` computes `periodicAlgo` identically. -/
@[simp, grind =] theorem periodicOracleProgram_eval {N : ℕ} [NeZero N]
    (K_op : (Fin N → ℝ) → (Fin N → ℝ)) (u₀ : Fin N → ℝ) (α β : ℝ) :
    evalOracleProgram K_op u₀ (periodicOracleProgram α β) = periodicAlgo K_op u₀ α β := by
  ext i
  simp only [evalOracleProgram_apply, periodicOracleProgram_instrs, periodicOracleProgram_outReg,
    periodicAlgo_apply, List.foldl_cons, List.foldl_nil, execInstr_apply, evalVecArg_def,
    evalScalarExpr_add, evalScalarExpr_mul, evalScalarExpr_const, evalScalarExpr_get]
  by_cases hi0 : i = 0 <;>
    by_cases hiL : i = ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ <;> simp [hi0, hiL]

private theorem totalOpCost_le_of_bounds {N : ℕ} [NeZero N] (prog : KernelOracleProgram N)
    (C N_K : ℕ) (hNK : N ≤ C * N_K) (hCalls : prog.kernelCallCount ≤ 3)
    (hOps : prog.scalarOpCount ≤ 5 * N + 3) :
    prog.totalOpCost N_K ≤ (3 + 5 * C + 3) * N_K := by
  have hNpos : 1 ≤ N := NeZero.pos N
  have hNKpos : 1 ≤ N_K := by
    by_contra hlt; have h0 : N_K = 0 := by omega
    rw [h0, mul_zero] at hNK; omega
  rw [KernelOracleProgram.totalOpCost_def]
  have h1 : prog.kernelCallCount * N_K ≤ 3 * N_K := Nat.mul_le_mul_right N_K hCalls
  have h2 : 5 * N ≤ 5 * (C * N_K) := Nat.mul_le_mul_left 5 hNK
  have h3 : 3 ≤ 3 * N_K := by nlinarith
  nlinarith

/-- Complexity theorem for matrix-free kernel corrections: `dirichletOracleProgram` uses 3 kernel
calls, `≤ 3 * N + 3` scalar ops, `3 * N` aux scalars; `neumannOracleProgram` uses 3 kernel calls,
`≤ 5 * N + 3` scalar ops, `4 * N` aux scalars; `periodicOracleProgram` uses 1 kernel call, `≤ 3`
scalar ops, `N` aux scalars; and when `N ≤ C * N_K`, all take `≤ (3 + 5 * C + 3) * N_K` ops. -/
theorem theorem_alg_complexity {N : ℕ} [NeZero N] (αD αN α β : ℝ) (c : Fin N → ℝ) :
    let pD : KernelOracleProgram N := dirichletOracleProgram αD
    let pN : KernelOracleProgram N := neumannOracleProgram αN c
    let pP : KernelOracleProgram N := periodicOracleProgram α β
    (pD.kernelCallCount = 3 ∧ pD.kernelCallCount ≤ 3 ∧
      pD.scalarOpCount ≤ 3 * N + 3 ∧ pD.auxStorageCount = 3 * N) ∧
    (pN.kernelCallCount = 3 ∧ pN.kernelCallCount ≤ 3 ∧
      pN.scalarOpCount ≤ 5 * N + 3 ∧ pN.auxStorageCount = 4 * N) ∧
    (pP.kernelCallCount = 1 ∧ pP.kernelCallCount ≤ 3 ∧
      pP.scalarOpCount ≤ 3 ∧ pP.auxStorageCount = N) ∧
    (∀ C N_K : ℕ, N ≤ C * N_K →
      pD.totalOpCost N_K ≤ (3 + 5 * C + 3) * N_K ∧
      pN.totalOpCost N_K ≤ (3 + 5 * C + 3) * N_K ∧
      pP.totalOpCost N_K ≤ (3 + 5 * C + 3) * N_K) := by
  intro pD pN pP
  have hD_calls : pD.kernelCallCount = 3 := by rfl
  have hD_ops : pD.scalarOpCount = 3 := by rfl
  have hD_aux : pD.auxStorageCount = 3 * N := by
    simp only [pD, KernelOracleProgram.auxStorageCount_def, dirichletOracleProgram_instrs,
      OracleInstr.auxStorage_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hN_calls : pN.kernelCallCount = 3 := by rfl
  have hN_ops : pN.scalarOpCount ≤ 5 * N + 3 := by
    have hcard : (Finset.univ.erase (0 : Fin N)).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
    have h1 : N - 1 ≤ N := Nat.sub_le N 1
    dsimp only [pN]
    simp only [KernelOracleProgram.scalarOpCount_def, neumannOracleProgram_instrs,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, OracleInstr.scalarOps_apply,
      OracleScalarExpr.opCount_sub, OracleScalarExpr.opCount_mul, OracleScalarExpr.opCount_div,
      OracleScalarExpr.opCount_const, OracleScalarExpr.opCount_get,
      OracleScalarExpr.opCount_finsetSum]
    rw [Finset.sum_const, smul_eq_mul, hcard]
    have hN : 1 ≤ N := NeZero.pos N
    have h2 : (N - 1) * (1 + (1 + 0 + 0) + 0) ≤ N * 2 := Nat.mul_le_mul h1 (by decide)
    nlinarith
  have hN_aux : pN.auxStorageCount = 4 * N := by
    simp only [pN, KernelOracleProgram.auxStorageCount_def, neumannOracleProgram_instrs,
      OracleInstr.auxStorage_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hP_calls : pP.kernelCallCount = 1 := by rfl
  have hP_ops : pP.scalarOpCount = 3 := by rfl
  have hP_aux : pP.auxStorageCount = N := by simp [pP, periodicOracleProgram_instrs]
  exact ⟨⟨hD_calls, by omega, by omega, hD_aux⟩, ⟨hN_calls, by omega, hN_ops, hN_aux⟩,
    ⟨hP_calls, by omega, by omega, hP_aux⟩, fun C N_K hNK ↦
      ⟨totalOpCost_le_of_bounds pD C N_K hNK (by omega) (by omega),
       totalOpCost_le_of_bounds pN C N_K hNK (by omega) hN_ops,
       totalOpCost_le_of_bounds pP C N_K hNK (by omega) (by omega)⟩⟩

/-- Resolution independence across every positive grid resolution `N`: given any family of kernel
evaluators `K_op N`, the matrix-free algorithms enforce boundary conditions and maintain kernel
call count `≤ 3` uniformly across all resolutions `N`. -/
theorem algorithms_resolution_independent
    (K_op : ∀ (N : ℕ) [NeZero N], (Fin N → ℝ) → (Fin N → ℝ))
    (u₀ : ∀ (N : ℕ) [NeZero N], Fin N → ℝ)
    (αD αN α β : ℝ) (c : ∀ (N : ℕ) [NeZero N], Fin N → ℝ)
    (hc : ∀ (N : ℕ) [NeZero N], c N 0 ≠ 0) :
    ∀ (N : ℕ) [NeZero N],
      dirichletAlgo (K_op N) (u₀ N) αD 0 = αD ∧
      discreteNeumannOp (c N) (neumannAlgo (K_op N) (u₀ N) αN (c N)) = αN ∧
      periodicAlgo (K_op N) (u₀ N) α β 0 =
        periodicAlgo (K_op N) (u₀ N) α β ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ∧
      (dirichletOracleProgram (N := N) αD).kernelCallCount ≤ 3 ∧
      (neumannOracleProgram (N := N) αN (c N)).kernelCallCount ≤ 3 ∧
      (periodicOracleProgram (N := N) α β).kernelCallCount ≤ 3 := by
  intro N _; have h := theorem_alg_complexity (N := N) αD αN α β (c N)
  exact ⟨dirichletAlgo_bc (K_op N) (u₀ N) αD, neumannAlgo_bc (K_op N) (u₀ N) αN (c N) (hc N),
    periodicAlgo_bc (K_op N) (u₀ N) α β, h.1.2.1, h.2.1.2.1, h.2.2.1.2.1⟩

/-! ### 4. Multi-Layer BOON Architecture -/

/-- Boundary refinement mode for a single BOON layer. -/
inductive BOONLayerMode (N : ℕ) where
  | dirichlet (αD : ℝ) : BOONLayerMode N | neumann (αN : ℝ) (c : Fin N → ℝ) : BOONLayerMode N
  | periodic (α β : ℝ) : BOONLayerMode N

/-- Single BOON neural-operator layer pairing `kernelOp` with boundary mode `mode`. -/
structure BOONLayer (N : ℕ) where
  /-- Underlying kernel evaluation operator for the layer. -/
  kernelOp : (Fin N → ℝ) → (Fin N → ℝ)
  /-- Boundary refinement mode applied by the layer. -/
  mode : BOONLayerMode N

/-- Evaluates a single `BOONLayer` on an input vector `u`. -/
def evalBOONLayer {N : ℕ} [NeZero N] (layer : BOONLayer N) (u : Fin N → ℝ) : Fin N → ℝ :=
  match layer.mode with
  | .dirichlet αD => dirichletAlgo layer.kernelOp u αD
  | .neumann αN c => neumannAlgo layer.kernelOp u αN c
  | .periodic α β => periodicAlgo layer.kernelOp u α β

/-- Unfolding lemma for `evalBOONLayer`. -/
theorem evalBOONLayer_def {N : ℕ} [NeZero N] (layer : BOONLayer N) (u : Fin N → ℝ) :
    evalBOONLayer layer u = match layer.mode with
      | .dirichlet αD => dirichletAlgo layer.kernelOp u αD
      | .neumann αN c => neumannAlgo layer.kernelOp u αN c
      | .periodic α β => periodicAlgo layer.kernelOp u α β := by rfl

@[simp, grind =] theorem evalBOONLayer_apply {N : ℕ} [NeZero N] (layer : BOONLayer N)
    (u : Fin N → ℝ) (i : Fin N) :
    evalBOONLayer layer u i = (match layer.mode with
      | .dirichlet αD => dirichletAlgo layer.kernelOp u αD
      | .neumann αN c => neumannAlgo layer.kernelOp u αN c
      | .periodic α β => periodicAlgo layer.kernelOp u α β) i := by rfl

/-- Evaluates a concatenated stack of BOON layers with pointwise nonlinearity `σ` applied between
consecutive layers. -/
def evalBOONStack {N : ℕ} [NeZero N] (σ : ℝ → ℝ) :
    List (BOONLayer N) → (Fin N → ℝ) → (Fin N → ℝ)
  | [] => fun u ↦ u | [layer] => evalBOONLayer layer
  | layer :: rest => fun u ↦ evalBOONStack σ rest (fun i ↦ σ (evalBOONLayer layer u i))

/-- Unfolding lemma for `evalBOONStack`. -/
theorem evalBOONStack_def {N : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (layers : List (BOONLayer N)) (u : Fin N → ℝ) :
    evalBOONStack σ layers u = match layers with
      | [] => u | [layer] => evalBOONLayer layer u
      | layer :: next :: rest =>
        evalBOONStack σ (next :: rest) (fun i ↦ σ (evalBOONLayer layer u i)) := by
  cases layers with | nil => rfl | cons _ tl => cases tl <;> rfl

@[simp, grind =] theorem evalBOONStack_nil {N : ℕ} [NeZero N] (σ : ℝ → ℝ) (u : Fin N → ℝ) :
    evalBOONStack σ [] u = u := by rfl
@[simp, grind =] theorem evalBOONStack_singleton {N : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (layer : BOONLayer N) (u : Fin N → ℝ) :
    evalBOONStack σ [layer] u = evalBOONLayer layer u := by rfl
@[simp, grind =] theorem evalBOONStack_cons_cons {N : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (layer next : BOONLayer N) (rest : List (BOONLayer N)) (u : Fin N → ℝ) :
    evalBOONStack σ (layer :: next :: rest) u =
      evalBOONStack σ (next :: rest) (fun i ↦ σ (evalBOONLayer layer u i)) := by rfl

/-- Boundary satisfaction predicate corresponding to a `BOONLayerMode`. -/
def BOONLayerMode.SatisfiesBC {N : ℕ} [NeZero N] (mode : BOONLayerMode N)
    (u : Fin N → ℝ) : Prop :=
  match mode with
  | .dirichlet αD => u 0 = αD
  | .neumann αN c => c 0 ≠ 0 → discreteNeumannOp c u = αN
  | .periodic _ _ => u 0 = u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩

/-- Unfolding lemma for `BOONLayerMode.SatisfiesBC`. -/
theorem BOONLayerMode.satisfiesBC_def {N : ℕ} [NeZero N] (mode : BOONLayerMode N)
    (u : Fin N → ℝ) :
    mode.SatisfiesBC u ↔ match mode with
      | .dirichlet αD => u 0 = αD
      | .neumann αN c => c 0 ≠ 0 → discreteNeumannOp c u = αN
      | .periodic _ _ => u 0 = u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := Iff.rfl

@[simp, grind =] theorem BOONLayerMode.satisfiesBC_iff {N : ℕ} [NeZero N]
    (mode : BOONLayerMode N) (u : Fin N → ℝ) :
    mode.SatisfiesBC u ↔ match mode with
      | .dirichlet αD => u 0 = αD
      | .neumann αN c => c 0 ≠ 0 → discreteNeumannOp c u = αN
      | .periodic _ _ => u 0 = u ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := Iff.rfl

private theorem evalBOONLayer_satisfies_bc {N : ℕ} [NeZero N] (layer : BOONLayer N)
    (u : Fin N → ℝ) : layer.mode.SatisfiesBC (evalBOONLayer layer u) := by
  rcases layer with ⟨K_op, mode⟩
  cases mode with
  | dirichlet αD => simp [evalBOONLayer_def, BOONLayerMode.satisfiesBC_def]
  | neumann αN c => intro hc0; exact neumannAlgo_bc K_op u αN c hc0
  | periodic α β => exact periodicAlgo_bc K_op u α β

private theorem evalBOONStack_append_singleton {N : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (layers : List (BOONLayer N)) (lastLayer : BOONLayer N) (u₀ : Fin N → ℝ) :
    ∃ uPrev : Fin N → ℝ,
      evalBOONStack σ (layers ++ [lastLayer]) u₀ = evalBOONLayer lastLayer uPrev := by
  induction layers generalizing u₀ with
  | nil => exact ⟨u₀, rfl⟩
  | cons head tail ih =>
    have hne : tail ++ [lastLayer] ≠ [] := List.append_ne_nil_of_right_ne_nil tail (by simp)
    have hcons : evalBOONStack σ (head :: (tail ++ [lastLayer])) u₀ =
        evalBOONStack σ (tail ++ [lastLayer]) (fun i ↦ σ (evalBOONLayer head u₀ i)) := by
      cases htail : tail ++ [lastLayer] with
      | nil => exact absurd htail hne | cons x xs => rw [evalBOONStack_cons_cons]
    rw [List.cons_append, hcons]; exact ih (fun i ↦ σ (evalBOONLayer head u₀ i))

/-- Any non-empty concatenated BOON stack with arbitrary intermediate pointwise nonlinearity `σ`
enforces the boundary condition of its final layer. -/
theorem boonStack_satisfies_bc {N : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (layers : List (BOONLayer N)) (lastLayer : BOONLayer N) (u₀ : Fin N → ℝ) :
    lastLayer.mode.SatisfiesBC (evalBOONStack σ (layers ++ [lastLayer]) u₀) := by
  obtain ⟨uPrev, hu⟩ := evalBOONStack_append_singleton σ layers lastLayer u₀
  rw [hu]; exact evalBOONLayer_satisfies_bc lastLayer uPrev

/-- Multi-layer BOON stack ending in a Dirichlet layer enforces `u 0 = αD`. -/
theorem boonStack_dirichlet_bc {N : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (layers : List (BOONLayer N)) (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (αD : ℝ) (u₀ : Fin N → ℝ) :
    evalBOONStack σ (layers ++ [⟨K_op, .dirichlet αD⟩]) u₀ 0 = αD :=
  boonStack_satisfies_bc σ layers ⟨K_op, .dirichlet αD⟩ u₀

/-- Multi-layer BOON stack ending in a Neumann layer enforces `discreteNeumannOp c u = αN`. -/
theorem boonStack_neumann_bc {N : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (layers : List (BOONLayer N)) (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (αN : ℝ) (c : Fin N → ℝ) (hc0 : c 0 ≠ 0) (u₀ : Fin N → ℝ) :
    discreteNeumannOp c (evalBOONStack σ (layers ++ [⟨K_op, .neumann αN c⟩]) u₀) = αN :=
  boonStack_satisfies_bc σ layers ⟨K_op, .neumann αN c⟩ u₀ hc0

/-- Multi-layer BOON stack ending in a periodic layer enforces equal endpoint values. -/
theorem boonStack_periodic_bc {N : ℕ} [NeZero N] (σ : ℝ → ℝ)
    (layers : List (BOONLayer N)) (K_op : (Fin N → ℝ) → (Fin N → ℝ))
    (α β : ℝ) (u₀ : Fin N → ℝ) :
    evalBOONStack σ (layers ++ [⟨K_op, .periodic α β⟩]) u₀ 0 =
      evalBOONStack σ (layers ++ [⟨K_op, .periodic α β⟩]) u₀
        ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ :=
  boonStack_satisfies_bc σ layers ⟨K_op, .periodic α β⟩ u₀

/-! ### 5. Appendix Display Counterexample and Non-Degenerate Witness -/

/-- Counterexample showing that retaining the extraneous factor `yHat 0` in the appendix
Neumann display violates the discrete Neumann condition when `K 0 0 * u₀ 0 ≠ 1`, whereas
`neumannAlgo` satisfies it. -/
theorem neumann_appendix_display_counterexample :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let u₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let αN : ℝ := 1
    let yTilde : Fin 2 → ℝ := fun i ↦
      if i = 0 then 2 * u₀ 0 - (K *ᵥ u₀) 0 / (K *ᵥ Pi.single 0 1) 0 else u₀ i
    let yHat : Fin 2 → ℝ := K *ᵥ yTilde
    let uDisplay : Fin 2 → ℝ := fun i ↦
      if i = 0 then (αN / c 0) * yHat 0 - ∑ k ∈ Finset.univ.erase 0, (c k / c 0) * yHat k
      else yHat i
    discreteNeumannOp c uDisplay ≠ αN ∧
      discreteNeumannOp c (neumannAlgo (K *ᵥ ·) u₀ αN c) = αN := by
  intro K u₀ c αN yTilde yHat uDisplay
  refine ⟨?_, neumannAlgo_bc _ u₀ αN c (by norm_num [c])⟩
  have hy0 : yHat 0 = 2 := by simp [yHat, yTilde, K, Matrix.mulVec, dotProduct, u₀]; norm_num
  have hy1 : yHat 1 = 0 := by simp [yHat, yTilde, K, Matrix.mulVec, dotProduct, u₀]
  have hdisp : discreteNeumannOp c uDisplay = 2 := by
    rw [discreteNeumannOp_eq_add_erase]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    simp [herase, uDisplay, c, αN, hy0, hy1]
  norm_num [hdisp, αN]

/-- Non-degenerate `3 × 3` dense kernel witness verifying joint satisfiability of Dirichlet,
two-endpoint Dirichlet, Neumann, periodic, matrix-free equivalences, and multi-layer nonlinear
BOON stack guarantees. -/
theorem benchmark_nondegenerate_witness :
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then (i.val : ℝ) + 2 else 1
    let u₀ : Fin 3 → ℝ := fun i ↦ (i.val : ℝ) + 2
    let c : Fin 3 → ℝ := fun i ↦ if i = 0 then -3 / 2 else if i = 1 then 2 else -1 / 2
    dirichletAlgo (K *ᵥ ·) u₀ 7 = (dirichletCorrectedKernel K (7 / 2)) *ᵥ u₀ ∧
    ((dirichletCorrectedKernel K (7 / 2)) *ᵥ u₀) 0 = 7 ∧
    ((dirichletTwoEndpointKernel (by omega : 2 ≤ 3) K (7 / 2) (9 / 4)) *ᵥ u₀) 0 = 7 ∧
    ((dirichletTwoEndpointKernel (by omega : 2 ≤ 3) K (7 / 2) (9 / 4)) *ᵥ u₀)
      ⟨2, by omega⟩ = 9 ∧
    neumannAlgo (K *ᵥ ·) u₀ 4 c = (neumannCorrectedKernel K (4 / (c 0 * u₀ 0)) c) *ᵥ u₀ ∧
    discreteNeumannOp c ((neumannCorrectedKernel K (4 / (c 0 * u₀ 0)) c) *ᵥ u₀) = 4 ∧
    ((periodicCorrectedKernel K (1 / 2) (1 / 2)) *ᵥ u₀) 0 =
      ((periodicCorrectedKernel K (1 / 2) (1 / 2)) *ᵥ u₀) ⟨2, by omega⟩ ∧
    evalBOONStack (fun x ↦ x ^ 2)
      [⟨(K *ᵥ ·), .periodic (1 / 2) (1 / 2)⟩, ⟨(K *ᵥ ·), .dirichlet 7⟩] u₀ 0 = 7 := by
  intro K u₀ c
  have hK0 : K 0 0 ≠ 0 := by norm_num [K]
  have hDet : K 0 0 * K ⟨2, by omega⟩ ⟨2, by omega⟩ -
      K 0 ⟨2, by omega⟩ * K ⟨2, by omega⟩ 0 ≠ 0 := by norm_num [K]
  have hc0 : c 0 ≠ 0 := by norm_num [c]
  have hu0 : u₀ 0 ≠ 0 := by norm_num [u₀]
  have hDirEq := dirichletAlgo_eq_mulVec K u₀ 2 7 hK0 (by norm_num) (by norm_num [u₀])
  have hDir := lemma_dirichlet K u₀ 2 7 hK0 (by norm_num) (by norm_num [u₀])
  have hTwo := dirichletTwoEndpoint_bdy (by omega : 2 ≤ 3) K u₀ 2 4 7 9
    hK0 hDet (by norm_num) (by norm_num) (by norm_num [u₀]) (by norm_num [u₀])
  have hNeuEq := neumannAlgo_eq_mulVec K u₀ 4 c hK0 hc0 hu0
  have hNeu := (lemma_neumann K c u₀ 4 (4 / (c 0 * u₀ 0)) hK0 hc0 hu0 rfl).2.2
  have hPer := lemma_periodic (by omega : 2 ≤ 3) K (1 / 2) (1 / 2) u₀
  have hStack := boonStack_dirichlet_bc (fun x : ℝ ↦ x ^ 2)
    [⟨(K *ᵥ ·), .periodic (1 / 2) (1 / 2)⟩] (K *ᵥ ·) 7 u₀
  exact ⟨hDirEq, hDir, hTwo.1, hTwo.2, hNeuEq, hNeu, hPer, hStack⟩

end Papers.arxiv_2212_07477
