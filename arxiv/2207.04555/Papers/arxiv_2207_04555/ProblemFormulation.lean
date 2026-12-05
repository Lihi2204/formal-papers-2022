module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rogozin, Demyan Yarmoshik, Ksenia
   Kopylova, Alexander Gasnikov, "Decentralized Strongly-Convex Optimization with Affine
   Constraints: Primal and Dual Approaches", arXiv:2207.04555, https://arxiv.org/abs/2207.04555,
   DOI: https://doi.org/10.1007/978-3-031-22990-9_7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Decentralized Optimization Problem Formulation, Mixing Matrices, and Consensus Lifting

Problem setup, smoothness and strong-convexity assumptions on local node objectives,
graph-compatible mixing matrices (including the combinatorial graph Laplacian), and equivalence
between the original decentralized problem and the Kronecker-lifted consensus problem
(`arXiv:2207.04555`, Section 3).

## Main declarations

* `Papers.arxiv_2207_04555.StackedVec`, `Papers.arxiv_2207_04555.stackVec`,
  `Papers.arxiv_2207_04555.unstackVec`.
* `Papers.arxiv_2207_04555.IsSmoothStronglyConvexObj`,
  `Papers.arxiv_2207_04555.IsMixingMatrix`,
  `Papers.arxiv_2207_04555.lapMatrix_isMixingMatrix`.
* `Papers.arxiv_2207_04555.liftedObj`, `Papers.arxiv_2207_04555.liftedGrad`,
  `Papers.arxiv_2207_04555.commMatrix`, `Papers.arxiv_2207_04555.constraintMatrix`,
  `Papers.arxiv_2207_04555.liftedObj_strongConvexOn`,
  `Papers.arxiv_2207_04555.liftedObj_hasLipschitzGrad`,
  `Papers.arxiv_2207_04555.commMatrix_toEuclideanLin_eq_zero_iff`,
  `Papers.arxiv_2207_04555.constraintMatrix_toEuclideanLin_eq_zero_iff`,
  `Papers.arxiv_2207_04555.lifted_problem_equiv_initial`.

## Source correspondence

* `main.tex` (,
  `\eqref{eq:problem_initial}`, , `\eqref{eq:laplacian}`,
  `\eqref{eq:problem_constraints}`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix SimpleGraph Set
open scoped InnerProductSpace Kronecker

namespace Papers.arxiv_2207_04555

private lemma ofLp_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin]

/-! ### 1. Stacked Network Carrier `col(x_1, ..., x_m) ∈ ℝ^{md}` -/

section StackedCarrier

/-- Canonical Hilbert carrier `\mathbb{R}^{md}` for stacked node vectors
`\mathrm{col}(x_1, \dots, x_m)`. -/
abbrev StackedVec (m d : ℕ) : Type := EuclideanSpace ℝ (Fin m × Fin d)

/-- Stack `m` local vectors `x_i ∈ \mathbb{R}^d` into `\mathrm{col}(x_1, \dots, x_m)`. -/
def stackVec {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) : StackedVec m d :=
  WithLp.toLp 2 fun p : Fin m × Fin d ↦ (x p.1).ofLp p.2

/-- Extract the `i`-th local block `x_i ∈ \mathbb{R}^d` from a stacked vector
`x ∈ \mathbb{R}^{md}`. -/
def unstackVec {m d : ℕ} (x : StackedVec m d) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ x.ofLp (i, j)

@[simp] theorem unstackVec_stackVec {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    unstackVec (stackVec x) i = x i := by
  ext j; rfl

@[simp] theorem stackVec_unstackVec {m d : ℕ} (x : StackedVec m d) :
    stackVec (unstackVec x) = x := by
  ext ⟨i, j⟩; rfl

@[simp] theorem unstackVec_zero {m d : ℕ} (i : Fin m) :
    unstackVec (0 : StackedVec m d) i = 0 := by
  ext j; rfl

@[simp] theorem unstackVec_add {m d : ℕ} (x y : StackedVec m d) (i : Fin m) :
    unstackVec (x + y) i = unstackVec x i + unstackVec y i := by
  ext j; rfl

@[simp] theorem unstackVec_sub {m d : ℕ} (x y : StackedVec m d) (i : Fin m) :
    unstackVec (x - y) i = unstackVec x i - unstackVec y i := by
  ext j; rfl

@[simp] theorem unstackVec_smul {m d : ℕ} (c : ℝ) (x : StackedVec m d) (i : Fin m) :
    unstackVec (c • x) i = c • unstackVec x i := by
  ext j; rfl

/-- Pythagorean norm identity `‖x‖^2 = ∑_{i=1}^m ‖x_i‖^2` on `StackedVec m d`. -/
theorem norm_sq_eq_sum_unstackVec {m d : ℕ} (x : StackedVec m d) :
    ‖x‖ ^ 2 = ∑ i : Fin m, ‖unstackVec x i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, unstackVec]

/-- Block inner product identity `⟪x, y⟫ = ∑_{i=1}^m ⟪x_i, y_i⟫` on `StackedVec m d`. -/
theorem inner_eq_sum_unstackVec {m d : ℕ} (x y : StackedVec m d) :
    ⟪x, y⟫_ℝ = ∑ i : Fin m, ⟪unstackVec x i, unstackVec y i⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_prod_type, unstackVec]

/-- Constant block embedding `x_0 ↦ \mathrm{col}(x_0, \dots, x_0)` has norm `√m * ‖x_0‖`. -/
theorem norm_stackVec_const_sq {m d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖stackVec (fun _ : Fin m ↦ x₀)‖ ^ 2 = (m : ℝ) * ‖x₀‖ ^ 2 := by
  rw [norm_sq_eq_sum_unstackVec]
  simp

end StackedCarrier

/-! ### 2. Local Objective Assumptions and Network Mixing Matrices (Assumptions 1 & 2) -/

section Assumptions

/-- **Assumption 1 (`main.tex:122`)**: each local objective `f_i : ℝ^d → ℝ` is differentiable,
`μ`-strongly convex, and `L`-smooth with gradient `g_i` (`0 < μ ≤ L`). -/
def IsSmoothStronglyConvexObj {m d : ℕ} (μ L : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < μ ∧ μ ≤ L ∧ ∀ i : Fin m,
    StrongConvexOn Set.univ μ (f i) ∧ TauCeti.HasLipschitzGrad L (f i) (g i)

theorem isSmoothStronglyConvexObj_def {m d : ℕ} (μ L : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsSmoothStronglyConvexObj μ L f g = (0 < μ ∧ μ ≤ L ∧ ∀ i : Fin m,
      StrongConvexOn Set.univ μ (f i) ∧ TauCeti.HasLipschitzGrad L (f i) (g i)) := rfl

/-- **Assumption 2 (, `main.tex:131`)**: `W ∈ ℝ^{m × m}` is symmetric
PSD, respects the edges of `G`, and satisfies `\ker W = \mathrm{span}\{\mathbf{1}\}`. -/
def IsMixingMatrix {m : ℕ} (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  W.PosSemidef ∧
    (∀ i j : Fin m, i ≠ j → ¬ G.Adj i j → W i j = 0) ∧
    (∀ v : Fin m → ℝ, W *ᵥ v = 0 ↔ ∀ i j : Fin m, v i = v j)

theorem isMixingMatrix_def {m : ℕ} (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) :
    IsMixingMatrix G W = (W.PosSemidef ∧
      (∀ i j : Fin m, i ≠ j → ¬ G.Adj i j → W i j = 0) ∧
      (∀ v : Fin m → ℝ, W *ᵥ v = 0 ↔ ∀ i j : Fin m, v i = v j)) := rfl

/-- **Graph Laplacian (`\eqref{eq:laplacian}`, `main.tex:139`)**: for any connected simple graph `G`
on `Fin m`, `G.lapMatrix ℝ` satisfies Assumption 2 (`IsMixingMatrix G (G.lapMatrix ℝ)`). -/
theorem lapMatrix_isMixingMatrix {m : ℕ} {G : SimpleGraph (Fin m)} (hG : G.Connected) :
    let _ := Classical.decRel G.Adj
    IsMixingMatrix G (G.lapMatrix ℝ) := by
  classical
  refine ⟨SimpleGraph.posSemidef_lapMatrix ℝ G, ?_, ?_⟩
  · intro i j hij hadj
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hij, hadj]
  · intro v
    rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    exact ⟨fun h i j ↦ h i j (hG.preconnected i j), fun h i j _ ↦ h i j⟩

/-- On a connected graph with `2 ≤ m` vertices, any mixing matrix `W` is nonzero and has a
nonzero kernel vector (namely the all-ones vector `\mathbf{1}`). -/
theorem isMixingMatrix_ne_zero_and_ker {m : ℕ} (hm : 2 ≤ m) {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsMixingMatrix G W) :
    W ≠ 0 ∧ ∃ u : EuclideanSpace ℝ (Fin m), u ≠ 0 ∧ W.toEuclideanLin u = 0 := by
  have hm0 : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm0⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  refine ⟨?_, ⟨WithLp.toLp 2 fun _ : Fin m ↦ 1, ?_, ?_⟩⟩
  · intro h0
    have hall : ∀ i j : Fin m, (if i = i0 then (1 : ℝ) else 0) = if j = i0 then 1 else 0 :=
      (hW.2.2 _).1 (by rw [h0, zero_mulVec])
    have h := hall i1 i0
    simp [Fin.ext_iff, i0, i1] at h
  · intro h0
    have h := congrFun (congrArg WithLp.ofLp h0) i0
    simp at h
  · ext i
    exact congrFun ((hW.2.2 fun _ ↦ 1).2 fun _ _ ↦ rfl) i

end Assumptions

/-! ### 3. Lifted Consensus Problem (`\eqref{eq:problem_constraints}`) and Equivalence -/

section LiftedProblem

/-- Lifted global objective `F(\mathbf{x}) = \sum_{i=1}^m f_i(x_i)` on `StackedVec m d`. -/
def liftedObj {m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : StackedVec m d) : ℝ :=
  ∑ i : Fin m, f i (unstackVec x i)

theorem liftedObj_def {m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : StackedVec m d) :
    liftedObj f x = ∑ i : Fin m, f i (unstackVec x i) := rfl

@[simp] theorem liftedObj_stackVec {m d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    liftedObj f (stackVec x) = ∑ i : Fin m, f i (x i) := by
  simp [liftedObj_def]

/-- Lifted gradient `\nabla F(\mathbf{x}) = \mathrm{col}(\nabla f_1(x_1), \dots, \nabla f_m(x_m))`.
-/
def liftedGrad {m d : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : StackedVec m d) : StackedVec m d :=
  stackVec fun i ↦ g i (unstackVec x i)

theorem liftedGrad_def {m d : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : StackedVec m d) :
    liftedGrad g x = stackVec fun i ↦ g i (unstackVec x i) := rfl

/-- Kronecker consensus matrix `\mathbf{W} = W \otimes I_d`. -/
def commMatrix {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (d : ℕ) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem commMatrix_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (d : ℕ) :
    commMatrix W d = W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Kronecker block-constraint matrix `\mathbf{B} = I_m \otimes B`. -/
def constraintMatrix (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) :
    Matrix (Fin m × Fin p) (Fin m × Fin d) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B

theorem constraintMatrix_def (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) :
    constraintMatrix m B = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B := rfl

/-- Block action of `\mathbf{W} = W \otimes I_d` on `StackedVec m d`. -/
theorem unstackVec_commMatrix_toEuclideanLin {m d : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (x : StackedVec m d) (i : Fin m) :
    unstackVec ((commMatrix W d).toEuclideanLin x) i = ∑ j : Fin m, W i j • unstackVec x j := by
  ext k
  rw [unstackVec, ofLp_toEuclideanLin_apply]
  simp only [commMatrix_def, mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unstackVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'; simp [Ne.symm hk']
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Block action of `\mathbf{B} = I_m \otimes B` on `StackedVec m d`. -/
theorem unstackVec_constraintMatrix_toEuclideanLin {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (x : StackedVec m d) (i : Fin m) :
    unstackVec ((constraintMatrix m B).toEuclideanLin x) i = B.toEuclideanLin (unstackVec x i) := by
  ext k
  rw [unstackVec, ofLp_toEuclideanLin_apply, ofLp_toEuclideanLin_apply]
  simp only [constraintMatrix_def, mulVec, dotProduct, kronecker_apply,
    Fintype.sum_prod_type, unstackVec]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'; simp [Ne.symm hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Consensus equivalence (`main.tex:149`): under Assumption 2 (`IsMixingMatrix G W`),
`\mathbf{W}\mathbf{x} = 0` iff `x_1 = \dots = x_m`. -/
theorem commMatrix_toEuclideanLin_eq_zero_iff {m d : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsMixingMatrix G W) (x : StackedVec m d) :
    (commMatrix W d).toEuclideanLin x = 0 ↔
      ∀ i j : Fin m, unstackVec x i = unstackVec x j := by
  constructor
  · intro h0 i j
    ext k
    have hv : W *ᵥ (fun r : Fin m ↦ (unstackVec x r).ofLp k) = 0 := by
      ext r
      have hr := congrFun (congrArg WithLp.ofLp (congrArg (fun z ↦ unstackVec z r) h0)) k
      rw [unstackVec_commMatrix_toEuclideanLin, unstackVec_zero] at hr
      simpa [mulVec, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul] using hr
    exact (hW.2.2 _).1 hv i j
  · intro hall
    ext ⟨i, k⟩
    have hv : W *ᵥ (fun r : Fin m ↦ (unstackVec x r).ofLp k) = 0 :=
      (hW.2.2 _).2 fun r s ↦ congrFun (congrArg WithLp.ofLp (hall r s)) k
    have hi : (W *ᵥ fun r ↦ (unstackVec x r).ofLp k) i = 0 := congrFun hv i
    have hr := congrFun (congrArg WithLp.ofLp (unstackVec_commMatrix_toEuclideanLin W x i)) k
    simp only [unstackVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hr
    simpa [mulVec, dotProduct] using hr.trans hi

/-- Local affine feasibility equivalence: `\mathbf{B}\mathbf{x} = 0` iff `B x_i = 0` for all `i`. -/
theorem constraintMatrix_toEuclideanLin_eq_zero_iff {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (x : StackedVec m d) :
    (constraintMatrix m B).toEuclideanLin x = 0 ↔
      ∀ i : Fin m, B.toEuclideanLin (unstackVec x i) = 0 := by
  constructor
  · intro h0 i
    have hi := congrArg (fun z ↦ unstackVec z i) h0
    rwa [unstackVec_constraintMatrix_toEuclideanLin, unstackVec_zero] at hi
  · intro hall
    ext ⟨i, k⟩
    have hi := congrFun (congrArg WithLp.ofLp (hall i)) k
    rw [← unstackVec_constraintMatrix_toEuclideanLin] at hi
    exact hi

/-- `liftedObj f` is `μ`-strongly convex on `Set.univ` whenever each `f_i` is
`μ`-strongly convex. -/
theorem liftedObj_strongConvexOn {m d : ℕ} {μ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ μ (f i)) :
    StrongConvexOn Set.univ μ (liftedObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [liftedObj_def, unstackVec_add, unstackVec_smul, norm_sq_eq_sum_unstackVec,
    unstackVec_sub, smul_eq_mul]
  calc ∑ i : Fin m, f i (a • unstackVec x i + b • unstackVec y i)
      ≤ ∑ i : Fin m, (a * f i (unstackVec x i) + b * f i (unstackVec y i) -
          a * b * (μ / 2 * ‖unstackVec x i - unstackVec y i‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := (hconv i).2 (mem_univ (unstackVec x i)) (mem_univ (unstackVec y i)) ha hb hab
        simpa only [smul_eq_mul] using hi
    _ = a * ∑ i : Fin m, f i (unstackVec x i) + b * ∑ i : Fin m, f i (unstackVec y i) -
          a * b * (μ / 2 * ∑ i : Fin m, ‖unstackVec x i - unstackVec y i‖ ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- `liftedObj f` has `L`-Lipschitz gradient `liftedGrad g` whenever each `(f_i, g_i)` is
`L`-smooth. -/
theorem liftedObj_hasLipschitzGrad {m d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : ∀ i : Fin m, TauCeti.HasLipschitzGrad L (f i) (g i)) :
    TauCeti.HasLipschitzGrad L (liftedObj f) (liftedGrad g) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hterm : ∀ i : Fin m, HasFDerivAt (fun z : StackedVec m d ↦ f i (unstackVec z i))
        (innerSL ℝ (stackVec fun r ↦ if r = i then g i (unstackVec x i) else 0)) x := fun i ↦ by
      let projLM : StackedVec m d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
        { toFun := fun z ↦ unstackVec z i
          map_add' := fun u v ↦ unstackVec_add u v i
          map_smul' := fun c u ↦ unstackVec_smul c u i }
      let proj : StackedVec m d →L[ℝ] EuclideanSpace ℝ (Fin d) := projLM.toContinuousLinearMap
      have hdf : HasFDerivAt (f i) (innerSL ℝ (g i (unstackVec x i))) (unstackVec x i) :=
        (hsmooth i).hasFDerivAt (unstackVec x i)
      refine (hdf.comp x (ContinuousLinearMap.hasFDerivAt proj)).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_eq_sum_unstackVec,
        unstackVec_stackVec]
      rw [Finset.sum_eq_single i]
      · simp [proj, projLM]
      · intro r _ hr; simp [hr]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum : ∀ s : Finset (Fin m),
        HasFDerivAt (fun z : StackedVec m d ↦ ∑ i ∈ s, f i (unstackVec z i))
          (∑ i ∈ s, innerSL ℝ (stackVec fun r ↦ if r = i then g i (unstackVec x i) else 0)) x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using (hasFDerivAt_const (0 : ℝ) x)
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    refine (hsum Finset.univ).congr_fderiv ?_
    ext v
    simp only [sum_apply, innerSL_apply_apply, inner_eq_sum_unstackVec,
      liftedGrad_def, unstackVec_stackVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hr; simp [hr]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hsq : ‖liftedGrad g x - liftedGrad g y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
      rw [norm_sq_eq_sum_unstackVec, mul_pow, norm_sq_eq_sum_unstackVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [liftedGrad_def, unstackVec_sub, unstackVec_stackVec]
      have hlip := (hsmooth i).lipschitz (unstackVec x i) (unstackVec y i)
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).2 hlip
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).1 hsq

/-- **Exact equivalence between `\eqref{eq:problem_initial}` and `\eqref{eq:problem_constraints}`**:
under Assumption 2 (`IsMixingMatrix G W`) and `0 < m`, `x : StackedVec m d` is an optimal feasible
point of `\eqref{eq:problem_constraints}` iff `x = stackVec (fun _ ↦ x₀)` for an optimal feasible
point `x₀` of `\eqref{eq:problem_initial}`. -/
theorem lifted_problem_equiv_initial {m p d : ℕ} (hm : 0 < m) {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsMixingMatrix G W) (B : Matrix (Fin p) (Fin d) ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : StackedVec m d) :
    ((commMatrix W d).toEuclideanLin x = 0 ∧
      (constraintMatrix m B).toEuclideanLin x = 0 ∧
      IsMinOn (liftedObj f)
        {z : StackedVec m d | (commMatrix W d).toEuclideanLin z = 0 ∧
          (constraintMatrix m B).toEuclideanLin z = 0} x) ↔
    ∃ x₀ : EuclideanSpace ℝ (Fin d),
      x = stackVec (fun _ ↦ x₀) ∧
      B.toEuclideanLin x₀ = 0 ∧
      IsMinOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin m, f i u)
        {u : EuclideanSpace ℝ (Fin d) | B.toEuclideanLin u = 0} x₀ := by
  let i0 : Fin m := ⟨0, hm⟩
  constructor
  · rintro ⟨hcomm, hcons, hmin⟩
    have hall_eq := (commMatrix_toEuclideanLin_eq_zero_iff hW x).1 hcomm
    have hall_B := (constraintMatrix_toEuclideanLin_eq_zero_iff B x).1 hcons
    refine ⟨unstackVec x i0, ?_, hall_B i0, fun u hu ↦ ?_⟩
    · ext ⟨i, j⟩
      have hi := congrFun (congrArg WithLp.ofLp (hall_eq i i0)) j
      simpa [stackVec, unstackVec] using hi
    · let zu : StackedVec m d := stackVec fun _ ↦ u
      have hzu_comm : (commMatrix W d).toEuclideanLin zu = 0 :=
        (commMatrix_toEuclideanLin_eq_zero_iff hW zu).2 fun _ _ ↦ by simp [zu]
      have hzu_cons : (constraintMatrix m B).toEuclideanLin zu = 0 :=
        (constraintMatrix_toEuclideanLin_eq_zero_iff B zu).2 fun _ ↦ by simpa [zu] using hu
      have hle := hmin ⟨hzu_comm, hzu_cons⟩
      change liftedObj f x ≤ liftedObj f zu at hle
      rw [liftedObj_stackVec] at hle
      have hx_val : liftedObj f x = ∑ i : Fin m, f i (unstackVec x i0) := by
        rw [liftedObj_def]; refine Finset.sum_congr rfl fun i _ ↦ by rw [hall_eq i i0]
      rw [hx_val] at hle
      exact hle
  · rintro ⟨x₀, rfl, hBx₀, hmin₀⟩
    have hcomm : (commMatrix W d).toEuclideanLin (stackVec fun _ ↦ x₀) = 0 :=
      (commMatrix_toEuclideanLin_eq_zero_iff hW _).2 fun _ _ ↦ by simp
    have hcons : (constraintMatrix m B).toEuclideanLin (stackVec fun _ ↦ x₀) = 0 :=
      (constraintMatrix_toEuclideanLin_eq_zero_iff B _).2 fun _ ↦ by simpa using hBx₀
    refine ⟨hcomm, hcons, fun z ⟨hz_comm, hz_cons⟩ ↦ ?_⟩
    have hall_eq := (commMatrix_toEuclideanLin_eq_zero_iff hW z).1 hz_comm
    have hall_B := (constraintMatrix_toEuclideanLin_eq_zero_iff B z).1 hz_cons
    change liftedObj f (stackVec fun _ ↦ x₀) ≤ liftedObj f z
    rw [liftedObj_stackVec, liftedObj_def]
    have hz_val : ∑ i : Fin m, f i (unstackVec z i) = ∑ i : Fin m, f i (unstackVec z i0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hall_eq i i0]
    rw [hz_val]
    exact hmin₀ (hall_B i0)

end LiftedProblem

end Papers.arxiv_2207_04555

end
