module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Zamolo, Davide Miotti, Enrico
   Nobile, "Accurate Stabilization Techniques for RBF-FD Meshless Discretizations with Neumann
   Boundary Conditions", arXiv:2207.06725 (v1), https://arxiv.org/abs/2207.06725v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2207_06725.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
/-! # RBF-FD Collocation, Neumann Cardinal Functions, and Lebesgue Error Estimates

Collocation (`\label{eq:interp_cond}`–`\label{eq:interpSystem}`), adjoint stencils and global
assembly (`\label{eq:collocation2}`–`\label{eq:sparseFinal}`), Neumann cardinal functions
(`\label{eq:cardinalExpansion}`–`\label{eq:card_no_poly}`), and Lebesgue error bounds
(`\label{eq:LebFunc}`–`\label{eq:error2}`) from `arXiv:2207.06725v1` (`sections/RBFFD.tex`;
`\label{eq:adjoint_cardinal}` repaired via `cardinalPolyMult`). -/
public noncomputable section
namespace Papers.arxiv_2207_06725
open Filter Topology Matrix Set
open scoped InnerProductSpace Matrix Gradient
local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" η "]" => EuclideanSpace.single η (1 : ℝ)
private lemma sum_mul_comm {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ i, a i * b i) = ∑ i, b i * a i := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma differentiableAt_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → Euc[d] → ℝ) {x : Euc[d]} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, a i * f i y) x := by
  rw [show (fun y ↦ ∑ i ∈ s, a i * f i y) = ∑ i ∈ s, fun y ↦ a i * f i y by ext; simp]
  exact DifferentiableAt.sum fun i hi ↦ (hf i hi).const_mul (a i)
private lemma fderiv_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → Euc[d] → ℝ) {x : Euc[d]} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : Euc[d]) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, a i * f i y) x v = ∑ i ∈ s, a i * fderiv ℝ (f i) x v := by
  rw [show (fun y ↦ ∑ i ∈ s, a i * f i y) = ∑ i ∈ s, fun y ↦ a i * f i y by ext; simp,
    fderiv_sum (fun i hi ↦ (hf i hi).const_mul (a i)), sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [fderiv_const_mul (hf i hi), smul_apply, smul_eq_mul]
private lemma continuous_finset_sum_apply {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x by
      ext x; simp [Finset.sum_insert ha]]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma polyBCMatrix_inl {d : ℕ} {ιI ιB ιP : Type*} (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d])
    (p : ιP → Euc[d] → ℝ) (i : ιI) (j : ιP) : polyBCMatrix xI xB nB p (Sum.inl i) j = p j (xI i) :=
  by rw [polyBCMatrix_def]; exact polyInternalBlock_apply xI p i j
private lemma polyBCMatrix_inr {d : ℕ} {ιI ιB ιP : Type*} (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d])
    (p : ιP → Euc[d] → ℝ) (k : ιB) (j : ιP) :
    polyBCMatrix xI xB nB p (Sum.inr k) j = normalDeriv (p j) (xB k) (nB k) := by
  rw [polyBCMatrix_def]; exact polyBoundaryDerivBlock_apply xB nB p k j
/-! ### 1. Collocation, Neumann Boundary Conditions, and Polynomial Orthogonality -/
section Collocation
variable {d : ℕ} {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB] [Fintype ιP] {Φ : ℝ → ℝ}
  {xI : ιI → Euc[d]} {xB nB : ιB → Euc[d]} {p : ιP → Euc[d] → ℝ}
/-- Directional derivative of `polyInterpolant` at `xk` along `nk` under nodal differentiability. -/
theorem normalDeriv_polyInterpolant {xk : Euc[d]}
    (hφ : ∀ s : ιI ⊕ ιB, DifferentiableAt ℝ (radialBasis Φ (Sum.elim xI xB s)) xk)
    (hp : ∀ j : ιP, DifferentiableAt ℝ (p j) xk) (α : ιI ⊕ ιB → ℝ) (β : ιP → ℝ) (nk : Euc[d]) :
    normalDeriv (polyInterpolant Φ xI xB p α β) xk nk =
      (∑ s : ιI ⊕ ιB, α s * normalDeriv (radialBasis Φ (Sum.elim xI xB s)) xk nk) +
        ∑ j : ιP, β j * normalDeriv (p j) xk nk := by
  rw [normalDeriv_def, show polyInterpolant Φ xI xB p α β =
      (fun y ↦ ∑ s, α s * radialBasis Φ (Sum.elim xI xB s) y) + fun y ↦ ∑ j, β j * p j y by
      ext y; rw [polyInterpolant_def, bareInterpolant_def]; rfl,
    fderiv_add (differentiableAt_sum_const_mul _ _ _ fun s _ ↦ hφ s)
      (differentiableAt_sum_const_mul _ _ _ fun j _ ↦ hp j), add_apply,
    fderiv_sum_const_mul _ _ _ (fun s _ ↦ hφ s), fderiv_sum_const_mul _ _ _ (fun j _ ↦ hp j)]
  simp only [normalDeriv_def]
/-- Equivalence between `interpMatrix Φ xI xB nB p *ᵥ Sum.elim α β = Sum.elim (Sum.elim uI gB) 0`
and internal collocation, boundary Neumann conditions, and polynomial moment orthogonality. -/
theorem interpMatrix_mulVec_iff
    (hφ : ∀ (k : ιB) (s : ιI ⊕ ιB), DifferentiableAt ℝ (radialBasis Φ (Sum.elim xI xB s)) (xB k))
    (hp : ∀ (k : ιB) (j : ιP), DifferentiableAt ℝ (p j) (xB k))
    (α : ιI ⊕ ιB → ℝ) (β : ιP → ℝ) (uI : ιI → ℝ) (gB : ιB → ℝ) :
    interpMatrix Φ xI xB nB p *ᵥ Sum.elim α β = Sum.elim (Sum.elim uI gB) 0 ↔
      (∀ i : ιI, polyInterpolant Φ xI xB p α β (xI i) = uI i) ∧
      (∀ k : ιB, normalDeriv (polyInterpolant Φ xI xB p α β) (xB k) (nB k) = gB k) ∧
      (∀ j : ιP, ∑ s : ιI ⊕ ιB, α s * p j (Sum.elim xI xB s) = 0) := by
  rw [interpMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_eq_iff, Matrix.zero_mulVec, add_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hbc : rbfBCMatrix Φ xI xB nB *ᵥ α + polyBCMatrix xI xB nB p *ᵥ β = Sum.elim uI gB ↔
      (∀ i : ιI, polyInterpolant Φ xI xB p α β (xI i) = uI i) ∧
      (∀ k : ιB, normalDeriv (polyInterpolant Φ xI xB p α β) (xB k) (nB k) = gB k) := by
    rw [funext_iff, Sum.forall]
    refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun k ↦ ?_)
    · suffices (rbfBCMatrix Φ xI xB nB *ᵥ α + polyBCMatrix xI xB nB p *ᵥ β) (Sum.inl i) =
          polyInterpolant Φ xI xB p α β (xI i) by simp only [Sum.elim_inl, this]
      simp only [Pi.add_apply, rbfBCMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, rbfInternalBlock_apply,
        rbfInternalBoundaryBlock_apply, polyBCMatrix_inl, polyInterpolant_def, bareInterpolant_def]
      refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> apply sum_mul_comm
    · suffices (rbfBCMatrix Φ xI xB nB *ᵥ α + polyBCMatrix xI xB nB p *ᵥ β) (Sum.inr k) =
          normalDeriv (polyInterpolant Φ xI xB p α β) (xB k) (nB k) by
        simp only [Sum.elim_inr, this]
      simp only [Pi.add_apply, rbfBCMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, rbfBoundaryInternalBlock_apply,
        rbfBoundaryBlock_apply, polyBCMatrix_inr, normalDeriv_polyInterpolant (hφ k) (hp k)]
      refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> apply sum_mul_comm
  have hort : polyEvalTranspose xI xB p *ᵥ α = 0 ↔
      ∀ j : ιP, ∑ s : ιI ⊕ ιB, α s * p j (Sum.elim xI xB s) = 0 := by
    simp only [funext_iff, Pi.zero_apply, Matrix.mulVec, dotProduct, polyEvalTranspose_apply]
    exact forall_congr' fun _ ↦ by rw [sum_mul_comm]
  rw [hbc, hort, and_assoc]
/-- Unique solvability of the augmented RBF-FD Neumann interpolation system for nonsingular `M`. -/
theorem existsUnique_interpCoeffs [DecidableEq ιI] [DecidableEq ιB] [DecidableEq ιP]
    (hM : IsUnit (interpMatrix Φ xI xB nB p).det) (uI : ιI → ℝ) (gB : ιB → ℝ) :
    ∃! c : (ιI ⊕ ιB) ⊕ ιP → ℝ, interpMatrix Φ xI xB nB p *ᵥ c = Sum.elim (Sum.elim uI gB) 0 := by
  let M := interpMatrix Φ xI xB nB p; let rhs := Sum.elim (Sum.elim uI gB) (0 : ιP → ℝ)
  refine ⟨M⁻¹ *ᵥ rhs, by dsimp only [M, rhs]; rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec],
    fun c hc ↦ ?_⟩
  dsimp only [M, rhs] at hc ⊢; rw [← hc, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
end Collocation
/-! ### 2. Operator Collocation and Adjoint Stencil System -/
section AdjointBasic
variable {d : ℕ} {ιI ιB ιP : Type*} (L : (Euc[d] → ℝ) →ₗ[ℝ] (Euc[d] → ℝ)) (Φ : ℝ → ℝ)
  (xI : ιI → Euc[d]) (xB : ιB → Euc[d]) (p : ιP → Euc[d] → ℝ)
/-- Column vector `Ψ(x)` of a linear operator `L` applied to the stencil radial basis functions. -/
def opRBFVec (x : Euc[d]) : ιI ⊕ ιB → ℝ := fun s ↦ L (radialBasis Φ (Sum.elim xI xB s)) x
/-- Column vector `Π(x)` of a linear operator `L` applied to the augmenting polynomials. -/
def opPolyVec (x : Euc[d]) : ιP → ℝ := fun j ↦ L (p j) x
/-- Expansion of a linear operator `L` acting on `polyInterpolant` across the basis functions. -/
theorem map_polyInterpolant [Fintype ιI] [Fintype ιB] [Fintype ιP]
    (α : ιI ⊕ ιB → ℝ) (β : ιP → ℝ) (x : Euc[d]) : L (polyInterpolant Φ xI xB p α β) x =
      (∑ i : ιI ⊕ ιB, α i * L (radialBasis Φ (Sum.elim xI xB i)) x) +
        ∑ j : ιP, β j * L (p j) x := by
  rw [show polyInterpolant Φ xI xB p α β =
    (∑ i : ιI ⊕ ιB, α i • radialBasis Φ (Sum.elim xI xB i)) + ∑ j : ιP, β j • p j by
    ext y; simp [polyInterpolant_def, bareInterpolant_def, Finset.sum_apply],
    map_add, map_sum, map_sum]; simp [Finset.sum_apply, map_smul]
/-- Compact inner-product form `L u^h(x) = [Ψ(x); Π(x)] ⬝ᵥ [α; β]` of operator collocation. -/
theorem map_polyInterpolant_eq_dotProduct [Fintype ιI] [Fintype ιB] [Fintype ιP]
    (α : ιI ⊕ ιB → ℝ) (β : ιP → ℝ) (x : Euc[d]) : L (polyInterpolant Φ xI xB p α β) x =
      Sum.elim (opRBFVec L Φ xI xB x) (opPolyVec L p x) ⬝ᵥ Sum.elim α β := by
  rw [map_polyInterpolant]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, opRBFVec, opPolyVec]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> apply sum_mul_comm
end AdjointBasic
section AdjointDefs
variable {d : ℕ} {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB] [Fintype ιP]
  [DecidableEq ιI] [DecidableEq ιB] [DecidableEq ιP] (L : (Euc[d] → ℝ) →ₗ[ℝ] (Euc[d] → ℝ))
  (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (p : ιP → Euc[d] → ℝ)
/-- Equality of determinants `(interpMatrix ...)ᵀ.det = (interpMatrix ...).det`. -/
theorem det_transpose_interpMatrix :
    (interpMatrix Φ xI xB nB p)ᵀ.det = (interpMatrix Φ xI xB nB p).det := by apply det_transpose
/-- Adjoint RBF-FD stencil weight vector `c = (Mᵀ)⁻¹ *ᵥ [Ψ(x); Π(x)]` for operator `L` at `x`. -/
def stencilWeights (x : Euc[d]) : (ιI ⊕ ιB) ⊕ ιP → ℝ :=
  ((interpMatrix Φ xI xB nB p)ᵀ)⁻¹ *ᵥ Sum.elim (opRBFVec L Φ xI xB x) (opPolyVec L p x)
end AdjointDefs
section AdjointTheorems
variable {d : ℕ} {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB] [Fintype ιP]
  [DecidableEq ιI] [DecidableEq ιB] [DecidableEq ιP] {Φ : ℝ → ℝ}
  {xI : ιI → Euc[d]} {xB nB : ιB → Euc[d]} {p : ιP → Euc[d] → ℝ}
/-- Adjoint linear system `Mᵀ *ᵥ stencilWeights = [Ψ(x); Π(x)]` when `det M` is a unit. -/
theorem transpose_interpMatrix_mulVec_stencilWeights (hM : IsUnit (interpMatrix Φ xI xB nB p).det)
    (L : (Euc[d] → ℝ) →ₗ[ℝ] (Euc[d] → ℝ)) (x : Euc[d]) :
    (interpMatrix Φ xI xB nB p)ᵀ *ᵥ stencilWeights L Φ xI xB nB p x =
      Sum.elim (opRBFVec L Φ xI xB x) (opPolyVec L p x) := by
  rw [stencilWeights, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_transpose _ hM), one_mulVec]
/-- Uniqueness of `stencilWeights` solving `Mᵀ *ᵥ c = [Ψ(x); Π(x)]`. -/
theorem existsUnique_adjoint_stencilWeights (hM : IsUnit (interpMatrix Φ xI xB nB p).det)
    (L : (Euc[d] → ℝ) →ₗ[ℝ] (Euc[d] → ℝ)) (x : Euc[d]) : ∃! c : (ιI ⊕ ιB) ⊕ ιP → ℝ,
      (interpMatrix Φ xI xB nB p)ᵀ *ᵥ c = Sum.elim (opRBFVec L Φ xI xB x) (opPolyVec L p x) := by
  refine ⟨_, transpose_interpMatrix_mulVec_stencilWeights hM L x, fun c hc ↦ ?_⟩
  dsimp only at hc
  rw [stencilWeights, ← hc, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_transpose _ hM),
    one_mulVec]
/-- Stencil collocation formula `L u^h(x) = c_I ⬝ᵥ uI + c_B ⬝ᵥ gB`. -/
theorem map_polyInterpolant_eq_stencilWeights (hM : IsUnit (interpMatrix Φ xI xB nB p).det)
    (L : (Euc[d] → ℝ) →ₗ[ℝ] (Euc[d] → ℝ)) {α : ιI ⊕ ιB → ℝ} {β : ιP → ℝ} {uI : ιI → ℝ}
    {gB : ιB → ℝ} (hsys : interpMatrix Φ xI xB nB p *ᵥ Sum.elim α β = Sum.elim (Sum.elim uI gB) 0)
    (x : Euc[d]) : L (polyInterpolant Φ xI xB p α β) x =
      (fun i : ιI ↦ stencilWeights L Φ xI xB nB p x (Sum.inl (Sum.inl i))) ⬝ᵥ uI +
        (fun k : ιB ↦ stencilWeights L Φ xI xB nB p x (Sum.inl (Sum.inr k))) ⬝ᵥ gB := by
  rw [map_polyInterpolant_eq_dotProduct, ← transpose_interpMatrix_mulVec_stencilWeights hM L x,
    mulVec_transpose, ← dotProduct_mulVec, hsys]; simp [dotProduct, Fintype.sum_sum_type]
end AdjointTheorems
section GlobalAssembly
/-- Global `N_I × N_I` sparse collocation matrix assembled from local internal stencil weights. -/
def globalStiffnessMatrix {ιG : Type*} [DecidableEq ιG] {ιLoc : ιG → Type*} [∀ r, Fintype (ιLoc r)]
    (locToGlob : ∀ r : ιG, ιLoc r → ιG) (cI : ∀ r : ιG, ιLoc r → ℝ) : Matrix ιG ιG ℝ :=
  Matrix.of fun r s ↦ ∑ i : ιLoc r, if locToGlob r i = s then cI r i else 0
/-- Global boundary right-hand side vector `q` with `r`-th component `-(cB r ⬝ᵥ gB r)`. -/
def boundaryRhsVec {ιG : Type*} {ιBLoc : ιG → Type*} [∀ r, Fintype (ιBLoc r)]
    (cB gB : ∀ r : ιG, ιBLoc r → ℝ) : ιG → ℝ := fun r ↦ -(cB r ⬝ᵥ gB r)
/-- Global sparse RBF-FD linear system `L *ᵥ u = q + f` assembled from local collocation rows. -/
theorem globalStiffnessMatrix_mulVec_eq {ιG : Type*} [Fintype ιG] [DecidableEq ιG]
    {ιLoc : ιG → Type*} [∀ r, Fintype (ιLoc r)] {ιBLoc : ιG → Type*} [∀ r, Fintype (ιBLoc r)]
    (locToGlob : ∀ r : ιG, ιLoc r → ιG) (cI : ∀ r : ιG, ιLoc r → ℝ)
    (cB gB : ∀ r : ιG, ιBLoc r → ℝ) (uVec fVec : ιG → ℝ)
    (hloc : ∀ r : ιG, cI r ⬝ᵥ (fun i ↦ uVec (locToGlob r i)) + cB r ⬝ᵥ gB r = fVec r) :
    globalStiffnessMatrix locToGlob cI *ᵥ uVec = boundaryRhsVec cB gB + fVec := by
  ext r; have hrow : (globalStiffnessMatrix locToGlob cI *ᵥ uVec) r =
      cI r ⬝ᵥ fun i ↦ uVec (locToGlob r i) := by
    simp only [globalStiffnessMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ite_mul]
  rw [hrow, Pi.add_apply, boundaryRhsVec]; linarith [hloc r]
end GlobalAssembly
/-! ### 3. Cardinal Functions, Trial-Space Reproduction, and Adjoint Counterexample -/
section TrialSpace
variable {d : ℕ} {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB] [Fintype ιP]
/-- Orthogonal-moment polynomial-augmented RBF trial subspace. -/
def rbfTrialSubspace (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB : ιB → Euc[d]) (p : ιP → Euc[d] → ℝ) :
    Submodule ℝ (Euc[d] → ℝ) where
  carrier := {u | ∃ (α : ιI ⊕ ιB → ℝ) (β : ιP → ℝ),
    (∀ j : ιP, ∑ s : ιI ⊕ ιB, α s * p j (Sum.elim xI xB s) = 0) ∧
      u = polyInterpolant Φ xI xB p α β}
  zero_mem' := ⟨0, 0, fun _ ↦ by simp, by ext x; simp [polyInterpolant_def, bareInterpolant_def]⟩
  add_mem' := by
    rintro _ _ ⟨α₁, β₁, h₁, rfl⟩ ⟨α₂, β₂, h₂, rfl⟩
    refine ⟨α₁ + α₂, β₁ + β₂, fun j ↦ by simp [add_mul, Finset.sum_add_distrib, h₁ j, h₂ j], ?_⟩
    ext x; simp [polyInterpolant_def, bareInterpolant_def, add_mul, Finset.sum_add_distrib]; ring
  smul_mem' := by
    rintro c _ ⟨α, β, h, rfl⟩
    refine ⟨c • α, c • β, fun j ↦ by simp [mul_assoc, ← Finset.mul_sum, h j], ?_⟩
    ext x; simp [polyInterpolant_def, bareInterpolant_def, mul_add, Finset.mul_sum, mul_assoc]
/-- Inclusion of `Submodule.span ℝ (Set.range p)` inside `rbfTrialSubspace Φ xI xB p`. -/
theorem span_range_le_rbfTrialSubspace (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB : ιB → Euc[d])
    (p : ιP → Euc[d] → ℝ) : Submodule.span ℝ (Set.range p) ≤ rbfTrialSubspace Φ xI xB p := by
  classical rw [Submodule.span_le]; rintro _ ⟨j₀, rfl⟩; exact ⟨0, Pi.single j₀ 1, fun _ ↦ by simp,
    by ext x; simp [polyInterpolant_def, bareInterpolant_def, Pi.single_apply]⟩
end TrialSpace
section CardinalDefs
variable {d : ℕ} {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB] [Fintype ιP]
  [DecidableEq ιI] [DecidableEq ιB] [DecidableEq ιP]
  (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (p : ιP → Euc[d] → ℝ)
/-- Full `(m + q)`-component cardinal adjoint vector `(Mᵀ)⁻¹ *ᵥ [φ(x); p(x)]`. -/
def cardinalAdjointVec (x : Euc[d]) : (ιI ⊕ ιB) ⊕ ιP → ℝ := ((interpMatrix Φ xI xB nB p)ᵀ)⁻¹ *ᵥ
  Sum.elim (fun s ↦ radialBasis Φ (Sum.elim xI xB s) x) (fun j ↦ p j x)
/-- Neumann RBF-FD cardinal function `ψ_s(x)` associated with stencil node `s : ιI ⊕ ιB`. -/
def cardinalFun (s : ιI ⊕ ιB) (x : Euc[d]) : ℝ := cardinalAdjointVec Φ xI xB nB p x (Sum.inl s)
/-- Polynomial multiplier component `γ_j(x)` in the lower `ιP` block of `cardinalAdjointVec`. -/
def cardinalPolyMult (j : ιP) (x : Euc[d]) : ℝ := cardinalAdjointVec Φ xI xB nB p x (Sum.inr j)
/-- Vanishing of `cardinalPolyMult` when `ιP` is empty. -/
@[simp, grind =]
theorem cardinalPolyMult_of_isEmpty [IsEmpty ιP] : cardinalPolyMult Φ xI xB nB p = 0 := by
  ext j; exact IsEmpty.elim ‹IsEmpty ιP› j
/-- Reduction of `cardinalFun` to `((rbfBCMatrix ...)ᵀ)⁻¹ *ᵥ φ(x)` when `ιP` is empty. -/
theorem cardinalFun_of_isEmpty_poly [IsEmpty ιP] (s : ιI ⊕ ιB) (x : Euc[d]) :
    cardinalFun Φ xI xB nB p s x =
      (((rbfBCMatrix Φ xI xB nB)ᵀ)⁻¹ *ᵥ fun t ↦ radialBasis Φ (Sum.elim xI xB t) x) s := by
  let e : (ιI ⊕ ιB) ⊕ ιP ≃ ιI ⊕ ιB := Equiv.sumEmpty (ιI ⊕ ιB) ιP
  have hsub : (interpMatrix Φ xI xB nB p)ᵀ = (rbfBCMatrix Φ xI xB nB)ᵀ.submatrix e e := by
    ext (_ | j) (_ | k) <;> first | (simp [interpMatrix_def, e]; done) |
      exact IsEmpty.elim ‹IsEmpty ιP› ‹ιP›
  rw [cardinalFun, cardinalAdjointVec, hsub, Matrix.inv_submatrix_equiv]
  simp [e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
private lemma cardinalFun_eq_polyInterpolant (s : ιI ⊕ ιB) :
    cardinalFun Φ xI xB nB p s = polyInterpolant Φ xI xB p
      (fun t ↦ (interpMatrix Φ xI xB nB p)⁻¹ (Sum.inl t) (Sum.inl s))
      (fun j ↦ (interpMatrix Φ xI xB nB p)⁻¹ (Sum.inr j) (Sum.inl s)) := by
  ext x; rw [cardinalFun, cardinalAdjointVec, ← Matrix.transpose_nonsing_inv]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, polyInterpolant_def, bareInterpolant_def]
/-- RBF-FD Neumann interpolant built from nodal values and boundary normal derivatives. -/
def neumannInterpolant (u : Euc[d] → ℝ) (x : Euc[d]) : ℝ :=
  let c := (interpMatrix Φ xI xB nB p)⁻¹ *ᵥ
    Sum.elim (Sum.elim (fun i ↦ u (xI i)) (fun k ↦ normalDeriv u (xB k) (nB k))) 0
  polyInterpolant Φ xI xB p (fun s ↦ c (Sum.inl s)) (fun j ↦ c (Sum.inr j)) x
/-- Cardinal expansion `u^h(x) = ∑ i, u(xI_i) ψ_i(x) + ∑ k, ∂u(xB_k) ψ_k(x)`. -/
theorem neumannInterpolant_eq_cardinalExpansion (u : Euc[d] → ℝ) (x : Euc[d]) :
    neumannInterpolant Φ xI xB nB p u x =
      (∑ i : ιI, u (xI i) * cardinalFun Φ xI xB nB p (Sum.inl i) x) +
        ∑ k : ιB, normalDeriv u (xB k) (nB k) * cardinalFun Φ xI xB nB p (Sum.inr k) x := by
  let rhs := Sum.elim (Sum.elim (fun i ↦ u (xI i)) (fun k ↦ normalDeriv u (xB k) (nB k)))
    (0 : ιP → ℝ); let c := (interpMatrix Φ xI xB nB p)⁻¹ *ᵥ rhs
  have hsum : Sum.elim (fun s ↦ c (Sum.inl s)) (fun j ↦ c (Sum.inr j)) = c := by ext (_ | _) <;> rfl
  have hid : neumannInterpolant Φ xI xB nB p u x = (LinearMap.id (R := ℝ))
      (polyInterpolant Φ xI xB p (fun s ↦ c (Sum.inl s)) (fun j ↦ c (Sum.inr j))) x := rfl
  rw [hid, map_polyInterpolant_eq_dotProduct, hsum]
  change _ ⬝ᵥ ((interpMatrix Φ xI xB nB p)⁻¹ *ᵥ rhs) = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv]
  change cardinalAdjointVec Φ xI xB nB p x ⬝ᵥ rhs = _
  simp only [rhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero, cardinalFun]
  congr 1 <;> apply sum_mul_comm
private lemma neumannInterpolant_sub {u v : Euc[d] → ℝ}
    (hu : ∀ k : ιB, DifferentiableAt ℝ u (xB k)) (hv : ∀ k : ιB, DifferentiableAt ℝ v (xB k)) :
    neumannInterpolant Φ xI xB nB p (u - v) =
      neumannInterpolant Φ xI xB nB p u - neumannInterpolant Φ xI xB nB p v := by
  ext x; simp only [Pi.sub_apply, neumannInterpolant_eq_cardinalExpansion]
  have hnd (k : ιB) : normalDeriv (u - v) (xB k) (nB k) =
      normalDeriv u (xB k) (nB k) - normalDeriv v (xB k) (nB k) := by
    rw [normalDeriv_def, fderiv_sub (hu k) (hv k), sub_apply, ← normalDeriv_def, ← normalDeriv_def]
  simp only [hnd, sub_mul, Finset.sum_sub_distrib]; ring
end CardinalDefs
section CardinalTheorems
variable {d : ℕ} {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB] [Fintype ιP]
  [DecidableEq ιI] [DecidableEq ιB] [DecidableEq ιP] {Φ : ℝ → ℝ}
  {xI : ιI → Euc[d]} {xB nB : ιB → Euc[d]} {p : ιP → Euc[d] → ℝ}
/-- Repaired cardinal adjoint linear system `Mᵀ *ᵥ [ψ(x); γ(x)] = [φ(x); p(x)]`. -/
theorem transpose_interpMatrix_mulVec_cardinal (hM : IsUnit (interpMatrix Φ xI xB nB p).det)
    (x : Euc[d]) : (interpMatrix Φ xI xB nB p)ᵀ *ᵥ Sum.elim (fun s ↦ cardinalFun Φ xI xB nB p s x)
        (fun j ↦ cardinalPolyMult Φ xI xB nB p j x) =
      Sum.elim (fun s ↦ radialBasis Φ (Sum.elim xI xB s) x) (fun j ↦ p j x) := by
  rw [show Sum.elim (fun s ↦ cardinalFun Φ xI xB nB p s x)
      (fun j ↦ cardinalPolyMult Φ xI xB nB p j x) =
      stencilWeights LinearMap.id Φ xI xB nB p x by ext (_ | _) <;> rfl]
  exact transpose_interpMatrix_mulVec_stencilWeights hM LinearMap.id x
/-- Agreement of `neumannInterpolant` with `polyInterpolant` for solved coefficients `(α, β)`. -/
theorem neumannInterpolant_eq_polyInterpolant (hM : IsUnit (interpMatrix Φ xI xB nB p).det)
    {u : Euc[d] → ℝ} {α : ιI ⊕ ιB → ℝ} {β : ιP → ℝ}
    (hsys : interpMatrix Φ xI xB nB p *ᵥ Sum.elim α β =
      Sum.elim (Sum.elim (fun i ↦ u (xI i)) (fun k ↦ normalDeriv u (xB k) (nB k))) 0) :
    neumannInterpolant Φ xI xB nB p u = polyInterpolant Φ xI xB p α β := by
  ext x; simp [neumannInterpolant, show (interpMatrix Φ xI xB nB p)⁻¹ *ᵥ
    Sum.elim (Sum.elim (fun i ↦ u (xI i)) (fun k ↦ normalDeriv u (xB k) (nB k))) 0 = Sum.elim α β by
    rw [← hsys, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]]
section KroneckerAndRepro
variable (hM : IsUnit (interpMatrix Φ xI xB nB p).det)
  (hφ : ∀ (k : ιB) (s : ιI ⊕ ιB), DifferentiableAt ℝ (radialBasis Φ (Sum.elim xI xB s)) (xB k))
  (hp : ∀ (k : ιB) (j : ιP), DifferentiableAt ℝ (p j) (xB k))
include hM hφ hp
private lemma cardinalFun_col_conds (s : ιI ⊕ ιB) :
    (∀ j : ιI, cardinalFun Φ xI xB nB p s (xI j) = if s = Sum.inl j then 1 else 0) ∧
      (∀ l : ιB, normalDeriv (cardinalFun Φ xI xB nB p s) (xB l) (nB l) =
        if s = Sum.inr l then 1 else 0) := by
  let M := interpMatrix Φ xI xB nB p; let αs : ιI ⊕ ιB → ℝ := fun t ↦ M⁻¹ (Sum.inl t) (Sum.inl s)
  let βs : ιP → ℝ := fun j ↦ M⁻¹ (Sum.inr j) (Sum.inl s)
  have hcol : Sum.elim αs βs = M⁻¹ *ᵥ Pi.single (Sum.inl s) 1 := by ext (_ | _) <;> simp [αs, βs]
  have hsys : M *ᵥ Sum.elim αs βs =
      Sum.elim (Sum.elim (fun j : ιI ↦ if s = Sum.inl j then (1 : ℝ) else 0)
        (fun l : ιB ↦ if s = Sum.inr l then (1 : ℝ) else 0)) 0 := by
    rw [hcol, mulVec_mulVec, mul_nonsing_inv M hM, one_mulVec]
    ext ((_ | _) | _) <;> simp [Pi.single_apply, eq_comm]
  have hiff := (interpMatrix_mulVec_iff hφ hp αs βs _ _).mp hsys
  rw [cardinalFun_eq_polyInterpolant]; exact ⟨hiff.1, hiff.2.1⟩
/-- Kronecker delta property `ψ_{inl i}(xI j) = δ_{i,j}` of internal cardinal functions. -/
theorem cardinalFun_inl_apply_xI (i j : ιI) : cardinalFun Φ xI xB nB p (Sum.inl i) (xI j) =
    if i = j then 1 else 0 := by simpa using (cardinalFun_col_conds hM hφ hp (Sum.inl i)).1 j
/-- Vanishing normal derivative `∂ψ_{inl i}(xB k) = 0` of internal cardinal functions. -/
theorem normalDeriv_cardinalFun_inl_xB (i : ιI) (k : ιB) :
    normalDeriv (cardinalFun Φ xI xB nB p (Sum.inl i)) (xB k) (nB k) = 0 := by
  simpa using (cardinalFun_col_conds hM hφ hp (Sum.inl i)).2 k
/-- Vanishing nodal value `ψ_{inr k}(xI j) = 0` of boundary cardinal functions at internal nodes. -/
theorem cardinalFun_inr_apply_xI (k : ιB) (j : ιI) :
    cardinalFun Φ xI xB nB p (Sum.inr k) (xI j) = 0 := by
  simpa using (cardinalFun_col_conds hM hφ hp (Sum.inr k)).1 j
/-- Kronecker delta normal-derivative property `∂ψ_{inr k}(xB l) = δ_{k,l}` on boundary nodes. -/
theorem normalDeriv_cardinalFun_inr_xB (k l : ιB) :
    normalDeriv (cardinalFun Φ xI xB nB p (Sum.inr k)) (xB l) (nB l) = if k = l then 1 else 0 := by
  simpa using (cardinalFun_col_conds hM hφ hp (Sum.inr k)).2 l
/-- Exact reproduction `neumannInterpolant ... uStar = uStar` on `rbfTrialSubspace`. -/
theorem neumannInterpolant_eq_self_of_mem_rbfTrialSubspace {uStar : Euc[d] → ℝ}
    (hu : uStar ∈ rbfTrialSubspace Φ xI xB p) : neumannInterpolant Φ xI xB nB p uStar = uStar := by
  obtain ⟨α, β, hort, rfl⟩ := hu; exact neumannInterpolant_eq_polyInterpolant hM
    ((interpMatrix_mulVec_iff hφ hp α β _ _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl, hort⟩)
/-- Exact reproduction of every augmenting polynomial in `Submodule.span ℝ (Set.range p)`. -/
theorem neumannInterpolant_eq_self_of_mem_span {q : Euc[d] → ℝ}
    (hq : q ∈ Submodule.span ℝ (Set.range p)) : neumannInterpolant Φ xI xB nB p q = q := by
  exact neumannInterpolant_eq_self_of_mem_rbfTrialSubspace hM hφ hp
    (span_range_le_rbfTrialSubspace Φ xI xB p hq)
end KroneckerAndRepro
/-- Exact reproduction of every degree-`P` polynomial in `RadialBasis.euclideanPolySubspace d P`. -/
theorem neumannInterpolant_eq_self_of_mem_euclideanPolySubspace {P : ℕ}
    (hM : IsUnit (interpMatrix Φ xI xB nB
      (fun α ↦ (RadialBasis.euclideanPolyBasis d P α : Euc[d] → ℝ))).det)
    (hφ : ∀ (k : ιB) (s : ιI ⊕ ιB), DifferentiableAt ℝ (radialBasis Φ (Sum.elim xI xB s)) (xB k))
    {q : Euc[d] → ℝ} (hq : q ∈ RadialBasis.euclideanPolySubspace d P) :
    neumannInterpolant Φ xI xB nB
      (fun α ↦ (RadialBasis.euclideanPolyBasis d P α : Euc[d] → ℝ)) q = q := by
  let B := RadialBasis.euclideanPolyBasis d P; let pB (α : _) : Euc[d] → ℝ := B α
  have hp (k : ιB) (j : _) : DifferentiableAt ℝ (pB j) (xB k) :=
    (RadialBasis.contDiff_of_mem_euclideanPolySubspace (B j).2 1).differentiable one_ne_zero (xB k)
  have hq_eq : q = ∑ α, B.repr ⟨q, hq⟩ α • pB α := by
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using
      congrArg (RadialBasis.euclideanPolySubspace d P).subtype (B.sum_repr ⟨q, hq⟩).symm
  rw [hq_eq]; exact neumannInterpolant_eq_self_of_mem_span (p := pB) hM hφ hp
    (Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))
end CardinalTheorems
section Counterexample
local notation "v2[" a ", " b "]" => WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)
private lemma norm_sq_toLp_two (a b c d : ℝ) : ‖v2[a, b] - v2[c, d]‖ ^ 2 =
    (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma normalDeriv_invQuadratic_pt (c0 : ℝ) (hc : c0 = 0 ∨ c0 = 1) :
    normalDeriv (radialBasis (invQuadraticRBF 1) v2[c0, 0]) v2[0, 1] v2[0, 1] =
      -2 / (1 + (c0 ^ 2 + 1)) ^ 2 := by
  have hne : v2[0, 1] ≠ v2[c0, 0] := fun h ↦ by have h1 := congrArg (· 1) h; norm_num at h1
  rw [normalDeriv_radialBasis_of_ne hne (hasDerivAt_invQuadraticRBF 1 _), unitDir_def,
    inner_smul_left, RCLike.conj_to_real]
  have hsq : ‖v2[0, 1] - v2[c0, 0]‖ ^ 2 = c0 ^ 2 + 1 := by rw [norm_sq_toLp_two]; ring
  have hnz : ‖v2[0, 1] - v2[c0, 0]‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hin : ⟪v2[0, 1] - v2[c0, 0], v2[0, 1]⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  rcases hc with rfl | rfl <;> (rw [hin, one_mul, hsq]; field_simp [hnz])
/-- Planar inverse-quadratic counterexample (`P = 0`, `det = -11 / 27`) showing that the literal
zero-polynomial-block cardinal adjoint equation admits no solution at `(0, 2)`. -/
theorem not_exists_zero_poly_block_cardinal_invQuadratic :
    let Φ := invQuadraticRBF 1; let xI : Fin 2 → Euc[2] := ![v2[0, 0], v2[1, 0]]
    let xB : Fin 1 → Euc[2] := fun _ ↦ v2[0, 1]; let nB : Fin 1 → Euc[2] := fun _ ↦ v2[0, 1]
    let p : Fin 1 → Euc[2] → ℝ := fun _ _ ↦ 1; let xEval : Euc[2] := v2[0, 2]
    Function.Injective (Sum.elim xI xB) ∧ ‖nB 0‖ = 1 ∧
      (interpMatrix Φ xI xB nB p).det = -11 / 27 ∧ IsUnit (interpMatrix Φ xI xB nB p).det ∧
      ¬ ∃ ψ : Fin 2 ⊕ Fin 1 → ℝ, (interpMatrix Φ xI xB nB p)ᵀ *ᵥ Sum.elim ψ 0 =
        Sum.elim (fun s ↦ radialBasis Φ (Sum.elim xI xB s) xEval) (fun j ↦ p j xEval) := by
  intro Φ xI xB nB p xEval; have hinj : Function.Injective (Sum.elim xI xB) := by
    rintro (i | k) (j | l) h
    · fin_cases i <;> fin_cases j <;> first | rfl |
        (have h0 := congrArg (· 0) h; norm_num [xI] at h0)
    · have h1 := congrArg (· 1) h; fin_cases i <;> norm_num [xI, xB] at h1
    · have h1 := congrArg (· 1) h; fin_cases j <;> norm_num [xI, xB] at h1
    · exact congrArg Sum.inr (Subsingleton.elim k l)
  have hnB : ‖nB 0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [nB]
  have hndP : normalDeriv (fun _ : Euc[2] ↦ 1) v2[0, 1] v2[0, 1] = 0 := by simp [normalDeriv_def]
  let e : ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) ≃ Fin 4 :=
    { toFun := fun
        | Sum.inl (Sum.inl 0) => 0 | Sum.inl (Sum.inl 1) => 1
        | Sum.inl (Sum.inr _) => 2 | Sum.inr _ => 3
      invFun := fun i ↦ if i = 0 then Sum.inl (Sum.inl 0) else if i = 1 then Sum.inl (Sum.inl 1)
        else if i = 2 then Sum.inl (Sum.inr 0) else Sum.inr 0
      left_inv := fun
        | Sum.inl (Sum.inl i) => by fin_cases i <;> rfl
        | Sum.inl (Sum.inr k) => by rw [Subsingleton.elim k 0]; rfl
        | Sum.inr j => by rw [Subsingleton.elim j 0]; rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.reindex e e (interpMatrix Φ xI xB nB p)
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 / 2 | 0, 2 => 1 / 2 | 0, 3 => 1
    | 1, 0 => 1 / 2 | 1, 1 => 1 | 1, 2 => 1 / 3 | 1, 3 => 1
    | 2, 0 => -1 / 2 | 2, 1 => -2 / 9 | 2, 2 => 0 | 2, 3 => 0
    | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 0
  have hAB : A = B := by
    ext i j; (fin_cases i <;> fin_cases j <;> simp [A, B, e, interpMatrix_def, rbfBCMatrix_def,
      polyBCMatrix_inl, polyBCMatrix_inr, invQuadraticRBF_def, norm_sq_toLp_two,
      normalDeriv_invQuadratic_pt 0 (Or.inl rfl), normalDeriv_invQuadratic_pt 1 (Or.inr rfl),
      normalDeriv_radialBasis_self (hasDerivAt_zero_invQuadraticRBF 1), hndP, Φ, xI, xB, nB, p])
      <;> norm_num
  have hdet : (interpMatrix Φ xI xB nB p).det = -11 / 27 := by
    rw [← det_reindex_self e, show reindex e e _ = B from hAB, det_fin_four]; norm_num [B]
  refine ⟨hinj, hnB, hdet, by rw [hdet]; norm_num, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  have r0 := congrFun hψ (Sum.inl (Sum.inl 0)); have r1 := congrFun hψ (Sum.inl (Sum.inl 1))
  have r2 := congrFun hψ (Sum.inl (Sum.inr 0)); have r3 := congrFun hψ (Sum.inr 0)
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
    transpose_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero] at r0 r1 r2 r3
  change A 0 0 * ψ (Sum.inl 0) + A 1 0 * ψ (Sum.inl 1) + A 2 0 * ψ (Sum.inr 0) = _ at r0
  change A 0 1 * ψ (Sum.inl 0) + A 1 1 * ψ (Sum.inl 1) + A 2 1 * ψ (Sum.inr 0) = _ at r1
  change A 0 2 * ψ (Sum.inl 0) + A 1 2 * ψ (Sum.inl 1) + A 2 2 * ψ (Sum.inr 0) = _ at r2
  change A 0 3 * ψ (Sum.inl 0) + A 1 3 * ψ (Sum.inl 1) + A 2 3 * ψ (Sum.inr 0) = _ at r3
  rw [hAB] at r0 r1 r2 r3
  simp only [B, of_apply, Φ, xI, xB, xEval, p, radialBasis_apply, invQuadraticRBF_def,
    one_mul, cons_val_zero, cons_val_one, norm_sq_toLp_two] at r0 r1 r2 r3
  norm_num at r0 r1 r2 r3; linarith
end Counterexample
/-! ### 4. Lebesgue Functions, Lebesgue Constants, and Uniform / Sobolev Error Bounds -/
section StencilHullAndNorms
variable {d : ℕ} {ιI ιB ιP : Type*}
/-- Minimal convex set `K = convexHull ℝ (Set.range (Sum.elim xI xB))` containing stencil nodes. -/
def stencilHull (xI : ιI → Euc[d]) (xB : ιB → Euc[d]) : Set Euc[d] :=
  convexHull ℝ (Set.range (Sum.elim xI xB))
theorem stencilHull_def (xI : ιI → Euc[d]) (xB : ιB → Euc[d]) :
    stencilHull xI xB = convexHull ℝ (Set.range (Sum.elim xI xB)) := by rfl
/-- Compactness of `stencilHull xI xB` for finite stencil index sets. -/
theorem isCompact_stencilHull [Finite ιI] [Finite ιB] (xI : ιI → Euc[d]) (xB : ιB → Euc[d]) :
    IsCompact (stencilHull xI xB) := by exact (finite_range (Sum.elim xI xB)).isCompact_convexHull ℝ
/-- Nonemptiness of `stencilHull xI xB` whenever `ιI ⊕ ιB` is nonempty. -/
theorem nonempty_stencilHull [Nonempty (ιI ⊕ ιB)] (xI : ιI → Euc[d]) (xB : ιB → Euc[d]) :
    (stencilHull xI xB).Nonempty := by exact (Set.range_nonempty (Sum.elim xI xB)).convexHull
local notation "SH[" xI ", " xB "]" => stencilHull xI xB
/-- Uniform supremum norm `sup_{x ∈ K} |f(x)|` on `K`. -/
def supNormOn (K : Set Euc[d]) (f : Euc[d] → ℝ) : ℝ := sSup ((fun x ↦ |f x|) '' K)
/-- Euclidean gradient supremum seminorm `C_∞(f) = sup_{x ∈ K} ‖∇f(x)‖_2` on `K`. -/
def gradSupNormOn (K : Set Euc[d]) (f : Euc[d] → ℝ) : ℝ := sSup ((fun x ↦ ‖gradient f x‖) '' K)
/-- First-order Sobolev supremum norm `‖f‖_{W^{1,∞}(K)} = ‖f‖_{∞,K} + ∑ η, ‖∂_η f‖_{∞,K}`. -/
def w1InfNormOn (K : Set Euc[d]) (f : Euc[d] → ℝ) : ℝ :=
  supNormOn K f + ∑ η : Fin d, supNormOn K (fun x ↦ fderiv ℝ f x e[η])
private lemma csSup_image_nonneg {K : Set Euc[d]} (hne : K.Nonempty) (hK : IsCompact K)
    {g : Euc[d] → ℝ} (hg : Continuous g) (h0 : ∀ x ∈ K, 0 ≤ g x) : 0 ≤ sSup (g '' K) := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact (h0 x₀ hx₀).trans (le_csSup (hK.bddAbove_image hg.continuousOn) ⟨x₀, hx₀, rfl⟩)
private lemma supNormOn_nonneg {K : Set Euc[d]} (hne : K.Nonempty) (hK : IsCompact K)
    {f : Euc[d] → ℝ} (hf : Continuous f) : 0 ≤ supNormOn K f :=
  csSup_image_nonneg hne hK hf.abs fun _ _ ↦ abs_nonneg _
private lemma csSup_sum_abs_nonneg {ι : Type*} [Fintype ι] {K : Set Euc[d]} (hne : K.Nonempty)
    (hK : IsCompact K) {ψ : ι → Euc[d] → ℝ} (hc : Continuous (fun x ↦ ∑ i, |ψ i x|)) :
    0 ≤ sSup ((fun x ↦ ∑ i, |ψ i x|) '' K) :=
  csSup_image_nonneg hne hK hc fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
private lemma le_supNormOn {K : Set Euc[d]} {f : Euc[d] → ℝ} (hf : Continuous f) (hK : IsCompact K)
    {x : Euc[d]} (hx : x ∈ K) : |f x| ≤ supNormOn K f :=
  le_csSup (hK.bddAbove_image hf.abs.continuousOn) ⟨x, hx, rfl⟩
private lemma supNormOn_sub_le {K : Set Euc[d]} (hK : IsCompact K) (hne : K.Nonempty)
    {f g : Euc[d] → ℝ} (hf : Continuous f) (hg : Continuous g) :
    supNormOn K (f - g) ≤ supNormOn K f + supNormOn K g := by
  refine csSup_le (Set.Nonempty.image _ hne) ?_; rintro _ ⟨x, hx, rfl⟩; dsimp only [Pi.sub_apply]
  exact (abs_sub (f x) (g x)).trans (add_le_add (le_supNormOn hf hK hx) (le_supNormOn hg hK hx))
private lemma cont_fderiv_coord {f : Euc[d] → ℝ} (hf : ContDiff ℝ 1 f) (η : Fin d) :
    Continuous (fun x ↦ fderiv ℝ f x e[η]) :=
  (hf.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
private lemma w1InfNormOn_sub_le {K : Set Euc[d]} (hK : IsCompact K) (hne : K.Nonempty)
    {f g : Euc[d] → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    w1InfNormOn K (f - g) ≤ w1InfNormOn K f + w1InfNormOn K g := by
  have h1 (η : Fin d) : supNormOn K (fun x ↦ fderiv ℝ (f - g) x e[η]) ≤
      supNormOn K (fun x ↦ fderiv ℝ f x e[η]) + supNormOn K (fun x ↦ fderiv ℝ g x e[η]) := by
    rw [show (fun x ↦ fderiv ℝ (f - g) x e[η]) =
        (fun x ↦ fderiv ℝ f x e[η]) - fun x ↦ fderiv ℝ g x e[η] by
      ext x; rw [fderiv_sub (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x),
        sub_apply, Pi.sub_apply]]
    exact supNormOn_sub_le hK hne (cont_fderiv_coord hf η) (cont_fderiv_coord hg η)
  have hs := Finset.sum_le_sum fun η (_ : η ∈ Finset.univ) ↦ h1 η
  rw [Finset.sum_add_distrib] at hs; simp only [w1InfNormOn]
  linarith [supNormOn_sub_le hK hne hf.continuous hg.continuous]
private lemma abs_normalDeriv_le_sum_coord [Finite ιI] [Finite ιB] {xI : ιI → Euc[d]}
    {xB nB : ιB → Euc[d]} (hnB : ∀ k, ‖nB k‖ = 1) {u : Euc[d] → ℝ} (hu : ContDiff ℝ 1 u)
    (k : ιB) : |normalDeriv u (xB k) (nB k)| ≤
      ∑ η : Fin d, supNormOn SH[xI, xB] (fun x ↦ fderiv ℝ u x e[η]) := by
  have hnk : nB k = ∑ η : Fin d, (nB k η) • e[η] := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (nB k)).symm
  have hfderiv : normalDeriv u (xB k) (nB k) = ∑ η : Fin d, (nB k η) * fderiv ℝ u (xB k) e[η] := by
    conv_lhs => rw [normalDeriv_def, hnk, map_sum]
    exact Finset.sum_congr rfl fun η _ ↦ by rw [map_smul, smul_eq_mul]
  have habs := Finset.abs_sum_le_sum_abs (fun η : Fin d ↦ (nB k η) * fderiv ℝ u (xB k) e[η])
    Finset.univ
  rw [hfderiv]; refine habs.trans ?_; simp only [abs_mul]
  exact Finset.sum_le_sum fun η _ ↦ by
    simpa only [one_mul] using mul_le_mul
      ((Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le (nB k) η).trans (hnB k).le))
      (le_supNormOn (cont_fderiv_coord hu η) (isCompact_stencilHull xI xB)
        (show xB k ∈ SH[xI, xB] from subset_convexHull ℝ _ ⟨Sum.inr k, rfl⟩))
      (abs_nonneg _) zero_le_one
private lemma abs_sum_mul_le_csSup {ι : Type*} [Fintype ι] {K : Set Euc[d]} (hK : IsCompact K)
    {a : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i, |a i| ≤ A) {ψ : ι → Euc[d] → ℝ}
    (hc : Continuous (fun x ↦ ∑ i, |ψ i x|)) {x : Euc[d]} (hx : x ∈ K) :
    |∑ i, a i * ψ i x| ≤ A * sSup ((fun y ↦ ∑ i, |ψ i y|) '' K) :=
  calc |∑ i, a i * ψ i x| ≤ ∑ i, |a i| * |ψ i x| := by
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i : ι ↦ a i * ψ i x) Finset.univ
    _ ≤ ∑ i, A * |ψ i x| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
    _ = A * ∑ i, |ψ i x| := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_csSup (hK.bddAbove_image hc.continuousOn) ⟨x, hx, rfl⟩) hA
private lemma supNormOn_weighted_sum_le [Fintype ιI] [Fintype ιB] [Nonempty (ιI ⊕ ιB)]
    {xI : ιI → Euc[d]} {xB : ιB → Euc[d]} {a : ιI → ℝ} {b : ιB → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ A) (hb : ∀ k, |b k| ≤ B) {ψI : ιI → Euc[d] → ℝ}
    {ψB : ιB → Euc[d] → ℝ} (hcI : Continuous (fun x ↦ ∑ i, |ψI i x|))
    (hcB : Continuous (fun x ↦ ∑ k, |ψB k x|)) :
    supNormOn SH[xI, xB] (fun x ↦ (∑ i, a i * ψI i x) + ∑ k, b k * ψB k x) ≤
      A * sSup ((fun x ↦ ∑ i, |ψI i x|) '' SH[xI, xB]) +
        B * sSup ((fun x ↦ ∑ k, |ψB k x|) '' SH[xI, xB]) := by
  have hK := isCompact_stencilHull xI xB
  refine csSup_le (Set.Nonempty.image _ (nonempty_stencilHull xI xB)) ?_; rintro _ ⟨x, hx, rfl⟩
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_mul_le_csSup hK hA ha hcI hx)
    (abs_sum_mul_le_csSup hK hB hb hcB hx))
private lemma contDiff_one_polyInterpolant [Fintype ιI] [Fintype ιB] [Fintype ιP]
    {Φ : ℝ → ℝ} (xI : ιI → Euc[d]) (xB : ιB → Euc[d]) {p : ιP → Euc[d] → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : deriv Φ 0 = 0) (hp : ∀ j, ContDiff ℝ 1 (p j))
    (α : ιI ⊕ ιB → ℝ) (β : ιP → ℝ) : ContDiff ℝ 1 (polyInterpolant Φ xI xB p α β) := by
  rw [show polyInterpolant Φ xI xB p α β = fun x ↦
    (∑ s, α s * radialBasis Φ (Sum.elim xI xB s) x) + ∑ j, β j * p j x by
      ext x; rw [polyInterpolant_def, bareInterpolant_def]]
  exact (ContDiff.sum fun s _ ↦ contDiff_const.mul (contDiff_one_radialBasis hΦ hΦ0 _)).add
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (hp j))
end StencilHullAndNorms
local notation "SH[" xI ", " xB "]" => stencilHull xI xB
section LebesgueDefs
variable {d : ℕ} {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB] [Fintype ιP]
  [DecidableEq ιI] [DecidableEq ιB] [DecidableEq ιP]
  (Φ : ℝ → ℝ) (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d]) (p : ιP → Euc[d] → ℝ)
/-- Internal Lebesgue function `λ_I(x) = ∑ i : ιI, |ψ_{inl i}(x)|`. -/
def internalLebesgueFun (x : Euc[d]) : ℝ := ∑ i : ιI, |cardinalFun Φ xI xB nB p (Sum.inl i) x|
theorem internalLebesgueFun_def (x : Euc[d]) :
    internalLebesgueFun Φ xI xB nB p x = ∑ i, |cardinalFun Φ xI xB nB p (Sum.inl i) x| := by rfl
/-- Boundary Lebesgue function `λ_B(x) = ∑ k : ιB, |ψ_{inr k}(x)|`. -/
def boundaryLebesgueFun (x : Euc[d]) : ℝ := ∑ k : ιB, |cardinalFun Φ xI xB nB p (Sum.inr k) x|
/-- Internal Lebesgue constant `Λ_I = sup_{x ∈ K} λ_I(x)` on `K = stencilHull xI xB`. -/
def internalLebesgueConst : ℝ := sSup (internalLebesgueFun Φ xI xB nB p '' SH[xI, xB])
theorem internalLebesgueConst_def : internalLebesgueConst Φ xI xB nB p =
    sSup (internalLebesgueFun Φ xI xB nB p '' SH[xI, xB]) := by rfl
/-- Boundary Lebesgue constant `Λ_B = sup_{x ∈ K} λ_B(x)` on `K = stencilHull xI xB`. -/
def boundaryLebesgueConst : ℝ := sSup (boundaryLebesgueFun Φ xI xB nB p '' SH[xI, xB])
/-- Coordinate-derivative internal Lebesgue constant `Λ_I^{(η)} = sup_{x ∈ K} ∑_i |∂_η ψ_i(x)|`. -/
def derivInternalLebesgueConst (η : Fin d) : ℝ :=
  sSup ((fun x ↦ ∑ i : ιI, |fderiv ℝ (cardinalFun Φ xI xB nB p (Sum.inl i)) x e[η]|) '' SH[xI, xB])
/-- Coordinate-derivative boundary Lebesgue constant `Λ_B^{(η)} = sup_{x ∈ K} ∑_k |∂_η ψ_k(x)|`. -/
def derivBoundaryLebesgueConst (η : Fin d) : ℝ :=
  sSup ((fun x ↦ ∑ k : ιB, |fderiv ℝ (cardinalFun Φ xI xB nB p (Sum.inr k)) x e[η]|) '' SH[xI, xB])
/-- Combined Sobolev Lebesgue constant `Λ_m = Λ_I + Λ_B + ∑ η, (Λ_I^{(η)} + Λ_B^{(η)})`. -/
def sobolevLebesgueConst : ℝ := internalLebesgueConst Φ xI xB nB p +
  boundaryLebesgueConst Φ xI xB nB p + ∑ η,
    (derivInternalLebesgueConst Φ xI xB nB p η + derivBoundaryLebesgueConst Φ xI xB nB p η)
/-- Vanishing of `boundaryLebesgueConst` when `ιB` is empty. -/
@[simp, grind =]
theorem boundaryLebesgueConst_of_isEmpty [IsEmpty ιB] : boundaryLebesgueConst Φ xI xB nB p = 0 := by
  have h0 : boundaryLebesgueFun Φ xI xB nB p = 0 := by ext x; simp [boundaryLebesgueFun]
  rw [boundaryLebesgueConst, h0]; rcases SH[xI, xB].eq_empty_or_nonempty with _ | _ <;> simp [*]
end LebesgueDefs
section LebesgueEstimates
variable {d : ℕ} {ιI ιB ιP : Type*} [Fintype ιI] [Fintype ιB] [Fintype ιP]
  [DecidableEq ιI] [DecidableEq ιB] [DecidableEq ιP] {Φ : ℝ → ℝ}
  {xI : ιI → Euc[d]} {xB nB : ιB → Euc[d]} {p : ιP → Euc[d] → ℝ}
/-- Continuity of `cardinalFun` when `Φ` and all augmenting polynomials `p j` are continuous. -/
theorem continuous_cardinalFun (hΦ : Continuous Φ) (hp : ∀ j, Continuous (p j)) (s : ιI ⊕ ιB) :
    Continuous (cardinalFun Φ xI xB nB p s) := by
  rw [cardinalFun_eq_polyInterpolant, show polyInterpolant Φ xI xB p _ _ = fun x ↦
    (∑ t, (interpMatrix Φ xI xB nB p)⁻¹ (Sum.inl t) (Sum.inl s) * Φ ‖x - Sum.elim xI xB t‖) +
      ∑ j, (interpMatrix Φ xI xB nB p)⁻¹ (Sum.inr j) (Sum.inl s) * p j x by
    ext x; simp [polyInterpolant_def, bareInterpolant_def]]
  exact (continuous_finset_sum_apply _ fun t _ ↦ continuous_const.mul
    (hΦ.comp (continuous_id.sub continuous_const).norm)).add
    (continuous_finset_sum_apply _ fun j _ ↦ continuous_const.mul (hp j))
private lemma continuous_internalLebesgueFun (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d])
    (p : ιP → Euc[d] → ℝ) (hΦ : Continuous Φ) (hp : ∀ j, Continuous (p j)) :
    Continuous (internalLebesgueFun Φ xI xB nB p) :=
  continuous_finset_sum_apply _ fun i _ ↦ (continuous_cardinalFun hΦ hp (Sum.inl i)).abs
private lemma continuous_boundaryLebesgueFun (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d])
    (p : ιP → Euc[d] → ℝ) (hΦ : Continuous Φ) (hp : ∀ j, Continuous (p j)) :
    Continuous (boundaryLebesgueFun Φ xI xB nB p) :=
  continuous_finset_sum_apply _ fun k _ ↦ (continuous_cardinalFun hΦ hp (Sum.inr k)).abs
/-- Attainment of `internalLebesgueConst` on the compact stencil hull `stencilHull xI xB`. -/
theorem exists_mem_stencilHull_internalLebesgueFun_eq [Nonempty (ιI ⊕ ιB)]
    (hΦ : Continuous Φ) (hp : ∀ j, Continuous (p j)) :
    ∃ x ∈ SH[xI, xB], internalLebesgueFun Φ xI xB nB p x = internalLebesgueConst Φ xI xB nB p := by
  exact ((isCompact_stencilHull xI xB).image
    (continuous_internalLebesgueFun xI xB nB p hΦ hp)).sSup_mem
    (Set.Nonempty.image _ (nonempty_stencilHull xI xB))
/-- Attainment of `boundaryLebesgueConst` on the compact stencil hull `stencilHull xI xB`. -/
theorem exists_mem_stencilHull_boundaryLebesgueFun_eq [Nonempty (ιI ⊕ ιB)]
    (hΦ : Continuous Φ) (hp : ∀ j, Continuous (p j)) :
    ∃ x ∈ SH[xI, xB], boundaryLebesgueFun Φ xI xB nB p x = boundaryLebesgueConst Φ xI xB nB p := by
  exact ((isCompact_stencilHull xI xB).image
    (continuous_boundaryLebesgueFun xI xB nB p hΦ hp)).sSup_mem
    (Set.Nonempty.image _ (nonempty_stencilHull xI xB))
/-- Uniform Lebesgue stability bound `‖u^h‖_{∞,K} ≤ ‖u‖_{∞,K} Λ_I + C_∞(u) Λ_B`. -/
theorem supNormOn_neumannInterpolant_le [Nonempty (ιI ⊕ ιB)] (hΦ : Continuous Φ)
    (hp : ∀ j, Continuous (p j)) (hnB : ∀ k, ‖nB k‖ = 1) {u : Euc[d] → ℝ} (hu : ContDiff ℝ 1 u) :
    supNormOn SH[xI, xB] (neumannInterpolant Φ xI xB nB p u) ≤
      supNormOn SH[xI, xB] u * internalLebesgueConst Φ xI xB nB p +
        gradSupNormOn SH[xI, xB] u * boundaryLebesgueConst Φ xI xB nB p := by
  have hK := isCompact_stencilHull xI xB; have hne := nonempty_stencilHull xI xB
  have hcg : Continuous (fun x ↦ ‖gradient u x‖) := by
    rw [show (fun x ↦ ‖gradient u x‖) = fun x ↦ ‖fderiv ℝ u x‖ by
      ext x; rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ Euc[d]),
        toDual_gradient]]; exact (hu.continuous_fderiv one_ne_zero).norm
  rw [funext (neumannInterpolant_eq_cardinalExpansion Φ xI xB nB p u)]
  refine supNormOn_weighted_sum_le (supNormOn_nonneg hne hK hu.continuous)
    (csSup_image_nonneg hne hK hcg fun _ _ ↦ norm_nonneg _)
    (fun i ↦ le_supNormOn hu.continuous hK (subset_convexHull ℝ _ ⟨Sum.inl i, rfl⟩)) (fun k ↦ ?_)
    (continuous_internalLebesgueFun xI xB nB p hΦ hp)
    (continuous_boundaryLebesgueFun xI xB nB p hΦ hp)
  rw [normalDeriv_def, ← inner_gradient_left]
  refine (abs_real_inner_le_norm _ _).trans ?_; rw [hnB k, mul_one]
  exact le_csSup (hK.bddAbove_image hcg.continuousOn)
    ⟨xB k, subset_convexHull ℝ _ ⟨Sum.inr k, rfl⟩, rfl⟩
/-- Classical internal-stencil Lebesgue bound `‖u^h‖_{∞,K} ≤ Λ_I ‖u‖_{∞,K}` when `ιB` is empty. -/
theorem supNormOn_neumannInterpolant_le_of_isEmpty_boundary [IsEmpty ιB] [Nonempty ιI]
    (hΦ : Continuous Φ) (hp : ∀ j, Continuous (p j)) {u : Euc[d] → ℝ} (hu : Continuous u) :
    supNormOn SH[xI, xB] (neumannInterpolant Φ xI xB nB p u) ≤
      internalLebesgueConst Φ xI xB nB p * supNormOn SH[xI, xB] u := by
  have : Nonempty (ιI ⊕ ιB) := ⟨Sum.inl (Classical.arbitrary ιI)⟩
  have hK := isCompact_stencilHull xI xB
  have h := supNormOn_weighted_sum_le (xI := xI) (xB := xB) (a := fun i ↦ u (xI i))
    (b := fun k ↦ normalDeriv u (xB k) (nB k))
    (supNormOn_nonneg (nonempty_stencilHull xI xB) hK hu) le_rfl
    (fun i ↦ le_supNormOn hu hK (show xI i ∈ SH[xI, xB] from
      subset_convexHull ℝ _ ⟨Sum.inl i, rfl⟩))
    (fun k ↦ IsEmpty.elim ‹IsEmpty ιB› k) (continuous_internalLebesgueFun xI xB nB p hΦ hp)
    (continuous_boundaryLebesgueFun xI xB nB p hΦ hp)
  rw [← funext (neumannInterpolant_eq_cardinalExpansion Φ xI xB nB p u), zero_mul, add_zero] at h
  exact h.trans_eq (mul_comm _ _)
section SmoothLebesgue
variable (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : deriv Φ 0 = 0) (hp : ∀ j, ContDiff ℝ 1 (p j))
include hΦ hΦ0 hp
/-- Global `C^1` smoothness of `cardinalFun` for `C^1` radial kernel `Φ` with `deriv Φ 0 = 0`. -/
theorem contDiff_one_cardinalFun (s : ιI ⊕ ιB) : ContDiff ℝ 1 (cardinalFun Φ xI xB nB p s) := by
  rw [cardinalFun_eq_polyInterpolant]; exact contDiff_one_polyInterpolant xI xB hΦ hΦ0 hp _ _
private lemma contDiff_one_neumannInterpolant (xI : ιI → Euc[d]) (xB nB : ιB → Euc[d])
    (u : Euc[d] → ℝ) : ContDiff ℝ 1 (neumannInterpolant Φ xI xB nB p u) := by
  rw [funext (neumannInterpolant_eq_cardinalExpansion Φ xI xB nB p u)]
  exact (ContDiff.sum fun i _ ↦ contDiff_const.mul
    (contDiff_one_cardinalFun hΦ hΦ0 hp (Sum.inl i))).add
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_one_cardinalFun hΦ hΦ0 hp (Sum.inr k)))
private lemma sub_neumannInterpolant_eq_of_mem (hM : IsUnit (interpMatrix Φ xI xB nB p).det)
    {u uStar : Euc[d] → ℝ} (hu : ContDiff ℝ 1 u) (huStar : uStar ∈ rbfTrialSubspace Φ xI xB p) :
    ContDiff ℝ 1 (u - uStar) ∧ u - neumannInterpolant Φ xI xB nB p u =
      (u - uStar) - neumannInterpolant Φ xI xB nB p (u - uStar) := by
  obtain ⟨α, β, hort, rfl⟩ := huStar
  have huStar_c1 := contDiff_one_polyInterpolant xI xB hΦ hΦ0 hp α β
  have hrepro := neumannInterpolant_eq_self_of_mem_rbfTrialSubspace hM
    (fun k s ↦ (contDiff_one_radialBasis hΦ hΦ0 _).differentiable one_ne_zero (xB k))
    (fun k j ↦ (hp j).differentiable one_ne_zero (xB k)) ⟨α, β, hort, rfl⟩
  refine ⟨hu.sub huStar_c1, ?_⟩; rw [neumannInterpolant_sub Φ xI xB nB p
    (fun k ↦ hu.differentiable one_ne_zero (xB k))
    (fun k ↦ huStar_c1.differentiable one_ne_zero (xB k)), hrepro]
  ext x; simp only [Pi.sub_apply]; ring
/-- Uniform interpolation error estimate for `uStar ∈ rbfTrialSubspace`. -/
theorem supNormOn_sub_neumannInterpolant_le [Nonempty (ιI ⊕ ιB)] (hnB : ∀ k, ‖nB k‖ = 1)
    (hM : IsUnit (interpMatrix Φ xI xB nB p).det) {u uStar : Euc[d] → ℝ} (hu : ContDiff ℝ 1 u)
    (huStar : uStar ∈ rbfTrialSubspace Φ xI xB p) :
    supNormOn SH[xI, xB] (u - neumannInterpolant Φ xI xB nB p u) ≤
      (1 + internalLebesgueConst Φ xI xB nB p) * supNormOn SH[xI, xB] (u - uStar) +
        boundaryLebesgueConst Φ xI xB nB p * gradSupNormOn SH[xI, xB] (u - uStar) := by
  obtain ⟨hd, hsp⟩ := sub_neumannInterpolant_eq_of_mem hΦ hΦ0 hp hM hu huStar; rw [hsp]
  linarith [supNormOn_sub_le (isCompact_stencilHull xI xB) (nonempty_stencilHull xI xB)
    hd.continuous (contDiff_one_neumannInterpolant hΦ hΦ0 hp xI xB nB (u - uStar)).continuous,
    supNormOn_neumannInterpolant_le (xI := xI) (xB := xB) (nB := nB) (p := p) hΦ.continuous
      (fun j ↦ (hp j).continuous) hnB hd]
/-- Derivative adjoint system `Mᵀ *ᵥ [∂_η ψ(x); ∂_η γ(x)] = [∂_η φ(x); ∂_η p(x)]`. -/
theorem transpose_interpMatrix_mulVec_fderiv_cardinal (hM : IsUnit (interpMatrix Φ xI xB nB p).det)
    (η : Fin d) (x : Euc[d]) : (interpMatrix Φ xI xB nB p)ᵀ *ᵥ
      Sum.elim (fun s ↦ fderiv ℝ (cardinalFun Φ xI xB nB p s) x e[η])
        (fun j ↦ fderiv ℝ (cardinalPolyMult Φ xI xB nB p j) x e[η]) =
      Sum.elim (fun s ↦ fderiv ℝ (radialBasis Φ (Sum.elim xI xB s)) x e[η])
        (fun j ↦ fderiv ℝ (p j) x e[η]) := by
  let A := ((interpMatrix Φ xI xB nB p)ᵀ)⁻¹
  have hd1 (s : ιI ⊕ ιB) := (contDiff_one_radialBasis hΦ hΦ0 (Sum.elim xI xB s)).differentiable
    one_ne_zero x; have hd2 (j : ιP) := (hp j).differentiable one_ne_zero x
  have hdf (r : (ιI ⊕ ιB) ⊕ ιP) : fderiv ℝ (fun y ↦ cardinalAdjointVec Φ xI xB nB p y r) x e[η] =
      (A *ᵥ Sum.elim (fun s ↦ fderiv ℝ (radialBasis Φ (Sum.elim xI xB s)) x e[η])
        (fun j ↦ fderiv ℝ (p j) x e[η])) r := by
    rw [show (fun y ↦ cardinalAdjointVec Φ xI xB nB p y r) =
      (fun y ↦ ∑ s, A r (Sum.inl s) * radialBasis Φ (Sum.elim xI xB s) y) +
        fun y ↦ ∑ j, A r (Sum.inr j) * p j y by
      ext y; simp [cardinalAdjointVec, A, mulVec, dotProduct, Fintype.sum_sum_type],
      fderiv_add (differentiableAt_sum_const_mul _ _ _ fun s _ ↦ hd1 s)
        (differentiableAt_sum_const_mul _ _ _ fun j _ ↦ hd2 j), add_apply,
      fderiv_sum_const_mul _ _ _ (fun s _ ↦ hd1 s), fderiv_sum_const_mul _ _ _ (fun j _ ↦ hd2 j)]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [show Sum.elim (fun s ↦ fderiv ℝ (cardinalFun Φ xI xB nB p s) x e[η])
      (fun j ↦ fderiv ℝ (cardinalPolyMult Φ xI xB nB p j) x e[η]) =
      A *ᵥ Sum.elim (fun s ↦ fderiv ℝ (radialBasis Φ (Sum.elim xI xB s)) x e[η])
        (fun j ↦ fderiv ℝ (p j) x e[η]) by ext (_ | _) <;> exact hdf _,
    mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_transpose _ hM), one_mulVec]
/-- First-order Sobolev Lebesgue stability bound `‖u^h‖_{W^{1,∞}(K)} ≤ ‖u‖_{W^{1,∞}(K)} Λ_m`. -/
theorem w1InfNormOn_neumannInterpolant_le [Nonempty (ιI ⊕ ιB)] (hnB : ∀ k, ‖nB k‖ = 1)
    {u : Euc[d] → ℝ} (hu : ContDiff ℝ 1 u) :
    w1InfNormOn SH[xI, xB] (neumannInterpolant Φ xI xB nB p u) ≤
      w1InfNormOn SH[xI, xB] u * sobolevLebesgueConst Φ xI xB nB p := by
  have hK := isCompact_stencilHull xI xB; have hne := nonempty_stencilHull xI xB
  let M0 := supNormOn SH[xI, xB] u; have hM0 : 0 ≤ M0 := supNormOn_nonneg hne hK hu.continuous
  let M1 := ∑ η : Fin d, supNormOn SH[xI, xB] (fun x ↦ fderiv ℝ u x e[η])
  have hM1 : 0 ≤ M1 := Finset.sum_nonneg fun η _ ↦ supNormOn_nonneg hne hK (cont_fderiv_coord hu η)
  have hcI := continuous_internalLebesgueFun xI xB nB p hΦ.continuous fun j ↦ (hp j).continuous
  have hcB := continuous_boundaryLebesgueFun xI xB nB p hΦ.continuous fun j ↦ (hp j).continuous
  have hLI : 0 ≤ internalLebesgueConst Φ xI xB nB p := csSup_sum_abs_nonneg hne hK hcI
  have hLB : 0 ≤ boundaryLebesgueConst Φ xI xB nB p := csSup_sum_abs_nonneg hne hK hcB
  have h0_le : supNormOn SH[xI, xB] (neumannInterpolant Φ xI xB nB p u) ≤
      M0 * internalLebesgueConst Φ xI xB nB p + M1 * boundaryLebesgueConst Φ xI xB nB p := by
    rw [funext (neumannInterpolant_eq_cardinalExpansion Φ xI xB nB p u)]
    exact supNormOn_weighted_sum_le hM0 hM1
      (fun i ↦ le_supNormOn hu.continuous hK (subset_convexHull ℝ _ ⟨Sum.inl i, rfl⟩))
      (fun k ↦ abs_normalDeriv_le_sum_coord hnB hu k) hcI hcB
  have hcdI (η : Fin d) := continuous_finset_sum_apply Finset.univ fun i _ ↦ (cont_fderiv_coord
    (contDiff_one_cardinalFun (xI := xI) (xB := xB) (nB := nB) hΦ hΦ0 hp (Sum.inl i)) η).abs
  have hcdB (η : Fin d) := continuous_finset_sum_apply Finset.univ fun k _ ↦ (cont_fderiv_coord
    (contDiff_one_cardinalFun (xI := xI) (xB := xB) (nB := nB) hΦ hΦ0 hp (Sum.inr k)) η).abs
  have h1_le (η : Fin d) : supNormOn SH[xI, xB]
      (fun x ↦ fderiv ℝ (neumannInterpolant Φ xI xB nB p u) x e[η]) ≤
      M0 * derivInternalLebesgueConst Φ xI xB nB p η +
        M1 * derivBoundaryLebesgueConst Φ xI xB nB p η := by
    have hf : (fun x ↦ fderiv ℝ (neumannInterpolant Φ xI xB nB p u) x e[η]) = fun x ↦
        (∑ i, u (xI i) * fderiv ℝ (cardinalFun Φ xI xB nB p (Sum.inl i)) x e[η]) +
          ∑ k, normalDeriv u (xB k) (nB k) *
            fderiv ℝ (cardinalFun Φ xI xB nB p (Sum.inr k)) x e[η] := by
      ext x; have hds := fun s ↦ (contDiff_one_cardinalFun (xI := xI) (xB := xB) (nB := nB) hΦ hΦ0
        hp s).differentiable one_ne_zero x; rw [show neumannInterpolant Φ xI xB nB p u =
          (fun y ↦ ∑ i, u (xI i) * cardinalFun Φ xI xB nB p (Sum.inl i) y) +
            fun y ↦ ∑ k, normalDeriv u (xB k) (nB k) * cardinalFun Φ xI xB nB p (Sum.inr k) y by
          ext y; exact neumannInterpolant_eq_cardinalExpansion _ _ _ _ _ _ _,
        fderiv_add (differentiableAt_sum_const_mul _ _ _ fun i _ ↦ hds (Sum.inl i))
          (differentiableAt_sum_const_mul _ _ _ fun k _ ↦ hds (Sum.inr k)), add_apply,
        fderiv_sum_const_mul _ _ _ (fun i _ ↦ hds (Sum.inl i)),
        fderiv_sum_const_mul _ _ _ (fun k _ ↦ hds (Sum.inr k))]
    rw [hf]; exact supNormOn_weighted_sum_le hM0 hM1
      (fun i ↦ le_supNormOn hu.continuous hK (subset_convexHull ℝ _ ⟨Sum.inl i, rfl⟩))
      (fun k ↦ abs_normalDeriv_le_sum_coord hnB hu k) (hcdI η) (hcdB η)
  have hdI : 0 ≤ ∑ η, derivInternalLebesgueConst Φ xI xB nB p η :=
    Finset.sum_nonneg fun η _ ↦ csSup_sum_abs_nonneg hne hK (hcdI η)
  have hdB : 0 ≤ ∑ η, derivBoundaryLebesgueConst Φ xI xB nB p η :=
    Finset.sum_nonneg fun η _ ↦ csSup_sum_abs_nonneg hne hK (hcdB η)
  have hsum1 := Finset.sum_le_sum fun η (_ : η ∈ Finset.univ) ↦ h1_le η
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
  change _ ≤ (M0 + M1) * _
  rw [w1InfNormOn, sobolevLebesgueConst, Finset.sum_add_distrib]; nlinarith
/-- First-order Sobolev interpolation error estimate for `uStar ∈ rbfTrialSubspace`. -/
theorem w1InfNormOn_sub_neumannInterpolant_le [Nonempty (ιI ⊕ ιB)] (hnB : ∀ k, ‖nB k‖ = 1)
    (hM : IsUnit (interpMatrix Φ xI xB nB p).det) {u uStar : Euc[d] → ℝ} (hu : ContDiff ℝ 1 u)
    (huStar : uStar ∈ rbfTrialSubspace Φ xI xB p) :
    w1InfNormOn SH[xI, xB] (u - neumannInterpolant Φ xI xB nB p u) ≤
      (1 + sobolevLebesgueConst Φ xI xB nB p) * w1InfNormOn SH[xI, xB] (u - uStar) := by
  obtain ⟨he, hsp⟩ := sub_neumannInterpolant_eq_of_mem hΦ hΦ0 hp hM hu huStar; rw [hsp]
  linarith [w1InfNormOn_sub_le (isCompact_stencilHull xI xB) (nonempty_stencilHull xI xB) he
    (contDiff_one_neumannInterpolant hΦ hΦ0 hp xI xB nB (u - uStar)),
    w1InfNormOn_neumannInterpolant_le (xI := xI) (xB := xB) (nB := nB) (p := p) hΦ hΦ0 hp hnB he]
end SmoothLebesgue
end LebesgueEstimates
end Papers.arxiv_2207_06725
