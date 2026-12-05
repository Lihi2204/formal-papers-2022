module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Sun, "U-duality and Courant Algebroid
   in Exceptional Field Theory", arXiv:2211.08286 (v1), https://arxiv.org/abs/2211.08286.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08286.Defs
public import PaperLib.Geometry.Manifold.CourantAlgebroid.HigherCourant
public import PaperLib.Geometry.Manifold.PoissonManifold.CotangentAlgebroid
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Lie Algebroid, Courant Algebroid, and M-Theory Generalized Metric (`arXiv:2211.08286v1`)

Sections 2 and 3 of Rui Sun, *U-duality and Courant Algebroid in Exceptional Field Theory*
(`arXiv:2211.08286v1`), formalized under standard Lean axioms:

1. **`O(d, d)` T-duality, anchor linear algebra, and Lie algebroids**: `oddBlockMatrix`, `oddEta`,
   `IsOddOrthogonal`, `B`/`β`-shifts, `anchorDual`, `TauCeti.LieAlgebroid` laws, tangent Lie
   algebroid specialization, and Poisson cotangent Koszul bracket (smooth Cartan + flat `fderiv`).
2. **`TM ⊕ Λ² T*M` Courant algebroid and 3-form gauge closure**: `pullbackBundleMetric`,
   `ExftSection`, `exftGenLieDeriv`, `exftCourantBracket`, `exftJacobiator`, exact-term dropout in
   `δ_{[X, Y]_C} C`, and Jacobiator gauge closure `δ_{J(X, Y, Z)} C = 0`.
3. **M-theory 4-form strength, `3 + 1` split, M2-brane integrand, and generalized metric**:
   `fourFormFieldStrength`, `coordFourFormStrength` gauge invariance, kinetic and 11D Chern–Simons
   densities, `spatialMagneticAndElectric`, `m2BraneLagrangian`, and `mTheoryGenMetric` with
   unitriangular twist factorization, `(1 / √2)` tensor congruence, `PosDef`, and `L > 0`.

## Main declarations

- `Papers.«arxiv-2211.08286».oddBlockMatrix`, `Papers.«arxiv-2211.08286».IsOddOrthogonal`,
  `Papers.«arxiv-2211.08286».isOddOrthogonal_block_iff`, `Papers.«arxiv-2211.08286».anchorDual`.
- `Papers.«arxiv-2211.08286».lieAlgebroid_leibniz`, `Papers.«arxiv-2211.08286».lieAlgebroid_jacobi`,
  `Papers.«arxiv-2211.08286».lieAlgebroid_anchor_hom`,
  `Papers.«arxiv-2211.08286».poissonKoszulBracket_eq_cartan`,
  `Papers.«arxiv-2211.08286».coordKoszulBracket`,
  `Papers.«arxiv-2211.08286».coordKoszulBracket_skew`.
- `Papers.«arxiv-2211.08286».pullbackBundleMetric`, `Papers.«arxiv-2211.08286».ExftSection`,
  `Papers.«arxiv-2211.08286».exftGenLieDeriv`, `Papers.«arxiv-2211.08286».exftCourantBracket`,
  `Papers.«arxiv-2211.08286».exftJacobiator`,
  `Papers.«arxiv-2211.08286».threeFormGaugeVar_jacobiator_eq_zero`.
- `Papers.«arxiv-2211.08286».fourFormFieldStrength`, `Papers.«arxiv-2211.08286».m2BraneLagrangian`,
  `Papers.«arxiv-2211.08286».mTheoryGenMetric`,
  `Papers.«arxiv-2211.08286».mTheoryGenMetric_eq_twist`,
  `Papers.«arxiv-2211.08286».posDef_mTheoryGenMetric`,
  `Papers.«arxiv-2211.08286».mTheoryGenLagrangian_pos`,
  `Papers.«arxiv-2211.08286».mTheoryGenDivergence_skew_eq_zero`.

## Source correspondence

- `main-M.tex`: Section 2 (`\label{sec:algebroid}`, `\label{abcd}`,
  `\label{fig_01}`, `\label{Leibniz}`, `\label{jacobii}`, `\label{anhom}`, `\label{koszul}`,
  `\label{TMdelta}`, `\label{defgenLie}`, `\label{Courant}`, `\label{bid}`, lines 221–402) and
  Section 3 (`\label{kin}`, `\label{eq:M2action}`, `\label{genmet}`, `\label{genmet1}`,
  `\label{genm}`, `\label{lag}`, lines 437–524).
-/

public section
noncomputable section

namespace Papers.arxiv_2211_08286

open Matrix BigOperators Finset Bundle Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### 1. `O(d, d)` T-duality transformations and anchor linear algebra -/

/-- `O(d, d)` block matrix `[[a, b], [c, dMat]]` acting on `(Fin d ⊕ Fin d) → ℝ`. -/
def oddBlockMatrix {d : ℕ} (a b c dMat : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks a b c dMat
/-- Action of `oddBlockMatrix a b c dMat` on a vector-covector tuple `Sum.elim X ξ`. -/
@[simp, grind =] theorem oddBlockMatrix_mulVec_elim {d : ℕ}
    (a b c dMat : Matrix (Fin d) (Fin d) ℝ) (X ξ : Fin d → ℝ) :
    oddBlockMatrix a b c dMat *ᵥ Sum.elim X ξ =
      Sum.elim (a *ᵥ X + b *ᵥ ξ) (c *ᵥ X + dMat *ᵥ ξ) := by
  simp [oddBlockMatrix, Matrix.fromBlocks_mulVec]

/-- Split-signature neutral `O(d, d)` pairing matrix `[[0, I], [I, 0]]`. -/
def oddEta (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks 0 1 1 0
/-- `oddEta d` is symmetric. -/
@[simp] theorem oddEta_transpose (d : ℕ) : (oddEta d)ᵀ = oddEta d := by
  simp [oddEta, Matrix.fromBlocks_transpose]

/-- Predicate that `U` preserves the `O(d, d)` split pairing `oddEta d`. -/
def IsOddOrthogonal {d : ℕ} (U : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) : Prop :=
  Uᵀ * oddEta d * U = oddEta d
/-- Unfolding equivalence for `IsOddOrthogonal`. -/
@[simp, grind =] theorem isOddOrthogonal_iff {d : ℕ}
    (U : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    IsOddOrthogonal U ↔ Uᵀ * oddEta d * U = oddEta d := by rfl

/-- Block characterization of `O(d, d)` transformations `[[a, b], [c, dMat]]`. -/
theorem isOddOrthogonal_block_iff {d : ℕ} (a b c dMat : Matrix (Fin d) (Fin d) ℝ) :
    IsOddOrthogonal (oddBlockMatrix a b c dMat) ↔
      aᵀ * c + cᵀ * a = 0 ∧ bᵀ * dMat + dMatᵀ * b = 0 ∧ aᵀ * dMat + cᵀ * b = 1 := by
  rw [isOddOrthogonal_iff, oddBlockMatrix, oddEta, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, Matrix.fromBlocks_inj]
  refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨by rw [add_comm]; exact h1, by rw [add_comm]; exact h4,
      by rw [add_comm]; exact h2⟩, fun ⟨h1, h4, h2⟩ ↦ ⟨by rw [add_comm]; exact h1,
      by rw [add_comm]; exact h2, ?_, by rw [add_comm]; exact h4⟩⟩
  have ht := congrArg Matrix.transpose h2
  rwa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.transpose_one] at ht

/-- The identity matrix belongs to `O(d, d)`. -/
theorem isOddOrthogonal_one (d : ℕ) :
    IsOddOrthogonal (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by simp [isOddOrthogonal_iff]
/-- Multiplicative closure of `O(d, d)` matrices. -/
theorem IsOddOrthogonal.mul {d : ℕ} {U V : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hU : IsOddOrthogonal U) (hV : IsOddOrthogonal V) : IsOddOrthogonal (U * V) := by
  rw [isOddOrthogonal_iff] at hU hV ⊢
  calc (U * V)ᵀ * oddEta d * (U * V)
      = Vᵀ * (Uᵀ * oddEta d * U) * V := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Vᵀ * oddEta d * V := by rw [hU]
    _ = oddEta d := hV

/-- Antisymmetric `B`-field shear `[[I, 0], [B, I]]` lies in `O(d, d)`. -/
theorem isOddOrthogonal_bShift {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = -B) :
    IsOddOrthogonal (oddBlockMatrix 1 0 B 1) := by rw [isOddOrthogonal_block_iff]; simp [hB]
/-- Antisymmetric bivector `β`-shift `[[I, β], [0, I]]` lies in `O(d, d)`. -/
theorem isOddOrthogonal_betaShift {d : ℕ} {β : Matrix (Fin d) (Fin d) ℝ} (hβ : βᵀ = -β) :
    IsOddOrthogonal (oddBlockMatrix 1 β 0 1) := by rw [isOddOrthogonal_block_iff]; simp [hβ]

/-- Contragredient dual anchor matrix `ρ^* = (ρ⁻¹)ᵀ` mapping `T*M` to the Lie algebroid dual. -/
def anchorDual {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := (ρ⁻¹)ᵀ
/-- Entrywise evaluation of `anchorDual`. -/
@[simp, grind =] theorem anchorDual_apply {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    anchorDual ρ i j = ρ⁻¹ j i := by rfl

/-- Inverse-transpose identity `(ρᵀ)⁻¹ = anchorDual ρ`, mutual invertibility with `ρᵀ`,
homomorphism law `anchorDual (ρ * σ) = anchorDual ρ * anchorDual σ`, and `O(d, d)` frame embedding
`[[ρ, 0], [0, anchorDual ρ]]` for invertible `ρ`. -/
theorem transpose_inv_eq_anchorDual {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℝ} (hρ : IsUnit ρ.det)
    (σ : Matrix (Fin d) (Fin d) ℝ) :
    (ρᵀ)⁻¹ = anchorDual ρ ∧ ρᵀ * anchorDual ρ = 1 ∧ anchorDual ρ * ρᵀ = 1 ∧
      anchorDual (ρ * σ) = anchorDual ρ * anchorDual σ ∧
      IsOddOrthogonal (oddBlockMatrix ρ 0 0 (anchorDual ρ)) := by
  have hL : ρᵀ * anchorDual ρ = 1 := by
    rw [anchorDual, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul ρ hρ, Matrix.transpose_one]
  have hR : anchorDual ρ * ρᵀ = 1 := by
    rw [anchorDual, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv ρ hρ, Matrix.transpose_one]
  refine ⟨(Matrix.transpose_nonsing_inv ρ).symm, hL, hR, by simp [anchorDual, Matrix.mul_inv_rev],
    by rw [isOddOrthogonal_block_iff]; simp [hL]⟩

/-! ### 2. Lie algebroids: general laws, tangent bundle, and Poisson Koszul bracket -/

section LieAlgebroidLaws
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Right Leibniz rule `[s₁, f • s₂]_E = f • [s₁, s₂]_E + (ρ(s₁) f) • s₂` on `A`. -/
theorem lieAlgebroid_leibniz (A : LieAlgebroid I F V) (s₁ s₂ : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.bracket s₁ (f • s₂) = f • A.bracket s₁ s₂ + A.anchorDeriv s₁ f • s₂ :=
  A.bracket_smul_right s₁ s₂ f

/-- Left Loday–Jacobi identity `[s₁, [s₂, s₃]_E]_E = [[s₁, s₂]_E, s₃]_E + [s₂, [s₁, s₃]_E]_E`. -/
theorem lieAlgebroid_jacobi (A : LieAlgebroid I F V) (s₁ s₂ s₃ : Cₛ^∞⟮I; F, V⟯) :
    A.bracket s₁ (A.bracket s₂ s₃) =
      A.bracket (A.bracket s₁ s₂) s₃ + A.bracket s₂ (A.bracket s₁ s₃) :=
  A.bracket_bracket s₁ s₂ s₃

/-- Anchor homomorphism `ρ([s₁, s₂]_E) = [ρ(s₁), ρ(s₂)]_L` into `LieAlgebroid.tangent I M`. -/
theorem lieAlgebroid_anchor_hom [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] (A : LieAlgebroid I F V) (s₁ s₂ : Cₛ^∞⟮I; F, V⟯) :
    A.anchorField (A.bracket s₁ s₂) =
      (LieAlgebroid.tangent I M).bracket (A.anchorField s₁) (A.anchorField s₂) := by
  ext x; rw [LieAlgebroid.anchorField_apply, A.anchor_bracket s₁ s₂ x,
    LieAlgebroid.tangent_bracket_apply]

/-- On `LieAlgebroid.tangent I M`, `anchorField` is the identity map on smooth vector fields. -/
@[simp] theorem tangentLieAlgebroid_anchorField_eq_id [FiniteDimensional ℝ E]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (LieAlgebroid.tangent I M).anchorField X = X := by ext x; simp

end LieAlgebroidLaws

section PoissonCotangentLaws
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Smooth Cartan formula `[ξ, η]_K = L_{β♯(ξ)} η - ι_{β♯(η)} dξ` for the Koszul bracket on smooth
one-forms of a Poisson manifold `(M, B)`, with Leibniz, Loday–Jacobi, and anchor homomorphism. -/
theorem poissonKoszulBracket_eq_cartan (hB : B.IsPoissonBracket)
    (ξ η ζ : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) :
    hB.oneFormKoszulBracket ξ η =
        SmoothForm.lieDeriv (hB.oneFormField ξ) η -
          (mextDerivₗ I 1 ξ).interior (hB.oneFormField η) ∧
      hB.oneFormKoszulBracket ξ (f • η) =
        f • hB.oneFormKoszulBracket ξ η +
          (derivationEquivSmoothVectorField.symm (hB.oneFormField ξ) f) • η ∧
      hB.oneFormKoszulBracket ξ (hB.oneFormKoszulBracket η ζ) =
        hB.oneFormKoszulBracket (hB.oneFormKoszulBracket ξ η) ζ +
          hB.oneFormKoszulBracket η (hB.oneFormKoszulBracket ξ ζ) ∧
      hB.oneFormField (hB.oneFormKoszulBracket ξ η) =
        (LieAlgebroid.tangent I M).bracket (hB.oneFormField ξ) (hB.oneFormField η) := by
  refine ⟨Subtype.ext ?_, hB.oneFormKoszulBracket_smul_right ξ η f,
    hB.oneFormKoszulBracket_leibniz_lie ξ η ζ, ?_⟩
  · simpa only [Submodule.coe_sub, SmoothForm.coe_lieDeriv, SmoothForm.coe_interior,
      mextDerivₗ_apply] using hB.oneFormKoszulBracket_eq_mlieDerivForm_sub_interior ξ η
  · ext x; rw [hB.oneFormField_oneFormKoszulBracket ξ η x, LieAlgebroid.tangent_bracket_apply]

end PoissonCotangentLaws

/-- Directional coordinate partial derivative `∂_a f(x)` on `Fin d → ℝ` via `fderiv ℝ`. -/
def coordDeriv {d : ℕ} (a : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single a 1)

/-- Definitional expansion of `coordDeriv`. -/
theorem coordDeriv_def {d : ℕ} (a : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordDeriv a f x = fderiv ℝ f x (Pi.single a 1) := by rfl

private lemma coordDeriv_neg {d : ℕ} (a : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordDeriv a (fun y ↦ -f y) x = -coordDeriv a f x := by
  change fderiv ℝ (-f) x (Pi.single a 1) = -fderiv ℝ f x (Pi.single a 1)
  rw [fderiv_neg, neg_apply]

/-- Flat-chart coordinate Koszul bracket
`([ξ, η]_K)_m = ∑_{a, b} (ξ_a β^{ab} ∂_b η_m - η_a β^{ab} ∂_b ξ_m + ξ_a η_b ∂_m β^{ab})`. -/
def coordKoszulBracket {d : ℕ} (β : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (ξ η : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (m : Fin d) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d,
    (ξ x a * β x a b * coordDeriv b (fun y ↦ η y m) x -
      η x a * β x a b * coordDeriv b (fun y ↦ ξ y m) x +
      ξ x a * η x b * coordDeriv m (fun y ↦ β y a b) x)

/-- Skew-symmetry and right Leibniz rule of `coordKoszulBracket` for antisymmetric `β`. -/
theorem coordKoszulBracket_skew {d : ℕ} {β : (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hβ : ∀ y a b, β y b a = -β y a b) (ξ η : (Fin d → ℝ) → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (m : Fin d)
    (hf : DifferentiableAt ℝ f x) (hη : DifferentiableAt ℝ (fun y ↦ η y m) x) :
    coordKoszulBracket β ξ η x m = -coordKoszulBracket β η ξ x m ∧
      coordKoszulBracket β ξ (fun y k ↦ f y * η y k) x m =
        f x * coordKoszulBracket β ξ η x m +
          (∑ a, ∑ b, ξ x a * β x a b * coordDeriv b f x) * η x m := by
  refine ⟨?_, ?_⟩
  · rw [coordKoszulBracket, coordKoszulBracket, ← sub_eq_zero, sub_neg_eq_add]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hswap : ∑ a, ∑ b, η x a * ξ x b * coordDeriv m (fun y ↦ β y a b) x =
        -(∑ a, ∑ b, ξ x a * η x b * coordDeriv m (fun y ↦ β y a b) x) := by
      rw [Finset.sum_comm]; simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hfun : (fun y ↦ β y b a) = fun y ↦ -β y a b := funext fun y ↦ hβ y a b
      rw [hfun, coordDeriv_neg]; ring
    rw [hswap]; ring
  · rw [coordKoszulBracket, coordKoszulBracket, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hmul : coordDeriv b (fun y ↦ f y * η y m) x =
        f x * coordDeriv b (fun y ↦ η y m) x + coordDeriv b f x * η x m := by
      rw [coordDeriv_def, coordDeriv_def, coordDeriv_def,
        show (fun y ↦ f y * η y m) = f * (fun y ↦ η y m) from rfl, fderiv_mul hf hη]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    rw [hmul]; ring

/-! ### 3. `TM ⊕ Λ² T*M` Courant algebroid and 3-form gauge closure -/

private lemma sum_elim_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (u₁ w₁ : m → ℝ) (u₂ w₂ : n → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim w₁ w₂ = u₁ ⬝ᵥ w₁ + u₂ ⬝ᵥ w₂ := by
  simp [dotProduct, Fintype.sum_sum_type]
/-- Pullback metric `g + cᵀ * h * c` on `TM` induced by `c : TM → Λ² T*M` and metric `h`. -/
def pullbackBundleMetric {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (c : Matrix (AntisymmPair d) (Fin d) ℝ)
    (h : Matrix (AntisymmPair d) (AntisymmPair d) ℝ) : Matrix (Fin d) (Fin d) ℝ := g + cᵀ * h * c
/-- Quadratic-form pullback identity, symmetry, and `PosDef` of `pullbackBundleMetric g c h`. -/
theorem pullbackBundleMetric_symm_and_posDef {d : ℕ} {g : Matrix (Fin d) (Fin d) ℝ}
    (c : Matrix (AntisymmPair d) (Fin d) ℝ) {h : Matrix (AntisymmPair d) (AntisymmPair d) ℝ}
    (hg : g.PosDef) (hh : h.PosDef) (v : Fin d → ℝ) :
    Sum.elim v (c *ᵥ v) ⬝ᵥ (Matrix.fromBlocks g 0 0 h *ᵥ Sum.elim v (c *ᵥ v)) =
        v ⬝ᵥ (pullbackBundleMetric g c h *ᵥ v) ∧
      (pullbackBundleMetric g c h).IsSymm ∧ (pullbackBundleMetric g c h).PosDef := by
  have hpos : (pullbackBundleMetric g c h).PosDef := hg.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hh.posSemidef.conjTranspose_mul_mul_same c)
  refine ⟨?_, by rw [Matrix.IsSymm]; simpa only [Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hpos.isHermitian, hpos⟩
  have hcv : c *ᵥ v = v ᵥ* cᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.star_mulVec c v
  rw [pullbackBundleMetric, Matrix.fromBlocks_mulVec, Matrix.add_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    sum_elim_dotProduct, dotProduct_add]
  rw [Matrix.mulVec_mulVec, hcv, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

section ExftCourantAlgebroid
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
/-- Smooth sections `𝔛(M) × Ω²(M)` of the M2-brane extended tangent bundle `TM ⊕ Λ² T*M`. -/
abbrev ExftSection (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] : Type _ := HigherCourant.Section I M 2

section GaugeAndFieldStrength
variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
/-- Abelian 2-form gauge transformation `C ↦ C + dλ` of a smooth 3-form potential `C`. -/
def threeFormGaugeShift (C : SmoothForm I M ℝ 3) (lam : SmoothForm I M ℝ 2) : SmoothForm I M ℝ 3 :=
  C + mextDerivₗ I 2 lam
/-- Infinitesimal gauge variation `δ_X C = dλ` generated by `X = (x, λ) : ExftSection I M`. -/
def threeFormGaugeVar (X : ExftSection I M) : SmoothForm I M ℝ 3 := mextDerivₗ I 2 X.2
/-- Abelian 4-form field strength `F = dC` of a smooth 3-form potential `C`. -/
def fourFormFieldStrength (C : SmoothForm I M ℝ 3) : SmoothForm I M ℝ 4 := mextDerivₗ I 3 C
/-- Gauge invariance `d(C + dΛ) = dC` of `fourFormFieldStrength` under `threeFormGaugeShift`. -/
@[simp] theorem fourFormFieldStrength_threeFormGaugeShift (C : SmoothForm I M ℝ 3)
    (Λ : SmoothForm I M ℝ 2) :
    fourFormFieldStrength (threeFormGaugeShift C Λ) = fourFormFieldStrength C := by
  have hd2 : mextDerivₗ I 3 (mextDerivₗ I 2 Λ) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 2) Λ
  simp [fourFormFieldStrength, threeFormGaugeShift, hd2]
end GaugeAndFieldStrength

section BracketsAndClosure
variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
/-- Generalized Lie derivative `L̂_X V = ([x, v], L_x μ - ι_v dλ)` on `ExftSection I M`. -/
def exftGenLieDeriv : ExftSection I M →ₗ[ℝ] ExftSection I M →ₗ[ℝ] ExftSection I M :=
  HigherCourant.dorfmanBracket (I := I) (M := M) (p := 2)
/-- Explicit component formula `exftGenLieDeriv X V = ([x, v], L_x μ - ι_v dλ)`. -/
theorem exftGenLieDeriv_eq (X V : ExftSection I M) :
    exftGenLieDeriv X V = ((LieAlgebroid.tangent I M).bracket X.1 V.1,
      SmoothForm.lieDeriv X.1 V.2 - (mextDerivₗ I 2 X.2).interior V.1) :=
  HigherCourant.dorfmanBracket_def X V
/-- Courant bracket `[X, Y]_C = (1 / 2) (L̂_X Y - L̂_Y X)` on `TM ⊕ Λ² T*M`. -/
def exftCourantBracket : ExftSection I M →ₗ[ℝ] ExftSection I M →ₗ[ℝ] ExftSection I M :=
  HigherCourant.courantBracket (I := I) (M := M) (p := 1)

/-- Antisymmetrization and Cartan expansion
`[X, Y]_C = ([x, y], L_x η - L_y λ + (1 / 2) d(ι_y λ - ι_x η))` of `exftCourantBracket`. -/
theorem exftCourantBracket_eq (X Y : ExftSection I M) :
    exftCourantBracket X Y = (2⁻¹ : ℝ) • (exftGenLieDeriv X Y - exftGenLieDeriv Y X) ∧
      exftCourantBracket X Y = ((LieAlgebroid.tangent I M).bracket X.1 Y.1,
        SmoothForm.lieDeriv X.1 Y.2 - SmoothForm.lieDeriv Y.1 X.2 +
          (2⁻¹ : ℝ) • mextDerivₗ I 1 (X.2.interior Y.1 - Y.2.interior X.1)) :=
  ⟨HigherCourant.courantBracket_def X Y, HigherCourant.courantBracket_eq X Y⟩

/-- Courant Jacobiator `J(X, Y, Z) = [[X, Y]_C, Z]_C + [[Y, Z]_C, X]_C + [[Z, X]_C, Y]_C`. -/
def exftJacobiator (X Y Z : ExftSection I M) : ExftSection I M :=
  HigherCourant.jacobiator (I := I) (M := M) (p := 1) X Y Z

/-- Exact differential formula
`J(X, Y, Z) = (0, (1 / 4) d((ι_x L_y - ι_y L_x)κ + (ι_y L_z - ι_z L_y)λ + (ι_z L_x - ι_x L_z)μ))`
for `exftJacobiator`. -/
theorem exftJacobiator_eq (X Y Z : ExftSection I M) :
    exftJacobiator X Y Z = HigherCourant.diffLift ((4⁻¹ : ℝ) •
      ((SmoothForm.lieDeriv Y.1 Z.2).interior X.1 - (SmoothForm.lieDeriv X.1 Z.2).interior Y.1 +
      ((SmoothForm.lieDeriv Z.1 X.2).interior Y.1 - (SmoothForm.lieDeriv Y.1 X.2).interior Z.1) +
      ((SmoothForm.lieDeriv X.1 Y.2).interior Z.1 - (SmoothForm.lieDeriv Z.1 Y.2).interior X.1))) :=
  HigherCourant.jacobiator_eq X Y Z

/-- The exact `(1 / 2) d(ι_y λ - ι_x η)` term in `[X, Y]_C` drops out of `δ_{[X, Y]_C} C`. -/
theorem threeFormGaugeVar_courantBracket (X Y : ExftSection I M) :
    threeFormGaugeVar (exftCourantBracket X Y) =
      mextDerivₗ I 2 (SmoothForm.lieDeriv X.1 Y.2 - SmoothForm.lieDeriv Y.1 X.2) := by
  have hd2 : mextDerivₗ I 2 (mextDerivₗ I 1 (X.2.interior Y.1 - Y.2.interior X.1)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) _
  rw [threeFormGaugeVar, (exftCourantBracket_eq X Y).2, map_add, map_smul, hd2, smul_zero, add_zero]

/-- **Gauge Closure of the Courant Jacobiator**: `δ_{J(X, Y, Z)} C = 0` on the 3-form potential. -/
@[simp] theorem threeFormGaugeVar_jacobiator_eq_zero (X Y Z : ExftSection I M) :
    threeFormGaugeVar (exftJacobiator X Y Z) = 0 :=
  HigherCourant.jacobiator_isClosed (p := 1) X Y Z

/-- Shifting `C` by `(exftJacobiator X Y Z).2` leaves `C` invariant. -/
@[simp] theorem threeFormGaugeShift_jacobiator (C : SmoothForm I M ℝ 3) (X Y Z : ExftSection I M) :
    threeFormGaugeShift C (exftJacobiator X Y Z).2 = C := by
  change C + threeFormGaugeVar (exftJacobiator X Y Z) = C
  rw [threeFormGaugeVar_jacobiator_eq_zero, add_zero]
end BracketsAndClosure
end ExftCourantAlgebroid

/-! ### 4. Coordinate 4-form field strength, `3 + 1` split, and M2-brane integrand -/

private lemma differentiableAt_coordDeriv_of_contDiff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (b : Fin d) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (fun y ↦ coordDeriv b f y) x := by
  let L : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)
  exact L.differentiableAt.comp x
    ((hf.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)

private lemma coordDeriv_comm_of_contDiff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (a b : Fin d) (x : Fin d → ℝ) :
    coordDeriv a (fun y ↦ coordDeriv b f y) x = coordDeriv b (fun y ↦ coordDeriv a f y) x := by
  have hdf (i j : Fin d) : coordDeriv i (fun y ↦ coordDeriv j f y) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    let L : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    simpa [L, coordDeriv_def, Function.comp_def] using
      congrArg (fun D : (Fin d → ℝ) →L[ℝ] ℝ ↦ D (Pi.single i 1))
        (L.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  rw [hdf a b, hdf b a]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single a 1) (Pi.single b 1)

/-- Coordinate 4-form field strength `F_{abcd} = 4 ∂_{[a} C_{bcd]}` on `Fin d → ℝ`. -/
def coordFourFormStrength {d : ℕ} (C : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (x : Fin d → ℝ) (a b c e : Fin d) : ℝ :=
  coordDeriv a (fun y ↦ C y b c e) x - coordDeriv b (fun y ↦ C y a c e) x +
    coordDeriv c (fun y ↦ C y a b e) x - coordDeriv e (fun y ↦ C y a b c) x

/-- Coordinate 2-form gauge transformation `C_{abc} + 3 ∂_{[a} Λ_{bc]}` on `Fin d → ℝ`. -/
def coordThreeFormGaugeShift {d : ℕ} (C : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (Λ : (Fin d → ℝ) → Fin d → Fin d → ℝ) (x : Fin d → ℝ) (a b c : Fin d) : ℝ :=
  C x a b c + coordDeriv a (fun y ↦ Λ y b c) x + coordDeriv b (fun y ↦ Λ y c a) x +
    coordDeriv c (fun y ↦ Λ y a b) x

/-- Coordinate kinetic Lagrangian density `-(1 / 48) √(det g) F_{abcd} F^{abcd}`. -/
def fourFormKineticDensity {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (F : Fin d → Fin d → Fin d → Fin d → ℝ) : ℝ :=
  -(48⁻¹ : ℝ) * Real.sqrt g.det *
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ a', ∑ b', ∑ c', ∑ e',
      g⁻¹ a a' * g⁻¹ b b' * g⁻¹ c c' * g⁻¹ e e' * F a b c e * F a' b' c' e'

/-- Eleven-dimensional Chern–Simons Lagrangian density
`λ ∑_{idx} ε^{a₁ … a₁₁} C_{a₁ a₂ a₃} F_{a₄ a₅ a₆ a₇} F_{a₈ a₉ a₁₀ a₁₁}`. -/
def elevenDimChernSimonsDensity (lam : ℝ) (C : Fin 11 → Fin 11 → Fin 11 → ℝ)
    (F : Fin 11 → Fin 11 → Fin 11 → Fin 11 → ℝ) : ℝ :=
  lam * ∑ idx : Fin 11 → Fin 11, leviCivita idx * C (idx 0) (idx 1) (idx 2) *
    F (idx 3) (idx 4) (idx 5) (idx 6) * F (idx 7) (idx 8) (idx 9) (idx 10)

/-- Coordinate gauge invariance of `coordFourFormStrength` and `fourFormKineticDensity` under a
`C²` antisymmetric 2-form shift `Λ`. -/
theorem coordFourFormStrength_gauge_invariant {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    {C : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ} {Λ : (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hC : ∀ x a b c, DifferentiableAt ℝ (fun y ↦ C y a b c) x)
    (hΛ_skew : ∀ x a b, Λ x b a = -Λ x a b)
    (hΛ : ∀ a b, ContDiff ℝ 2 (fun y ↦ Λ y a b)) (x : Fin d → ℝ) :
    coordFourFormStrength (coordThreeFormGaugeShift C Λ) x = coordFourFormStrength C x ∧
      fourFormKineticDensity g (coordFourFormStrength (coordThreeFormGaugeShift C Λ) x) =
        fourFormKineticDensity g (coordFourFormStrength C x) := by
  have hF : coordFourFormStrength (coordThreeFormGaugeShift C Λ) x = coordFourFormStrength C x := by
    ext a b c e
    have hshift (u i j k : Fin d) :
        coordDeriv u (fun y ↦ coordThreeFormGaugeShift C Λ y i j k) x =
          coordDeriv u (fun y ↦ C y i j k) x +
            coordDeriv u (fun y ↦ coordDeriv i (fun z ↦ Λ z j k) y) x +
            coordDeriv u (fun y ↦ coordDeriv j (fun z ↦ Λ z k i) y) x +
            coordDeriv u (fun y ↦ coordDeriv k (fun z ↦ Λ z i j) y) x := by
      have hd1 := differentiableAt_coordDeriv_of_contDiff (hΛ j k) i x
      have hd2 := differentiableAt_coordDeriv_of_contDiff (hΛ k i) j x
      have hd3 := differentiableAt_coordDeriv_of_contDiff (hΛ i j) k x
      rw [coordDeriv_def, show (fun y ↦ coordThreeFormGaugeShift C Λ y i j k) =
          (((fun y ↦ C y i j k) + (fun y ↦ coordDeriv i (fun z ↦ Λ z j k) y)) +
            (fun y ↦ coordDeriv j (fun z ↦ Λ z k i) y)) +
            (fun y ↦ coordDeriv k (fun z ↦ Λ z i j) y) from rfl,
        fderiv_add (((hC x i j k).add hd1).add hd2) hd3,
        fderiv_add ((hC x i j k).add hd1) hd2, fderiv_add (hC x i j k) hd1]
      simp [coordDeriv_def]
    have hneg (u v i j : Fin d) :
        coordDeriv u (fun y ↦ coordDeriv v (fun z ↦ Λ z j i) y) x =
          -coordDeriv u (fun y ↦ coordDeriv v (fun z ↦ Λ z i j) y) x := by
      have h1 : (fun z ↦ Λ z j i) = fun z ↦ -Λ z i j := funext fun z ↦ hΛ_skew z i j
      have h2 : (fun y ↦ coordDeriv v (fun z ↦ Λ z j i) y) =
          fun y ↦ -coordDeriv v (fun z ↦ Λ z i j) y :=
        funext fun y ↦ by rw [h1, coordDeriv_neg]
      rw [h2, coordDeriv_neg]
    simp only [coordFourFormStrength, hshift]
    rw [hneg a c b e, hneg b e c a,
      coordDeriv_comm_of_contDiff (hΛ c e) b a x, coordDeriv_comm_of_contDiff (hΛ b e) c a x,
      coordDeriv_comm_of_contDiff (hΛ b c) e a x, coordDeriv_comm_of_contDiff (hΛ e a) c b x,
      coordDeriv_comm_of_contDiff (hΛ c a) e b x, coordDeriv_comm_of_contDiff (hΛ a b) e c x]
    ring
  exact ⟨hF, by rw [hF]⟩

/-- Spatial magnetic 4-form `F_{ijkl} = 4 ∂_{[i} C_{jkl]}` and dual electric 3-form
`G_{ijk} = 3 ∂_{[i} B_{jk]}` in the `3 + 1` spacetime decomposition `ℝ × (Fin d → ℝ)`. -/
def spatialMagneticAndElectric {d : ℕ} (Cs : ℝ × (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (B : ℝ × (Fin d → ℝ) → Fin d → Fin d → ℝ) (tx : ℝ × (Fin d → ℝ)) :
    (Fin d → Fin d → Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) :=
  (coordFourFormStrength (fun y ↦ Cs (tx.1, y)) tx.2,
    fun i j k ↦ coordDeriv i (fun y ↦ B (tx.1, y) j k) tx.2 +
      coordDeriv j (fun y ↦ B (tx.1, y) k i) tx.2 + coordDeriv k (fun y ↦ B (tx.1, y) i j) tx.2)

/-- Bosonic M2-brane worldvolume Lagrangian density
`√(-det h) ((1 / 2) h^{μν} ∂_μ X^a ∂_ν X^b g_{ab} + (1 / 6) ε^{μνρ} ∂_μ X^a ∂_ν X^b ∂_ρ X^c C_{abc}
- 1 / 2)` for a Lorentzian worldvolume metric `h : Matrix (Fin 3) (Fin 3) ℝ`. -/
def m2BraneLagrangian {D : ℕ} (h : Matrix (Fin 3) (Fin 3) ℝ) (g : Matrix (Fin D) (Fin D) ℝ)
    (C : Fin D → Fin D → Fin D → ℝ) (X : (Fin 3 → ℝ) → Fin D → ℝ) (ξ : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (-h.det) *
    ((2⁻¹ : ℝ) * ∑ μ, ∑ ν, ∑ a, ∑ b,
        h⁻¹ μ ν * coordDeriv μ (fun ζ ↦ X ζ a) ξ * coordDeriv ν (fun ζ ↦ X ζ b) ξ * g a b +
      (6⁻¹ : ℝ) * ∑ μ, ∑ ν, ∑ ρ, ∑ a, ∑ b, ∑ c,
        leviCivita ![μ, ν, ρ] * coordDeriv μ (fun ζ ↦ X ζ a) ξ *
          coordDeriv ν (fun ζ ↦ X ζ b) ξ * coordDeriv ρ (fun ζ ↦ X ζ c) ξ * C a b c - (2⁻¹ : ℝ))

/-- For a Lorentzian worldvolume metric with `h.det < 0` (such as `diagonal ![-1, 1, 1]`),
`Real.sqrt (-h.det) > 0` and `h * h⁻¹ = 1`. -/
theorem m2Brane_lorentzian_volume_pos {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.det < 0) :
    0 < Real.sqrt (-h.det) ∧ h * h⁻¹ = 1 ∧ (Matrix.diagonal ![-1, 1, (1 : ℝ)]).det < 0 :=
  ⟨Real.sqrt_pos.mpr (neg_pos.mpr hh), Matrix.mul_nonsing_inv h (isUnit_iff_ne_zero.mpr hh.ne),
    by rw [Matrix.det_diagonal]; simp [Fin.prod_univ_three]⟩

/-! ### 5. M-theory generalized metric `M_{MN}`, twist factorization, and `PosDef` -/

/-- Lower-unitriangular `C`-field twist `[[I, 0], [C_{b, kl}, I]]` on `Fin d ⊕ AntisymmPair d`. -/
def mTheoryTwist {d : ℕ} (C : Fin d → Fin d → Fin d → ℝ) :
    Matrix (Fin d ⊕ AntisymmPair d) (Fin d ⊕ AntisymmPair d) ℝ :=
  Matrix.fromBlocks 1 0 (Matrix.of fun p b ↦ C b p.1.1 p.1.2) 1

/-- `mTheoryTwist C` has unit determinant `1`. -/
@[simp] theorem det_mTheoryTwist {d : ℕ} (C : Fin d → Fin d → Fin d → ℝ) :
    (mTheoryTwist C).det = 1 := by
  rw [mTheoryTwist, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

/-- M-theory generalized metric `M_{MN}` on `Fin d ⊕ AntisymmPair d` in the orthonormal-pair
basis, with upper-left `g_{ab} + (1 / 2) C_a{}^{kl} C_{bkl}`, off-diagonal `C_a{}^{kl}`, and
lower-right `wedgeTwoMatrix g⁻¹`. -/
def mTheoryGenMetric {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → Fin d → Fin d → ℝ) :
    Matrix (Fin d ⊕ AntisymmPair d) (Fin d ⊕ AntisymmPair d) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun a b ↦ g a b + (2⁻¹ : ℝ) * ∑ e, ∑ f, ∑ k, ∑ l,
      g⁻¹ e k * g⁻¹ f l * C a e f * C b k l)
    (Matrix.of fun a q ↦ ∑ e, ∑ f, g⁻¹ e q.1.1 * g⁻¹ f q.1.2 * C a e f)
    (Matrix.of fun p b ↦ ∑ k, ∑ l, g⁻¹ p.1.1 k * g⁻¹ p.1.2 l * C b k l)
    (wedgeTwoMatrix g⁻¹)

private lemma antisymm_double_sum_neg {d : ℕ} (u v : Fin d → ℝ) (A : Fin d → Fin d → ℝ)
    (hA : ∀ k l, A l k = -A k l) :
    (∑ k, ∑ l, u l * v k * A k l) = -(∑ k, ∑ l, u k * v l * A k l) := by
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hA k l]; ring

/-- Unitriangular congruence factorization
`mTheoryGenMetric g C = (mTheoryTwist C)ᵀ * diag(g, wedgeTwoMatrix g⁻¹) * mTheoryTwist C`. -/
theorem mTheoryGenMetric_eq_twist {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    {C : Fin d → Fin d → Fin d → ℝ} (hC : ∀ a k l, C a l k = -C a k l) :
    mTheoryGenMetric g C =
      (mTheoryTwist C)ᵀ * Matrix.fromBlocks g 0 0 (wedgeTwoMatrix g⁻¹) * mTheoryTwist C := by
  let N : Matrix (AntisymmPair d) (Fin d) ℝ := Matrix.of fun p b ↦ C b p.1.1 p.1.2
  have hWN : wedgeTwoMatrix g⁻¹ * N =
      Matrix.of fun p b ↦ ∑ k, ∑ l, g⁻¹ p.1.1 k * g⁻¹ p.1.2 l * C b k l := by
    ext p b
    have h1 : (∑ k : AntisymmPair d, wedgeTwoMatrix g⁻¹ p k * N k b) = ∑ k : AntisymmPair d,
        (g⁻¹ p.1.1 k.1.1 * g⁻¹ p.1.2 k.1.2 - g⁻¹ p.1.1 k.1.2 * g⁻¹ p.1.2 k.1.1) *
          C b k.1.1 k.1.2 := Finset.sum_congr rfl fun _ _ ↦ by rw [wedgeTwoMatrix_apply]; rfl
    rw [Matrix.mul_apply, Matrix.of_apply, h1, sum_antisymmPair_eq_half_sum
      (fun k l ↦ (g⁻¹ p.1.1 k * g⁻¹ p.1.2 l - g⁻¹ p.1.1 l * g⁻¹ p.1.2 k) * C b k l)
      (fun k l ↦ by rw [hC b k l]; ring) (fun _ ↦ by ring)]
    simp only [sub_mul, Finset.sum_sub_distrib,
      antisymm_double_sum_neg (g⁻¹ p.1.1) (g⁻¹ p.1.2) (C b) (hC b)]; ring
  have hNW : Nᵀ * wedgeTwoMatrix g⁻¹ =
      Matrix.of fun a q ↦ ∑ e, ∑ f, g⁻¹ e q.1.1 * g⁻¹ f q.1.2 * C a e f := by
    ext a q
    have h1 : (∑ p : AntisymmPair d, Nᵀ a p * wedgeTwoMatrix g⁻¹ p q) = ∑ p : AntisymmPair d,
        (g⁻¹ p.1.1 q.1.1 * g⁻¹ p.1.2 q.1.2 - g⁻¹ p.1.1 q.1.2 * g⁻¹ p.1.2 q.1.1) *
          C a p.1.1 p.1.2 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [wedgeTwoMatrix_apply]; dsimp [N]; ring
    have hsw : (∑ e, ∑ f, g⁻¹ e q.1.2 * g⁻¹ f q.1.1 * C a e f) =
        -(∑ e, ∑ f, g⁻¹ e q.1.1 * g⁻¹ f q.1.2 * C a e f) := by
      simpa only [mul_comm (g⁻¹ _ q.1.2), mul_assoc] using
        antisymm_double_sum_neg (fun e ↦ g⁻¹ e q.1.1) (fun f ↦ g⁻¹ f q.1.2) (C a) (hC a)
    rw [Matrix.mul_apply, Matrix.of_apply, h1, sum_antisymmPair_eq_half_sum
      (fun e f ↦ (g⁻¹ e q.1.1 * g⁻¹ f q.1.2 - g⁻¹ e q.1.2 * g⁻¹ f q.1.1) * C a e f)
      (fun e f ↦ by rw [hC a e f]; ring) (fun _ ↦ by ring)]
    simp only [sub_mul, Finset.sum_sub_distrib, hsw]; ring
  have hNWN : Nᵀ * wedgeTwoMatrix g⁻¹ * N =
      Matrix.of fun a b ↦ (2⁻¹ : ℝ) * ∑ e, ∑ f, ∑ k, ∑ l,
        g⁻¹ e k * g⁻¹ f l * C a e f * C b k l := by
    rw [Matrix.mul_assoc, hWN]; ext a b
    have hsym_kl (e f : Fin d) : (∑ k, ∑ l, g⁻¹ f k * g⁻¹ e l * C b k l) =
        -(∑ k, ∑ l, g⁻¹ e k * g⁻¹ f l * C b k l) := by
      simpa only [mul_comm (g⁻¹ f _), mul_assoc] using
        antisymm_double_sum_neg (g⁻¹ e) (g⁻¹ f) (C b) (hC b)
    have h1 : (∑ p : AntisymmPair d, Nᵀ a p * (Matrix.of fun p b ↦
          ∑ k, ∑ l, g⁻¹ p.1.1 k * g⁻¹ p.1.2 l * C b k l) p b) =
        ∑ p : AntisymmPair d, C a p.1.1 p.1.2 * ∑ k, ∑ l, g⁻¹ p.1.1 k * g⁻¹ p.1.2 l * C b k l :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [Matrix.mul_apply, Matrix.of_apply, h1, sum_antisymmPair_eq_half_sum
      (fun e f ↦ C a e f * ∑ k, ∑ l, g⁻¹ e k * g⁻¹ f l * C b k l)
      (fun e f ↦ by rw [hC a e f, hsym_kl e f]; ring)
      (fun e ↦ by
        have h0 : (∑ k, ∑ l, g⁻¹ e k * g⁻¹ e l * C b k l) = 0 := by have := hsym_kl e e; linarith
        rw [h0, mul_zero])]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [mTheoryGenMetric, mTheoryTwist, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  change _ = Matrix.fromBlocks (g + (Nᵀ * wedgeTwoMatrix g⁻¹ * N)) (Nᵀ * wedgeTwoMatrix g⁻¹)
    (wedgeTwoMatrix g⁻¹ * N) (wedgeTwoMatrix g⁻¹)
  rw [hNWN, hNW, hWN, Matrix.fromBlocks_inj]; refine ⟨by ext a b; simp, rfl, rfl, rfl⟩

/-- Rescaling the `AntisymmPair d` block by `(1 / √2) • I` converts `mTheoryGenMetric g C` into the
tensor-convention blocks `(1 / √2) C_a{}^{kl}` and `metricPairTensor g⁻¹` (`g^{mn,kl}`). -/
theorem mTheoryGenMetric_tensor_congruence {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (C : Fin d → Fin d → Fin d → ℝ) :
    let D : Matrix (Fin d ⊕ AntisymmPair d) (Fin d ⊕ AntisymmPair d) ℝ :=
      Matrix.fromBlocks 1 0 0 ((1 / Real.sqrt 2 : ℝ) • 1)
    Dᵀ * mTheoryGenMetric g C * D = Matrix.fromBlocks
      (Matrix.of fun a b ↦ g a b + (2⁻¹ : ℝ) * ∑ e, ∑ f, ∑ k, ∑ l,
        g⁻¹ e k * g⁻¹ f l * C a e f * C b k l)
      (Matrix.of fun a q ↦ (1 / Real.sqrt 2) * ∑ e, ∑ f, g⁻¹ e q.1.1 * g⁻¹ f q.1.2 * C a e f)
      (Matrix.of fun p b ↦ (1 / Real.sqrt 2) * ∑ k, ∑ l, g⁻¹ p.1.1 k * g⁻¹ p.1.2 l * C b k l)
      (Matrix.of fun p q ↦ metricPairTensor g⁻¹ p.1.1 p.1.2 q.1.1 q.1.2) := by
  intro D
  have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 2⁻¹ := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  dsimp only [D]
  rw [mTheoryGenMetric, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hsq, Matrix.fromBlocks_inj]
  refine ⟨trivial, by ext a q; simp, by ext p b; simp, funext fun p ↦ funext fun q ↦ ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, wedgeTwoMatrix_eq_two_mul_metricPairTensor, Matrix.of_apply]
  ring

private lemma posDef_fromBlocks_zero {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype n
  have hAs : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  have hBs : Bᵀ = B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, hAs, hBs]) fun x hx ↦ ?_
  let x₁ : m → ℝ := x ∘ Sum.inl; let x₂ : n → ℝ := x ∘ Sum.inr
  have hx_eq : Sum.elim x₁ x₂ = x := Sum.elim_comp_inl_inr x
  rw [star_trivial, ← hx_eq, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    sum_elim_dotProduct]
  by_cases h1 : x₁ = 0
  · have h2 : x₂ ≠ 0 := fun h2 ↦ hx (by rw [← hx_eq, h1, h2]; ext (_ | _) <;> rfl)
    have hp2 : 0 < x₂ ⬝ᵥ (B *ᵥ x₂) := by simpa using hB.dotProduct_mulVec_pos h2
    simp [h1, hp2]
  · have hp1 : 0 < x₁ ⬝ᵥ (A *ᵥ x₁) := by simpa using hA.dotProduct_mulVec_pos h1
    have hp2 : 0 ≤ x₂ ⬝ᵥ (B *ᵥ x₂) := by simpa using hB.posSemidef.dotProduct_mulVec_nonneg x₂
    linarith

/-- **Symmetry and Strict Positive Definiteness of `mTheoryGenMetric`**:
Whenever `g.PosDef` and `C` is antisymmetric in its last two slots, `mTheoryGenMetric g C` is
symmetric and strictly positive definite (`PosDef`). -/
theorem posDef_mTheoryGenMetric {d : ℕ} {g : Matrix (Fin d) (Fin d) ℝ}
    {C : Fin d → Fin d → Fin d → ℝ} (hg : g.PosDef) (hC : ∀ a k l, C a l k = -C a k l) :
    (mTheoryGenMetric g C).IsSymm ∧ (mTheoryGenMetric g C).PosDef := by
  have hpos : (mTheoryGenMetric g C).PosDef := by
    rw [mTheoryGenMetric_eq_twist g hC]
    exact posDef_transpose_mul_mul (posDef_fromBlocks_zero hg (posDef_wedgeTwoMatrix hg.inv))
      (by simp)
  exact ⟨by rw [Matrix.IsSymm]; simpa only [Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hpos.isHermitian, hpos⟩

/-- Generalized field strength `G_μ = M *ᵥ F_μ` pairing `mTheoryGenMetric` with `F_μ`. -/
def mTheoryGenFieldStrength {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (C : Fin d → Fin d → Fin d → ℝ) (Fμ : Fin d ⊕ AntisymmPair d → ℝ) :
    Fin d ⊕ AntisymmPair d → ℝ := mTheoryGenMetric g C *ᵥ Fμ

/-- Unified external divergence `∑_μ ∂_μ G^μ_M` for the M-theory EoM and Bianchi identities. -/
def mTheoryGenDivergence {p d : ℕ} (G : (Fin p → ℝ) → Fin p → (Fin d ⊕ AntisymmPair d) → ℝ)
    (x : Fin p → ℝ) (idx : Fin d ⊕ AntisymmPair d) : ℝ :=
  ∑ μ : Fin p, coordDeriv μ (fun y ↦ G y μ idx) x

/-- Generalized kinetic Lagrangian scalar `L = F_μ ⬝ᵥ G_μ = F_μ ⬝ᵥ (M *ᵥ F_μ)`. -/
def mTheoryGenLagrangian {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (C : Fin d → Fin d → Fin d → ℝ) (Fμ : Fin d ⊕ AntisymmPair d → ℝ) : ℝ :=
  Fμ ⬝ᵥ mTheoryGenFieldStrength g C Fμ

/-- Strict positivity `L = F_μ ⬝ᵥ G_μ > 0` of `mTheoryGenLagrangian` for `F_μ ≠ 0` when `g.PosDef`
and `C` is antisymmetric in its last two slots. -/
theorem mTheoryGenLagrangian_pos {d : ℕ} {g : Matrix (Fin d) (Fin d) ℝ}
    {C : Fin d → Fin d → Fin d → ℝ} (hg : g.PosDef) (hC : ∀ a k l, C a l k = -C a k l)
    {Fμ : Fin d ⊕ AntisymmPair d → ℝ} (hF : Fμ ≠ 0) :
    0 < mTheoryGenLagrangian g C Fμ := by
  simpa [mTheoryGenLagrangian, mTheoryGenFieldStrength] using
    (posDef_mTheoryGenMetric hg hC).2.dotProduct_mulVec_pos hF

/-- Vanishing of `mTheoryGenDivergence` (`∑_μ ∂_μ G^μ_M = 0`) on divergences
`G^μ_M = ∑_ν ∂_ν Ω^{μν}_M` of `C²` antisymmetric dual 2-vectors `Ω^{νμ}_M = -Ω^{μν}_M`. -/
theorem mTheoryGenDivergence_skew_eq_zero {d p : ℕ}
    (Ω : (Fin p → ℝ) → Fin p → Fin p → (Fin d ⊕ AntisymmPair d) → ℝ)
    (hΩ_skew : ∀ y μ ν idx, Ω y ν μ idx = -Ω y μ ν idx)
    (hΩ : ∀ μ ν idx, ContDiff ℝ 2 (fun y ↦ Ω y μ ν idx))
    (x : Fin p → ℝ) (idx : Fin d ⊕ AntisymmPair d) :
    mTheoryGenDivergence (fun y μ j ↦ ∑ ν, coordDeriv ν (fun z ↦ Ω z μ ν j) y) x idx = 0 := by
  have hsum (μ : Fin p) : coordDeriv μ (fun y ↦ ∑ ν, coordDeriv ν (fun z ↦ Ω z μ ν idx) y) x =
      ∑ ν, coordDeriv μ (fun y ↦ coordDeriv ν (fun z ↦ Ω z μ ν idx) y) x := by
    classical
    have hdiff : ∀ ν ∈ (Finset.univ : Finset (Fin p)),
        DifferentiableAt ℝ (fun y ↦ coordDeriv ν (fun z ↦ Ω z μ ν idx) y) x :=
      fun ν _ ↦ differentiableAt_coordDeriv_of_contDiff (hΩ μ ν idx) ν x
    rw [coordDeriv_def, fderiv_fun_sum hdiff]; simp [coordDeriv_def]
  simp only [mTheoryGenDivergence]; simp_rw [hsum]
  have hanti : ∑ μ, ∑ ν, coordDeriv μ (fun y ↦ coordDeriv ν (fun z ↦ Ω z μ ν idx) y) x =
      -(∑ μ, ∑ ν, coordDeriv μ (fun y ↦ coordDeriv ν (fun z ↦ Ω z μ ν idx) y) x) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [coordDeriv_comm_of_contDiff (hΩ ν μ idx) ν μ x]
    have h1 : (fun z ↦ Ω z ν μ idx) = fun z ↦ -Ω z μ ν idx := funext fun z ↦ hΩ_skew z μ ν idx
    have h2 : (fun y ↦ coordDeriv ν (fun z ↦ Ω z ν μ idx) y) =
        fun y ↦ -coordDeriv ν (fun z ↦ Ω z μ ν idx) y := funext fun y ↦ by rw [h1, coordDeriv_neg]
    rw [h2, coordDeriv_neg]
  linarith

/-- Non-vacuity witness on `d = 4` with `g = 1` and nonzero totally antisymmetric 3-form flux
`C_{abc} = ε_{abc3}`: `mTheoryGenMetric 1 C` is strictly `PosDef` and strictly non-diagonal. -/
theorem mTheoryGenMetric_fourDim_nonvacuous :
    let C4 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c ↦ leviCivita ![a, b, c, 3]
    (mTheoryGenMetric (1 : Matrix (Fin 4) (Fin 4) ℝ) C4).PosDef ∧
      mTheoryGenMetric (1 : Matrix (Fin 4) (Fin 4) ℝ) C4 ≠ 1 := by
  intro C4
  have hC4 : ∀ a k l : Fin 4, C4 a l k = -C4 a k l := fun a k l ↦ by
    have hsw : (![a, l, k, (3 : Fin 4)] : Fin 4 → Fin 4) =
        ![a, k, l, 3] ∘ Equiv.swap (1 : Fin 4) 2 := by ext i; fin_cases i <;> rfl
    simpa only [C4, hsw] using leviCivita_swap ![a, k, l, 3] (by decide : (1 : Fin 4) ≠ 2)
  refine ⟨(posDef_mTheoryGenMetric (posDef_one_real (Fin 4)) hC4).2, fun h1 ↦ ?_⟩
  let q12 : AntisymmPair 4 := AntisymmPair.mk' 1 2 (by decide)
  have hentry := congrFun (congrFun h1 (Sum.inl 0)) (Sum.inr q12)
  have hzero : (1 : Matrix (Fin 4 ⊕ AntisymmPair 4) (Fin 4 ⊕ AntisymmPair 4) ℝ)
      (Sum.inl 0) (Sum.inr q12) = 0 := by simp
  have hinv1 : (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = 1 := by simp
  rw [hzero, mTheoryGenMetric] at hentry
  simp only [Matrix.fromBlocks_apply₁₂, hinv1, Matrix.of_apply, Matrix.one_apply, q12,
    AntisymmPair.mk'_fst, AntisymmPair.mk'_snd, Fin.sum_univ_four] at hentry
  have hid : (![(0 : Fin 4), 1, 2, 3] : Fin 4 → Fin 4) = id := by ext i; fin_cases i <;> rfl
  have hone : C4 0 1 2 = 1 := by simpa only [C4, hid] using leviCivita_id 4
  norm_num [hone] at hentry

end Papers.arxiv_2211_08286
end
