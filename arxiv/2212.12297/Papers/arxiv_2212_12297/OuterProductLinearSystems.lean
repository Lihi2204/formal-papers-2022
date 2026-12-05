module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Solution of Linear Systems
   of Equations Ax=b and Ax=0 using Unifying Approach with Geometric Algebra: Outer Product
   Application and Angular Conditionality", arXiv:2212.12297 (v1),
   https://arxiv.org/abs/2212.12297. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2212_12297.GeometricProduct

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Projective Duality and Unified Linear System Solution via Outer Product

Formalization of Sections 4, 5, and the Appendix of `arXiv:2212.12297v1`:
- Projective point–hyperplane incidence $\mathbf{p} \cdot \mathbf{x} = 0$ and duality in
  $\mathbb{P}^n$ (Section 4, Tables 1–2).
- The generalized $n$-ary outer product (extended cross-product)
  $\boldsymbol{\xi} = \mathbf{d}_1 \wedge \dots \wedge \mathbf{d}_n \in R^{n+1}$ defined via
  signed $n \times n$ minors $\xi_j = (-1)^j \det(\mathbf{D}_{\widehat{j}})$ (Section 5,
  Eq. (18)).
- Fundamental orthogonality $\mathbf{D}\boldsymbol{\xi} = \mathbf{0}$, kernel characterization
  $\ker(\mathbf{D}) = \mathrm{span}\{\boldsymbol{\xi}\}$ when $\mathrm{rank}(\mathbf{D}) = n$, and
  unified analytical solution of both $\mathbf{A}\mathbf{x} = \mathbf{b}$ (via $[\mathbf{A} \mid
  -\mathbf{b}]$) and $\mathbf{A}\mathbf{x} = \mathbf{0}$, including the ideal-point (direction)
  behavior when $\det(\mathbf{A}) = 0$ (Section 5, Eqs. (18)–(19)).
- Equivalence of the 3-ary outer product in $R^4$ with the 4D cross-product formula in the
  Appendix (`cross4D`).

## Main declarations
- `Papers.«arxiv-2212.12297».projIncident`: homogeneous incidence relation
  $\mathbf{p} \cdot \mathbf{x} = 0$ and projective duality lemmas (Section 4).
- `Papers.«arxiv-2212.12297».extCross`, `Papers.«arxiv-2212.12297».extCrossAlternating`:
  generalized $n$-ary outer product in $R^{n+1}$ and its alternating multilinear structure.
- `Papers.«arxiv-2212.12297».dotProduct_extCross`,
  `Papers.«arxiv-2212.12297».mulVec_extCross_eq_zero`,
  `Papers.«arxiv-2212.12297».extCross_ne_zero_iff_linearIndependent`,
  `Papers.«arxiv-2212.12297».mulVec_eq_zero_iff_exists_smul_extCross`: orthogonality and full-rank
  kernel characterization for $\mathbf{D}\boldsymbol{\xi} = \mathbf{0}$.
- `Papers.«arxiv-2212.12297».augNegMatrix`,
  `Papers.«arxiv-2212.12297».extCross_augNegMatrix_last`,
  `Papers.«arxiv-2212.12297».extCross_augNegMatrix_castSucc`,
  `Papers.«arxiv-2212.12297».augNegMatrix_extCross_solves`,
  `Papers.«arxiv-2212.12297».augNegMatrix_extCross_singular_direction`: unified outer-product
  solution of $\mathbf{A}\mathbf{x} = \mathbf{b}$ in both regular and singular cases.
- `Papers.«arxiv-2212.12297».cross4D`,
  `Papers.«arxiv-2212.12297».extCross_three_eq_cross4D`: 4D cross-product formula from the
  Appendix.

## Source correspondence
- Section 4 (`\label{tab:my_label_1}`, `\label{tab:my_label_2}`): `projIncident`,
  `projIncident_comm`, `projIncident_euclidToHomog_iff`.
- Section 5 (`\label{eq:ksi-1}`, Eqs. (18)–(19)): `extCross`, `extCrossAlternating`,
  `dotProduct_extCross`, `extCross_two_eq_crossProduct`, `mulVec_extCross_eq_zero`,
  `extCross_ne_zero_iff_linearIndependent`, `mulVec_eq_zero_iff_exists_smul_extCross`,
  `augNegMatrix`, `extCross_augNegMatrix_last`, `extCross_augNegMatrix_castSucc`,
  `augNegMatrix_extCross_solves`, `augNegMatrix_extCross_singular_direction`.
- Appendix: `cross4D`, `extCross_three_eq_cross4D`.
-/

@[expose] public section

namespace Papers.arxiv_2212_12297

open Matrix

section ProjectiveDuality

/-- Projective incidence relation between a homogeneous hyperplane `[a₁, …, aₙ : c]` and a
homogeneous point `[x₁, …, xₙ : w]` in `Fin (n + 1) → R`: $\mathbf{p} \cdot \mathbf{x} = 0$. -/
def projIncident {R : Type*} [CommRing R] {n : ℕ} (p x : Fin (n + 1) → R) : Prop :=
  p ⬝ᵥ x = 0

/-- Definitional unfolding of `projIncident`. -/
theorem projIncident_def {R : Type*} [CommRing R] {n : ℕ} (p x : Fin (n + 1) → R) :
    projIncident p x ↔ p ⬝ᵥ x = 0 := Iff.rfl

/-- Principle of projective duality for incidence: `p` is incident to `x` if and only if `x` is
incident to `p`. -/
theorem projIncident_comm {R : Type*} [CommRing R] {n : ℕ} (p x : Fin (n + 1) → R) :
    projIncident p x ↔ projIncident x p := by
  simp [projIncident_def, dotProduct_comm]

/-- Incidence is invariant under nonzero scaling of the hyperplane coordinates. -/
theorem projIncident_smul_left {K : Type*} [Field K] {n : ℕ} {c : K} (hc : c ≠ 0)
    (p x : Fin (n + 1) → K) :
    projIncident (c • p) x ↔ projIncident p x := by
  simp [projIncident_def, smul_dotProduct, hc]

/-- Incidence is invariant under nonzero scaling of the point coordinates. -/
theorem projIncident_smul_right {K : Type*} [Field K] {n : ℕ} {c : K} (hc : c ≠ 0)
    (p x : Fin (n + 1) → K) :
    projIncident p (c • x) ↔ projIncident p x := by
  simp [projIncident_def, dotProduct_smul, hc]

/-- A hyperplane `[a : c]` is incident to the embedded Euclidean point `euclidToHomog X` if and
only if $\mathbf{a} \cdot \mathbf{X} + c = 0$. -/
theorem projIncident_euclidToHomog_iff {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (c : R) (X : Fin n → R) :
    projIncident (Fin.snoc a c) (euclidToHomog X) ↔ a ⬝ᵥ X + c = 0 := by
  simp [projIncident_def, euclidToHomog_def, dotProduct, Fin.sum_univ_castSucc]

end ProjectiveDuality

section GeneralizedOuterProduct

/-- Generalized $n$-ary outer product (extended cross-product) of $n$ row vectors
`D : Matrix (Fin n) (Fin (n + 1)) R` in `Fin (n + 1) → R`, defined componentwise by signed
$n \times n$ minors $\xi_j = (-1)^j \det(\mathbf{D}_{\widehat{j}})$ (Eq. (18)). -/
def extCross {R : Type*} [CommRing R] {n : ℕ} (D : Matrix (Fin n) (Fin (n + 1)) R) :
    Fin (n + 1) → R :=
  fun j => (-1 : R) ^ (j : ℕ) * (D.submatrix id j.succAbove).det

/-- Definitional unfolding of `extCross`. -/
theorem extCross_def {R : Type*} [CommRing R] {n : ℕ} (D : Matrix (Fin n) (Fin (n + 1)) R) :
    extCross D = fun (j : Fin (n + 1)) => (-1 : R) ^ (j : ℕ) * (D.submatrix id j.succAbove).det :=
  rfl

/-- Component evaluation of `extCross D` at index `j : Fin (n + 1)`. -/
@[simp]
theorem extCross_apply {R : Type*} [CommRing R] {n : ℕ}
    (D : Matrix (Fin n) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    extCross D j = (-1 : R) ^ (j : ℕ) * (D.submatrix id j.succAbove).det := rfl

/-- Master Laplace-expansion duality identity: for any vector `v : Fin (n + 1) → R`,
$\mathbf{v} \cdot \mathrm{extCross}(\mathbf{D}) = \det\begin{bmatrix}\mathbf{v} \\
\mathbf{D}\end{bmatrix}$. -/
theorem dotProduct_extCross {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin (n + 1) → R) (D : Matrix (Fin n) (Fin (n + 1)) R) :
    v ⬝ᵥ extCross D = (Matrix.of (Matrix.vecCons v D)).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [dotProduct, extCross_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub :
      (Matrix.of (Matrix.vecCons v D)).submatrix Fin.succ j.succAbove =
        D.submatrix id j.succAbove := by
    ext i k
    rfl
  rw [hsub]
  change v j * ((-1 : R) ^ (j : ℕ) * (D.submatrix id j.succAbove).det) =
    (-1 : R) ^ (j : ℕ) * v j * (D.submatrix id j.succAbove).det
  ring

/-- Fundamental orthogonality (Eq. (18)): the $n$-ary outer product $\boldsymbol{\xi} =
\mathrm{extCross}(\mathbf{D})$ is orthogonal to every row of $\mathbf{D}$, i.e.
$\mathbf{D}\boldsymbol{\xi} = \mathbf{0}$. -/
@[simp]
theorem mulVec_extCross_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (D : Matrix (Fin n) (Fin (n + 1)) R) :
    D.mulVec (extCross D) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct_extCross, Pi.zero_apply]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm rfl

/-- Scaling one row of `D` scales `extCross D` by the same scalar. -/
theorem extCross_updateRow_smul {R : Type*} [CommRing R] {n : ℕ}
    (D : Matrix (Fin n) (Fin (n + 1)) R) (i : Fin n) (c : R) :
    extCross (Matrix.updateRow D i (c • D i)) = c • extCross D := by
  ext j
  simp only [extCross_apply, Pi.smul_apply, smul_eq_mul]
  have hsub :
      (Matrix.updateRow D i (c • D i)).submatrix id j.succAbove =
        Matrix.updateRow (D.submatrix id j.succAbove) i (c • (D.submatrix id j.succAbove) i) := by
    ext r k
    simp [Matrix.updateRow_apply]
  have hself :
      (D.submatrix id j.succAbove).updateRow i (D.submatrix id j.succAbove i) =
        D.submatrix id j.succAbove := by
    ext r k
    simp only [Matrix.updateRow_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [hsub, Matrix.det_updateRow_smul, hself]
  ring

/-- Replacing row `i` of `D` with `u + v` distributes linearly in `extCross`. -/
theorem extCross_updateRow_add {R : Type*} [CommRing R] {n : ℕ}
    (D : Matrix (Fin n) (Fin (n + 1)) R) (i : Fin n) (u v : Fin (n + 1) → R) :
    extCross (Matrix.updateRow D i (u + v)) =
      extCross (Matrix.updateRow D i u) + extCross (Matrix.updateRow D i v) := by
  ext j
  simp only [extCross_apply, Pi.add_apply]
  have hsub (w : Fin (n + 1) → R) :
      (Matrix.updateRow D i w).submatrix id j.succAbove =
        Matrix.updateRow (D.submatrix id j.succAbove) i (fun k => w (j.succAbove k)) := by
    ext r k
    simp [Matrix.updateRow_apply]
  have hadd :
      (fun k => (u + v) (j.succAbove k)) =
        (fun k => u (j.succAbove k)) + (fun k => v (j.succAbove k)) := rfl
  rw [hsub (u + v), hsub u, hsub v, hadd, Matrix.det_updateRow_add]
  ring

/-- `extCross D` vanishes whenever two rows of `D` coincide. -/
theorem extCross_eq_zero_of_row_eq {R : Type*} [CommRing R] {n : ℕ}
    {D : Matrix (Fin n) (Fin (n + 1)) R} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (heq : D i₁ = D i₂) :
    extCross D = 0 := by
  ext j
  simp only [extCross_apply, Pi.zero_apply]
  have hdet : (D.submatrix id j.succAbove).det = 0 :=
    Matrix.det_zero_of_row_eq hne (by ext k; exact congr_fun heq (j.succAbove k))
  rw [hdet, mul_zero]

/-- Bundled alternating $n$-linear map `extCrossAlternating` corresponding to the $n$-ary outer
product in $R^{n+1}$. -/
def extCrossAlternating (R : Type*) [CommRing R] (n : ℕ) :
    AlternatingMap R (Fin (n + 1) → R) (Fin (n + 1) → R) (Fin n) where
  toFun D := extCross (Matrix.of D)
  map_update_add' D i u v := by
    let M : Matrix (Fin n) (Fin (n + 1)) R := Matrix.of D
    have hu : Matrix.of (Function.update D i u) = Matrix.updateRow M i u := rfl
    have hv : Matrix.of (Function.update D i v) = Matrix.updateRow M i v := rfl
    have huv : Matrix.of (Function.update D i (u + v)) = Matrix.updateRow M i (u + v) := rfl
    rw [huv, hu, hv]
    convert extCross_updateRow_add M i u v
  map_update_smul' D i c u := by
    let M' : Matrix (Fin n) (Fin (n + 1)) R := Matrix.of (Function.update D i u)
    have hcu : Matrix.of (Function.update D i (c • u)) = Matrix.updateRow M' i (c • M' i) := by
      ext r k
      simp only [M', Matrix.of_apply, Function.update_apply, Matrix.updateRow_apply]
      split_ifs with h <;> simp
    rw [hcu]
    convert extCross_updateRow_smul M' i c
  map_eq_zero_of_eq' D i₁ i₂ heq hne :=
    extCross_eq_zero_of_row_eq (D := Matrix.of D) hne heq

/-- For $n = 2$ (two vectors in $R^3$), `extCross ![u, v]` coincides with the standard 3D cross
product `crossProduct u v` (Eq. (6)). -/
theorem extCross_two_eq_crossProduct {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    extCross ![u, v] = crossProduct u v := by
  ext j
  change extCross (Matrix.of ![u, v]) j = crossProduct u v j
  rw [extCross_apply]
  fin_cases j <;>
    simp only [crossProduct] <;>
    rw [Matrix.det_fin_two] <;>
    simp [Matrix.submatrix_apply, Fin.succAbove]

/-- Over a field `K`, `extCross D` is nonzero if and only if the $n$ rows of `D` are linearly
independent (full row rank $n$). -/
theorem extCross_ne_zero_iff_linearIndependent {K : Type*} [Field K] {n : ℕ}
    (D : Matrix (Fin n) (Fin (n + 1)) K) :
    extCross D ≠ 0 ↔ LinearIndependent K D := by
  constructor
  · intro hne
    rw [ne_eq, funext_iff, not_forall] at hne
    obtain ⟨j, hj⟩ := hne
    simp only [extCross_apply, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero,
      one_ne_zero, ne_eq, false_and, false_or] at hj
    have hli_sub : LinearIndependent K (fun i : Fin n => D.submatrix id j.succAbove i) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hj
    rw [Fintype.linearIndependent_iff (v := fun i : Fin n => D.submatrix id j.succAbove i)]
      at hli_sub
    rw [Fintype.linearIndependent_iff (v := fun i : Fin n => D i)]
    intro g hg i
    refine hli_sub g ?_ i
    ext k
    have hk := congr_fun hg (j.succAbove k)
    simpa [Matrix.submatrix_apply] using hk
  · intro hli hzero
    have hlt : Submodule.span K (Set.range D) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have hfin := congrArg (fun S : Submodule K (Fin (n + 1) → K) => Module.finrank K S) htop
      rw [finrank_span_eq_card hli, finrank_top, Module.finrank_pi, Fintype.card_fin,
        Fintype.card_fin] at hfin
      omega
    obtain ⟨v, hv_not_mem⟩ := IsConcreteLE.exists_of_lt hlt
    have hv_not_span : v ∉ Submodule.span K (Set.range D) := hv_not_mem.2
    have hrow0 : (Matrix.of (Matrix.vecCons v D)).row 0 = v := rfl
    have hrows (i : Fin n) : (Matrix.of (Matrix.vecCons v D)).row i.succ = D i := rfl
    have hcons_succ (i : Fin n) : Matrix.vecCons v D i.succ = D i := rfl
    have hli_cons : LinearIndependent K (Matrix.of (Matrix.vecCons v D)).row := by
      rw [Fintype.linearIndependent_iff (v := fun i : Fin n => D i)] at hli
      rw [Fintype.linearIndependent_iff (v := (Matrix.of (Matrix.vecCons v D)).row)]
      intro g hg
      have hg0 : g 0 = 0 := by
        by_contra hg0_ne
        have hv_eq : v = ∑ i : Fin n, (-(g i.succ / g 0)) • D i := by
          have hsum := congrArg (fun w => (g 0)⁻¹ • w) hg
          simp only [Fin.sum_univ_succ, hrow0, hrows, smul_add, smul_smul,
            inv_mul_cancel₀ hg0_ne, one_smul, smul_zero] at hsum
          ext k
          have hk := congr_fun hsum k
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            neg_smul, Pi.neg_apply, div_eq_mul_inv, Finset.sum_neg_distrib,
            Finset.mul_sum] at hk ⊢
          linear_combination hk +
            sub_eq_zero.mpr (Finset.sum_congr rfl fun x _ => (by ring :
              g x.succ * (g 0)⁻¹ * D x k = (g 0)⁻¹ * (g x.succ * D x k)))
        apply hv_not_span
        rw [hv_eq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      intro r
      refine Fin.cases hg0 (fun i => ?_) r
      apply hli (fun i => g i.succ)
      simpa [Fin.sum_univ_succ, hrow0, hrows, Matrix.of_apply, hcons_succ, hg0] using hg
    obtain ⟨u, hu⟩ := Matrix.linearIndependent_row_iff_isUnit.mp hli_cons
    have hdet_ne : (Matrix.of (Matrix.vecCons v D)).det ≠ 0 := by
      have hmul :
          (Matrix.of (Matrix.vecCons v D)).det *
            ((u⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ) :
              Matrix (Fin (n + 1)) (Fin (n + 1)) K).det = 1 := by
        rw [← Matrix.det_mul, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one hmul
    have hdet_zero : (Matrix.of (Matrix.vecCons v D)).det = 0 := by
      rw [← dotProduct_extCross, hzero, dotProduct_zero]
    exact hdet_ne hdet_zero

/-- Over a field `K`, when the $n$ rows of `D : Matrix (Fin n) (Fin (n + 1)) K` are linearly
independent, the solution space of $\mathbf{D}\mathbf{v} = \mathbf{0}$ is the 1-dimensional
subspace spanned by $\boldsymbol{\xi} = \mathrm{extCross}(\mathbf{D})$ (Section 5). -/
theorem mulVec_eq_zero_iff_exists_smul_extCross {K : Type*} [Field K] {n : ℕ}
    {D : Matrix (Fin n) (Fin (n + 1)) K} (hli : LinearIndependent K D) (v : Fin (n + 1) → K) :
    D.mulVec v = 0 ↔ ∃ t : K, v = t • extCross D := by
  constructor
  · intro hv
    have hne : extCross D ≠ 0 := (extCross_ne_zero_iff_linearIndependent D).mpr hli
    rw [ne_eq, funext_iff, not_forall] at hne
    obtain ⟨j, hj⟩ := hne
    have hdet : (D.submatrix id j.succAbove).det ≠ 0 := by
      simp only [extCross_apply, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero,
        one_ne_zero, ne_eq, false_and, false_or] at hj
      exact hj
    refine ⟨v j / extCross D j, ?_⟩
    set u : Fin (n + 1) → K := v - (v j / extCross D j) • extCross D
    have hu_mul : D.mulVec u = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv, mulVec_extCross_eq_zero, smul_zero, sub_zero]
    have huj : u j = 0 := by
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hj, sub_self]
    have hu_sub :
        (D.submatrix id j.succAbove).mulVec (fun i : Fin n => u (j.succAbove i)) = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply]
      have hr : ∑ x : Fin (n + 1), D r x * u x = 0 := congr_fun hu_mul r
      rw [Fin.sum_univ_succAbove (fun x => D r x * u x) j, huj, mul_zero, zero_add] at hr
      exact hr
    have hu_sub_zero : (fun i : Fin n => u (j.succAbove i)) = 0 := by
      rw [← Matrix.one_mulVec (fun i : Fin n => u (j.succAbove i)),
        ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        ← Matrix.mulVec_mulVec, hu_sub, Matrix.mulVec_zero]
    have hu_zero : u = 0 := by
      ext k
      by_cases hkj : k = j
      · subst hkj; exact huj
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
        exact congr_fun hu_sub_zero i
    exact sub_eq_zero.mp hu_zero
  · rintro ⟨t, rfl⟩
    rw [Matrix.mulVec_smul, mulVec_extCross_eq_zero, smul_zero]

end GeneralizedOuterProduct

section UnifiedLinearSystems

/-- Augmented $n \times (n + 1)$ matrix $\mathbf{D} = [\mathbf{A} \mid -\mathbf{b}]$ formed by
appending $-\mathbf{b}$ as the homogeneous column to $\mathbf{A}$ (Section 5, Eq. (19)). -/
def augNegMatrix {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) : Matrix (Fin n) (Fin (n + 1)) R :=
  fun i => Fin.snoc (A i) (-b i)

/-- Row evaluation of `augNegMatrix A b`. -/
@[simp]
theorem augNegMatrix_apply {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i : Fin n) :
    augNegMatrix A b i = Fin.snoc (A i) (-b i) := rfl

/-- Entry of `augNegMatrix A b` at column `j.castSucc`. -/
@[simp]
theorem augNegMatrix_castSucc {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i j : Fin n) :
    augNegMatrix A b i j.castSucc = A i j := by
  simp [augNegMatrix]

/-- Entry of `augNegMatrix A b` at the homogeneous column `Fin.last n`. -/
@[simp]
theorem augNegMatrix_last {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i : Fin n) :
    augNegMatrix A b i (Fin.last n) = -b i := by
  simp [augNegMatrix]

/-- The homogeneous coordinate $\xi_w = \mathrm{extCross}([\mathbf{A} \mid -\mathbf{b}])_n$
equals $(-1)^n \det(\mathbf{A})$ (Section 5). -/
theorem extCross_augNegMatrix_last {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    extCross (augNegMatrix A b) (Fin.last n) = (-1 : R) ^ n * A.det := by
  simp only [extCross_apply, Fin.val_last]
  congr 2
  ext i j
  simp

/-- The $j$-th spatial coordinate $\xi_j = \mathrm{extCross}([\mathbf{A} \mid -\mathbf{b}])_j$
($j : \mathrm{Fin}\ n$) equals $(-1)^n \det(\mathbf{A}[j \leftarrow \mathbf{b}])$ (Cramer's
numerator, Section 5). -/
theorem extCross_augNegMatrix_castSucc {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (j : Fin n) :
    extCross (augNegMatrix A b) j.castSucc = (-1 : R) ^ n * (A.updateCol j b).det := by
  have hdot :
      extCross (augNegMatrix A b) j.castSucc =
        (Matrix.of (Matrix.vecCons (Pi.single j.castSucc (1 : R)) (augNegMatrix A b))).det := by
    have h1 : (Pi.single j.castSucc (1 : R)) ⬝ᵥ extCross (augNegMatrix A b) =
        extCross (augNegMatrix A b) j.castSucc := by
      rw [dotProduct, Finset.sum_eq_single j.castSucc]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [← h1, dotProduct_extCross]
  rw [hdot]
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j.castSucc (Fin.last n)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of (Matrix.vecCons (Pi.single j.castSucc (1 : R)) (augNegMatrix A b))
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) R := M.submatrix id σ
  have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
  have hperm : M'.det = -M.det := by
    have hp := Matrix.det_permute σ Mᵀ
    have htr : (Mᵀ).submatrix σ id = (M')ᵀ := by ext a b; rfl
    rw [htr, Matrix.det_transpose, Matrix.det_transpose, Equiv.Perm.sign_swap hne] at hp
    simpa using hp
  have hM'_det : M'.det = (-1 : R) ^ n * (-(A.updateCol j b).det) := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (Fin.last n)]
    · have h0 : M' 0 (Fin.last n) = 1 := by
        dsimp [M', M, σ]
        rw [Equiv.swap_apply_right]
        exact Pi.single_eq_same _ _
      have hsub :
          M'.submatrix Fin.succ (Fin.last n).succAbove =
            (A.updateCol j b).updateCol j (-b) := by
        ext i k
        simp only [M', M, σ, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last]
        by_cases hkj : k = j
        · subst hkj
          rw [Equiv.swap_apply_left]
          change augNegMatrix A b i (Fin.last n) = (A.updateCol k b).updateCol k (-b) i k
          simp
        · rw [Equiv.swap_apply_of_ne_of_ne (mt Fin.castSucc_inj.mp hkj) (Fin.castSucc_ne_last k)]
          change augNegMatrix A b i k.castSucc = (A.updateCol j b).updateCol j (-b) i k
          simp [hkj]
      have hdet_neg : ((A.updateCol j b).updateCol j (-b)).det = -(A.updateCol j b).det := by
        have hsmul := Matrix.det_updateCol_smul (A.updateCol j b) j (-1 : R) (A.updateCol j b · j)
        have hcol : ((-1 : R) • fun i => A.updateCol j b i j) = -b := by
          ext i; simp
        rw [hcol] at hsmul
        simpa using hsmul
      rw [h0, hsub, hdet_neg, Fin.val_last, mul_one]
    · intro k _ hk
      have h0 : M' 0 k = 0 := by
        simp only [M', M, σ, Matrix.submatrix_apply, Matrix.of_apply]
        by_cases hkj : k = j.castSucc
        · subst hkj
          rw [Equiv.swap_apply_left]
          simp [hne.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hkj hk]
          simp [hkj]
      simp [h0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  calc
    M.det = -M'.det := by rw [hperm, neg_neg]
    _ = -((-1 : R) ^ n * -(A.updateCol j b).det) := by rw [hM'_det]
    _ = (-1 : R) ^ n * (A.updateCol j b).det := by ring

/-- Unified outer-product solver for non-homogeneous linear systems $\mathbf{A}\mathbf{x} =
\mathbf{b}$ (Section 5, Eqs. (18)–(19)): when $\det(\mathbf{A}) \ne 0$, the projective conversion
`homogToEuclid (extCross (augNegMatrix A b))` satisfies $\mathbf{A}\mathbf{x} = \mathbf{b}$. -/
theorem augNegMatrix_extCross_solves {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hdet : A.det ≠ 0) (b : Fin n → K) :
    A.mulVec (homogToEuclid (extCross (augNegMatrix A b))) = b := by
  have hlast_ne : extCross (augNegMatrix A b) (Fin.last n) ≠ 0 := by
    rw [extCross_augNegMatrix_last]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hdet
  have horth := mulVec_extCross_eq_zero (augNegMatrix A b)
  ext i
  have hi := congr_fun horth i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_castSucc,
    augNegMatrix_castSucc, augNegMatrix_last, homogToEuclid_apply] at hi ⊢
  have hsum :
      ∑ x : Fin n, A i x * (extCross (augNegMatrix A b) x.castSucc /
        extCross (augNegMatrix A b) (Fin.last n)) =
      (∑ x : Fin n, A i x * extCross (augNegMatrix A b) x.castSucc) /
        extCross (augNegMatrix A b) (Fin.last n) := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  rw [hsum, div_eq_iff hlast_ne]
  linear_combination hi

/-- Singular / ideal-point case of the unified outer-product solver (Section 5): when
$\det(\mathbf{A}) = 0$ and the augmented rows of $[\mathbf{A} \mid -\mathbf{b}]$ are linearly
independent, the homogeneous coordinate $\xi_w$ vanishes (point at infinity) and the leading
Euclidean direction vector $\mathbf{u}_j = \xi_j$ is nonzero and satisfies
$\mathbf{A}\mathbf{u} = \mathbf{0}$. -/
theorem augNegMatrix_extCross_singular_direction {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hdet : A.det = 0) {b : Fin n → K}
    (hli : LinearIndependent K (augNegMatrix A b)) :
    extCross (augNegMatrix A b) (Fin.last n) = 0 ∧
      (fun j : Fin n => extCross (augNegMatrix A b) j.castSucc) ≠ 0 ∧
      A.mulVec (fun j : Fin n => extCross (augNegMatrix A b) j.castSucc) = 0 := by
  have hlast : extCross (augNegMatrix A b) (Fin.last n) = 0 := by
    rw [extCross_augNegMatrix_last, hdet, mul_zero]
  refine ⟨hlast, ?_, ?_⟩
  · intro hdir
    apply (extCross_ne_zero_iff_linearIndependent (augNegMatrix A b)).mpr hli
    ext k
    refine Fin.lastCases hlast (fun j => congr_fun hdir j) k
  · ext i
    have hi := congr_fun (mulVec_extCross_eq_zero (augNegMatrix A b)) i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_castSucc,
      augNegMatrix_castSucc, augNegMatrix_last, hlast, mul_zero, add_zero] at hi ⊢
    exact hi

end UnifiedLinearSystems

section AppendixFourD

/-- Explicit 4D outer product formula `cross4D` from the Appendix (lines 972–986), computing the
3-ary outer product of three vectors in $R^4$ from four 3D dot-cross triple products. -/
def cross4D {R : Type*} [CommRing R] (x₁ x₂ x₃ : Fin 4 → R) : Fin 4 → R :=
  ![ ![x₁ 1, x₁ 2, x₁ 3] ⬝ᵥ crossProduct ![x₂ 1, x₂ 2, x₂ 3] ![x₃ 1, x₃ 2, x₃ 3],
    -(![x₁ 0, x₁ 2, x₁ 3] ⬝ᵥ crossProduct ![x₂ 0, x₂ 2, x₂ 3] ![x₃ 0, x₃ 2, x₃ 3]),
     ![x₁ 0, x₁ 1, x₁ 3] ⬝ᵥ crossProduct ![x₂ 0, x₂ 1, x₂ 3] ![x₃ 0, x₃ 1, x₃ 3],
    -(![x₁ 0, x₁ 1, x₁ 2] ⬝ᵥ crossProduct ![x₂ 0, x₂ 1, x₂ 2] ![x₃ 0, x₃ 1, x₃ 2]) ]

/-- The general 3-ary outer product `extCross ![x₁, x₂, x₃]` in $R^4$ equals the explicit GPU
formula `cross4D x₁ x₂ x₃` from the Appendix. -/
theorem extCross_three_eq_cross4D {R : Type*} [CommRing R] (x₁ x₂ x₃ : Fin 4 → R) :
    extCross ![x₁, x₂, x₃] = cross4D x₁ x₂ x₃ := by
  ext j
  change extCross (Matrix.of ![x₁, x₂, x₃]) j = cross4D x₁ x₂ x₃ j
  rw [extCross_apply]
  fin_cases j <;>
    simp only [cross4D, crossProduct, vec3_dotProduct] <;>
    rw [Matrix.det_fin_three] <;>
    simp [Matrix.submatrix_apply, Fin.succAbove] <;>
    ring

end AppendixFourD

end Papers.arxiv_2212_12297
