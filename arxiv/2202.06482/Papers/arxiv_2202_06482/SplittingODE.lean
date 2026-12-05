module

public import Papers.arxiv_2202_06482.Manifold
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Song, "Splitting numerical
   integration for matrix completion", arXiv:2202.06482 (v1), https://arxiv.org/abs/2202.06482.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Galerkin Tangent Projection and Sub-ODE Splitting on the Low-Rank Manifold

Formalizes Subsections 3.1 and 3.2 of Qianqian Song, *Splitting numerical integration for matrix
completion* (`arXiv:2202.06482v1`):

1. **Galerkin condition and tangent projector**: equivalence between the Galerkin orthogonality
   condition `⟪Ydot - Adot, δY⟫_ℝ = 0` for all `δY ∈ T_Y M_r` and the explicit projector
   `Ydot = P̃_Y(Adot) = U * Uᵀ * Adot - U * Uᵀ * Adot * V * Vᵀ + Adot * V * Vᵀ`.
2. **Three-term sub-generator splitting**: decomposition `P̃_Y(Adot) = L_A + L_B + L_O` into
   `L_A = U * Uᵀ * Adot`, `L_B = -(U * Uᵀ * Adot * V * Vᵀ)`, and `L_O = Adot * V * Vᵀ`.
3. **Theorem 1 (`thm:subODE`)**: exact equivalence between the three sub-ODEs on
   `Y(t) = U(t) S(t) V(t)ᵀ` under the gauge orthogonality conditions `Uᵀ * Udot = 0` and
   `Vᵀ * Vdot = 0`:
   - `L_A`: `d/dt (S * Vᵀ) = Uᵀ * Adot` and `Udot = 0`;
   - `L_B`: `Sdot = -(Uᵀ * Adot * V)` and `Udot = 0, Vdot = 0`;
   - `L_O`: `d/dt (U * S) = Adot * V` and `Vdot = 0`.

## Main declarations

- `tangentProjOrth`, `tangentProj`, `tangentProj_eq_three_terms`,
  `tangentProj_mem_rankTangent`, `galerkin_iff_eq_tangentProj`.
- `subGenA`, `subGenB`, `subGenO`, `subGenA_add_subGenB_add_subGenO`.
- `hasDerivAt_matrix_mul`, `hasDerivAt_matrix_transpose`, `hasDerivAt_rankFactorization`,
  `thm_subODE_A`, `thm_subODE_B`, `thm_subODE_O`, `thm_subODE`.

## Source correspondence

- `main.tex`:
  - , , ,
    : `tangentProjOrth`, `tangentProj`,
    `tangentProj_eq_three_terms`, `galerkin_iff_eq_tangentProj`.
  - : `subGenA`, `subGenB`, `subGenO`, `subGenA_add_subGenB_add_subGenO`.
  - Theorem 1: `thm_subODE_A`, `thm_subODE_B`, `thm_subODE_O`, `thm_subODE`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_06482

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

section TangentProjectorAndSplitting

/-- Orthogonal complement projector `P̃_Y^⊥(B) = P_U^⊥ * B * P_V^⊥` of the rank-`r`
tangent space. -/
def tangentProjOrth {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (B : Matrix m n ℝ) : Matrix m n ℝ :=
  colProjOrth U * B * colProjOrth V

theorem tangentProjOrth_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (B : Matrix m n ℝ) :
    tangentProjOrth U V B = colProjOrth U * B * colProjOrth V := rfl

/-- Orthogonal projector `P̃_Y(B) = B - P̃_Y^⊥(B)` onto the rank-`r` tangent space `T_Y M_r`. -/
def tangentProj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (B : Matrix m n ℝ) : Matrix m n ℝ :=
  B - tangentProjOrth U V B

theorem tangentProj_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (B : Matrix m n ℝ) :
    tangentProj U V B = B - tangentProjOrth U V B := rfl

/-- Explicit three-term expansion
`P̃_Y(Adot) = U * Uᵀ * Adot - U * Uᵀ * Adot * V * Vᵀ + Adot * V * Vᵀ`. -/
theorem tangentProj_eq_three_terms {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (Adot : Matrix m n ℝ) :
    tangentProj U V Adot =
      U * Uᵀ * Adot - U * Uᵀ * Adot * V * Vᵀ + Adot * V * Vᵀ := by
  simp only [tangentProj_def, tangentProjOrth_def, colProjOrth_def, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- `tangentProj U V Adot` coincides with the Koch–Lubich tangent assembly and hence lies in
`rankTangent U S V`. -/
theorem tangentProj_eq_tangentCoord_assemble {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {U : Matrix m r ℝ} {S : Matrix r r ℝ}
    {V : Matrix n r ℝ} (hS : IsUnit S.det) (Adot : Matrix m n ℝ) :
    tangentProj U V Adot =
      tangentCoordU U S V Adot * S * Vᵀ + U * tangentCoordS U V Adot * Vᵀ +
        U * S * (tangentCoordV U S V Adot)ᵀ := by
  rw [tangentProj_eq_three_terms, tangentCoord_assemble_eq hS]
  simp only [colProj_def, Matrix.mul_assoc]

theorem tangentProj_mem_rankTangent {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hU : IsColumnOrthonormal U) (hV : IsColumnOrthonormal V) (hS : IsUnit S.det)
    (Adot : Matrix m n ℝ) :
    tangentProj U V Adot ∈ rankTangent U S V := by
  rw [tangentProj_eq_tangentCoord_assemble hS]
  exact (prop_koch_lubich_tangent_proj hU hV hS Adot).1

/-- Equivalence between the Galerkin condition (`Ydot ∈ T_Y M_r` and
`∀ δY ∈ T_Y M_r, ⟪Ydot - Adot, δY⟫_ℝ = 0`) and `Ydot = P̃_Y(Adot)`. -/
theorem galerkin_iff_eq_tangentProj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hU : IsColumnOrthonormal U) (hV : IsColumnOrthonormal V) (hS : IsUnit S.det)
    (Adot Ydot : Matrix m n ℝ) :
    (Ydot ∈ rankTangent U S V ∧ ∀ δY ∈ rankTangent U S V, ⟪Ydot - Adot, δY⟫_ℝ = 0) ↔
      Ydot = tangentProj U V Adot := by
  obtain ⟨h_mem, h_gal⟩ := prop_koch_lubich_tangent_proj hU hV hS Adot
  rw [← tangentProj_eq_tangentCoord_assemble hS Adot] at h_mem h_gal
  constructor
  · rintro ⟨hY_mem, hY_gal⟩
    have h_diff_mem : Ydot - tangentProj U V Adot ∈ rankTangent U S V :=
      Submodule.sub_mem _ hY_mem h_mem
    have h1 : ⟪Ydot - Adot, Ydot - tangentProj U V Adot⟫_ℝ = 0 := hY_gal _ h_diff_mem
    have h2 : ⟪tangentProj U V Adot - Adot, Ydot - tangentProj U V Adot⟫_ℝ = 0 :=
      h_gal _ h_diff_mem
    have h_eq : (Ydot - Adot) - (tangentProj U V Adot - Adot) = Ydot - tangentProj U V Adot := by
      abel
    have h_inner : ⟪Ydot - tangentProj U V Adot, Ydot - tangentProj U V Adot⟫_ℝ = 0 := by
      rw [← h_eq] at h1 h2 ⊢
      rw [inner_sub_left, h1, h2, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h_inner)
  · rintro rfl
    exact ⟨h_mem, h_gal⟩

/-- Sub-generator `L_A`: `U * Uᵀ * Adot`. -/
def subGenA {m n r : Type*} [Fintype m] [Fintype r]
    (U : Matrix m r ℝ) (Adot : Matrix m n ℝ) : Matrix m n ℝ :=
  U * Uᵀ * Adot

theorem subGenA_def {m n r : Type*} [Fintype m] [Fintype r]
    (U : Matrix m r ℝ) (Adot : Matrix m n ℝ) :
    subGenA U Adot = U * Uᵀ * Adot := rfl

/-- Sub-generator `L_B`: `-(U * Uᵀ * Adot * V * Vᵀ)`. -/
def subGenB {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (Adot : Matrix m n ℝ) : Matrix m n ℝ :=
  -(U * Uᵀ * Adot * V * Vᵀ)

theorem subGenB_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (Adot : Matrix m n ℝ) :
    subGenB U V Adot = -(U * Uᵀ * Adot * V * Vᵀ) := rfl

/-- Sub-generator `L_O`: `Adot * V * Vᵀ`. -/
def subGenO {m n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n r ℝ) (Adot : Matrix m n ℝ) : Matrix m n ℝ :=
  Adot * V * Vᵀ

theorem subGenO_def {m n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n r ℝ) (Adot : Matrix m n ℝ) :
    subGenO V Adot = Adot * V * Vᵀ := rfl

/-- Splitting identity `L_A + L_B + L_O = P̃_Y(Adot)`. -/
theorem subGenA_add_subGenB_add_subGenO {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (Adot : Matrix m n ℝ) :
    subGenA U Adot + subGenB U V Adot + subGenO V Adot = tangentProj U V Adot := by
  rw [tangentProj_eq_three_terms, subGenA_def, subGenB_def, subGenO_def]
  abel

end TangentProjectorAndSplitting

section MatrixCalculusAndSubODE

private lemma entry_norm_le_frobenius {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (i : α) (j : β) :
    ‖M i j‖ ≤ ‖M‖ := by
  have hsq : ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    have hinner : M i j * M i j ≤ ∑ b : β, M i b * M i b :=
      Finset.single_le_sum (fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    have houter : (∑ b : β, M i b * M i b) ≤ ∑ a : α, ∑ b : β, M a b * M a b :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _)
        (Finset.mem_univ i)
    linarith
  nlinarith [norm_nonneg (M i j), norm_nonneg M]

private lemma hasDerivAt_matrix_iff {α β : Type*} [Finite α] [Finite β]
    {F : ℝ → Matrix α β ℝ} {Fdot : Matrix α β ℝ} {t : ℝ} :
    HasDerivAt F Fdot t ↔ ∀ i j, HasDerivAt (fun s ↦ F s i j) (Fdot i j) t := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hbdd : IsBoundedLinearMap ℝ (fun M : Matrix α β ℝ ↦ M i j) :=
      ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ⟨1, zero_lt_one, fun M ↦ by
        simpa using entry_norm_le_frobenius M i j⟩⟩
    exact hbdd.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  · have hsum : HasDerivAt (fun s ↦ ∑ i : α, ∑ j : β, (F s i j) • Matrix.single i j (1 : ℝ))
        (∑ i : α, ∑ j : β, (Fdot i j) • Matrix.single i j (1 : ℝ)) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
      exact (h i j).smul_const _
    have h1 : (fun s ↦ ∑ i : α, ∑ j : β, (F s i j) • Matrix.single i j (1 : ℝ)) = F := by
      ext s a b
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    have h2 : (∑ i : α, ∑ j : β, (Fdot i j) • Matrix.single i j (1 : ℝ)) = Fdot := by
      ext a b
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rwa [h1, h2] at hsum

/-- Transpose rule for matrix-valued functions of a real time variable. -/
theorem hasDerivAt_matrix_transpose {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℝ} {Fdot : Matrix m n ℝ} {t : ℝ}
    (hF : HasDerivAt F Fdot t) :
    HasDerivAt (fun s ↦ (F s)ᵀ) Fdotᵀ t := by
  rw [hasDerivAt_matrix_iff] at hF ⊢
  intro i j
  exact hF j i

/-- Product rule for matrix multiplication `s ↦ A s * B s`. -/
theorem hasDerivAt_matrix_mul {m n r : Type*} [Finite m] [Finite n] [Fintype r]
    {A : ℝ → Matrix m r ℝ} {Adot : Matrix m r ℝ}
    {B : ℝ → Matrix r n ℝ} {Bdot : Matrix r n ℝ} {t : ℝ}
    (hA : HasDerivAt A Adot t) (hB : HasDerivAt B Bdot t) :
    HasDerivAt (fun s ↦ A s * B s) (Adot * B t + A t * Bdot) t := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  have h_sum : HasDerivAt (fun s ↦ ∑ k : r, A s i k * B s k j)
      (∑ k : r, (Adot i k * B t k j + A t i k * Bdot k j)) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (hA i k).mul (hB k j)
  simpa [Finset.sum_add_distrib] using h_sum

/-- Product rule for `Y(s) = U(s) * S(s) * V(s)ᵀ`. -/
theorem hasDerivAt_rankFactorization {m n r : Type*} [Finite m] [Finite n] [Fintype r]
    {U : ℝ → Matrix m r ℝ} {Udot : Matrix m r ℝ}
    {S : ℝ → Matrix r r ℝ} {Sdot : Matrix r r ℝ}
    {V : ℝ → Matrix n r ℝ} {Vdot : Matrix n r ℝ} {t : ℝ}
    (hU : HasDerivAt U Udot t) (hS : HasDerivAt S Sdot t) (hV : HasDerivAt V Vdot t) :
    HasDerivAt (fun s ↦ U s * S s * (V s)ᵀ)
      (Udot * S t * (V t)ᵀ + U t * Sdot * (V t)ᵀ + U t * S t * Vdotᵀ) t := by
  have hUS := hasDerivAt_matrix_mul hU hS
  have hVT := hasDerivAt_matrix_transpose hV
  have hAll := hasDerivAt_matrix_mul hUS hVT
  convert hAll using 1
  simp only [Matrix.add_mul, Matrix.mul_assoc]

/-- Theorem 1 (Part `L_A`): under gauge orthogonality `Uᵀ * Udot = 0` and `Vᵀ * Vdot = 0`,
`Ydot = U * Uᵀ * Adot` holds iff `d/dt (S * Vᵀ) = Uᵀ * Adot` and `Udot = 0`. -/
theorem thm_subODE_A {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {U : ℝ → Matrix m r ℝ} {Udot : Matrix m r ℝ}
    {S : ℝ → Matrix r r ℝ} {Sdot : Matrix r r ℝ}
    {V : ℝ → Matrix n r ℝ} {Vdot : Matrix n r ℝ} {t : ℝ}
    (hS_deriv : HasDerivAt S Sdot t) (hV_deriv : HasDerivAt V Vdot t)
    (hU : IsColumnOrthonormal (U t)) (hV : IsColumnOrthonormal (V t)) (hS : IsUnit (S t).det)
    (h_orthU : (U t)ᵀ * Udot = 0) (h_orthV : (V t)ᵀ * Vdot = 0)
    (Adot : Matrix m n ℝ) :
    (Udot * S t * (V t)ᵀ + U t * Sdot * (V t)ᵀ + U t * S t * Vdotᵀ = subGenA (U t) Adot) ↔
      (HasDerivAt (fun s ↦ S s * (V s)ᵀ) ((U t)ᵀ * Adot) t ∧ Udot = 0) := by
  classical
  have hSV_deriv : HasDerivAt (fun s ↦ S s * (V s)ᵀ) (Sdot * (V t)ᵀ + S t * Vdotᵀ) t :=
    hasDerivAt_matrix_mul hS_deriv (hasDerivAt_matrix_transpose hV_deriv)
  constructor
  · intro h_eq
    have h_decomp :
        (0 : Matrix m r ℝ) * S t * (V t)ᵀ + U t * ((U t)ᵀ * Adot * V t) * (V t)ᵀ +
          U t * S t * (tangentCoordV (U t) (S t) (V t) (subGenA (U t) Adot))ᵀ =
        subGenA (U t) Adot := by
      have hV_trans :
          (tangentCoordV (U t) (S t) (V t) (subGenA (U t) Adot))ᵀ =
            (S t)⁻¹ * (U t)ᵀ * subGenA (U t) Adot * colProjOrth (V t) := by
        simp only [tangentCoordV_def, Matrix.transpose_mul, Matrix.transpose_transpose,
          colProjOrth_transpose, Matrix.mul_assoc]
      rw [hV_trans, subGenA_def]
      have hUU : (U t)ᵀ * U t = 1 := hU
      have hSS : S t * (S t)⁻¹ = 1 := Matrix.mul_nonsing_inv (S t) hS
      calc
        (0 : Matrix m r ℝ) * S t * (V t)ᵀ + U t * ((U t)ᵀ * Adot * V t) * (V t)ᵀ +
            U t * S t * ((S t)⁻¹ * (U t)ᵀ * (U t * (U t)ᵀ * Adot) * colProjOrth (V t)) =
          U t * (U t)ᵀ * Adot * (V t * (V t)ᵀ) +
            U t * (S t * (S t)⁻¹) * ((U t)ᵀ * U t) * (U t)ᵀ * Adot * (1 - V t * (V t)ᵀ) := by
          simp only [colProjOrth_def, Matrix.zero_mul, zero_add, Matrix.mul_assoc]
        _ = U t * (U t)ᵀ * Adot * (V t * (V t)ᵀ) +
              U t * (U t)ᵀ * Adot * (1 - V t * (V t)ᵀ) := by
          rw [hSS, hUU, Matrix.mul_one, Matrix.mul_one]
        _ = U t * (U t)ᵀ * Adot := by
          rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
    have h_sub :
        Udot * S t * (V t)ᵀ + U t * Sdot * (V t)ᵀ + U t * S t * Vdotᵀ =
          (0 : Matrix m r ℝ) * S t * (V t)ᵀ + U t * ((U t)ᵀ * Adot * V t) * (V t)ᵀ +
            U t * S t * (tangentCoordV (U t) (S t) (V t) (subGenA (U t) Adot))ᵀ :=
      h_eq.trans h_decomp.symm
    obtain ⟨_, hU_eq, _⟩ := tangentCoord_unique hU hV hS h_sub h_orthU h_orthV
    have hU0 : Udot = 0 := by
      rw [hU_eq, tangentCoordU_def, h_decomp, subGenA_def]
      calc
        colProjOrth (U t) * (U t * (U t)ᵀ * Adot) * V t * (S t)⁻¹ =
            (colProjOrth (U t) * U t) * ((U t)ᵀ * Adot * V t * (S t)⁻¹) := by
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [colProjOrth_mul_self_right hU, Matrix.zero_mul]
    have hSV_eq : Sdot * (V t)ᵀ + S t * Vdotᵀ = (U t)ᵀ * Adot := by
      have h1 : U t * (Sdot * (V t)ᵀ + S t * Vdotᵀ) = U t * ((U t)ᵀ * Adot) := by
        have h2 := h_eq
        rw [hU0, Matrix.zero_mul, Matrix.zero_mul, zero_add] at h2
        calc
          U t * (Sdot * (V t)ᵀ + S t * Vdotᵀ) =
              U t * Sdot * (V t)ᵀ + U t * S t * Vdotᵀ := by
            rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = U t * ((U t)ᵀ * Adot) := by simpa [subGenA_def, Matrix.mul_assoc] using h2
      have h3 := congrArg (fun M ↦ (U t)ᵀ * M) h1
      have hUU : (U t)ᵀ * U t = 1 := hU
      calc
        Sdot * (V t)ᵀ + S t * Vdotᵀ = ((U t)ᵀ * U t) * (Sdot * (V t)ᵀ + S t * Vdotᵀ) := by
          rw [hUU, Matrix.one_mul]
        _ = (U t)ᵀ * (U t * (Sdot * (V t)ᵀ + S t * Vdotᵀ)) := by simp only [Matrix.mul_assoc]
        _ = (U t)ᵀ * (U t * ((U t)ᵀ * Adot)) := h3
        _ = ((U t)ᵀ * U t) * ((U t)ᵀ * Adot) := by simp only [Matrix.mul_assoc]
        _ = (U t)ᵀ * Adot := by rw [hUU, Matrix.one_mul]
    rw [hSV_eq] at hSV_deriv
    exact ⟨hSV_deriv, hU0⟩
  · rintro ⟨h_deriv, hU0⟩
    have hSV_eq : Sdot * (V t)ᵀ + S t * Vdotᵀ = (U t)ᵀ * Adot :=
      hSV_deriv.unique h_deriv
    rw [hU0, Matrix.zero_mul, Matrix.zero_mul, zero_add, subGenA_def]
    calc
      U t * Sdot * (V t)ᵀ + U t * S t * Vdotᵀ = U t * (Sdot * (V t)ᵀ + S t * Vdotᵀ) := by
        rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U t * ((U t)ᵀ * Adot) := by rw [hSV_eq]
      _ = U t * (U t)ᵀ * Adot := by simp only [Matrix.mul_assoc]

/-- Theorem 1 (Part `L_B`): under gauge orthogonality `Uᵀ * Udot = 0` and `Vᵀ * Vdot = 0`,
`Ydot = -(U * Uᵀ * Adot * V * Vᵀ)` holds iff `Sdot = -(Uᵀ * Adot * V)`, `Udot = 0`, and `Vdot = 0`.
-/
theorem thm_subODE_B {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {Udot : Matrix m r ℝ}
    {S : Matrix r r ℝ} {Sdot : Matrix r r ℝ}
    {V : Matrix n r ℝ} {Vdot : Matrix n r ℝ}
    (hU : IsColumnOrthonormal U) (hV : IsColumnOrthonormal V) (hS : IsUnit S.det)
    (h_orthU : Uᵀ * Udot = 0) (h_orthV : Vᵀ * Vdot = 0)
    (Adot : Matrix m n ℝ) :
    (Udot * S * Vᵀ + U * Sdot * Vᵀ + U * S * Vdotᵀ = subGenB U V Adot) ↔
      (Sdot = -(Uᵀ * Adot * V) ∧ Udot = 0 ∧ Vdot = 0) := by
  classical
  constructor
  · intro h_eq
    have h_decomp :
        (0 : Matrix m r ℝ) * S * Vᵀ + U * (-(Uᵀ * Adot * V)) * Vᵀ +
          U * S * (0 : Matrix n r ℝ)ᵀ = subGenB U V Adot := by
      simp [subGenB_def, Matrix.mul_assoc]
    obtain ⟨hS_eq, hU_eq, hV_eq⟩ :=
      tangentCoord_unique hU hV hS (h_eq.trans h_decomp.symm) h_orthU h_orthV
    refine ⟨?_, ?_, ?_⟩
    · rw [hS_eq, tangentCoordS_def]
      have hUU : Uᵀ * U = 1 := hU
      have hVV : Vᵀ * V = 1 := hV
      calc
        Uᵀ * ((0 : Matrix m r ℝ) * S * Vᵀ + U * (-(Uᵀ * Adot * V)) * Vᵀ +
            U * S * (0 : Matrix n r ℝ)ᵀ) * V =
            (Uᵀ * U) * (-(Uᵀ * Adot * V)) * (Vᵀ * V) := by
          simp only [Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, zero_add, add_zero,
            Matrix.mul_assoc]
        _ = -(Uᵀ * Adot * V) := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
    · rw [hU_eq, tangentCoordU_def, h_decomp, subGenB_def]
      calc
        colProjOrth U * (-(U * Uᵀ * Adot * V * Vᵀ)) * V * S⁻¹ =
            -((colProjOrth U * U) * (Uᵀ * Adot * V * Vᵀ * V * S⁻¹)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = 0 := by rw [colProjOrth_mul_self_right hU, Matrix.zero_mul, neg_zero]
    · rw [hV_eq, tangentCoordV_def, h_decomp, subGenB_def]
      calc
        colProjOrth V * (-(U * Uᵀ * Adot * V * Vᵀ))ᵀ * U * S⁻¹ᵀ =
            -((colProjOrth V * V) * (Vᵀ * Adotᵀ * U * Uᵀ * U * S⁻¹ᵀ)) := by
          simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = 0 := by rw [colProjOrth_mul_self_right hV, Matrix.zero_mul, neg_zero]
  · rintro ⟨hS_eq, hU_eq, hV_eq⟩
    rw [hS_eq, hU_eq, hV_eq, subGenB_def]
    simp [Matrix.mul_assoc]

/-- Theorem 1 (Part `L_O`): under gauge orthogonality `Uᵀ * Udot = 0` and `Vᵀ * Vdot = 0`,
`Ydot = Adot * V * Vᵀ` holds iff `d/dt (U * S) = Adot * V` and `Vdot = 0`. -/
theorem thm_subODE_O {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {U : ℝ → Matrix m r ℝ} {Udot : Matrix m r ℝ}
    {S : ℝ → Matrix r r ℝ} {Sdot : Matrix r r ℝ}
    {V : ℝ → Matrix n r ℝ} {Vdot : Matrix n r ℝ} {t : ℝ}
    (hU_deriv : HasDerivAt U Udot t) (hS_deriv : HasDerivAt S Sdot t)
    (hU : IsColumnOrthonormal (U t)) (hV : IsColumnOrthonormal (V t)) (hS : IsUnit (S t).det)
    (h_orthU : (U t)ᵀ * Udot = 0) (h_orthV : (V t)ᵀ * Vdot = 0)
    (Adot : Matrix m n ℝ) :
    (Udot * S t * (V t)ᵀ + U t * Sdot * (V t)ᵀ + U t * S t * Vdotᵀ = subGenO (V t) Adot) ↔
      (HasDerivAt (fun s ↦ U s * S s) (Adot * V t) t ∧ Vdot = 0) := by
  classical
  have hUS_deriv : HasDerivAt (fun s ↦ U s * S s) (Udot * S t + U t * Sdot) t :=
    hasDerivAt_matrix_mul hU_deriv hS_deriv
  constructor
  · intro h_eq
    have h_decomp :
        tangentCoordU (U t) (S t) (V t) (subGenO (V t) Adot) * S t * (V t)ᵀ +
          U t * ((U t)ᵀ * Adot * V t) * (V t)ᵀ +
          U t * S t * (0 : Matrix n r ℝ)ᵀ =
        subGenO (V t) Adot := by
      rw [tangentCoordU_def, subGenO_def]
      have hVV : (V t)ᵀ * V t = 1 := hV
      have hSS : (S t)⁻¹ * S t = 1 := Matrix.nonsing_inv_mul (S t) hS
      calc
        colProjOrth (U t) * (Adot * V t * (V t)ᵀ) * V t * (S t)⁻¹ * S t * (V t)ᵀ +
            U t * ((U t)ᵀ * Adot * V t) * (V t)ᵀ + U t * S t * (0 : Matrix n r ℝ)ᵀ =
          (1 - U t * (U t)ᵀ) * Adot * V t * ((V t)ᵀ * V t) * ((S t)⁻¹ * S t) * (V t)ᵀ +
            U t * (U t)ᵀ * Adot * V t * (V t)ᵀ := by
          simp only [colProjOrth_def, Matrix.transpose_zero, Matrix.mul_zero, add_zero,
            Matrix.mul_assoc]
        _ = (1 - U t * (U t)ᵀ) * Adot * V t * (V t)ᵀ + U t * (U t)ᵀ * Adot * V t * (V t)ᵀ := by
          rw [hVV, hSS, Matrix.mul_one, Matrix.mul_one]
        _ = Adot * V t * (V t)ᵀ := by
          simp only [Matrix.sub_mul, Matrix.one_mul]
          abel
    have h_sub :
        Udot * S t * (V t)ᵀ + U t * Sdot * (V t)ᵀ + U t * S t * Vdotᵀ =
          tangentCoordU (U t) (S t) (V t) (subGenO (V t) Adot) * S t * (V t)ᵀ +
            U t * ((U t)ᵀ * Adot * V t) * (V t)ᵀ +
            U t * S t * (0 : Matrix n r ℝ)ᵀ :=
      h_eq.trans h_decomp.symm
    obtain ⟨_, _, hV_eq⟩ := tangentCoord_unique hU hV hS h_sub h_orthU h_orthV
    have hV0 : Vdot = 0 := by
      rw [hV_eq, tangentCoordV_def, h_decomp, subGenO_def]
      calc
        colProjOrth (V t) * (Adot * V t * (V t)ᵀ)ᵀ * U t * (S t)⁻¹ᵀ =
            (colProjOrth (V t) * V t) * ((V t)ᵀ * Adotᵀ * U t * (S t)⁻¹ᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 0 := by rw [colProjOrth_mul_self_right hV, Matrix.zero_mul]
    have hUS_eq : Udot * S t + U t * Sdot = Adot * V t := by
      have h1 : (Udot * S t + U t * Sdot) * (V t)ᵀ = (Adot * V t) * (V t)ᵀ := by
        have h2 := h_eq
        rw [hV0, Matrix.transpose_zero, Matrix.mul_zero, add_zero] at h2
        simpa [Matrix.add_mul, subGenO_def] using h2
      have h3 := congrArg (fun M ↦ M * V t) h1
      have hVV : (V t)ᵀ * V t = 1 := hV
      calc
        Udot * S t + U t * Sdot = (Udot * S t + U t * Sdot) * ((V t)ᵀ * V t) := by
          rw [hVV, Matrix.mul_one]
        _ = (Udot * S t + U t * Sdot) * (V t)ᵀ * V t := by simp only [Matrix.mul_assoc]
        _ = (Adot * V t) * (V t)ᵀ * V t := h3
        _ = (Adot * V t) * ((V t)ᵀ * V t) := by simp only [Matrix.mul_assoc]
        _ = Adot * V t := by rw [hVV, Matrix.mul_one]
    rw [hUS_eq] at hUS_deriv
    exact ⟨hUS_deriv, hV0⟩
  · rintro ⟨h_deriv, hV0⟩
    have hUS_eq : Udot * S t + U t * Sdot = Adot * V t :=
      hUS_deriv.unique h_deriv
    rw [hV0, Matrix.transpose_zero, Matrix.mul_zero, add_zero, subGenO_def,
      ← Matrix.add_mul, hUS_eq]

/-- Theorem 1 (`thm:subODE`, combined statement): characterization of the analytical solutions
to all three sub-generators `L_A`, `L_B`, and `L_O`. -/
theorem thm_subODE {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {U : ℝ → Matrix m r ℝ} {Udot : Matrix m r ℝ}
    {S : ℝ → Matrix r r ℝ} {Sdot : Matrix r r ℝ}
    {V : ℝ → Matrix n r ℝ} {Vdot : Matrix n r ℝ} {t : ℝ}
    (hU_deriv : HasDerivAt U Udot t) (hS_deriv : HasDerivAt S Sdot t)
    (hV_deriv : HasDerivAt V Vdot t)
    (hU : IsColumnOrthonormal (U t)) (hV : IsColumnOrthonormal (V t)) (hS : IsUnit (S t).det)
    (h_orthU : (U t)ᵀ * Udot = 0) (h_orthV : (V t)ᵀ * Vdot = 0)
    (Adot : Matrix m n ℝ) :
    let Ydot := Udot * S t * (V t)ᵀ + U t * Sdot * (V t)ᵀ + U t * S t * Vdotᵀ
    (Ydot = subGenA (U t) Adot ↔
        HasDerivAt (fun s ↦ S s * (V s)ᵀ) ((U t)ᵀ * Adot) t ∧ Udot = 0) ∧
      (Ydot = subGenB (U t) (V t) Adot ↔
        Sdot = -((U t)ᵀ * Adot * V t) ∧ Udot = 0 ∧ Vdot = 0) ∧
      (Ydot = subGenO (V t) Adot ↔
        HasDerivAt (fun s ↦ U s * S s) (Adot * V t) t ∧ Vdot = 0) :=
  ⟨thm_subODE_A hS_deriv hV_deriv hU hV hS h_orthU h_orthV Adot,
   thm_subODE_B hU hV hS h_orthU h_orthV Adot,
   thm_subODE_O hU_deriv hS_deriv hU hV hS h_orthU h_orthV Adot⟩

end MatrixCalculusAndSubODE

end Papers.arxiv_2202_06482
