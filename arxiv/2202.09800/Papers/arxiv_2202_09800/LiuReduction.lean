module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hojoo Lee, "Marginally trapped surfaces in ${\mathbb{L}}^{4}$ and three Weierstrass
representations", arXiv:2202.09800 (v1), https://arxiv.org/abs/2202.09800. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.PseudoRiemannian.SpacelikeSurface
public import PaperLib.Analysis.Complex.WirtingerPoincare
public import Papers.arxiv_2202_09800.IntegrableSystems
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Reduction of the Liu Integrable System to Second-Kind Weierstrass Data

Formalization of Section 3 of Hojoo Lee, "Marginally trapped surfaces in
${\mathbb{L}}^{4}$ and three Weierstrass representations": Liu's frame vectors `F_0, F_1, F_2` and
their complexified Minkowski inner products, reconstruction of `(Ψ, f_1, f_2)` from `X_z`,
automatic `C^1` regularity of `(Ψ, f_1, f_2)` when `X` is `C^2`, the decomposition of
`X_{z\bar z}`, Liu's integrability and holomorphicity conditions (`f_{1,\bar z} = 0` or
`f_{2,\bar z} = 0`) for marginally trapped conformal patches, and the algebraic reduction of the
`f_{2,\bar z} = 0` branch to `IsWeierstrassSecondKind Ω h M N` with `M = x_1`, `N = x_3 + x_4`,
and `h = f_2`.

## Main declarations

- `Papers.arxiv_2202_09800.liuF0`, `Papers.arxiv_2202_09800.liuF1`,
  `Papers.arxiv_2202_09800.liuF2`: Liu's complex null frame vectors in `ℂ^4`, with Minkowski
  bilinear pairings (`liuF1` and `liuF2` pair to `2`, all other pairs vanish).
- `Papers.arxiv_2202_09800.reconstruct_eq_of_eq_smul_liuF0`: explicit reconstruction formulas
  for `Ψ`, `Ψ * f_1 * f_2`, `Ψ * f_1`, and `Ψ * f_2` from `X_z = Ψ • liuF0 f_1 f_2`.
- `Papers.arxiv_2202_09800.contDiffOn_Psi_f1_f2`: automatic `C^1` regularity of `Ψ, f_1, f_2`
  on open `Ω` from `ContDiffOn ℝ 2 X Ω`, `X_z = Ψ • liuF0 f_1 f_2`, and `Ψ ≠ 0`.
- `Papers.arxiv_2202_09800.wirtingerBarZ_wirtingerZ_ofReal_eq_liu_decomp`: decomposition of
  `X_{z\bar z}` in the `(F_0, F_2, F_1)` basis and null-mean-curvature norm formula.
- `Papers.arxiv_2202_09800.liu_integrability_and_holomorphicity`: Liu's Lemma,
  including both `IsConformalPatchAt` + `IsMarginallyTrappedOn` formulations.
- `Papers.arxiv_2202_09800.secondKind_pde_of_liu_branch`,
  `Papers.arxiv_2202_09800.isWeierstrassSecondKind_of_liu_branch`,
  `Papers.arxiv_2202_09800.liuReduction_nonvacuity`: algebraic reduction of the
  `f_{2,\bar z} = 0` branch to `M_{z\bar z} = (\mathrm{Re}\, h) N_{z\bar z}`, the nondegeneracy
  equivalence `M_z - (\mathrm{Re}\, h) N_z ≠ 0 ↔ f_1 ≠ conj f_2`, `IsWeierstrassSecondKind`,
  and an explicit conformal spacelike marginally trapped patch witness.

## Source correspondence

- `main.tex` (`arXiv:2202.09800v1`, Section 3):
  , , , , ,
  , , , , ,
  , , , , ,
  , , , ,
  .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09800

open scoped ComplexConjugate Topology
open Complex PseudoEuclidean Set

/-! ### 1. Liu Frame Vectors and Minkowski Bilinear Identities -/

section LiuFrame

/-- Liu's primary null frame vector `F_0(f_1, f_2) = weierstrassVec f_1 f_2 1` in `ℂ^4`. -/
def liuF0 (f₁ f₂ : ℂ) : Fin 4 → ℂ := weierstrassVec f₁ f₂ 1

/-- Liu's first conjugate null frame vector `F_1(f_1) = ![1, i, -f_1, f_1]` in `ℂ^4`. -/
def liuF1 (f₁ : ℂ) : Fin 4 → ℂ := ![1, I, -f₁, f₁]

/-- Liu's second conjugate null frame vector `F_2(f_2) = ![1, -i, -f_2, f_2]` in `ℂ^4`. -/
def liuF2 (f₂ : ℂ) : Fin 4 → ℂ := ![1, -I, -f₂, f₂]

lemma liuF0_def (f₁ f₂ : ℂ) : liuF0 f₁ f₂ = weierstrassVec f₁ f₂ 1 := by rfl
lemma liuF1_def (f₁ : ℂ) : liuF1 f₁ = ![1, I, -f₁, f₁] := by rfl
lemma liuF2_def (f₂ : ℂ) : liuF2 f₂ = ![1, -I, -f₂, f₂] := by rfl

@[simp, grind =] lemma liuF0_apply (f₁ f₂ : ℂ) (i : Fin 4) :
    liuF0 f₁ f₂ i = weierstrassVec f₁ f₂ 1 i := by rfl
@[simp, grind =] lemma liuF1_apply (f₁ : ℂ) (i : Fin 4) :
    liuF1 f₁ i = (![1, I, -f₁, f₁] : Fin 4 → ℂ) i := by rfl
@[simp, grind =] lemma liuF2_apply (f₂ : ℂ) (i : Fin 4) :
    liuF2 f₂ i = (![1, -I, -f₂, f₂] : Fin 4 → ℂ) i := by rfl

lemma liuF0_zero (f₁ f₂ : ℂ) : liuF0 f₁ f₂ 0 = f₁ + f₂ := by
  simp [liuF0_apply]
lemma liuF0_one (f₁ f₂ : ℂ) : liuF0 f₁ f₂ 1 = -I * (f₁ - f₂) := by
  simp [liuF0_apply]
lemma liuF0_two (f₁ f₂ : ℂ) : liuF0 f₁ f₂ 2 = 1 - f₁ * f₂ := by
  simp [liuF0_apply]
lemma liuF0_three (f₁ f₂ : ℂ) : liuF0 f₁ f₂ 3 = 1 + f₁ * f₂ := by
  simp [liuF0_apply]

/-- Minkowski bilinear pairing `⟨F_1(f_1), F_2(f_2)⟩ = 2`. -/
theorem complexMinkowski31Bilinear_liuF1_liuF2 (f₁ f₂ : ℂ) :
    complexMinkowski31Bilinear (liuF1 f₁) (liuF2 f₂) = 2 := by
  simp only [complexMinkowski31Bilinear_apply, liuF1_apply, liuF2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  linear_combination -I_sq

/-- Symmetric Minkowski bilinear pairing `⟨F_2(f_2), F_1(f_1)⟩ = 2`. -/
theorem complexMinkowski31Bilinear_liuF2_liuF1 (f₁ f₂ : ℂ) :
    complexMinkowski31Bilinear (liuF2 f₂) (liuF1 f₁) = 2 := by
  rw [complexMinkowski31Bilinear_comm, complexMinkowski31Bilinear_liuF1_liuF2]

/-- Nullity `⟨F_0(f_1, f_2), F_0(f_1, f_2)⟩ = 0`. -/
theorem complexMinkowski31Bilinear_liuF0_liuF0 (f₁ f₂ : ℂ) :
    complexMinkowski31Bilinear (liuF0 f₁ f₂) (liuF0 f₁ f₂) = 0 := by
  rw [← complexMinkowski31Quad_def, liuF0_def, complexMinkowski31Quad_weierstrassVec]

/-- Orthogonality `⟨F_0(f_1, f_2), F_1(f_1)⟩ = 0`. -/
theorem complexMinkowski31Bilinear_liuF0_liuF1 (f₁ f₂ : ℂ) :
    complexMinkowski31Bilinear (liuF0 f₁ f₂) (liuF1 f₁) = 0 := by
  simp only [complexMinkowski31Bilinear_apply, liuF0_zero, liuF0_one, liuF0_two, liuF0_three,
    liuF1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination -(f₁ - f₂) * I_sq

/-- Symmetric orthogonality `⟨F_1(f_1), F_0(f_1, f_2)⟩ = 0`. -/
theorem complexMinkowski31Bilinear_liuF1_liuF0 (f₁ f₂ : ℂ) :
    complexMinkowski31Bilinear (liuF1 f₁) (liuF0 f₁ f₂) = 0 := by
  rw [complexMinkowski31Bilinear_comm, complexMinkowski31Bilinear_liuF0_liuF1]

/-- Orthogonality `⟨F_0(f_1, f_2), F_2(f_2)⟩ = 0`. -/
theorem complexMinkowski31Bilinear_liuF0_liuF2 (f₁ f₂ : ℂ) :
    complexMinkowski31Bilinear (liuF0 f₁ f₂) (liuF2 f₂) = 0 := by
  simp only [complexMinkowski31Bilinear_apply, liuF0_zero, liuF0_one, liuF0_two, liuF0_three,
    liuF2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (f₁ - f₂) * I_sq

/-- Symmetric orthogonality `⟨F_2(f_2), F_0(f_1, f_2)⟩ = 0`. -/
theorem complexMinkowski31Bilinear_liuF2_liuF0 (f₁ f₂ : ℂ) :
    complexMinkowski31Bilinear (liuF2 f₂) (liuF0 f₁ f₂) = 0 := by
  rw [complexMinkowski31Bilinear_comm, complexMinkowski31Bilinear_liuF0_liuF2]

/-- Nullity `⟨F_1(f_1), F_1(f_1)⟩ = 0`. -/
theorem complexMinkowski31Bilinear_liuF1_liuF1 (f₁ : ℂ) :
    complexMinkowski31Bilinear (liuF1 f₁) (liuF1 f₁) = 0 := by
  simp only [complexMinkowski31Bilinear_apply, liuF1_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  linear_combination I_sq

/-- Nullity `⟨F_2(f_2), F_2(f_2)⟩ = 0`. -/
theorem complexMinkowski31Bilinear_liuF2_liuF2 (f₂ : ℂ) :
    complexMinkowski31Bilinear (liuF2 f₂) (liuF2 f₂) = 0 := by
  simp only [complexMinkowski31Bilinear_apply, liuF2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  linear_combination I_sq

/-- Minkowski quadratic form of a linear combination `a • F_0 + b • F_2 + c • F_1`. -/
theorem complexMinkowski31Quad_liu_comb (a b c f₁ f₂ : ℂ) :
    complexMinkowski31Quad (a • liuF0 f₁ f₂ + b • liuF2 f₂ + c • liuF1 f₁) = 4 * b * c := by
  have hlin : ∀ u v : Fin 4 → ℂ,
      complexMinkowski31Quad (u + v) =
        complexMinkowski31Quad u + 2 * complexMinkowski31Bilinear u v +
          complexMinkowski31Quad v := fun u v ↦ by
    simp only [complexMinkowski31Quad_apply, complexMinkowski31Bilinear_apply, Pi.add_apply]
    ring
  have hsmul_quad : ∀ (k : ℂ) (u : Fin 4 → ℂ),
      complexMinkowski31Quad (k • u) = k ^ 2 * complexMinkowski31Quad u := fun k u ↦ by
    simp only [complexMinkowski31Quad_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hbil_add_left : ∀ u₁ u₂ v : Fin 4 → ℂ,
      complexMinkowski31Bilinear (u₁ + u₂) v =
        complexMinkowski31Bilinear u₁ v + complexMinkowski31Bilinear u₂ v := fun u₁ u₂ v ↦ by
    simp only [complexMinkowski31Bilinear_apply, Pi.add_apply]
    ring
  have hbil_smul_left : ∀ (k : ℂ) (u v : Fin 4 → ℂ),
      complexMinkowski31Bilinear (k • u) v = k * complexMinkowski31Bilinear u v := fun k u v ↦ by
    simp only [complexMinkowski31Bilinear_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hbil_smul_right : ∀ (k : ℂ) (u v : Fin 4 → ℂ),
      complexMinkowski31Bilinear u (k • v) = k * complexMinkowski31Bilinear u v := fun k u v ↦ by
    simp only [complexMinkowski31Bilinear_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin, hlin, hbil_add_left]
  simp only [hsmul_quad, hbil_smul_left, hbil_smul_right, complexMinkowski31Quad_def]
  simp only [complexMinkowski31Bilinear_liuF0_liuF0, complexMinkowski31Bilinear_liuF0_liuF2,
    complexMinkowski31Bilinear_liuF0_liuF1, complexMinkowski31Bilinear_liuF2_liuF2,
    complexMinkowski31Bilinear_liuF2_liuF1, complexMinkowski31Bilinear_liuF1_liuF1]
  ring

end LiuFrame

/-! ### 2. Reconstruction, Automatic Regularity, and `X_{z\bar z}` Decomposition -/

section LiuCalculus

/-- Coordinate-level bridge between `TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i`
and `Complex.realWirtingerZ (fun w ↦ X w i) z`. -/
theorem wirtingerDeriv_ofReal_apply_eq_realWirtingerZ {X : ℂ → Fin 4 → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (i : Fin 4) :
    TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i =
      realWirtingerZ (fun w ↦ X w i) z := by
  have hpi : DifferentiableAt ℝ (fun w j ↦ (X w j : ℂ)) z :=
    differentiableAt_pi.mpr fun j ↦ (differentiableAt_pi.mp hX j).ofReal_comp
  rw [← wirtingerZ_def, wirtingerZ_pi_apply hpi i, wirtingerZ_ofReal]

/-- Pointwise algebraic reconstruction of `Ψ`, `Ψ * f_1 * f_2`, `Ψ * f_1`, and `Ψ * f_2`
from `Θ = Ψ • liuF0 f_1 f_2` (Equations ). -/
theorem reconstruct_eq_of_eq_smul_liuF0 {Θ : Fin 4 → ℂ} {Ψ f₁ f₂ : ℂ}
    (hΘ : Θ = Ψ • liuF0 f₁ f₂) :
    reconstructDh Θ = Ψ ∧
      reconstructPhiPsiDh Θ = Ψ * f₁ * f₂ ∧
      reconstructPhiDh Θ = Ψ * f₁ ∧
      reconstructPsiDh Θ = Ψ * f₂ := by
  have hvec : Θ = weierstrassVec f₁ f₂ Ψ := by
    rw [hΘ, liuF0_def]
    ext i; fin_cases i <;> simp <;> ring
  rw [hvec, weierstrassVec_eq_weierstrassVecOfForms]
  refine ⟨reconstructDh_weierstrassVecOfForms _ _ _ _,
    ?_,
    ?_,
    ?_⟩
  · rw [reconstructPhiPsiDh_weierstrassVecOfForms]; ring
  · rw [reconstructPhiDh_weierstrassVecOfForms]; ring
  · rw [reconstructPsiDh_weierstrassVecOfForms]; ring

/-- Component formulas for `Ψ`, `Ψ * f_1 * f_2`, `Ψ * f_1`, and `Ψ * f_2` directly in terms of
`realWirtingerZ (fun w ↦ X w i) z`. -/
theorem liu_component_identities {X : ℂ → Fin 4 → ℝ} {z Ψ f₁ f₂ : ℂ}
    (hX : DifferentiableAt ℝ X z)
    (hΘ : TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ • liuF0 f₁ f₂) :
    Ψ = (realWirtingerZ (fun w ↦ X w 2) z + realWirtingerZ (fun w ↦ X w 3) z) / 2 ∧
      Ψ * f₁ * f₂ =
        (-realWirtingerZ (fun w ↦ X w 2) z + realWirtingerZ (fun w ↦ X w 3) z) / 2 ∧
      Ψ * f₁ =
        (realWirtingerZ (fun w ↦ X w 0) z + I * realWirtingerZ (fun w ↦ X w 1) z) / 2 ∧
      Ψ * f₂ =
        (realWirtingerZ (fun w ↦ X w 0) z - I * realWirtingerZ (fun w ↦ X w 1) z) / 2 := by
  have hrec := reconstruct_eq_of_eq_smul_liuF0 hΘ
  have h0 := wirtingerDeriv_ofReal_apply_eq_realWirtingerZ hX 0
  have h1 := wirtingerDeriv_ofReal_apply_eq_realWirtingerZ hX 1
  have h2 := wirtingerDeriv_ofReal_apply_eq_realWirtingerZ hX 2
  have h3 := wirtingerDeriv_ofReal_apply_eq_realWirtingerZ hX 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hrec.1, reconstructDh_def, h2, h3]
  · rw [← hrec.2.1, reconstructPhiPsiDh_def, h2, h3]; ring
  · rw [← hrec.2.2.1, reconstructPhiDh_def, h0, h1]
  · rw [← hrec.2.2.2, reconstructPsiDh_def, h0, h1]

/-- Automatic `C^1` regularity of `Ψ`, `f_1`, and `f_2` on an open set `Ω ⊆ ℂ` whenever `X` is
`C^2` on `Ω`, `X_z = Ψ • liuF0 f_1 f_2` on `Ω`, and `Ψ` vanishes nowhere on `Ω`. -/
theorem contDiffOn_Psi_f1_f2 {Ω : Set ℂ} (hΩ : IsOpen Ω) {X : ℂ → Fin 4 → ℝ}
    (hX : ContDiffOn ℝ 2 X Ω) {Ψ f₁ f₂ : ℂ → ℂ} (hΨ0 : ∀ z ∈ Ω, Ψ z ≠ 0)
    (hΘ : ∀ z ∈ Ω,
      TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ z • liuF0 (f₁ z) (f₂ z)) :
    ContDiffOn ℝ 1 Ψ Ω ∧ ContDiffOn ℝ 1 f₁ Ω ∧ ContDiffOn ℝ 1 f₂ Ω := by
  have hcoord : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun w ↦ realWirtingerZ (fun y ↦ X y i) w) Ω :=
    fun i ↦ contDiffOn_realWirtingerZ hΩ ((contDiffOn_pi.mp hX) i)
  have hΨeq : EqOn Ψ
      (fun w ↦ (realWirtingerZ (fun y ↦ X y 2) w + realWirtingerZ (fun y ↦ X y 3) w) / 2) Ω :=
    fun z hz ↦ (liu_component_identities
      ((hX.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz))
      (hΘ z hz)).1
  have hΨ : ContDiffOn ℝ 1 Ψ Ω :=
    (((hcoord 2).add (hcoord 3)).div_const 2).congr hΨeq
  have hΨf₁_sm : ContDiffOn ℝ 1 (fun w ↦ Ψ w * f₁ w) Ω := by
    have heq : EqOn (fun w ↦ Ψ w * f₁ w)
        (fun w ↦
          (realWirtingerZ (fun y ↦ X y 0) w + I * realWirtingerZ (fun y ↦ X y 1) w) / 2) Ω :=
      fun z hz ↦ (liu_component_identities
        ((hX.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz))
        (hΘ z hz)).2.2.1
    exact (((hcoord 0).add (contDiffOn_const.mul (hcoord 1))).div_const 2).congr heq
  have hΨf₂_sm : ContDiffOn ℝ 1 (fun w ↦ Ψ w * f₂ w) Ω := by
    have heq : EqOn (fun w ↦ Ψ w * f₂ w)
        (fun w ↦
          (realWirtingerZ (fun y ↦ X y 0) w - I * realWirtingerZ (fun y ↦ X y 1) w) / 2) Ω :=
      fun z hz ↦ (liu_component_identities
        ((hX.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz))
        (hΘ z hz)).2.2.2
    exact (((hcoord 0).sub (contDiffOn_const.mul (hcoord 1))).div_const 2).congr heq
  have hf₁ : ContDiffOn ℝ 1 f₁ Ω :=
    (hΨf₁_sm.mul (hΨ.inv hΨ0)).congr fun z hz ↦ by
      change f₁ z = (Ψ z * f₁ z) * (Ψ z)⁻¹
      field_simp [hΨ0 z hz]
  have hf₂ : ContDiffOn ℝ 1 f₂ Ω :=
    (hΨf₂_sm.mul (hΨ.inv hΨ0)).congr fun z hz ↦ by
      change f₂ z = (Ψ z * f₂ z) * (Ψ z)⁻¹
      field_simp [hΨ0 z hz]
  exact ⟨hΨ, hf₁, hf₂⟩

private lemma differentiableAt_liuF0 {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z) :
    DifferentiableAt ℝ (fun w ↦ liuF0 (f₁ w) (f₂ w)) z := by
  have heq : (fun w ↦ liuF0 (f₁ w) (f₂ w)) = fun w ↦
      ![f₁ w + f₂ w, -I * (f₁ w - f₂ w), 1 - f₁ w * f₂ w, 1 + f₁ w * f₂ w] := by
    ext w i; fin_cases i <;> simp [liuF0_apply]
  rw [heq]
  refine differentiableAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact hf₁.add hf₂
  · exact (hf₁.sub hf₂).const_mul (-I)
  · exact (differentiableAt_const 1).sub (hf₁.mul hf₂)
  · exact (differentiableAt_const 1).add (hf₁.mul hf₂)

private lemma wirtingerBarZ_liuF0 {Ω : Set ℂ} (hΩ : IsOpen Ω) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℝ f₁ Ω) (hf₂ : DifferentiableOn ℝ f₂ Ω) {z : ℂ} (hz : z ∈ Ω) :
    wirtingerBarZ (fun w ↦ liuF0 (f₁ w) (f₂ w)) z =
      wirtingerBarZ f₁ z • liuF2 (f₂ z) + wirtingerBarZ f₂ z • liuF1 (f₁ z) := by
  have hd₁ : DifferentiableAt ℝ f₁ z := hf₁.differentiableAt (hΩ.mem_nhds hz)
  have hd₂ : DifferentiableAt ℝ f₂ z := hf₂.differentiableAt (hΩ.mem_nhds hz)
  have hF0d : DifferentiableAt ℝ (fun w ↦ liuF0 (f₁ w) (f₂ w)) z :=
    differentiableAt_liuF0 hd₁ hd₂
  ext i
  rw [wirtingerBarZ_pi_apply hF0d i]
  fin_cases i
  · have hfn : (fun w ↦ liuF0 (f₁ w) (f₂ w) ((fun j ↦ j) ⟨0, by decide⟩)) =
        fun w ↦ f₁ w + f₂ w := funext fun w ↦ liuF0_zero (f₁ w) (f₂ w)
    rw [hfn, wirtingerBarZ_add hd₁ hd₂]
    simp [liuF2_apply, liuF1_apply]
  · have hfn : (fun w ↦ liuF0 (f₁ w) (f₂ w) ((fun j ↦ j) ⟨1, by decide⟩)) =
        fun w ↦ (-I) * f₁ w - (-I) * f₂ w :=
      funext fun w ↦ by
        rw [show ((fun j ↦ j) ⟨1, by decide⟩ : Fin 4) = 1 from rfl, liuF0_one]; ring
    rw [hfn, wirtingerBarZ_sub (hd₁.const_mul (-I)) (hd₂.const_mul (-I)),
      wirtingerBarZ_const_mul, wirtingerBarZ_const_mul]
    change -I * wirtingerBarZ f₁ z - -I * wirtingerBarZ f₂ z =
      wirtingerBarZ f₁ z * liuF2 (f₂ z) 1 + wirtingerBarZ f₂ z * liuF1 (f₁ z) 1
    simp only [liuF2_apply, liuF1_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · have hfn : (fun w ↦ liuF0 (f₁ w) (f₂ w) ((fun j ↦ j) ⟨2, by decide⟩)) =
        fun w ↦ 1 - f₁ w * f₂ w :=
      funext fun w ↦ liuF0_two (f₁ w) (f₂ w)
    have hmul : DifferentiableAt ℝ (fun w ↦ f₁ w * f₂ w) z := hd₁.mul hd₂
    rw [hfn, wirtingerBarZ_sub (differentiableAt_const 1) hmul, wirtingerBarZ_const,
      wirtingerBarZ_mul hd₁ hd₂]
    change 0 - (wirtingerBarZ f₁ z * f₂ z + f₁ z * wirtingerBarZ f₂ z) =
      wirtingerBarZ f₁ z * liuF2 (f₂ z) 2 + wirtingerBarZ f₂ z * liuF1 (f₁ z) 2
    simp only [liuF2_apply, liuF1_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · have hfn : (fun w ↦ liuF0 (f₁ w) (f₂ w) ((fun j ↦ j) ⟨3, by decide⟩)) =
        fun w ↦ 1 + f₁ w * f₂ w :=
      funext fun w ↦ liuF0_three (f₁ w) (f₂ w)
    have hmul : DifferentiableAt ℝ (fun w ↦ f₁ w * f₂ w) z := hd₁.mul hd₂
    rw [hfn, wirtingerBarZ_add (differentiableAt_const 1) hmul, wirtingerBarZ_const,
      wirtingerBarZ_mul hd₁ hd₂]
    change 0 + (wirtingerBarZ f₁ z * f₂ z + f₁ z * wirtingerBarZ f₂ z) =
      wirtingerBarZ f₁ z * liuF2 (f₂ z) 3 + wirtingerBarZ f₂ z * liuF1 (f₁ z) 3
    simp only [liuF2_apply, liuF1_apply, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    ring

/-- Decomposition of `X_{z\bar z}(z)` in the Liu basis `(F_0, F_2, F_1)`
(Equation ) and comparison with the complexified Minkowski norm squared
(Equation ). -/
theorem wirtingerBarZ_wirtingerZ_ofReal_eq_liu_decomp {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {X : ℂ → Fin 4 → ℝ} (hX : ContDiffOn ℝ 2 X Ω) {Ψ f₁ f₂ : ℂ → ℂ}
    (hΨ0 : ∀ z ∈ Ω, Ψ z ≠ 0)
    (hΘ : ∀ z ∈ Ω,
      TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ z • liuF0 (f₁ z) (f₂ z))
    {z : ℂ} (hz : z ∈ Ω) :
    wirtingerBarZ (fun w ↦ wirtingerZ (fun y j ↦ (X y j : ℂ)) w) z =
      wirtingerBarZ Ψ z • liuF0 (f₁ z) (f₂ z) +
        (Ψ z * wirtingerBarZ f₁ z) • liuF2 (f₂ z) +
        (Ψ z * wirtingerBarZ f₂ z) • liuF1 (f₁ z) := by
  obtain ⟨hΨ_c1, hf₁_c1, hf₂_c1⟩ := contDiffOn_Psi_f1_f2 hΩ hX hΨ0 hΘ
  have hΨd : DifferentiableAt ℝ Ψ z :=
    (hΨ_c1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  have hf₁d : DifferentiableOn ℝ f₁ Ω := hf₁_c1.differentiableOn one_ne_zero
  have hf₂d : DifferentiableOn ℝ f₂ Ω := hf₂_c1.differentiableOn one_ne_zero
  have hF0d : DifferentiableAt ℝ (fun w ↦ liuF0 (f₁ w) (f₂ w)) z :=
    differentiableAt_liuF0 (hf₁d.differentiableAt (hΩ.mem_nhds hz))
      (hf₂d.differentiableAt (hΩ.mem_nhds hz))
  have hev : (fun w ↦ wirtingerZ (fun y j ↦ (X y j : ℂ)) w) =ᶠ[𝓝 z]
      fun w ↦ Ψ w • liuF0 (f₁ w) (f₂ w) :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun w hw ↦ by
      rw [wirtingerZ_def]; exact hΘ w hw
  rw [wirtingerBarZ_congr_of_eventuallyEq hev, wirtingerBarZ_smul hΨd hF0d,
    wirtingerBarZ_liuF0 hΩ hf₁d hf₂d hz]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Coordinatewise identification of `4 * wirtingerBarZ (wirtingerZ (X · : ℂ^4)) z` with the
real Laplacian `X_{uu} + X_{vv}` for `C^2` `X : ℂ → Fin 4 → ℝ`. -/
theorem four_mul_wirtingerBarZ_wirtingerZ_ofReal {X : ℂ → Fin 4 → ℝ} {z : ℂ}
    (hX : ContDiffAt ℝ 2 X z) (i : Fin 4) :
    4 * wirtingerBarZ (fun w ↦ wirtingerZ (fun y j ↦ (X y j : ℂ)) w) z i =
      ((fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 i +
        fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I i : ℝ) : ℂ) := by
  have hX' : DifferentiableAt ℝ (fun w ↦ wirtingerZ (fun y j ↦ (X y j : ℂ)) w) z := by
    have hXC : ContDiffAt ℝ 2 (fun y j ↦ (X y j : ℂ)) z :=
      contDiffAt_pi.mpr fun j ↦
        ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_pi.mp hX) j)
    exact (contDiffAt_wirtingerZ hXC (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero
  have hXpi : ContDiffAt ℝ 2 (fun y ↦ X y i) z := (contDiffAt_pi.mp hX) i
  have hev1 : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 X w :=
    (hX.of_le one_le_two).eventually (by norm_num)
  have hev : (fun w ↦ wirtingerZ (fun y j ↦ (X y j : ℂ)) w i) =ᶠ[𝓝 z]
      fun w ↦ realWirtingerZ (fun y ↦ X y i) w := by
    filter_upwards [hev1] with w hw
    rw [wirtingerZ_def]
    exact wirtingerDeriv_ofReal_apply_eq_realWirtingerZ (hw.differentiableAt one_ne_zero) i
  rw [wirtingerBarZ_pi_apply hX' i, wirtingerBarZ_congr_of_eventuallyEq hev,
    wirtingerBarZ_realWirtingerZ, four_mul_realWirtingerZZBar hXpi]
  have hf1 : fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ X y i) w 1) z 1 =
      fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 i := by
    have hev1' : (fun w ↦ fderiv ℝ (fun y ↦ X y i) w 1) =ᶠ[𝓝 z]
        fun w ↦ fderiv ℝ X w 1 i := by
      filter_upwards [hev1] with w hw
      rw [fderiv_apply (hw.differentiableAt one_ne_zero) i]; rfl
    have hdiff1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ X w 1) z :=
      ((hX.hasFDerivAt_fderiv_apply le_rfl (1 : ℂ))).differentiableAt
    rw [hev1'.fderiv_eq, fderiv_apply hdiff1 i]; rfl
  have hfI : fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ X y i) w I) z I =
      fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I i := by
    have hevI' : (fun w ↦ fderiv ℝ (fun y ↦ X y i) w I) =ᶠ[𝓝 z]
        fun w ↦ fderiv ℝ X w I i := by
      filter_upwards [hev1] with w hw
      rw [fderiv_apply (hw.differentiableAt one_ne_zero) i]; rfl
    have hdiffI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ X w I) z :=
      ((hX.hasFDerivAt_fderiv_apply le_rfl (I : ℂ))).differentiableAt
    rw [hevI'.fderiv_eq, fderiv_apply hdiffI i]; rfl
  rw [hf1, hfI]

/-- Equivalence between `minkowski31Quad (X_{uu} + X_{vv}) = 0` and
`complexMinkowski31Quad (X_{z\bar z}) = 0` at a `C^2` point `z`. -/
theorem minkowski31Quad_laplacian_eq_zero_iff_complexMinkowski31Quad {X : ℂ → Fin 4 → ℝ}
    {z : ℂ} (hX : ContDiffAt ℝ 2 X z) :
    minkowski31Quad
        (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I) = 0 ↔
      complexMinkowski31Quad (wirtingerBarZ (fun w ↦ wirtingerZ (fun y j ↦ (X y j : ℂ)) w) z) =
        0 := by
  let L : Fin 4 → ℝ :=
    fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I
  let W : Fin 4 → ℂ := wirtingerBarZ (fun w ↦ wirtingerZ (fun y j ↦ (X y j : ℂ)) w) z
  have h4 : ∀ i : Fin 4, 4 * W i = (L i : ℂ) := fun i ↦ by
    simpa [L, W] using four_mul_wirtingerBarZ_wirtingerZ_ofReal hX i
  have hquad : complexMinkowski31Quad (fun i ↦ (L i : ℂ)) = ((minkowski31Quad L : ℝ) : ℂ) := by
    simp only [complexMinkowski31Quad_apply, minkowski31Quad_apply]
    push_cast; ring
  have h16 : (16 : ℂ) * complexMinkowski31Quad W = ((minkowski31Quad L : ℝ) : ℂ) := by
    rw [← hquad]
    have h4sq : complexMinkowski31Quad (fun i ↦ 4 * W i) = 16 * complexMinkowski31Quad W := by
      simp only [complexMinkowski31Quad_apply]; ring
    rw [← h4sq]
    congr 1; ext i; exact h4 i
  change minkowski31Quad L = 0 ↔ complexMinkowski31Quad W = 0
  rw [← ofReal_eq_zero (z := minkowski31Quad L), ← h16, mul_eq_zero]
  simp

/-- Squared-norm identity `⟨X_{z\bar z}, X_{z\bar z}⟩ = 4 Ψ^2 (f_1)_{\bar z} (f_2)_{\bar z}`
(Equation ). -/
theorem complexMinkowski31Quad_wirtingerBarZ_wirtingerZ_ofReal {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {X : ℂ → Fin 4 → ℝ} (hX : ContDiffOn ℝ 2 X Ω) {Ψ f₁ f₂ : ℂ → ℂ}
    (hΨ0 : ∀ z ∈ Ω, Ψ z ≠ 0)
    (hΘ : ∀ z ∈ Ω,
      TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ z • liuF0 (f₁ z) (f₂ z))
    {z : ℂ} (hz : z ∈ Ω) :
    complexMinkowski31Quad (wirtingerBarZ (fun w ↦ wirtingerZ (fun y j ↦ (X y j : ℂ)) w) z) =
      4 * Ψ z ^ 2 * wirtingerBarZ f₁ z * wirtingerBarZ f₂ z := by
  rw [wirtingerBarZ_wirtingerZ_ofReal_eq_liu_decomp hΩ hX hΨ0 hΘ hz,
    complexMinkowski31Quad_liu_comb]
  ring

/-- Conformal patch and metric factor identity `E(z) = 4 |Ψ(z)|^2 |f_1(z) - conj (f_2(z))|^2`
for any differentiable `X` satisfying `∂_z X = Ψ • liuF0 f_1 f_2`. -/
theorem isConformalPatchAt_of_wirtingerDeriv_eq_smul_liuF0 {X : ℂ → Fin 4 → ℝ}
    {z Ψ f₁ f₂ : ℂ} (hX : DifferentiableAt ℝ X z)
    (hΘ : TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ • liuF0 f₁ f₂) :
    IsConformalPatchAt minkowski31Sign X z ∧
      surfaceMetricE minkowski31Sign X z = 4 * weierstrassMetricFactor f₁ f₂ Ψ := by
  have hweier : TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = weierstrassVec f₁ f₂ Ψ := by
    rw [hΘ, liuF0_def]
    ext i; fin_cases i <;> simp <;> ring
  exact isConformalPatchAt_of_wirtingerDeriv_eq_weierstrassVec hX hweier

/-- Null-Laplacian equivalence
`minkowski31Quad (X_{uu} + X_{vv}) = 0 ↔ 4 Ψ^2 (f_1)_{\bar z} (f_2)_{\bar z} = 0`
in Liu's representation on an open set `Ω ⊆ ℂ`. -/
theorem minkowski31Quad_laplacian_eq_zero_iff_liu {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {X : ℂ → Fin 4 → ℝ} (hX : ContDiffOn ℝ 2 X Ω) {Ψ f₁ f₂ : ℂ → ℂ}
    (hΨ0 : ∀ z ∈ Ω, Ψ z ≠ 0)
    (hΘ : ∀ z ∈ Ω,
      TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ z • liuF0 (f₁ z) (f₂ z))
    {z : ℂ} (hz : z ∈ Ω) :
    minkowski31Quad
        (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I) = 0 ↔
      4 * Ψ z ^ 2 * wirtingerBarZ f₁ z * wirtingerBarZ f₂ z = 0 := by
  rw [minkowski31Quad_laplacian_eq_zero_iff_complexMinkowski31Quad
      (hX.contDiffAt (hΩ.mem_nhds hz)),
    complexMinkowski31Quad_wirtingerBarZ_wirtingerZ_ofReal hΩ hX hΨ0 hΘ hz]

end LiuCalculus

/-! ### 3. Liu's Lemma and Algebraic Reduction to Second-Kind Data -/

section LiuReduction

/-- **Liu's integrability conditions (1)–(3) and holomorphicity condition (4).**
Given an open set `Ω ⊆ ℂ`, a `C^2` map `X : ℂ → Fin 4 → ℝ` on `Ω`, and functions `Ψ, f_1, f_2`
on `Ω` with `Ψ z ≠ 0` and `X_z(z) = Ψ(z) F_0(f_1(z), f_2(z))` on `Ω`:
1. `(Ψ)_{\bar z}` is real (`conj (Ψ_{\bar z}) = Ψ_{\bar z}`).
2. `(Ψ f_1 f_2)_{\bar z}` is real (`conj ((Ψ f_1 f_2)_{\bar z}) = (Ψ f_1 f_2)_{\bar z}`).
3. `(Ψ f_1)_{\bar z} = conj ((Ψ f_2)_{\bar z})`.
4. If `X` is marginally trapped on `Ω` (`IsMarginallyTrappedOn minkowski31Sign Ω X`), then at
every `z ∈ Ω`, `f_{1,\bar z}(z) = 0` or `f_{2,\bar z}(z) = 0`. -/
theorem liu_integrability_and_holomorphicity {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {X : ℂ → Fin 4 → ℝ} (hX : ContDiffOn ℝ 2 X Ω) {Ψ f₁ f₂ : ℂ → ℂ}
    (hΨ0 : ∀ z ∈ Ω, Ψ z ≠ 0)
    (hΘ : ∀ z ∈ Ω,
      TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ z • liuF0 (f₁ z) (f₂ z)) :
    (∀ z ∈ Ω, conj (wirtingerBarZ Ψ z) = wirtingerBarZ Ψ z) ∧
      (∀ z ∈ Ω,
        conj (wirtingerBarZ (fun w ↦ Ψ w * f₁ w * f₂ w) z) =
          wirtingerBarZ (fun w ↦ Ψ w * f₁ w * f₂ w) z) ∧
      (∀ z ∈ Ω,
        wirtingerBarZ (fun w ↦ Ψ w * f₁ w) z =
          conj (wirtingerBarZ (fun w ↦ Ψ w * f₂ w) z)) ∧
      (IsMarginallyTrappedOn minkowski31Sign Ω X →
        ∀ z ∈ Ω, wirtingerBarZ f₁ z = 0 ∨ wirtingerBarZ f₂ z = 0) := by
  have hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ X z := fun z hz ↦
    (hX.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz)
  have hXz2 : ∀ z ∈ Ω, ∀ i : Fin 4, ContDiffAt ℝ 2 (fun w ↦ X w i) z := fun z hz i ↦
    (contDiffAt_pi.mp (hX.contDiffAt (hΩ.mem_nhds hz))) i
  have hcond1 : ∀ z ∈ Ω, conj (wirtingerBarZ Ψ z) = wirtingerBarZ Ψ z := fun z hz ↦ by
    have hev : Ψ =ᶠ[𝓝 z]
        fun w ↦ (realWirtingerZ (fun y ↦ X y 2) w + realWirtingerZ (fun y ↦ X y 3) w) / 2 :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun w hw ↦
        (liu_component_identities (hdiff w hw) (hΘ w hw)).1
    have h2 : DifferentiableAt ℝ (realWirtingerZ (fun y ↦ X y 2)) z :=
      ((contDiffOn_realWirtingerZ hΩ ((contDiffOn_pi.mp hX) 2)).differentiableOn
        one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
    have h3 : DifferentiableAt ℝ (realWirtingerZ (fun y ↦ X y 3)) z :=
      ((contDiffOn_realWirtingerZ hΩ ((contDiffOn_pi.mp hX) 3)).differentiableOn
        one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
    rw [wirtingerBarZ_congr_of_eventuallyEq hev, wirtingerBarZ_div_const, wirtingerBarZ_add h2 h3,
      wirtingerBarZ_realWirtingerZ, wirtingerBarZ_realWirtingerZ,
      map_div₀, map_add, map_ofNat,
      conj_realWirtingerZZBar (hXz2 z hz 2), conj_realWirtingerZZBar (hXz2 z hz 3)]
  have hcond2 : ∀ z ∈ Ω,
      conj (wirtingerBarZ (fun w ↦ Ψ w * f₁ w * f₂ w) z) =
        wirtingerBarZ (fun w ↦ Ψ w * f₁ w * f₂ w) z := fun z hz ↦ by
    have hev : (fun w ↦ Ψ w * f₁ w * f₂ w) =ᶠ[𝓝 z]
        fun w ↦ (-realWirtingerZ (fun y ↦ X y 2) w + realWirtingerZ (fun y ↦ X y 3) w) / 2 :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun w hw ↦
        (liu_component_identities (hdiff w hw) (hΘ w hw)).2.1
    have h2 : DifferentiableAt ℝ (realWirtingerZ (fun y ↦ X y 2)) z :=
      ((contDiffOn_realWirtingerZ hΩ ((contDiffOn_pi.mp hX) 2)).differentiableOn
        one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
    have h3 : DifferentiableAt ℝ (realWirtingerZ (fun y ↦ X y 3)) z :=
      ((contDiffOn_realWirtingerZ hΩ ((contDiffOn_pi.mp hX) 3)).differentiableOn
        one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
    have hfn : (fun w ↦ (-realWirtingerZ (fun y ↦ X y 2) w +
        realWirtingerZ (fun y ↦ X y 3) w) / 2) =
        fun w ↦ (-1 * realWirtingerZ (fun y ↦ X y 2) w +
          realWirtingerZ (fun y ↦ X y 3) w) / 2 := by
      ext w; ring
    rw [wirtingerBarZ_congr_of_eventuallyEq hev, hfn, wirtingerBarZ_div_const,
      wirtingerBarZ_add (h2.const_mul (-1)) h3, wirtingerBarZ_const_mul,
      wirtingerBarZ_realWirtingerZ, wirtingerBarZ_realWirtingerZ,
      map_div₀, map_add, map_mul, map_neg, map_one, map_ofNat,
      conj_realWirtingerZZBar (hXz2 z hz 2), conj_realWirtingerZZBar (hXz2 z hz 3)]
  have hcond3 : ∀ z ∈ Ω,
      wirtingerBarZ (fun w ↦ Ψ w * f₁ w) z =
        conj (wirtingerBarZ (fun w ↦ Ψ w * f₂ w) z) := fun z hz ↦ by
    have hev1 : (fun w ↦ Ψ w * f₁ w) =ᶠ[𝓝 z]
        fun w ↦ (realWirtingerZ (fun y ↦ X y 0) w + I * realWirtingerZ (fun y ↦ X y 1) w) / 2 :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun w hw ↦
        (liu_component_identities (hdiff w hw) (hΘ w hw)).2.2.1
    have hev2 : (fun w ↦ Ψ w * f₂ w) =ᶠ[𝓝 z]
        fun w ↦ (realWirtingerZ (fun y ↦ X y 0) w - I * realWirtingerZ (fun y ↦ X y 1) w) / 2 :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun w hw ↦
        (liu_component_identities (hdiff w hw) (hΘ w hw)).2.2.2
    have h0 : DifferentiableAt ℝ (realWirtingerZ (fun y ↦ X y 0)) z :=
      ((contDiffOn_realWirtingerZ hΩ ((contDiffOn_pi.mp hX) 0)).differentiableOn
        one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
    have h1 : DifferentiableAt ℝ (realWirtingerZ (fun y ↦ X y 1)) z :=
      ((contDiffOn_realWirtingerZ hΩ ((contDiffOn_pi.mp hX) 1)).differentiableOn
        one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
    have hI1 : wirtingerBarZ (fun w ↦ I * realWirtingerZ (fun y ↦ X y 1) w) z =
        I * realWirtingerZZBar (fun y ↦ X y 1) z := by
      rw [wirtingerBarZ_const_mul, wirtingerBarZ_realWirtingerZ]
    rw [wirtingerBarZ_congr_of_eventuallyEq hev1, wirtingerBarZ_congr_of_eventuallyEq hev2,
      wirtingerBarZ_div_const, wirtingerBarZ_div_const,
      wirtingerBarZ_add h0 (h1.const_mul I), wirtingerBarZ_sub h0 (h1.const_mul I),
      hI1, wirtingerBarZ_realWirtingerZ,
      map_div₀, map_sub, map_mul, conj_I, map_ofNat,
      conj_realWirtingerZZBar (hXz2 z hz 0), conj_realWirtingerZZBar (hXz2 z hz 1)]
    ring
  refine ⟨hcond1, hcond2, hcond3, fun hmt z hz ↦ ?_⟩
  rw [isMarginallyTrappedOn_iff] at hmt
  have hconf_patch : ∀ w ∈ Ω, IsConformalPatchAt minkowski31Sign X w ∧
      0 < surfaceMetricE minkowski31Sign X w := fun w hw ↦ by
    have hmt_w : IsMarginallyTrappedAt minkowski31Sign X w := hmt.2 w hw
    rw [isMarginallyTrappedAt_iff, isSpacelikeImmersionAt_iff] at hmt_w
    have hweier : TauCeti.wirtingerDeriv (fun y j ↦ (X y j : ℂ)) w 1 =
        weierstrassVec (f₁ w) (f₂ w) (Ψ w) := by
      rw [hΘ w hw, liuF0_def]
      ext i; fin_cases i <;> simp <;> ring
    exact ⟨(isConformalPatchAt_of_wirtingerDeriv_eq_weierstrassVec (hdiff w hw) hweier).1,
      hmt_w.1.2.1⟩
  have hconf : IsConformalSpacelikeOn minkowski31Sign Ω X :=
    isConformalSpacelikeOn_iff.mpr ⟨hX, hconf_patch⟩
  have hmt' : IsMarginallyTrappedOn minkowski31Sign Ω X :=
    isMarginallyTrappedOn_iff.mpr hmt
  have hlap0 := (isMarginallyTrappedOn_iff_of_isConformalSpacelikeOn hΩ hconf).mp hmt' z hz
  have hq0 : complexMinkowski31Quad
      (wirtingerBarZ (fun w ↦ wirtingerZ (fun y j ↦ (X y j : ℂ)) w) z) = 0 :=
    (minkowski31Quad_laplacian_eq_zero_iff_complexMinkowski31Quad
      (hX.contDiffAt (hΩ.mem_nhds hz))).mp hlap0
  rw [complexMinkowski31Quad_wirtingerBarZ_wirtingerZ_ofReal hΩ hX hΨ0 hΘ hz] at hq0
  have h4Ψ : 4 * Ψ z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΨ0 z hz))
  rw [mul_assoc, mul_eq_zero] at hq0
  exact mul_eq_zero.mp (hq0.resolve_left h4Ψ)

/-- Direct algebraic reduction of the `f_{2,\bar z} = 0` branch of Liu's integrable system to
second-kind equations (Equations –):
defining `M := x_1`, `N := x_3 + x_4`, and `h := f_2`, we obtain `N_z = 2 Ψ ≠ 0`, `h` is
holomorphic on `Ω`, `2 Ψ f_2 = N_z h`, `2 Ψ f_1 = 2 M_z - N_z h`,
`M_z - (\mathrm{Re}\, h) N_z = Ψ (f_1 - conj f_2)`, and the PDE
`M_{z\bar z} = (\mathrm{Re}\, h) N_{z\bar z}` holds on `Ω`. -/
theorem secondKind_pde_of_liu_branch {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {X : ℂ → Fin 4 → ℝ} (hX : ContDiffOn ℝ 2 X Ω) {Ψ f₁ f₂ : ℂ → ℂ}
    (hΨ0 : ∀ z ∈ Ω, Ψ z ≠ 0)
    (hΘ : ∀ z ∈ Ω,
      TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ z • liuF0 (f₁ z) (f₂ z))
    (hf₂_bar : ∀ z ∈ Ω, wirtingerBarZ f₂ z = 0) :
    let M : ℂ → ℝ := fun z ↦ X z 0
    let N : ℂ → ℝ := fun z ↦ X z 2 + X z 3
    let h : ℂ → ℂ := f₂
    ContDiffOn ℝ 2 M Ω ∧
      ContDiffOn ℝ 2 N Ω ∧
      DifferentiableOn ℂ h Ω ∧
      (∀ z ∈ Ω, realWirtingerZ N z = 2 * Ψ z) ∧
      (∀ z ∈ Ω, realWirtingerZ N z ≠ 0) ∧
      (∀ z ∈ Ω, 2 * Ψ z * f₂ z = realWirtingerZ N z * h z) ∧
      (∀ z ∈ Ω, 2 * Ψ z * f₁ z = 2 * realWirtingerZ M z - realWirtingerZ N z * h z) ∧
      (∀ z ∈ Ω,
        realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z =
          Ψ z * (f₁ z - conj (f₂ z))) ∧
      (∀ z ∈ Ω, realWirtingerZZBar M z = ((h z).re : ℂ) * realWirtingerZZBar N z) := by
  intro M N h
  have hM_c2 : ContDiffOn ℝ 2 M Ω := (contDiffOn_pi.mp hX) 0
  have hN_c2 : ContDiffOn ℝ 2 N Ω := ((contDiffOn_pi.mp hX) 2).add ((contDiffOn_pi.mp hX) 3)
  obtain ⟨_, _, hf₂_c1⟩ := contDiffOn_Psi_f1_f2 hΩ hX hΨ0 hΘ
  have hh_holo : DifferentiableOn ℂ h Ω :=
    (differentiableOn_complex_iff_wirtingerBarZ_eq_zero hΩ
      (hf₂_c1.differentiableOn one_ne_zero)).mpr hf₂_bar
  have hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ X z := fun z hz ↦
    (hX.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz)
  have hNz : ∀ z ∈ Ω, realWirtingerZ N z = 2 * Ψ z := fun z hz ↦ by
    have h2 := (contDiffOn_pi.mp hX 2).differentiableOn (by norm_num) |>.differentiableAt
      (hΩ.mem_nhds hz)
    have h3 := (contDiffOn_pi.mp hX 3).differentiableOn (by norm_num) |>.differentiableAt
      (hΩ.mem_nhds hz)
    have hΨeq := (liu_component_identities (hdiff z hz) (hΘ z hz)).1
    change realWirtingerZ (fun w ↦ X w 2 + X w 3) z = 2 * Ψ z
    rw [realWirtingerZ_add h2 h3, hΨeq]; ring
  have hNz0 : ∀ z ∈ Ω, realWirtingerZ N z ≠ 0 := fun z hz ↦ by
    rw [hNz z hz]; exact mul_ne_zero two_ne_zero (hΨ0 z hz)
  have h2f₂ : ∀ z ∈ Ω, 2 * Ψ z * f₂ z = realWirtingerZ N z * h z := fun z hz ↦ by
    rw [hNz z hz]
  have h2f₁ : ∀ z ∈ Ω, 2 * Ψ z * f₁ z = 2 * realWirtingerZ M z - realWirtingerZ N z * h z :=
    fun z hz ↦ by
      have hcomp := liu_component_identities (hdiff z hz) (hΘ z hz)
      have hM_id : realWirtingerZ M z = Ψ z * f₁ z + Ψ z * f₂ z := by
        have h1 := hcomp.2.2.1
        have h2 := hcomp.2.2.2
        change Ψ z * f₁ z = (realWirtingerZ M z + I * realWirtingerZ (fun w ↦ X w 1) z) / 2
          at h1
        change Ψ z * f₂ z = (realWirtingerZ M z - I * realWirtingerZ (fun w ↦ X w 1) z) / 2
          at h2
        linear_combination -h1 - h2
      rw [hNz z hz]; dsimp only [h]; linear_combination -2 * hM_id
  have hnondeg : ∀ z ∈ Ω,
      realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z =
        Ψ z * (f₁ z - conj (f₂ z)) := fun z hz ↦ by
    have hre : 2 * ((h z).re : ℂ) = h z + conj (h z) := by
      simpa [two_mul] using (Complex.add_conj (h z)).symm
    have h2 := h2f₁ z hz
    rw [hNz z hz] at h2 ⊢
    dsimp only [h] at h2 hre ⊢
    linear_combination -h2 / 2 - (Ψ z) * hre
  have hpde : ∀ z ∈ Ω, realWirtingerZZBar M z = ((h z).re : ℂ) * realWirtingerZZBar N z :=
    fun z hz ↦ by
      have hcond3 := (liu_integrability_and_holomorphicity hΩ hX hΨ0 hΘ).2.2.1 z hz
      have hMz_diff : DifferentiableAt ℝ (realWirtingerZ M) z :=
        ((contDiffOn_realWirtingerZ hΩ hM_c2).differentiableOn one_ne_zero).differentiableAt
          (hΩ.mem_nhds hz)
      have hNz_diff : DifferentiableAt ℝ (realWirtingerZ N) z :=
        ((contDiffOn_realWirtingerZ hΩ hN_c2).differentiableOn one_ne_zero).differentiableAt
          (hΩ.mem_nhds hz)
      have hh_holo_z : DifferentiableAt ℂ h z := hh_holo.differentiableAt (hΩ.mem_nhds hz)
      have hev1 : (fun w ↦ Ψ w * f₁ w) =ᶠ[𝓝 z]
          fun w ↦ realWirtingerZ M w - (realWirtingerZ N w * h w) / 2 :=
        Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun w hw ↦ by
          have := h2f₁ w hw
          linear_combination this / 2
      have hev2 : (fun w ↦ Ψ w * f₂ w) =ᶠ[𝓝 z]
          fun w ↦ (realWirtingerZ N w * h w) / 2 :=
        Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun w hw ↦ by
          have := h2f₂ w hw
          linear_combination this / 2
      have hNh_bar : wirtingerBarZ (fun w ↦ realWirtingerZ N w * h w) z =
          h z * realWirtingerZZBar N z := by
        have hfun : (fun w ↦ realWirtingerZ N w * h w) = fun w ↦ h w * realWirtingerZ N w :=
          funext fun w ↦ mul_comm _ _
        rw [hfun]
        exact wirtingerBarZ_mul_realWirtingerZ_of_differentiableAt hh_holo_z hNz_diff
      have h1bar : wirtingerBarZ (fun w ↦ Ψ w * f₁ w) z =
          realWirtingerZZBar M z - (h z * realWirtingerZZBar N z) / 2 := by
        have hNh_diff : DifferentiableAt ℝ (fun w ↦ realWirtingerZ N w * h w / (2 : ℂ)) z :=
          (hNz_diff.mul (hh_holo_z.restrictScalars ℝ)).mul_const (2 : ℂ)⁻¹
        rw [wirtingerBarZ_congr_of_eventuallyEq hev1,
          wirtingerBarZ_sub hMz_diff hNh_diff,
          wirtingerBarZ_div_const, wirtingerBarZ_realWirtingerZ, hNh_bar]
      have h2bar : wirtingerBarZ (fun w ↦ Ψ w * f₂ w) z =
          (h z * realWirtingerZZBar N z) / 2 := by
        rw [wirtingerBarZ_congr_of_eventuallyEq hev2, wirtingerBarZ_div_const, hNh_bar]
      rw [h1bar, h2bar] at hcond3
      have hNz2 : ContDiffAt ℝ 2 N z := hN_c2.contDiffAt (hΩ.mem_nhds hz)
      have hre_h : 2 * ((h z).re : ℂ) = h z + conj (h z) := by
        simpa [two_mul] using (Complex.add_conj (h z)).symm
      have hconj_N : conj (realWirtingerZZBar N z) = realWirtingerZZBar N z :=
        conj_realWirtingerZZBar hNz2
      rw [map_div₀, map_mul, map_ofNat, hconj_N] at hcond3
      linear_combination hcond3 - (realWirtingerZZBar N z / 2) * hre_h
  exact ⟨hM_c2, hN_c2, hh_holo, hNz, hNz0, h2f₂, h2f₁, hnondeg, hpde⟩

/-- Algebraic equivalence between the second-kind nondegeneracy condition
`M_z - (\mathrm{Re}\, h) N_z ≠ 0` and the spacelike condition `f_1 ≠ conj f_2` on `Ω`. -/
theorem nondegenerate_secondKind_iff_f1_ne_conj_f2 {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {X : ℂ → Fin 4 → ℝ} (hX : ContDiffOn ℝ 2 X Ω) {Ψ f₁ f₂ : ℂ → ℂ}
    (hΨ0 : ∀ z ∈ Ω, Ψ z ≠ 0)
    (hΘ : ∀ z ∈ Ω,
      TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ z • liuF0 (f₁ z) (f₂ z))
    {z : ℂ} (hz : z ∈ Ω) :
    realWirtingerZ (fun w ↦ X w 0) z -
        ((f₂ z).re : ℂ) * realWirtingerZ (fun w ↦ X w 2 + X w 3) z ≠ 0 ↔
      f₁ z ≠ conj (f₂ z) := by
  have hdiff : DifferentiableAt ℝ X z :=
    (hX.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz)
  have h2 := (contDiffOn_pi.mp hX 2).differentiableOn (by norm_num) |>.differentiableAt
    (hΩ.mem_nhds hz)
  have h3 := (contDiffOn_pi.mp hX 3).differentiableOn (by norm_num) |>.differentiableAt
    (hΩ.mem_nhds hz)
  have hcomp := liu_component_identities hdiff (hΘ z hz)
  have hNz : realWirtingerZ (fun w ↦ X w 2 + X w 3) z = 2 * Ψ z := by
    rw [realWirtingerZ_add h2 h3, hcomp.1]; ring
  have hMz : realWirtingerZ (fun w ↦ X w 0) z = Ψ z * (f₁ z + f₂ z) := by
    have h1 := hcomp.2.2.1
    have h2' := hcomp.2.2.2
    linear_combination -h1 - h2'
  have hre : 2 * ((f₂ z).re : ℂ) = f₂ z + conj (f₂ z) := by
    simpa [two_mul] using (Complex.add_conj (f₂ z)).symm
  have hid : realWirtingerZ (fun w ↦ X w 0) z -
      ((f₂ z).re : ℂ) * realWirtingerZ (fun w ↦ X w 2 + X w 3) z =
      Ψ z * (f₁ z - conj (f₂ z)) := by
    rw [hNz, hMz]
    linear_combination -Ψ z * hre
  rw [hid, mul_ne_zero_iff, sub_ne_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hΨ0 z hz, h⟩⟩

/-- **Reduction from Liu's integrable system to `IsWeierstrassSecondKind`.**
On an open set `Ω ⊆ ℂ`, if `X` is a `C^2` spacelike immersion with `X_z = Ψ • liuF0 f_1 f_2`,
`Ψ ≠ 0`, `f_{2,\bar z} = 0`, and `f_2 ≠ 0` on `Ω`, then `(f_2, x_1, x_3 + x_4)` is Weierstrass
data of the second kind (`IsWeierstrassSecondKind Ω f_2 (fun z ↦ X z 0) (fun z ↦ X z 2 + X z 3)`).
(Note: nondegeneracy holds automatically from `0 < surfaceMetricE minkowski31Sign X z`, since
`surfaceMetricE = 4 * |Ψ|^2 * |f_1 - conj f_2|^2 > 0` forces `f_1 ≠ conj f_2`.) -/
theorem isWeierstrassSecondKind_of_liu_branch {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {X : ℂ → Fin 4 → ℝ} (hX : ContDiffOn ℝ 2 X Ω)
    (hE : ∀ z ∈ Ω, 0 < surfaceMetricE minkowski31Sign X z)
    {Ψ f₁ f₂ : ℂ → ℂ} (hΨ0 : ∀ z ∈ Ω, Ψ z ≠ 0) (hf₂0 : ∀ z ∈ Ω, f₂ z ≠ 0)
    (hΘ : ∀ z ∈ Ω,
      TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ z • liuF0 (f₁ z) (f₂ z))
    (hf₂_bar : ∀ z ∈ Ω, wirtingerBarZ f₂ z = 0) :
    IsWeierstrassSecondKind Ω f₂ (fun z ↦ X z 0) (fun z ↦ X z 2 + X z 3) := by
  have hpde := secondKind_pde_of_liu_branch hΩ hX hΨ0 hΘ hf₂_bar
  rw [isWeierstrassSecondKind_iff]
  refine ⟨hpde.2.2.1, hf₂0, hpde.1, hpde.2.1, hpde.2.2.2.2.2.2.2.2, fun z hz ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ X z :=
    (hX.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz)
  have hweier : TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
      weierstrassVec (f₁ z) (f₂ z) (Ψ z) := by
    rw [hΘ z hz, liuF0_def]
    ext i; fin_cases i <;> simp <;> ring
  have hEz := (isConformalPatchAt_of_wirtingerDeriv_eq_weierstrassVec hdiff hweier).2
  have hmetricPos : 0 < weierstrassMetricFactor (f₁ z) (f₂ z) (Ψ z) := by
    have := hE z hz; linarith
  have hf1_ne : f₁ z ≠ conj (f₂ z) := by
    rw [weierstrassMetricFactor_pos_iff] at hmetricPos
    exact hmetricPos.1
  exact (nondegenerate_secondKind_iff_f1_ne_conj_f2 hΩ hX hΨ0 hΘ hz).mpr hf1_ne

/-- Combined form of the reduction from a marginally trapped `C^2` conformal patch `X` satisfying
Liu's branch `f_{2,\bar z} = 0` and `f_2 ≠ 0` directly to `IsWeierstrassSecondKind`. -/
theorem isWeierstrassSecondKind_of_isMarginallyTrappedOn_liu_branch {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {X : ℂ → Fin 4 → ℝ} (hmt : IsMarginallyTrappedOn minkowski31Sign Ω X)
    {Ψ f₁ f₂ : ℂ → ℂ} (hΨ0 : ∀ z ∈ Ω, Ψ z ≠ 0) (hf₂0 : ∀ z ∈ Ω, f₂ z ≠ 0)
    (hΘ : ∀ z ∈ Ω,
      TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ z • liuF0 (f₁ z) (f₂ z))
    (hf₂_bar : ∀ z ∈ Ω, wirtingerBarZ f₂ z = 0) :
    IsWeierstrassSecondKind Ω f₂ (fun z ↦ X z 0) (fun z ↦ X z 2 + X z 3) := by
  rw [isMarginallyTrappedOn_iff] at hmt
  have hE : ∀ z ∈ Ω, 0 < surfaceMetricE minkowski31Sign X z := fun z hz ↦ by
    have hmt_z := hmt.2 z hz
    rw [isMarginallyTrappedAt_iff, isSpacelikeImmersionAt_iff] at hmt_z
    exact hmt_z.1.2.1
  exact isWeierstrassSecondKind_of_liu_branch hΩ hmt.1 hE hΨ0 hf₂0 hΘ hf₂_bar

end LiuReduction

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Intended-domain non-vacuity witness on `Ω = Set.univ`:** explicit `C^∞` conformal spacelike
marginally trapped planar patch `X(z) = (6 Re z, 2 Im z, -2 Re z, 6 Re z)` with Liu data
`Ψ(z) = 1`, `f_1(z) = 2`, `f_2(z) = 1` on `Set.univ ⊆ ℂ`, satisfying all hypotheses of Liu's
reduction to `IsWeierstrassSecondKind`. -/
theorem liuReduction_nonvacuity :
    ∃ (X : ℂ → Fin 4 → ℝ) (Ψ f₁ f₂ : ℂ → ℂ),
      IsOpen (Set.univ : Set ℂ) ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ X ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ X ∧
      (∀ z ∈ (Set.univ : Set ℂ), Ψ z ≠ 0) ∧
      (∀ z ∈ (Set.univ : Set ℂ), f₂ z ≠ 0) ∧
      (∀ z ∈ (Set.univ : Set ℂ), wirtingerBarZ f₂ z = 0) ∧
      (∀ z ∈ (Set.univ : Set ℂ),
        TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = Ψ z • liuF0 (f₁ z) (f₂ z)) ∧
      IsWeierstrassSecondKind Set.univ f₂ (fun z ↦ X z 0) (fun z ↦ X z 2 + X z 3) := by
  let L : ℂ →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi
    ![(6 : ℝ) • Complex.reCLM, (2 : ℝ) • Complex.imCLM,
      (-2 : ℝ) • Complex.reCLM, (6 : ℝ) • Complex.reCLM]
  let X : ℂ → Fin 4 → ℝ := fun z ↦ ![6 * z.re, 2 * z.im, -2 * z.re, 6 * z.re]
  have hXL : X = L := funext fun z ↦ by
    ext i
    fin_cases i <;> simp [X, L]
  have hX_cd : ContDiffOn ℝ 2 X Set.univ := by
    rw [hXL]
    exact L.contDiff.contDiffOn
  have hX_diff : ∀ z : ℂ, DifferentiableAt ℝ X z := fun z ↦ by
    rw [hXL]
    exact L.differentiableAt
  have hfderiv : ∀ z v : ℂ, fderiv ℝ X z v = L v := fun z v ↦ by
    rw [hXL, L.fderiv]
  have hE : ∀ z : ℂ, surfaceMetricE minkowski31Sign X z = 4 := fun z ↦ by
    rw [surfaceMetricE_apply, hfderiv z 1, ← minkowski31Inner_def, minkowski31Inner_apply]
    simp [L]
    norm_num
  have hG : ∀ z : ℂ, surfaceMetricG minkowski31Sign X z = 4 := fun z ↦ by
    rw [surfaceMetricG_apply, hfderiv z I, ← minkowski31Inner_def, minkowski31Inner_apply]
    simp [L]
    norm_num
  have hF : ∀ z : ℂ, surfaceMetricF minkowski31Sign X z = 0 := fun z ↦ by
    rw [surfaceMetricF_apply, hfderiv z 1, hfderiv z I, ← minkowski31Inner_def,
      minkowski31Inner_apply]
    simp [L]
  have hconf : IsConformalSpacelikeOn minkowski31Sign Set.univ X := by
    rw [isConformalSpacelikeOn_iff]
    refine ⟨hX_cd, fun z _ ↦ ⟨isConformalPatchAt_iff.mpr ⟨hX_diff z, ?_, hF z⟩, ?_⟩⟩
    · rw [hE z, hG z]
    · rw [hE z]; norm_num
  have hmt : IsMarginallyTrappedOn minkowski31Sign Set.univ X := by
    rw [isMarginallyTrappedOn_iff_of_isConformalSpacelikeOn isOpen_univ hconf]
    intro z _
    have hfun1 : (fun w ↦ fderiv ℝ X w 1) = fun _ ↦ L 1 := funext fun w ↦ hfderiv w 1
    have hfunI : (fun w ↦ fderiv ℝ X w I) = fun _ ↦ L I := funext fun w ↦ hfderiv w I
    rw [hfun1, hfunI, fderiv_const_apply, fderiv_const_apply]
    simp
  have hΘ : ∀ z ∈ (Set.univ : Set ℂ),
      TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = (1 : ℂ) • liuF0 2 1 := fun z _ ↦ by
    ext i
    rw [wirtingerDeriv_ofReal_apply_eq_realWirtingerZ (hX_diff z) i, one_smul]
    fin_cases i
    · change realWirtingerZ (fun w ↦ (6 : ℝ) * w.re) z = liuF0 2 1 0
      rw [realWirtingerZ_const_mul, realWirtingerZ_reCLM, liuF0_zero]
      push_cast; ring
    · change realWirtingerZ (fun w ↦ (2 : ℝ) * w.im) z = liuF0 2 1 1
      rw [realWirtingerZ_const_mul, realWirtingerZ_imCLM, liuF0_one]
      push_cast; ring
    · change realWirtingerZ (fun w ↦ (-2 : ℝ) * w.re) z = liuF0 2 1 2
      rw [realWirtingerZ_const_mul, realWirtingerZ_reCLM, liuF0_two]
      push_cast; ring
    · change realWirtingerZ (fun w ↦ (6 : ℝ) * w.re) z = liuF0 2 1 3
      rw [realWirtingerZ_const_mul, realWirtingerZ_reCLM, liuF0_three]
      push_cast; ring
  have hΨ0 : ∀ z ∈ (Set.univ : Set ℂ), (1 : ℂ) ≠ 0 := fun _ _ ↦ one_ne_zero
  have hf₂0 : ∀ z ∈ (Set.univ : Set ℂ), (1 : ℂ) ≠ 0 := fun _ _ ↦ one_ne_zero
  have hf₂_bar : ∀ z ∈ (Set.univ : Set ℂ), wirtingerBarZ (fun _ : ℂ ↦ (1 : ℂ)) z = 0 :=
    fun z _ ↦ wirtingerBarZ_const 1 z
  exact ⟨X, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 1, isOpen_univ, hconf, hmt, hΨ0, hf₂0, hf₂_bar, hΘ,
    isWeierstrassSecondKind_of_isMarginallyTrappedOn_liu_branch isOpen_univ hmt hΨ0 hf₂0 hΘ
      hf₂_bar⟩

end NonVacuity

end Papers.arxiv_2202_09800

