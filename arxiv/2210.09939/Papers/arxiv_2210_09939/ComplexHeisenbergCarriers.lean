module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Abdellatif Chahbi,
   Elhoucien Elqorachi, "A variant of Wilson's functional equation on semigroups",
   arXiv:2210.09939 (v1), https://arxiv.org/abs/2210.09939. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2210_09939.SemigroupCharacters
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import PaperLib.Analysis.FunctionalEquation.ExponentialCauchy
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Complex Additive and Real Heisenberg Topological Group Carriers

This module constructs the topological group carriers and continuous character classifications
for Examples 4.2 and 4.3 of Aserrar, Chahbi, and Elqorachi (*A variant of Wilson's functional
equation on semigroups*, `arXiv:2210.09939v1`, `youssef2.tex`,
lines 484–545):

1. **The complex additive group `(ℂ, +)`**: realized multiplicatively as `Multiplicative ℂ` with
   the doubling automorphism `Papers.arxiv_2210_09939.complexDoubleAut`, transporting
   `Papers.arxiv_2210_09939.IsMulAdditive`, `Papers.arxiv_2210_09939.IsMultiplicative`, and
   `Continuous` to `ℂ` and classifying continuous additive maps as
   `c₁ * z + c₂ * starRingEnd ℂ z` and nonzero continuous characters as
   `Complex.exp (a * z + b * starRingEnd ℂ z)`.
2. **The real `3 × 3` Heisenberg group `H₃`**: realized via
   `TauCeti.upperUnitriangularGroup (Fin 3) ℝ` parametrized by
   `Papers.arxiv_2210_09939.heisenbergMat`, equipped with the automorphism
   `Papers.arxiv_2210_09939.heisenbergSigma` scaling `(y, z)` by `2`, and classifying continuous
   additive maps as `α * x + β * y` and nonzero continuous characters as
   `Complex.exp (a * x + b * y)`.

## Main declarations

- **Complex additive group (`Multiplicative ℂ`)**:
  `Papers.arxiv_2210_09939.complexDoubleAut`,
  `Papers.arxiv_2210_09939.complexDoubleAut_apply`,
  `Papers.arxiv_2210_09939.complexDoubleAut_symm_apply`,
  `Papers.arxiv_2210_09939.isMulAdditive_multiplicativeℂ_iff`,
  `Papers.arxiv_2210_09939.isMultiplicative_multiplicativeℂ_iff`,
  `Papers.arxiv_2210_09939.continuous_multiplicativeℂ_iff`,
  `Papers.arxiv_2210_09939.multiplicativeℂ_isMulAdditive_iff_of_continuous`,
  `Papers.arxiv_2210_09939.multiplicativeℂ_isMultiplicative_iff_of_continuous`.
- **Real `3 × 3` Heisenberg group `H₃`**:
  `Papers.arxiv_2210_09939.heisenbergMatrix`,
  `Papers.arxiv_2210_09939.isUpperUnitriangular_heisenbergMatrix`,
  `Papers.arxiv_2210_09939.heisenbergMat`,
  `Papers.arxiv_2210_09939.heisenbergMat_apply_01`,
  `Papers.arxiv_2210_09939.heisenbergMat_apply_12`,
  `Papers.arxiv_2210_09939.heisenbergMat_apply_02`,
  `Papers.arxiv_2210_09939.heisenbergMat_mul`, `Papers.arxiv_2210_09939.heisenbergMat_one`,
  `Papers.arxiv_2210_09939.heisenbergMat_inv`, `Papers.arxiv_2210_09939.heisenbergMat_eta`,
  `Papers.arxiv_2210_09939.continuous_heisenbergEntry`,
  `Papers.arxiv_2210_09939.continuous_heisenbergMat`,
  `Papers.arxiv_2210_09939.heisenbergSigma`,
  `Papers.arxiv_2210_09939.heisenbergSigma_apply`,
  `Papers.arxiv_2210_09939.heisenbergSigma_symm_apply`,
  `Papers.arxiv_2210_09939.heisenberg_isMulAdditive_iff_of_continuous`,
  `Papers.arxiv_2210_09939.heisenberg_isMultiplicative_iff_of_continuous`.

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, Section 4):
  - Example 4.2 (lines 484–497): `Papers.arxiv_2210_09939.complexDoubleAut`,
    `Papers.arxiv_2210_09939.multiplicativeℂ_isMulAdditive_iff_of_continuous`,
    `Papers.arxiv_2210_09939.multiplicativeℂ_isMultiplicative_iff_of_continuous`.
  - Example 4.3 (lines 500–545): `Papers.arxiv_2210_09939.heisenbergMat`,
    `Papers.arxiv_2210_09939.heisenbergSigma`,
    `Papers.arxiv_2210_09939.heisenberg_isMulAdditive_iff_of_continuous`,
    `Papers.arxiv_2210_09939.heisenberg_isMultiplicative_iff_of_continuous`.

## Formalization Notes

- **Example 4.2 (`youssef2.tex`, line 487)**: `arXiv:2210.09939v1` omits the anti-holomorphic term
  `b * starRingEnd ℂ z` in its list of continuous characters on `(ℂ, +)`;
  `Papers.arxiv_2210_09939.multiplicativeℂ_isMultiplicative_iff_of_continuous` gives the sharp
  real-analytic character family `Complex.exp (a * z + b * starRingEnd ℂ z)`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section CauchyBridges

private theorem real_continuous_addHom_eq_mul {A : ℝ → ℂ}
    (hadd : ∀ s t : ℝ, A (s + t) = A s + A t) (hcont : Continuous A) :
    ∃ α : ℂ, ∀ t : ℝ, A t = α * (t : ℂ) := by
  have h0 : A 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    linear_combination -h
  let f : ℝ →+ ℂ :=
    { toFun := A
      map_zero' := h0
      map_add' := hadd }
  let L : ℝ →L[ℝ] ℂ := f.toRealLinearMap hcont
  refine ⟨A 1, fun t ↦ ?_⟩
  have hcoe : ∀ x : ℝ, L x = A x :=
    congrFun (AddMonoidHom.coe_toRealLinearMap f hcont)
  have hL : L t = t • L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul t 1
  rw [← hcoe t, hL, hcoe 1, Complex.real_smul, mul_comm]

private theorem real_continuous_expEq_eq_exp_mul {φ : ℝ → ℂ}
    (hmul : ∀ s t : ℝ, φ (s + t) = φ s * φ t) (hne : φ ≠ 0) (hcont : Continuous φ) :
    ∃ a : ℂ, ∀ t : ℝ, φ t = Complex.exp (a * (t : ℂ)) := by
  have hcauchy : Complex.IsExponentialCauchy φ :=
    (Complex.isExponentialCauchy_iff φ).mpr hmul
  rcases hcauchy.eq_zero_or_exists_eq_exp_of_continuous hcont with h0 | hexp
  · exact absurd (funext h0) hne
  · exact hexp

private theorem complex_continuous_addHom_eq_add_conj {A : ℂ → ℂ}
    (hadd : ∀ z w : ℂ, A (z + w) = A z + A w) (hcont : Continuous A) :
    ∃ c₁ c₂ : ℂ, ∀ z : ℂ, A z = c₁ * z + c₂ * starRingEnd ℂ z := by
  let A₁ : ℝ → ℂ := fun t ↦ A (t : ℂ)
  let A₂ : ℝ → ℂ := fun t ↦ A ((t : ℂ) * Complex.I)
  have hA₁_add : ∀ s t : ℝ, A₁ (s + t) = A₁ s + A₁ t := fun s t ↦ by
    dsimp only [A₁]
    push_cast
    exact hadd (s : ℂ) (t : ℂ)
  have hA₂_add : ∀ s t : ℝ, A₂ (s + t) = A₂ s + A₂ t := fun s t ↦ by
    dsimp only [A₂]
    have hmul : ((s + t : ℝ) : ℂ) * Complex.I =
        (s : ℂ) * Complex.I + (t : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, hadd]
  have hA₁_cont : Continuous A₁ := hcont.comp Complex.continuous_ofReal
  have hA₂_cont : Continuous A₂ :=
    hcont.comp (Complex.continuous_ofReal.mul continuous_const)
  obtain ⟨α, hα⟩ := real_continuous_addHom_eq_mul hA₁_add hA₁_cont
  obtain ⟨β, hβ⟩ := real_continuous_addHom_eq_mul hA₂_add hA₂_cont
  refine ⟨(α - β * Complex.I) / 2, (α + β * Complex.I) / 2, fun z ↦ ?_⟩
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hre : A (z.re : ℂ) = α * (z.re : ℂ) := hα z.re
  have him : A ((z.im : ℂ) * Complex.I) = β * (z.im : ℂ) := hβ z.im
  have hconj : starRingEnd ℂ z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    conv_lhs => rw [hz]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  calc
    A z = A ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by conv_lhs => rw [hz]
    _ = A (z.re : ℂ) + A ((z.im : ℂ) * Complex.I) := hadd _ _
    _ = α * (z.re : ℂ) + β * (z.im : ℂ) := by rw [hre, him]
    _ = ((α - β * Complex.I) / 2) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) +
          ((α + β * Complex.I) / 2) * ((z.re : ℂ) - (z.im : ℂ) * Complex.I) := by
        ring_nf
        rw [Complex.I_sq]
        ring
    _ = ((α - β * Complex.I) / 2) * z + ((α + β * Complex.I) / 2) * starRingEnd ℂ z := by
        rw [← hz, ← hconj]

private theorem complex_continuous_expEq_eq_exp_add_conj {φ : ℂ → ℂ}
    (hmul : ∀ z w : ℂ, φ (z + w) = φ z * φ w) (hne : φ ≠ 0) (hcont : Continuous φ) :
    ∃ a b : ℂ, ∀ z : ℂ, φ z = Complex.exp (a * z + b * starRingEnd ℂ z) := by
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hne
  have h0 : φ 0 = 1 := by
    have h : φ z₀ * φ 0 = φ z₀ * 1 := by
      rw [← hmul z₀ 0, add_zero, mul_one]
    exact mul_left_cancel₀ hz₀ h
  let φ₁ : ℝ → ℂ := fun t ↦ φ (t : ℂ)
  let φ₂ : ℝ → ℂ := fun t ↦ φ ((t : ℂ) * Complex.I)
  have hφ₁_mul : ∀ s t : ℝ, φ₁ (s + t) = φ₁ s * φ₁ t := fun s t ↦ by
    dsimp only [φ₁]
    push_cast
    exact hmul (s : ℂ) (t : ℂ)
  have hφ₂_mul : ∀ s t : ℝ, φ₂ (s + t) = φ₂ s * φ₂ t := fun s t ↦ by
    dsimp only [φ₂]
    have hadd : ((s + t : ℝ) : ℂ) * Complex.I =
        (s : ℂ) * Complex.I + (t : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hadd, hmul]
  have hφ₁_ne : φ₁ ≠ 0 := by
    intro hzero
    have h := congrFun hzero 0
    dsimp only [φ₁] at h
    rw [Complex.ofReal_zero, h0] at h
    exact one_ne_zero h
  have hφ₂_ne : φ₂ ≠ 0 := by
    intro hzero
    have h := congrFun hzero 0
    dsimp only [φ₂] at h
    rw [Complex.ofReal_zero, zero_mul, h0] at h
    exact one_ne_zero h
  have hφ₁_cont : Continuous φ₁ := hcont.comp Complex.continuous_ofReal
  have hφ₂_cont : Continuous φ₂ :=
    hcont.comp (Complex.continuous_ofReal.mul continuous_const)
  obtain ⟨α, hα⟩ := real_continuous_expEq_eq_exp_mul hφ₁_mul hφ₁_ne hφ₁_cont
  obtain ⟨β, hβ⟩ := real_continuous_expEq_eq_exp_mul hφ₂_mul hφ₂_ne hφ₂_cont
  refine ⟨(α - β * Complex.I) / 2, (α + β * Complex.I) / 2, fun z ↦ ?_⟩
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hre : φ (z.re : ℂ) = Complex.exp (α * (z.re : ℂ)) := hα z.re
  have him : φ ((z.im : ℂ) * Complex.I) = Complex.exp (β * (z.im : ℂ)) := hβ z.im
  have hconj : starRingEnd ℂ z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    conv_lhs => rw [hz]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  calc
    φ z = φ ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by conv_lhs => rw [hz]
    _ = φ (z.re : ℂ) * φ ((z.im : ℂ) * Complex.I) := hmul _ _
    _ = Complex.exp (α * (z.re : ℂ) + β * (z.im : ℂ)) := by
        rw [hre, him, ← Complex.exp_add]
    _ = Complex.exp (((α - β * Complex.I) / 2) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) +
          ((α + β * Complex.I) / 2) * ((z.re : ℂ) - (z.im : ℂ) * Complex.I)) := by
        congr 1
        ring_nf
        rw [Complex.I_sq]
        ring
    _ = Complex.exp (((α - β * Complex.I) / 2) * z +
          ((α + β * Complex.I) / 2) * starRingEnd ℂ z) := by
        rw [← hz, ← hconj]

end CauchyBridges

section ComplexAdditive

/-- The doubling automorphism `z ↦ 2 * z` on `(ℂ, +)`, packaged as a multiplicative automorphism of
`Multiplicative ℂ`. -/
noncomputable def complexDoubleAut : Multiplicative ℂ ≃* Multiplicative ℂ where
  toFun z := Multiplicative.ofAdd (2 * Multiplicative.toAdd z)
  invFun z := Multiplicative.ofAdd (Multiplicative.toAdd z / 2)
  left_inv z := by
    apply Multiplicative.toAdd.injective
    simp
  right_inv z := by
    apply Multiplicative.toAdd.injective
    simp; ring
  map_mul' z w := by
    apply Multiplicative.toAdd.injective
    simp [mul_add]

/-- Action of `Papers.arxiv_2210_09939.complexDoubleAut` on `Multiplicative.ofAdd z`. -/
@[simp, grind =]
theorem complexDoubleAut_apply (z : ℂ) :
    complexDoubleAut (Multiplicative.ofAdd z) = Multiplicative.ofAdd (2 * z) := by
  rfl

/-- Action of `Papers.arxiv_2210_09939.complexDoubleAut.symm` on `Multiplicative.ofAdd z`. -/
@[simp, grind =]
theorem complexDoubleAut_symm_apply (z : ℂ) :
    complexDoubleAut.symm (Multiplicative.ofAdd z) = Multiplicative.ofAdd (z / 2) := by
  rfl

/-- Transport `Papers.arxiv_2210_09939.IsMulAdditive` from `Multiplicative ℂ` to additivity
on `ℂ`. -/
@[grind =]
theorem isMulAdditive_multiplicativeℂ_iff {E : Type*} [Add E] {A : Multiplicative ℂ → E} :
    IsMulAdditive A ↔
      ∀ z w : ℂ, A (Multiplicative.ofAdd (z + w)) =
        A (Multiplicative.ofAdd z) + A (Multiplicative.ofAdd w) :=
  ⟨fun h z w ↦ h (Multiplicative.ofAdd z) (Multiplicative.ofAdd w),
   fun h x y ↦ h (Multiplicative.toAdd x) (Multiplicative.toAdd y)⟩

/-- Transport `Papers.arxiv_2210_09939.IsMultiplicative` from `Multiplicative ℂ` to the
exponential Cauchy equation on `ℂ`. -/
@[grind =]
theorem isMultiplicative_multiplicativeℂ_iff {R : Type*} [Mul R] {χ : Multiplicative ℂ → R} :
    IsMultiplicative χ ↔
      ∀ z w : ℂ, χ (Multiplicative.ofAdd (z + w)) =
        χ (Multiplicative.ofAdd z) * χ (Multiplicative.ofAdd w) :=
  ⟨fun h z w ↦ h (Multiplicative.ofAdd z) (Multiplicative.ofAdd w),
   fun h x y ↦ h (Multiplicative.toAdd x) (Multiplicative.toAdd y)⟩

/-- Continuity of a map out of `Multiplicative ℂ` is equivalent to continuity of its composition
with `Multiplicative.ofAdd`. -/
@[simp, grind =]
theorem continuous_multiplicativeℂ_iff {X : Type*} [TopologicalSpace X]
    {f : Multiplicative ℂ → X} :
    Continuous f ↔ Continuous (fun z : ℂ ↦ f (Multiplicative.ofAdd z)) :=
  ⟨fun hf ↦ hf.comp continuous_ofAdd,
   fun hf ↦ hf.comp continuous_toAdd⟩

/-- Classification of continuous additive maps on `Multiplicative ℂ`: every continuous
`A : Multiplicative ℂ → ℂ` satisfies `IsMulAdditive A` if and only if
`A (Multiplicative.ofAdd z) = c₁ * z + c₂ * starRingEnd ℂ z` for some `c₁, c₂ : ℂ`. -/
theorem multiplicativeℂ_isMulAdditive_iff_of_continuous {A : Multiplicative ℂ → ℂ}
    (hcont : Continuous A) :
    IsMulAdditive A ↔
      ∃ c₁ c₂ : ℂ, ∀ z : ℂ,
        A (Multiplicative.ofAdd z) = c₁ * z + c₂ * starRingEnd ℂ z := by
  rw [isMulAdditive_multiplicativeℂ_iff]
  constructor
  · intro hadd
    exact complex_continuous_addHom_eq_add_conj hadd (continuous_multiplicativeℂ_iff.mp hcont)
  · rintro ⟨c₁, c₂, hc⟩ z w
    rw [hc, hc, hc, map_add]
    ring

/-- Classification of nonzero continuous multiplicative maps on `Multiplicative ℂ`: for a nonzero
continuous `χ : Multiplicative ℂ → ℂ`, `IsMultiplicative χ` holds if and only if
`χ (Multiplicative.ofAdd z) = Complex.exp (a * z + b * starRingEnd ℂ z)` for some `a, b : ℂ`. -/
theorem multiplicativeℂ_isMultiplicative_iff_of_continuous {χ : Multiplicative ℂ → ℂ}
    (hcont : Continuous χ) (hne : χ ≠ 0) :
    IsMultiplicative χ ↔
      ∃ a b : ℂ, ∀ z : ℂ,
        χ (Multiplicative.ofAdd z) = Complex.exp (a * z + b * starRingEnd ℂ z) := by
  rw [isMultiplicative_multiplicativeℂ_iff]
  constructor
  · intro hmul
    have hne' : (fun z : ℂ ↦ χ (Multiplicative.ofAdd z)) ≠ 0 := by
      intro h0
      apply hne
      ext x
      exact congrFun h0 (Multiplicative.toAdd x)
    exact complex_continuous_expEq_eq_exp_add_conj hmul hne'
      (continuous_multiplicativeℂ_iff.mp hcont)
  · rintro ⟨a, b, hab⟩ z w
    rw [hab, hab, hab, map_add, ← Complex.exp_add]
    congr 1
    ring

end ComplexAdditive

section Heisenberg

/-- The `3 × 3` upper-unitriangular real matrix `[[1, x, z], [0, 1, y], [0, 0, 1]]`. -/
def heisenbergMatrix (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => x
    | 0, 2 => z
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => y
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

/-- Every `Papers.arxiv_2210_09939.heisenbergMatrix x y z` is upper-unitriangular. -/
theorem isUpperUnitriangular_heisenbergMatrix (x y z : ℝ) :
    (heisenbergMatrix x y z).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [heisenbergMatrix]
  · fin_cases i <;> rfl

private theorem continuous_heisenbergMatrix {X : Type*} [TopologicalSpace X] {fx fy fz : X → ℝ}
    (hx : Continuous fx) (hy : Continuous fy) (hz : Continuous fz) :
    Continuous (fun p ↦ heisenbergMatrix (fx p) (fy p) (fz p)) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact hx
  · exact hz
  · exact continuous_const
  · exact continuous_const
  · exact hy
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- Construct the Heisenberg matrix `[[1, x, z], [0, 1, y], [0, 0, 1]]` in
`TauCeti.upperUnitriangularGroup (Fin 3) ℝ` via `Matrix.IsUpperUnitriangular.toGL`. -/
noncomputable def heisenbergMat (x y z : ℝ) : TauCeti.upperUnitriangularGroup (Fin 3) ℝ :=
  ⟨(isUpperUnitriangular_heisenbergMatrix x y z).toGL,
   TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩

@[simp, grind =]
theorem heisenbergMat_apply_01 (x y z : ℝ) :
    ((heisenbergMat x y z : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1 =
      x := by
  simp [heisenbergMat, heisenbergMatrix]

@[simp, grind =]
theorem heisenbergMat_apply_12 (x y z : ℝ) :
    ((heisenbergMat x y z : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 1 2 =
      y := by
  simp [heisenbergMat, heisenbergMatrix]

@[simp, grind =]
theorem heisenbergMat_apply_02 (x y z : ℝ) :
    ((heisenbergMat x y z : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2 =
      z := by
  simp [heisenbergMat, heisenbergMatrix]

/-- Multiplication law in the Heisenberg group `TauCeti.upperUnitriangularGroup (Fin 3) ℝ`:
`heisenbergMat x₁ y₁ z₁ * heisenbergMat x₂ y₂ z₂` equals
`heisenbergMat (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ * y₂)`. -/
@[simp]
theorem heisenbergMat_mul (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    heisenbergMat x₁ y₁ z₁ * heisenbergMat x₂ y₂ z₂ =
      heisenbergMat (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ * y₂) := by
  have hraw : heisenbergMatrix x₁ y₁ z₁ * heisenbergMatrix x₂ y₂ z₂ =
      heisenbergMatrix (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ * y₂) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, heisenbergMatrix] <;> ring
  apply TauCeti.UpperUnitriangularGroup.ext
  intro i j _
  simp only [Subgroup.coe_mul, Units.val_mul, heisenbergMat,
    Matrix.IsUpperUnitriangular.coe_toGL, hraw]

/-- Identity element of `TauCeti.upperUnitriangularGroup (Fin 3) ℝ` as `heisenbergMat 0 0 0`. -/
@[simp]
theorem heisenbergMat_one : heisenbergMat 0 0 0 = 1 := by
  apply TauCeti.UpperUnitriangularGroup.ext
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [heisenbergMat, heisenbergMatrix]

/-- Inverse formula in `TauCeti.upperUnitriangularGroup (Fin 3) ℝ`:
`(heisenbergMat x y z)⁻¹ = heisenbergMat (-x) (-y) (x * y - z)`. -/
@[simp]
theorem heisenbergMat_inv (x y z : ℝ) :
    (heisenbergMat x y z)⁻¹ = heisenbergMat (-x) (-y) (x * y - z) := by
  apply mul_left_cancel (a := heisenbergMat x y z)
  rw [mul_inv_cancel, heisenbergMat_mul, ← heisenbergMat_one]
  congr 1 <;> ring

/-- Every element `g : TauCeti.upperUnitriangularGroup (Fin 3) ℝ` is represented by
`heisenbergMat (g 0 1) (g 1 2) (g 0 2)`. -/
theorem heisenbergMat_eta (g : TauCeti.upperUnitriangularGroup (Fin 3) ℝ) :
    heisenbergMat
      (((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
      (((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 1 2)
      (((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2) = g := by
  apply TauCeti.UpperUnitriangularGroup.ext
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact heisenbergMat_apply_01 _ _ _
  · exact heisenbergMat_apply_02 _ _ _
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)
  · exact heisenbergMat_apply_12 _ _ _
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

/-- Extracting any `(i, j)` matrix entry from `TauCeti.upperUnitriangularGroup (Fin 3) ℝ` is
continuous. -/
theorem continuous_heisenbergEntry (i j : Fin 3) :
    Continuous (fun g : TauCeti.upperUnitriangularGroup (Fin 3) ℝ ↦
      ((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j) :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j

/-- The coordinate map `(x, y, z) ↦ heisenbergMat x y z` is continuous on `ℝ × ℝ × ℝ`. -/
theorem continuous_heisenbergMat :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ heisenbergMat p.1 p.2.1 p.2.2) := by
  refine Continuous.subtype_mk ?_ _
  rw [Units.continuous_iff]
  have hx : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have hy : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hz : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  refine ⟨?_, ?_⟩
  · refine (continuous_heisenbergMatrix hx hy hz).congr fun p ↦ ?_
    simp
  · refine (continuous_heisenbergMatrix hx.neg hy.neg ((hx.mul hy).sub hz)).congr fun p ↦ ?_
    have heq : (heisenbergMat p.1 p.2.1 p.2.2 : Matrix.GeneralLinearGroup (Fin 3) ℝ)⁻¹ =
        (heisenbergMat (-p.1) (-p.2.1) (p.1 * p.2.1 - p.2.2) :
          Matrix.GeneralLinearGroup (Fin 3) ℝ) :=
      congrArg Subtype.val (heisenbergMat_inv p.1 p.2.1 p.2.2)
    change heisenbergMatrix (-p.1) (-p.2.1) (p.1 * p.2.1 - p.2.2) =
      (((heisenbergMat p.1 p.2.1 p.2.2 : Matrix.GeneralLinearGroup (Fin 3) ℝ)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
    rw [heq]
    simp [heisenbergMat]

/-- The automorphism `σ` of `TauCeti.upperUnitriangularGroup (Fin 3) ℝ` mapping
`heisenbergMat x y z` to `heisenbergMat x (2 * y) (2 * z)`. -/
noncomputable def heisenbergSigma :
    TauCeti.upperUnitriangularGroup (Fin 3) ℝ ≃* TauCeti.upperUnitriangularGroup (Fin 3) ℝ where
  toFun g := heisenbergMat
    (((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
    (2 * ((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 1 2)
    (2 * ((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2)
  invFun g := heisenbergMat
    (((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
    (((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 1 2 / 2)
    (((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2 / 2)
  left_inv g := by
    conv_rhs => rw [← heisenbergMat_eta g]
    simp
  right_inv g := by
    conv_rhs => rw [← heisenbergMat_eta g]
    simp only [heisenbergMat_apply_01, heisenbergMat_apply_12, heisenbergMat_apply_02]
    congr 1 <;> ring
  map_mul' g h := by
    rw [← heisenbergMat_eta g, ← heisenbergMat_eta h]
    simp only [heisenbergMat_mul, heisenbergMat_apply_01, heisenbergMat_apply_12,
      heisenbergMat_apply_02]
    congr 1 <;> ring

/-- Action of `Papers.arxiv_2210_09939.heisenbergSigma` on `heisenbergMat x y z`. -/
@[simp, grind =]
theorem heisenbergSigma_apply (x y z : ℝ) :
    heisenbergSigma (heisenbergMat x y z) = heisenbergMat x (2 * y) (2 * z) := by
  simp [heisenbergSigma]

/-- Action of `Papers.arxiv_2210_09939.heisenbergSigma.symm` on `heisenbergMat x y z`. -/
@[simp, grind =]
theorem heisenbergSigma_symm_apply (x y z : ℝ) :
    heisenbergSigma.symm (heisenbergMat x y z) = heisenbergMat x (y / 2) (z / 2) := by
  simp [heisenbergSigma]

private theorem heisenberg_commutator (z : ℝ) :
    heisenbergMat z 0 0 * heisenbergMat 0 1 0 *
      (heisenbergMat z 0 0)⁻¹ * (heisenbergMat 0 1 0)⁻¹ = heisenbergMat 0 0 z := by
  simp only [heisenbergMat_inv, heisenbergMat_mul]
  congr 1 <;> ring

private theorem heisenberg_decomp (x y z : ℝ) :
    heisenbergMat x y z =
      heisenbergMat x 0 0 * heisenbergMat 0 y 0 * heisenbergMat 0 0 (z - x * y) := by
  simp only [heisenbergMat_mul]
  congr 1 <;> ring

/-- Classification of continuous additive functions on the Heisenberg group `H₃`: for a continuous
map `A : TauCeti.upperUnitriangularGroup (Fin 3) ℝ → ℂ`, `IsMulAdditive A` holds if and only if
`A (heisenbergMat x y z) = α * (x : ℂ) + β * (y : ℂ)` for some `α, β : ℂ`. -/
theorem heisenberg_isMulAdditive_iff_of_continuous
    {A : TauCeti.upperUnitriangularGroup (Fin 3) ℝ → ℂ} (hcont : Continuous A) :
    IsMulAdditive A ↔
      ∃ α β : ℂ, ∀ x y z : ℝ, A (heisenbergMat x y z) = α * (x : ℂ) + β * (y : ℂ) := by
  constructor
  · intro hA
    have h1 : A 1 = 0 := by
      have h := hA 1 1
      rw [mul_one] at h
      linear_combination -h
    have hinv : ∀ g, A g⁻¹ = -A g := by
      intro g
      have h := hA g g⁻¹
      rw [mul_inv_cancel, h1] at h
      linear_combination -h
    have hcenter : ∀ z : ℝ, A (heisenbergMat 0 0 z) = 0 := by
      intro z
      rw [← heisenberg_commutator z, hA, hA, hA, hinv, hinv]
      ring
    let A₁ : ℝ → ℂ := fun x ↦ A (heisenbergMat x 0 0)
    let A₂ : ℝ → ℂ := fun y ↦ A (heisenbergMat 0 y 0)
    have hA₁_add : ∀ s t : ℝ, A₁ (s + t) = A₁ s + A₁ t := by
      intro s t
      dsimp only [A₁]
      rw [← hA]
      congr 1
      simp
    have hA₂_add : ∀ s t : ℝ, A₂ (s + t) = A₂ s + A₂ t := by
      intro s t
      dsimp only [A₂]
      rw [← hA]
      congr 1
      simp
    have hA₁_cont : Continuous A₁ :=
      hcont.comp (continuous_heisenbergMat.comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
    have hA₂_cont : Continuous A₂ :=
      hcont.comp (continuous_heisenbergMat.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    obtain ⟨α, hα⟩ := real_continuous_addHom_eq_mul hA₁_add hA₁_cont
    obtain ⟨β, hβ⟩ := real_continuous_addHom_eq_mul hA₂_add hA₂_cont
    refine ⟨α, β, fun x y z ↦ ?_⟩
    rw [heisenberg_decomp x y z, hA, hA, hcenter, add_zero]
    exact congrArg₂ (· + ·) (hα x) (hβ y)
  · rintro ⟨α, β, hαβ⟩ g h
    rw [← heisenbergMat_eta g, ← heisenbergMat_eta h, heisenbergMat_mul, hαβ, hαβ, hαβ]
    push_cast
    ring

/-- Classification of nonzero continuous multiplicative functions on the Heisenberg group `H₃`:
for a nonzero continuous map `χ : TauCeti.upperUnitriangularGroup (Fin 3) ℝ → ℂ`,
`IsMultiplicative χ` holds if and only if
`χ (heisenbergMat x y z) = Complex.exp (a * (x : ℂ) + b * (y : ℂ))` for some `a, b : ℂ`. -/
theorem heisenberg_isMultiplicative_iff_of_continuous
    {χ : TauCeti.upperUnitriangularGroup (Fin 3) ℝ → ℂ} (hcont : Continuous χ) (hne : χ ≠ 0) :
    IsMultiplicative χ ↔
      ∃ a b : ℂ, ∀ x y z : ℝ,
        χ (heisenbergMat x y z) = Complex.exp (a * (x : ℂ) + b * (y : ℂ)) := by
  constructor
  · intro hχ
    obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hne
    have h1 : χ 1 = 1 := by
      have h : χ g₀ * χ 1 = χ g₀ * 1 := by rw [← hχ g₀ 1, mul_one, mul_one]
      exact mul_left_cancel₀ hg₀ h
    have hcenter : ∀ z : ℝ, χ (heisenbergMat 0 0 z) = 1 := by
      intro z
      rw [← heisenberg_commutator z, hχ, hχ, hχ]
      have hx : χ (heisenbergMat z 0 0) * χ (heisenbergMat z 0 0)⁻¹ = 1 := by
        rw [← hχ, mul_inv_cancel, h1]
      have hy : χ (heisenbergMat 0 1 0) * χ (heisenbergMat 0 1 0)⁻¹ = 1 := by
        rw [← hχ, mul_inv_cancel, h1]
      calc
        χ (heisenbergMat z 0 0) * χ (heisenbergMat 0 1 0) *
            χ (heisenbergMat z 0 0)⁻¹ * χ (heisenbergMat 0 1 0)⁻¹
          = (χ (heisenbergMat z 0 0) * χ (heisenbergMat z 0 0)⁻¹) *
              (χ (heisenbergMat 0 1 0) * χ (heisenbergMat 0 1 0)⁻¹) := by ring
        _ = 1 := by rw [hx, hy, one_mul]
    let φ₁ : ℝ → ℂ := fun x ↦ χ (heisenbergMat x 0 0)
    let φ₂ : ℝ → ℂ := fun y ↦ χ (heisenbergMat 0 y 0)
    have hφ₁_mul : ∀ s t : ℝ, φ₁ (s + t) = φ₁ s * φ₁ t := by
      intro s t
      dsimp only [φ₁]
      rw [← hχ]
      congr 1
      simp
    have hφ₂_mul : ∀ s t : ℝ, φ₂ (s + t) = φ₂ s * φ₂ t := by
      intro s t
      dsimp only [φ₂]
      rw [← hχ]
      congr 1
      simp
    have hφ₁_ne : φ₁ ≠ 0 := by
      intro h0
      have h := congrFun h0 0
      dsimp only [φ₁] at h
      rw [heisenbergMat_one, h1] at h
      exact one_ne_zero h
    have hφ₂_ne : φ₂ ≠ 0 := by
      intro h0
      have h := congrFun h0 0
      dsimp only [φ₂] at h
      rw [heisenbergMat_one, h1] at h
      exact one_ne_zero h
    have hφ₁_cont : Continuous φ₁ :=
      hcont.comp (continuous_heisenbergMat.comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
    have hφ₂_cont : Continuous φ₂ :=
      hcont.comp (continuous_heisenbergMat.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    obtain ⟨a, ha⟩ := real_continuous_expEq_eq_exp_mul hφ₁_mul hφ₁_ne hφ₁_cont
    obtain ⟨b, hb⟩ := real_continuous_expEq_eq_exp_mul hφ₂_mul hφ₂_ne hφ₂_cont
    refine ⟨a, b, fun x y z ↦ ?_⟩
    rw [heisenberg_decomp x y z, hχ, hχ, hcenter, mul_one]
    change φ₁ x * φ₂ y = _
    rw [ha x, hb y, ← Complex.exp_add]
  · rintro ⟨a, b, hab⟩ g h
    rw [← heisenbergMat_eta g, ← heisenbergMat_eta h, heisenbergMat_mul, hab, hab, hab,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

end Heisenberg

end Papers.arxiv_2210_09939
