module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Olivier Parisé, "Involutions of
   Bicomplex Numbers", arXiv:2207.06636, https://arxiv.org/abs/2207.06636. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Defs
public import PaperLib.Algebra.Multicomplex.Idempotent
public import PaperLib.Algebra.Multicomplex.Perplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Algebra.Multicomplex.Conjugation

/-!
# Algebra of Bicomplex Numbers

This module formalizes the algebraic foundation of the bicomplex numbers `Bicomplex` as the
second real multicomplex algebra `Multicomplex ℝ 2`:

- The imaginary units `i₁`, `i₂` (`i₁^2 = i₂^2 = -1`, `i₁ ≠ i₂`) and the hyperbolic unit
  `j₁ = i₁ * i₂` (`j₁^2 = 1`), together with their multiplication table.
- The complex-pair representation `s = z₁ + z₂ * i₂` (`z₁, z₂ : ℂ`), projections `fstComplex` and
  `sndComplex`, the `ℝ`-linear equivalence `complexPairEquiv : Bicomplex ≃ₗ[ℝ] ℂ × ℂ`, and
  pairwise distinctness of the eight signed units `{1, -1, i₁, -i₁, i₂, -i₂, j₁, -j₁}`.
- The real four-tuple representation `s = x₁ + x_{i₁} i₁ + x_{i₂} i₂ + x_{j₁} j₁`, coordinate map
  `realCoords : Bicomplex → EuclideanSpace ℝ (Fin 4)`, and `ℝ`-linear equivalence `realVecEquiv`.
- The hyperbolic subalgebra `hyperbolicSubalgebra` (`𝔻(j₁)`) and its coordinate characterizations.
- The canonical idempotents `e₁ = (1 + j₁) / 2` and `e₂ = (1 - j₁) / 2`, idempotent components
  `idemComp₁`, `idemComp₂`, constructor `mkIdem`, `ℂ`-algebra isomorphism
  `idemPairEquiv : Bicomplex ≃ₐ[ℂ] ℂ × ℂ`, and the invertibility and explicit inverse theorems.

## Main declarations

- `Papers.arxiv_2207_06636.Bicomplex`, `Papers.arxiv_2207_06636.i₁`,
  `Papers.arxiv_2207_06636.i₂`, `Papers.arxiv_2207_06636.j₁`.
- `Papers.arxiv_2207_06636.mkComplex`, `Papers.arxiv_2207_06636.fstComplex`,
  `Papers.arxiv_2207_06636.sndComplex`, `Papers.arxiv_2207_06636.complexPairEquiv`.
- `Papers.arxiv_2207_06636.mkReal`, `Papers.arxiv_2207_06636.realCoords`,
  `Papers.arxiv_2207_06636.realVecEquiv`.
- `Papers.arxiv_2207_06636.hyperbolicSubalgebra`,
  `Papers.arxiv_2207_06636.mem_hyperbolicSubalgebra_iff`.
- `Papers.arxiv_2207_06636.e₁`, `Papers.arxiv_2207_06636.e₂`,
  `Papers.arxiv_2207_06636.idemComp₁`, `Papers.arxiv_2207_06636.idemComp₂`,
  `Papers.arxiv_2207_06636.mkIdem`, `Papers.arxiv_2207_06636.idemPairEquiv`.
- `Papers.arxiv_2207_06636.isUnit_iff_idemComp_ne_zero`,
  `Papers.arxiv_2207_06636.not_isUnit_iff_idemComp_eq_zero`,
  `Papers.arxiv_2207_06636.ringInverse_eq_mkIdem_of_isUnit`,
  `Papers.arxiv_2207_06636.bicomplex_structure_witness`.

## Source correspondence

Formalizes Section 2 of Pierre-Olivier Parisé, *Involutions of Bicomplex
Numbers* (`comm_Alg.tex`), including the definition of `Bicomplex`,
the complex, real, and idempotent representations, the hyperbolic
subalgebra `𝔻(j₁)`, and the invertibility characterization.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_06636

/-- The algebra of bicomplex numbers, realized as the second real multicomplex algebra. -/
abbrev Bicomplex : Type := Multicomplex ℝ 2

section Units

/-- The first principal imaginary unit `i₁` of the bicomplex numbers. -/
def i₁ : Bicomplex := Multicomplex.unit ℝ 2 0

/-- The second principal imaginary unit `i₂` of the bicomplex numbers. -/
def i₂ : Bicomplex := Multicomplex.unit ℝ 2 1

/-- The hyperbolic unit `j₁ = i₁ * i₂` of the bicomplex numbers. -/
def j₁ : Bicomplex := i₁ * i₂

/-- The square of `i₁` equals `-1`. -/
@[simp] theorem i₁_sq : i₁ ^ 2 = -1 := Multicomplex.unit_sq 2 0

/-- Self-multiplication of `i₁` equals `-1`. -/
@[simp] theorem i₁_mul_i₁ : i₁ * i₁ = -1 := Multicomplex.unit_mul_unit 2 0

/-- The square of `i₂` equals `-1`. -/
@[simp] theorem i₂_sq : i₂ ^ 2 = -1 := Multicomplex.unit_sq 2 1

/-- Self-multiplication of `i₂` equals `-1`. -/
@[simp] theorem i₂_mul_i₂ : i₂ * i₂ = -1 := Multicomplex.unit_mul_unit 2 1

/-- Product `i₁ * i₂` equals the hyperbolic unit `j₁`. -/
@[simp] theorem i₁_mul_i₂ : i₁ * i₂ = j₁ := rfl

/-- Product `i₂ * i₁` equals the hyperbolic unit `j₁`. -/
@[simp] theorem i₂_mul_i₁ : i₂ * i₁ = j₁ := mul_comm i₂ i₁

/-- Self-multiplication of the hyperbolic unit `j₁` equals `1`. -/
@[simp] theorem j₁_mul_j₁ : j₁ * j₁ = 1 := by
  calc
    j₁ * j₁ = (i₁ * i₂) * (i₁ * i₂) := rfl
    _ = (i₁ * i₁) * (i₂ * i₂) := by ring
    _ = (-1) * (-1) := by rw [i₁_mul_i₁, i₂_mul_i₂]
    _ = 1 := by ring

/-- The square of the hyperbolic unit `j₁` equals `1`. -/
@[simp] theorem j₁_sq : j₁ ^ 2 = 1 := by rw [sq, j₁_mul_j₁]

/-- Product `i₁ * j₁` equals `-i₂`. -/
@[simp] theorem i₁_mul_j₁ : i₁ * j₁ = -i₂ := by
  calc
    i₁ * j₁ = i₁ * (i₁ * i₂) := rfl
    _ = (i₁ * i₁) * i₂ := by ring
    _ = (-1) * i₂ := by rw [i₁_mul_i₁]
    _ = -i₂ := by ring

/-- Product `j₁ * i₁` equals `-i₂`. -/
@[simp] theorem j₁_mul_i₁ : j₁ * i₁ = -i₂ := by rw [mul_comm, i₁_mul_j₁]

/-- Product `i₂ * j₁` equals `-i₁`. -/
@[simp] theorem i₂_mul_j₁ : i₂ * j₁ = -i₁ := by
  calc
    i₂ * j₁ = i₂ * (i₁ * i₂) := rfl
    _ = i₁ * (i₂ * i₂) := by ring
    _ = i₁ * (-1) := by rw [i₂_mul_i₂]
    _ = -i₁ := by ring

/-- Product `j₁ * i₂` equals `-i₁`. -/
@[simp] theorem j₁_mul_i₂ : j₁ * i₂ = -i₁ := by rw [mul_comm, i₂_mul_j₁]

/-- The two principal imaginary units `i₁` and `i₂` are distinct. -/
@[simp] theorem i₁_ne_i₂ : i₁ ≠ i₂ :=
  (Multicomplex.unit_injective (R := ℝ) 2).ne (by decide)

end Units

section ComplexRepresentation

/-- Constructor forming `z₁ + z₂ * i₂` from two complex numbers `z₁, z₂ : ℂ`. -/
noncomputable def mkComplex (z₁ z₂ : ℂ) : Bicomplex :=
  algebraMap ℂ Bicomplex z₁ + algebraMap ℂ Bicomplex z₂ * i₂

/-- First complex coordinate `z₁` of a bicomplex number `s = z₁ + z₂ * i₂`. -/
noncomputable def fstComplex (s : Bicomplex) : ℂ :=
  Multicomplex.equivComplex s.reSucc

/-- Second complex coordinate `z₂` of a bicomplex number `s = z₁ + z₂ * i₂`. -/
noncomputable def sndComplex (s : Bicomplex) : ℂ :=
  Multicomplex.equivComplex s.imSucc

private lemma algebraMap_complex_eq (z : ℂ) :
    algebraMap ℂ Bicomplex z = Multicomplex.mkSucc (Multicomplex.equivComplex.symm z) 0 :=
  rfl

private lemma i₂_eq_mkSucc : i₂ = Multicomplex.mkSucc (0 : Multicomplex ℝ 1) 1 := by
  change Multicomplex.unit ℝ 2 (Fin.last 1) = _
  rw [Multicomplex.unit_last, Multicomplex.omegaSucc_def]

private lemma mkComplex_eq_mkSucc (z₁ z₂ : ℂ) :
    mkComplex z₁ z₂ =
      Multicomplex.mkSucc (Multicomplex.equivComplex.symm z₁)
        (Multicomplex.equivComplex.symm z₂) := by
  rw [mkComplex, algebraMap_complex_eq, algebraMap_complex_eq, i₂_eq_mkSucc]
  ext <;> simp

/-- First complex coordinate of `mkComplex z₁ z₂` is `z₁`. -/
@[simp] theorem fstComplex_mkComplex (z₁ z₂ : ℂ) : fstComplex (mkComplex z₁ z₂) = z₁ := by
  rw [fstComplex, mkComplex_eq_mkSucc, Multicomplex.reSucc_mkSucc, AlgEquiv.apply_symm_apply]

/-- Second complex coordinate of `mkComplex z₁ z₂` is `z₂`. -/
@[simp] theorem sndComplex_mkComplex (z₁ z₂ : ℂ) : sndComplex (mkComplex z₁ z₂) = z₂ := by
  rw [sndComplex, mkComplex_eq_mkSucc, Multicomplex.imSucc_mkSucc, AlgEquiv.apply_symm_apply]

/-- Reconstructing a bicomplex number from `fstComplex s` and `sndComplex s` yields `s`. -/
@[simp] theorem mkComplex_fst_snd (s : Bicomplex) :
    mkComplex (fstComplex s) (sndComplex s) = s := by
  rw [mkComplex_eq_mkSucc, fstComplex, sndComplex, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply, Multicomplex.mkSucc_reSucc_imSucc]

/-- Extensionality for bicomplex numbers via `fstComplex` and `sndComplex`. -/
@[scoped ext] theorem ext_complex {s t : Bicomplex}
    (h₁ : fstComplex s = fstComplex t) (h₂ : sndComplex s = sndComplex t) : s = t := by
  rw [← mkComplex_fst_snd s, ← mkComplex_fst_snd t, h₁, h₂]

/-- First complex coordinate of `0`. -/
@[simp] theorem fstComplex_zero : fstComplex 0 = 0 := by simp [fstComplex]

/-- Second complex coordinate of `0`. -/
@[simp] theorem sndComplex_zero : sndComplex 0 = 0 := by simp [sndComplex]

/-- First complex coordinate of `1`. -/
@[simp] theorem fstComplex_one : fstComplex 1 = 1 := by simp [fstComplex]

/-- Second complex coordinate of `1`. -/
@[simp] theorem sndComplex_one : sndComplex 1 = 0 := by simp [sndComplex]

/-- First complex coordinate of a sum. -/
@[simp] theorem fstComplex_add (s t : Bicomplex) :
    fstComplex (s + t) = fstComplex s + fstComplex t := by
  rw [fstComplex, Multicomplex.reSucc_add, map_add, fstComplex, fstComplex]

/-- Second complex coordinate of a sum. -/
@[simp] theorem sndComplex_add (s t : Bicomplex) :
    sndComplex (s + t) = sndComplex s + sndComplex t := by
  rw [sndComplex, Multicomplex.imSucc_add, map_add, sndComplex, sndComplex]

/-- First complex coordinate of a negation. -/
@[simp] theorem fstComplex_neg (s : Bicomplex) : fstComplex (-s) = -fstComplex s := by
  rw [fstComplex, Multicomplex.reSucc_neg, map_neg, fstComplex]

/-- Second complex coordinate of a negation. -/
@[simp] theorem sndComplex_neg (s : Bicomplex) : sndComplex (-s) = -sndComplex s := by
  rw [sndComplex, Multicomplex.imSucc_neg, map_neg, sndComplex]

/-- First complex coordinate of a difference. -/
@[simp] theorem fstComplex_sub (s t : Bicomplex) :
    fstComplex (s - t) = fstComplex s - fstComplex t := by
  rw [fstComplex, Multicomplex.reSucc_sub, map_sub, fstComplex, fstComplex]

/-- Second complex coordinate of a difference. -/
@[simp] theorem sndComplex_sub (s t : Bicomplex) :
    sndComplex (s - t) = sndComplex s - sndComplex t := by
  rw [sndComplex, Multicomplex.imSucc_sub, map_sub, sndComplex, sndComplex]

/-- First complex coordinate of real scalar multiplication. -/
@[simp] theorem fstComplex_smul (r : ℝ) (s : Bicomplex) :
    fstComplex (r • s) = r • fstComplex s := by
  rw [fstComplex, Multicomplex.reSucc_smul, map_smul, fstComplex]

/-- Second complex coordinate of real scalar multiplication. -/
@[simp] theorem sndComplex_smul (r : ℝ) (s : Bicomplex) :
    sndComplex (r • s) = r • sndComplex s := by
  rw [sndComplex, Multicomplex.imSucc_smul, map_smul, sndComplex]

/-- First complex coordinate of a product. -/
@[simp] theorem fstComplex_mul (s t : Bicomplex) :
    fstComplex (s * t) = fstComplex s * fstComplex t - sndComplex s * sndComplex t := by
  rw [fstComplex, Multicomplex.reSucc_mul, map_sub, map_mul, map_mul]; rfl

/-- Second complex coordinate of a product. -/
@[simp] theorem sndComplex_mul (s t : Bicomplex) :
    sndComplex (s * t) = fstComplex s * sndComplex t + sndComplex s * fstComplex t := by
  rw [sndComplex, Multicomplex.imSucc_mul, map_add, map_mul, map_mul]; rfl

/-- `mkComplex 0 0` equals `0`. -/
@[simp] theorem mkComplex_zero : mkComplex 0 0 = 0 := by ext <;> simp

/-- `mkComplex 1 0` equals `1`. -/
@[simp] theorem mkComplex_one : mkComplex 1 0 = 1 := by ext <;> simp

/-- Addition in the complex-pair representation. -/
@[simp] theorem mkComplex_add (z₁ z₂ w₁ w₂ : ℂ) :
    mkComplex z₁ z₂ + mkComplex w₁ w₂ = mkComplex (z₁ + w₁) (z₂ + w₂) := by ext <;> simp

/-- Negation in the complex-pair representation. -/
@[simp] theorem mkComplex_neg (z₁ z₂ : ℂ) :
    -mkComplex z₁ z₂ = mkComplex (-z₁) (-z₂) := by ext <;> simp

/-- Subtraction in the complex-pair representation. -/
@[simp] theorem mkComplex_sub (z₁ z₂ w₁ w₂ : ℂ) :
    mkComplex z₁ z₂ - mkComplex w₁ w₂ = mkComplex (z₁ - w₁) (z₂ - w₂) := by ext <;> simp

/-- Real scalar multiplication in the complex-pair representation. -/
@[simp] theorem mkComplex_smul (r : ℝ) (z₁ z₂ : ℂ) :
    r • mkComplex z₁ z₂ = mkComplex (r • z₁) (r • z₂) := by ext <;> simp

/-- Multiplication in the complex-pair representation. -/
@[simp] theorem mkComplex_mul (z₁ z₂ w₁ w₂ : ℂ) :
    mkComplex z₁ z₂ * mkComplex w₁ w₂ = mkComplex (z₁ * w₁ - z₂ * w₂) (z₁ * w₂ + z₂ * w₁) := by
  ext <;> simp

/-- First complex coordinate of `i₁` is `Complex.I`. -/
@[simp] theorem fstComplex_i₁ : fstComplex i₁ = Complex.I := by
  change Multicomplex.equivComplex (Multicomplex.unit ℝ 2 (0 : Fin 1).castSucc).reSucc = _
  rw [Multicomplex.unit_castSucc, Multicomplex.reSucc_stepHom, Multicomplex.equivComplex_unit]

/-- Second complex coordinate of `i₁` is `0`. -/
@[simp] theorem sndComplex_i₁ : sndComplex i₁ = 0 := by
  change Multicomplex.equivComplex (Multicomplex.unit ℝ 2 (0 : Fin 1).castSucc).imSucc = _
  rw [Multicomplex.unit_castSucc, Multicomplex.imSucc_stepHom, map_zero]

/-- First complex coordinate of `i₂` is `0`. -/
@[simp] theorem fstComplex_i₂ : fstComplex i₂ = 0 := by
  rw [fstComplex, i₂_eq_mkSucc, Multicomplex.reSucc_mkSucc, map_zero]

/-- Second complex coordinate of `i₂` is `1`. -/
@[simp] theorem sndComplex_i₂ : sndComplex i₂ = 1 := by
  rw [sndComplex, i₂_eq_mkSucc, Multicomplex.imSucc_mkSucc, map_one]

/-- First complex coordinate of `j₁` is `0`. -/
@[simp] theorem fstComplex_j₁ : fstComplex j₁ = 0 := by
  rw [← i₁_mul_i₂, fstComplex_mul, fstComplex_i₁, fstComplex_i₂, sndComplex_i₁, sndComplex_i₂]
  ring

/-- Second complex coordinate of `j₁` is `Complex.I`. -/
@[simp] theorem sndComplex_j₁ : sndComplex j₁ = Complex.I := by
  rw [← i₁_mul_i₂, sndComplex_mul, fstComplex_i₁, fstComplex_i₂, sndComplex_i₁, sndComplex_i₂]
  ring

/-- First complex coordinate of a real scalar `algebraMap ℝ Bicomplex r` is `(r : ℂ)`. -/
@[simp] theorem fstComplex_algebraMap_real (r : ℝ) :
    fstComplex (algebraMap ℝ Bicomplex r) = r := by
  rw [fstComplex, Multicomplex.reSucc_algebraMap]
  exact Complex.ext (by simp) (by simp)

/-- Second complex coordinate of a real scalar `algebraMap ℝ Bicomplex r` is `0`. -/
@[simp] theorem sndComplex_algebraMap_real (r : ℝ) :
    sndComplex (algebraMap ℝ Bicomplex r) = 0 := by
  rw [sndComplex, Multicomplex.imSucc_algebraMap, map_zero]

/-- First complex coordinate of a complex scalar `algebraMap ℂ Bicomplex z` is `z`. -/
@[simp] theorem fstComplex_algebraMap_complex (z : ℂ) :
    fstComplex (algebraMap ℂ Bicomplex z) = z := by
  rw [fstComplex, algebraMap_complex_eq, Multicomplex.reSucc_mkSucc, AlgEquiv.apply_symm_apply]

/-- Second complex coordinate of a complex scalar `algebraMap ℂ Bicomplex z` is `0`. -/
@[simp] theorem sndComplex_algebraMap_complex (z : ℂ) :
    sndComplex (algebraMap ℂ Bicomplex z) = 0 := by
  rw [sndComplex, algebraMap_complex_eq, Multicomplex.imSucc_mkSucc, map_zero]

/-- First complex coordinate of complex scalar multiplication. -/
@[simp] theorem fstComplex_complex_smul (c : ℂ) (s : Bicomplex) :
    fstComplex (c • s) = c * fstComplex s := by
  rw [Algebra.smul_def, fstComplex_mul, fstComplex_algebraMap_complex,
    sndComplex_algebraMap_complex, zero_mul, sub_zero]

/-- Second complex coordinate of complex scalar multiplication. -/
@[simp] theorem sndComplex_complex_smul (c : ℂ) (s : Bicomplex) :
    sndComplex (c • s) = c * sndComplex s := by
  rw [Algebra.smul_def, sndComplex_mul, fstComplex_algebraMap_complex,
    sndComplex_algebraMap_complex, zero_mul, add_zero]

/-- Complex scalar multiplication in the complex-pair representation. -/
@[simp] theorem mkComplex_complex_smul (c z₁ z₂ : ℂ) :
    c • mkComplex z₁ z₂ = mkComplex (c * z₁) (c * z₂) := by ext <;> simp

/-- Canonical `ℝ`-linear equivalence identifying `Bicomplex` with `ℂ × ℂ`. -/
noncomputable def complexPairEquiv : Bicomplex ≃ₗ[ℝ] ℂ × ℂ where
  toFun s := (fstComplex s, sndComplex s)
  invFun p := mkComplex p.1 p.2
  left_inv := mkComplex_fst_snd
  right_inv p := Prod.ext (fstComplex_mkComplex p.1 p.2) (sndComplex_mkComplex p.1 p.2)
  map_add' s t := Prod.ext (fstComplex_add s t) (sndComplex_add s t)
  map_smul' r s := Prod.ext (fstComplex_smul r s) (sndComplex_smul r s)

/-- Forward evaluation of `complexPairEquiv`. -/
@[simp] theorem complexPairEquiv_apply (s : Bicomplex) :
    complexPairEquiv s = (fstComplex s, sndComplex s) := rfl

/-- Inverse evaluation of `complexPairEquiv`. -/
@[simp] theorem complexPairEquiv_symm_apply (p : ℂ × ℂ) :
    complexPairEquiv.symm p = mkComplex p.1 p.2 := rfl

section SignedUnitDistinctness

private lemma ne_of_complex_ne {s t : Bicomplex}
    (h : fstComplex s ≠ fstComplex t ∨ sndComplex s ≠ sndComplex t) : s ≠ t := by
  intro hst
  subst hst
  rcases h with h | h <;> exact h rfl

/-- `-1 ≠ 1` in `Bicomplex`. -/
theorem neg_one_ne_one : (-1 : Bicomplex) ≠ 1 :=
  ne_of_complex_ne (Or.inl (by simp [Complex.ext_iff]; norm_num))

/-- `i₁ ≠ 1` in `Bicomplex`. -/
theorem i₁_ne_one : i₁ ≠ 1 := ne_of_complex_ne (Or.inl (by simp [Complex.ext_iff]))

/-- `-i₁ ≠ 1` in `Bicomplex`. -/
theorem neg_i₁_ne_one : -i₁ ≠ 1 := ne_of_complex_ne (Or.inl (by simp [Complex.ext_iff]))

/-- `i₂ ≠ 1` in `Bicomplex`. -/
theorem i₂_ne_one : i₂ ≠ 1 := ne_of_complex_ne (Or.inl (by simp))

/-- `-i₂ ≠ 1` in `Bicomplex`. -/
theorem neg_i₂_ne_one : -i₂ ≠ 1 := ne_of_complex_ne (Or.inl (by simp))

/-- `j₁ ≠ 1` in `Bicomplex`. -/
theorem j₁_ne_one : j₁ ≠ 1 := ne_of_complex_ne (Or.inl (by simp))

/-- `-j₁ ≠ 1` in `Bicomplex`. -/
theorem neg_j₁_ne_one : -j₁ ≠ 1 := ne_of_complex_ne (Or.inl (by simp))

/-- `i₁ ≠ -1` in `Bicomplex`. -/
theorem i₁_ne_neg_one : i₁ ≠ -1 := ne_of_complex_ne (Or.inl (by simp [Complex.ext_iff]))

/-- `-i₁ ≠ -1` in `Bicomplex`. -/
theorem neg_i₁_ne_neg_one : -i₁ ≠ -1 := ne_of_complex_ne (Or.inl (by simp [Complex.ext_iff]))

/-- `i₂ ≠ -1` in `Bicomplex`. -/
theorem i₂_ne_neg_one : i₂ ≠ -1 := ne_of_complex_ne (Or.inl (by simp))

/-- `-i₂ ≠ -1` in `Bicomplex`. -/
theorem neg_i₂_ne_neg_one : -i₂ ≠ -1 := ne_of_complex_ne (Or.inl (by simp))

/-- `j₁ ≠ -1` in `Bicomplex`. -/
theorem j₁_ne_neg_one : j₁ ≠ -1 := ne_of_complex_ne (Or.inl (by simp))

/-- `-j₁ ≠ -1` in `Bicomplex`. -/
theorem neg_j₁_ne_neg_one : -j₁ ≠ -1 := ne_of_complex_ne (Or.inl (by simp))

/-- `i₁ ≠ -i₁` in `Bicomplex`. -/
theorem i₁_ne_neg_i₁ : i₁ ≠ -i₁ :=
  ne_of_complex_ne (Or.inl (by simp [Complex.ext_iff]; norm_num))

/-- `i₁ ≠ -i₂` in `Bicomplex`. -/
theorem i₁_ne_neg_i₂ : i₁ ≠ -i₂ := ne_of_complex_ne (Or.inl (by simp))

/-- `-i₁ ≠ i₂` in `Bicomplex`. -/
theorem neg_i₁_ne_i₂ : -i₁ ≠ i₂ := ne_of_complex_ne (Or.inl (by simp))

/-- `-i₁ ≠ -i₂` in `Bicomplex`. -/
theorem neg_i₁_ne_neg_i₂ : -i₁ ≠ -i₂ := ne_of_complex_ne (Or.inl (by simp))

/-- `i₂ ≠ -i₂` in `Bicomplex`. -/
theorem i₂_ne_neg_i₂ : i₂ ≠ -i₂ :=
  ne_of_complex_ne (Or.inr (by simp [Complex.ext_iff]; norm_num))

/-- `j₁ ≠ -j₁` in `Bicomplex`. -/
theorem j₁_ne_neg_j₁ : j₁ ≠ -j₁ :=
  ne_of_complex_ne (Or.inr (by simp [Complex.ext_iff]; norm_num))

/-- `i₁ ≠ j₁` in `Bicomplex`. -/
theorem i₁_ne_j₁ : i₁ ≠ j₁ := ne_of_complex_ne (Or.inl (by simp))

/-- `i₁ ≠ -j₁` in `Bicomplex`. -/
theorem i₁_ne_neg_j₁ : i₁ ≠ -j₁ := ne_of_complex_ne (Or.inl (by simp))

/-- `-i₁ ≠ j₁` in `Bicomplex`. -/
theorem neg_i₁_ne_j₁ : -i₁ ≠ j₁ := ne_of_complex_ne (Or.inl (by simp))

/-- `-i₁ ≠ -j₁` in `Bicomplex`. -/
theorem neg_i₁_ne_neg_j₁ : -i₁ ≠ -j₁ := ne_of_complex_ne (Or.inl (by simp))

/-- `i₂ ≠ j₁` in `Bicomplex`. -/
theorem i₂_ne_j₁ : i₂ ≠ j₁ := ne_of_complex_ne (Or.inr (by simp [Complex.ext_iff]))

/-- `i₂ ≠ -j₁` in `Bicomplex`. -/
theorem i₂_ne_neg_j₁ : i₂ ≠ -j₁ := ne_of_complex_ne (Or.inr (by simp [Complex.ext_iff]))

/-- `-i₂ ≠ j₁` in `Bicomplex`. -/
theorem neg_i₂_ne_j₁ : -i₂ ≠ j₁ := ne_of_complex_ne (Or.inr (by simp [Complex.ext_iff]))

/-- `-i₂ ≠ -j₁` in `Bicomplex`. -/
theorem neg_i₂_ne_neg_j₁ : -i₂ ≠ -j₁ := ne_of_complex_ne (Or.inr (by simp [Complex.ext_iff]))

/-- The eight signed units `{1, -1, i₁, -i₁, i₂, -i₂, j₁, -j₁}` are pairwise distinct. -/
theorem signedUnits_nodup : ([1, -1, i₁, -i₁, i₂, -i₂, j₁, -j₁] : List Bicomplex).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨neg_one_ne_one.symm, i₁_ne_one.symm, neg_i₁_ne_one.symm, i₂_ne_one.symm,
      neg_i₂_ne_one.symm, j₁_ne_one.symm, neg_j₁_ne_one.symm⟩,
    ⟨i₁_ne_neg_one.symm, neg_i₁_ne_neg_one.symm, i₂_ne_neg_one.symm, neg_i₂_ne_neg_one.symm,
      j₁_ne_neg_one.symm, neg_j₁_ne_neg_one.symm⟩,
    ⟨i₁_ne_neg_i₁, i₁_ne_i₂, i₁_ne_neg_i₂, i₁_ne_j₁, i₁_ne_neg_j₁⟩,
    ⟨neg_i₁_ne_i₂, neg_i₁_ne_neg_i₂, neg_i₁_ne_j₁, neg_i₁_ne_neg_j₁⟩,
    ⟨i₂_ne_neg_i₂, i₂_ne_j₁, i₂_ne_neg_j₁⟩,
    ⟨neg_i₂_ne_j₁, neg_i₂_ne_neg_j₁⟩,
    j₁_ne_neg_j₁⟩

end SignedUnitDistinctness

end ComplexRepresentation

section RealRepresentation

/-- Constructor forming `x₁ + x_{i₁} i₁ + x_{i₂} i₂ + x_{j₁} j₁` from four real numbers. -/
noncomputable def mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) : Bicomplex :=
  algebraMap ℝ Bicomplex x₁ + xi₁ • i₁ + xi₂ • i₂ + xj₁ • j₁

/-- Real four-tuple coordinate map `Bicomplex → EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def realCoords (s : Bicomplex) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(fstComplex s).re, (fstComplex s).im, (sndComplex s).re, (sndComplex s).im]

private lemma mkReal_eq_mkComplex (x₁ xi₁ xi₂ xj₁ : ℝ) :
    mkReal x₁ xi₁ xi₂ xj₁ = mkComplex ⟨x₁, xi₁⟩ ⟨xi₂, xj₁⟩ := by
  have hc1 : algebraMap ℂ Bicomplex ⟨x₁, xi₁⟩ = algebraMap ℝ Bicomplex x₁ + xi₁ • i₁ :=
    Multicomplex.complexToMulticomplex_re_add_im 1 ⟨x₁, xi₁⟩
  have hc2 : algebraMap ℂ Bicomplex ⟨xi₂, xj₁⟩ = algebraMap ℝ Bicomplex xi₂ + xj₁ • i₁ :=
    Multicomplex.complexToMulticomplex_re_add_im 1 ⟨xi₂, xj₁⟩
  rw [mkComplex, hc1, hc2, mkReal, add_mul, smul_mul_assoc, Algebra.smul_def, Algebra.smul_def,
    i₁_mul_i₂, add_assoc]

/-- Coordinate `0` (real part) of `realCoords s`. -/
@[simp] theorem realCoords_apply_zero (s : Bicomplex) : realCoords s 0 = (fstComplex s).re := rfl

/-- Coordinate `1` (`i₁`-component) of `realCoords s`. -/
@[simp] theorem realCoords_apply_one (s : Bicomplex) : realCoords s 1 = (fstComplex s).im := rfl

/-- Coordinate `2` (`i₂`-component) of `realCoords s`. -/
@[simp] theorem realCoords_apply_two (s : Bicomplex) : realCoords s 2 = (sndComplex s).re := rfl

/-- Coordinate `3` (`j₁`-component) of `realCoords s`. -/
@[simp] theorem realCoords_apply_three (s : Bicomplex) : realCoords s 3 = (sndComplex s).im := rfl

/-- Real coordinates of `mkReal x₁ xi₁ xi₂ xj₁`. -/
@[simp] theorem realCoords_mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) :
    realCoords (mkReal x₁ xi₁ xi₂ xj₁) = !₂[x₁, xi₁, xi₂, xj₁] := by
  rw [mkReal_eq_mkComplex]
  ext k
  fin_cases k <;> simp

/-- Reconstructing a bicomplex number from its four real coordinates yields `s`. -/
theorem mkReal_realCoords (s : Bicomplex) :
    mkReal (realCoords s 0) (realCoords s 1) (realCoords s 2) (realCoords s 3) = s := by
  rw [mkReal_eq_mkComplex]
  simp

/-- Real coordinates of `0`. -/
@[simp] theorem realCoords_zero : realCoords 0 = 0 := by ext k; fin_cases k <;> simp

/-- Real coordinates of `1`. -/
@[simp] theorem realCoords_one : realCoords 1 = !₂[1, 0, 0, 0] := by ext k; fin_cases k <;> simp

/-- Real coordinates of a sum. -/
@[simp] theorem realCoords_add (s t : Bicomplex) :
    realCoords (s + t) = realCoords s + realCoords t := by
  ext k; fin_cases k <;> simp

/-- Real coordinates of a negation. -/
@[simp] theorem realCoords_neg (s : Bicomplex) : realCoords (-s) = -realCoords s := by
  ext k; fin_cases k <;> simp

/-- Real coordinates of a difference. -/
@[simp] theorem realCoords_sub (s t : Bicomplex) :
    realCoords (s - t) = realCoords s - realCoords t := by
  ext k; fin_cases k <;> simp

/-- Real coordinates of real scalar multiplication. -/
@[simp] theorem realCoords_smul (r : ℝ) (s : Bicomplex) :
    realCoords (r • s) = r • realCoords s := by
  ext k; fin_cases k <;> simp

/-- Real coordinates of `i₁`. -/
@[simp] theorem realCoords_i₁ : realCoords i₁ = !₂[0, 1, 0, 0] := by ext k; fin_cases k <;> simp

/-- Real coordinates of `i₂`. -/
@[simp] theorem realCoords_i₂ : realCoords i₂ = !₂[0, 0, 1, 0] := by ext k; fin_cases k <;> simp

/-- Real coordinates of `j₁`. -/
@[simp] theorem realCoords_j₁ : realCoords j₁ = !₂[0, 0, 0, 1] := by ext k; fin_cases k <;> simp

/-- Extensionality for bicomplex numbers via `realCoords`. -/
theorem ext_realCoords {s t : Bicomplex} (h : realCoords s = realCoords t) : s = t := by
  rw [← mkReal_realCoords s, ← mkReal_realCoords t, h]

/-- Canonical `ℝ`-linear equivalence between `Bicomplex` and `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def realVecEquiv : Bicomplex ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := realCoords
  invFun v := mkReal (v 0) (v 1) (v 2) (v 3)
  left_inv := mkReal_realCoords
  right_inv v := by
    rw [realCoords_mkReal]
    ext k
    fin_cases k <;> rfl
  map_add' := realCoords_add
  map_smul' := realCoords_smul

/-- Forward evaluation of `realVecEquiv`. -/
@[simp] theorem realVecEquiv_apply (s : Bicomplex) : realVecEquiv s = realCoords s := rfl

/-- Inverse evaluation of `realVecEquiv`. -/
@[simp] theorem realVecEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 4)) :
    realVecEquiv.symm v = mkReal (v 0) (v 1) (v 2) (v 3) := rfl

end RealRepresentation

section HyperbolicSubalgebra

/-- The `ℝ`-subalgebra `𝔻(j₁)` of hyperbolic numbers inside `Bicomplex`. -/
def hyperbolicSubalgebra : Subalgebra ℝ Bicomplex :=
  Multicomplex.multiperplex ℝ 2

private lemma totalConj_mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) :
    Multicomplex.totalConj ℝ 2 (mkReal x₁ xi₁ xi₂ xj₁) = mkReal x₁ (-xi₁) (-xi₂) xj₁ := by
  have hi₁ : Multicomplex.totalConj ℝ 2 i₁ = -i₁ := Multicomplex.totalConj_unit 2 0
  have hi₂ : Multicomplex.totalConj ℝ 2 i₂ = -i₂ := Multicomplex.totalConj_unit 2 1
  have hj₁ : Multicomplex.totalConj ℝ 2 j₁ = j₁ := by
    rw [← i₁_mul_i₂, map_mul, hi₁, hi₂]; ring
  rw [mkReal, mkReal, map_add, map_add, map_add, AlgEquiv.commutes, map_smul, map_smul, map_smul,
    hi₁, hi₂, hj₁]
  simp only [smul_neg, neg_smul]

/-- Membership in `hyperbolicSubalgebra` in terms of real four-tuple coordinates. -/
theorem mem_hyperbolicSubalgebra_iff_realCoords (s : Bicomplex) :
    s ∈ hyperbolicSubalgebra ↔ realCoords s 1 = 0 ∧ realCoords s 2 = 0 := by
  rw [hyperbolicSubalgebra, Multicomplex.mem_multiperplex_iff]
  have hs : s = mkReal (realCoords s 0) (realCoords s 1) (realCoords s 2) (realCoords s 3) :=
    (mkReal_realCoords s).symm
  constructor
  · intro h
    have hc := congrArg realCoords h
    conv_lhs at hc => rw [hs, totalConj_mkReal, realCoords_mkReal]
    conv_rhs at hc => rw [hs, realCoords_mkReal]
    have h1 : -realCoords s 1 = realCoords s 1 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hc
    have h2 : -realCoords s 2 = realCoords s 2 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hc
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    conv_lhs => rw [hs, totalConj_mkReal, h1, h2, neg_zero]
    conv_rhs => rw [hs, h1, h2]

/-- Characterization of `hyperbolicSubalgebra` as `{x + y • j₁ | x, y ∈ ℝ}`. -/
theorem mem_hyperbolicSubalgebra_iff (s : Bicomplex) :
    s ∈ hyperbolicSubalgebra ↔ ∃ x y : ℝ, s = algebraMap ℝ Bicomplex x + y • j₁ := by
  rw [mem_hyperbolicSubalgebra_iff_realCoords]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨realCoords s 0, realCoords s 3, ?_⟩
    conv_lhs => rw [← mkReal_realCoords s, h1, h2, mkReal, zero_smul, add_zero, zero_smul, add_zero]
  · rintro ⟨x, y, rfl⟩
    have hxy : algebraMap ℝ Bicomplex x + y • j₁ = mkReal x 0 0 y := by
      rw [mkReal, zero_smul, add_zero, zero_smul, add_zero]
    rw [hxy, realCoords_mkReal]
    simp

end HyperbolicSubalgebra

section IdempotentRepresentation

/-- First canonical idempotent `e₁ = (1 + j₁) / 2` of `Bicomplex`. -/
noncomputable def e₁ : Bicomplex := Multicomplex.canonIdem ℝ 1 0

/-- Second canonical idempotent `e₂ = (1 - j₁) / 2` of `Bicomplex`. -/
noncomputable def e₂ : Bicomplex := Multicomplex.canonIdem ℝ 1 1

private lemma e₁_eq_stdGamma : e₁ = Multicomplex.stdGamma ℝ 0 := by
  have h0 : (0 : Fin (2 ^ 1)) = Multicomplex.finTwoPowEquiv 0 (Sum.inl 0) := rfl
  rw [e₁, h0, Multicomplex.canonIdem_succ_inl, Multicomplex.canonIdem_zero, map_one, one_mul]

private lemma e₂_eq_stdGammaConj : e₂ = Multicomplex.stdGammaConj ℝ 0 := by
  have h1 : (1 : Fin (2 ^ 1)) = Multicomplex.finTwoPowEquiv 0 (Sum.inr 0) := rfl
  rw [e₂, h1, Multicomplex.canonIdem_succ_inr, Multicomplex.canonIdem_zero, map_one, one_mul]

/-- Explicit formula `e₁ = (2 : ℝ)⁻¹ • (1 + j₁)`. -/
theorem e₁_def : e₁ = (2 : ℝ)⁻¹ • (1 + j₁) := by
  rw [e₁_eq_stdGamma, Multicomplex.stdGamma_def, invOf_eq_inv]
  rfl

/-- Explicit formula `e₂ = (2 : ℝ)⁻¹ • (1 - j₁)`. -/
theorem e₂_def : e₂ = (2 : ℝ)⁻¹ • (1 - j₁) := by
  rw [e₂_eq_stdGammaConj, Multicomplex.stdGammaConj_def, invOf_eq_inv]
  rfl

/-- Self-multiplication `e₁ * e₁ = e₁`. -/
@[simp] theorem e₁_mul_e₁ : e₁ * e₁ = e₁ := Multicomplex.canonIdem_mul_self (R := ℝ) 1 0

/-- Idempotence `e₁ ^ 2 = e₁`. -/
@[simp] theorem e₁_sq : e₁ ^ 2 = e₁ := by rw [sq, e₁_mul_e₁]

/-- Self-multiplication `e₂ * e₂ = e₂`. -/
@[simp] theorem e₂_mul_e₂ : e₂ * e₂ = e₂ := Multicomplex.canonIdem_mul_self (R := ℝ) 1 1

/-- Idempotence `e₂ ^ 2 = e₂`. -/
@[simp] theorem e₂_sq : e₂ ^ 2 = e₂ := by rw [sq, e₂_mul_e₂]

/-- Completeness `e₁ + e₂ = 1`. -/
@[simp] theorem e₁_add_e₂ : e₁ + e₂ = 1 := by
  simpa [e₁, e₂, Fin.sum_univ_two] using Multicomplex.sum_canonIdem (R := ℝ) 1

/-- Completeness `e₂ + e₁ = 1`. -/
@[simp] theorem e₂_add_e₁ : e₂ + e₁ = 1 := by rw [add_comm, e₁_add_e₂]

/-- Orthogonality `e₁ * e₂ = 0`. -/
@[simp] theorem e₁_mul_e₂ : e₁ * e₂ = 0 := Multicomplex.canonIdem_mul_of_ne (R := ℝ) 1 (by decide)

/-- Orthogonality `e₂ * e₁ = 0`. -/
@[simp] theorem e₂_mul_e₁ : e₂ * e₁ = 0 := Multicomplex.canonIdem_mul_of_ne (R := ℝ) 1 (by decide)

/-- `e₁` is nonzero. -/
@[simp] theorem e₁_ne_zero : e₁ ≠ 0 := Multicomplex.canonIdem_ne_zero (R := ℝ) 1 0

/-- `e₂` is nonzero. -/
@[simp] theorem e₂_ne_zero : e₂ ≠ 0 := Multicomplex.canonIdem_ne_zero (R := ℝ) 1 1

/-- `e₁` and `e₂` are distinct. -/
@[simp] theorem e₁_ne_e₂ : e₁ ≠ e₂ :=
  (Multicomplex.canonIdem_injective (R := ℝ) 1).ne (by decide)

/-- First complex coordinate of `e₁`. -/
@[simp] theorem fstComplex_e₁ : fstComplex e₁ = 2⁻¹ := by
  rw [e₁_def, fstComplex_smul, fstComplex_add, fstComplex_one, fstComplex_j₁, add_zero,
    Complex.real_smul, mul_one]
  norm_num

/-- Second complex coordinate of `e₁`. -/
@[simp] theorem sndComplex_e₁ : sndComplex e₁ = 2⁻¹ * Complex.I := by
  rw [e₁_def, sndComplex_smul, sndComplex_add, sndComplex_one, sndComplex_j₁, zero_add,
    Complex.real_smul]
  norm_num

/-- First complex coordinate of `e₂`. -/
@[simp] theorem fstComplex_e₂ : fstComplex e₂ = 2⁻¹ := by
  rw [e₂_def, fstComplex_smul, fstComplex_sub, fstComplex_one, fstComplex_j₁, sub_zero,
    Complex.real_smul, mul_one]
  norm_num

/-- Second complex coordinate of `e₂`. -/
@[simp] theorem sndComplex_e₂ : sndComplex e₂ = -(2⁻¹ * Complex.I) := by
  rw [e₂_def, sndComplex_smul, sndComplex_sub, sndComplex_one, sndComplex_j₁, zero_sub,
    Complex.real_smul]
  norm_num

/-- First idempotent component `z_{e₁}` of a bicomplex number `s`. -/
noncomputable def idemComp₁ (s : Bicomplex) : ℂ := Multicomplex.projℂ 1 0 s

/-- Second idempotent component `z_{e₂}` of a bicomplex number `s`. -/
noncomputable def idemComp₂ (s : Bicomplex) : ℂ := Multicomplex.projℂ 1 1 s

/-- Constructor forming `w₁ * e₁ + w₂ * e₂` from two complex numbers `w₁, w₂ : ℂ`. -/
noncomputable def mkIdem (w₁ w₂ : ℂ) : Bicomplex :=
  algebraMap ℂ Bicomplex w₁ * e₁ + algebraMap ℂ Bicomplex w₂ * e₂

/-- First idempotent component of `0`. -/
@[simp] theorem idemComp₁_zero : idemComp₁ 0 = 0 := map_zero _

/-- Second idempotent component of `0`. -/
@[simp] theorem idemComp₂_zero : idemComp₂ 0 = 0 := map_zero _

/-- First idempotent component of `1`. -/
@[simp] theorem idemComp₁_one : idemComp₁ 1 = 1 := map_one _

/-- Second idempotent component of `1`. -/
@[simp] theorem idemComp₂_one : idemComp₂ 1 = 1 := map_one _

/-- First idempotent component of a sum. -/
@[simp] theorem idemComp₁_add (s t : Bicomplex) :
    idemComp₁ (s + t) = idemComp₁ s + idemComp₁ t := map_add _ s t

/-- Second idempotent component of a sum. -/
@[simp] theorem idemComp₂_add (s t : Bicomplex) :
    idemComp₂ (s + t) = idemComp₂ s + idemComp₂ t := map_add _ s t

/-- First idempotent component of a negation. -/
@[simp] theorem idemComp₁_neg (s : Bicomplex) : idemComp₁ (-s) = -idemComp₁ s := map_neg _ s

/-- Second idempotent component of a negation. -/
@[simp] theorem idemComp₂_neg (s : Bicomplex) : idemComp₂ (-s) = -idemComp₂ s := map_neg _ s

/-- First idempotent component of a difference. -/
@[simp] theorem idemComp₁_sub (s t : Bicomplex) :
    idemComp₁ (s - t) = idemComp₁ s - idemComp₁ t := map_sub _ s t

/-- Second idempotent component of a difference. -/
@[simp] theorem idemComp₂_sub (s t : Bicomplex) :
    idemComp₂ (s - t) = idemComp₂ s - idemComp₂ t := map_sub _ s t

/-- First idempotent component of real scalar multiplication. -/
@[simp] theorem idemComp₁_smul (r : ℝ) (s : Bicomplex) :
    idemComp₁ (r • s) = r • idemComp₁ s := by
  rw [← Multicomplex.coe_smul r s, idemComp₁, map_smul, smul_eq_mul]; rfl

/-- Second idempotent component of real scalar multiplication. -/
@[simp] theorem idemComp₂_smul (r : ℝ) (s : Bicomplex) :
    idemComp₂ (r • s) = r • idemComp₂ s := by
  rw [← Multicomplex.coe_smul r s, idemComp₂, map_smul, smul_eq_mul]; rfl

/-- First idempotent component of complex scalar multiplication. -/
@[simp] theorem idemComp₁_complex_smul (c : ℂ) (s : Bicomplex) :
    idemComp₁ (c • s) = c * idemComp₁ s := by
  rw [idemComp₁, map_smul, smul_eq_mul]; rfl

/-- Second idempotent component of complex scalar multiplication. -/
@[simp] theorem idemComp₂_complex_smul (c : ℂ) (s : Bicomplex) :
    idemComp₂ (c • s) = c * idemComp₂ s := by
  rw [idemComp₂, map_smul, smul_eq_mul]; rfl

/-- First idempotent component of a product. -/
@[simp] theorem idemComp₁_mul (s t : Bicomplex) :
    idemComp₁ (s * t) = idemComp₁ s * idemComp₁ t := map_mul _ s t

/-- Second idempotent component of a product. -/
@[simp] theorem idemComp₂_mul (s t : Bicomplex) :
    idemComp₂ (s * t) = idemComp₂ s * idemComp₂ t := map_mul _ s t

/-- First idempotent component of `e₁` is `1`. -/
@[simp] theorem idemComp₁_e₁ : idemComp₁ e₁ = 1 := by simp [idemComp₁, e₁]

/-- Second idempotent component of `e₁` is `0`. -/
@[simp] theorem idemComp₂_e₁ : idemComp₂ e₁ = 0 := by simp [idemComp₂, e₁]

/-- First idempotent component of `e₂` is `0`. -/
@[simp] theorem idemComp₁_e₂ : idemComp₁ e₂ = 0 := by simp [idemComp₁, e₂]

/-- Second idempotent component of `e₂` is `1`. -/
@[simp] theorem idemComp₂_e₂ : idemComp₂ e₂ = 1 := by simp [idemComp₂, e₂]

/-- First idempotent component of a real scalar `algebraMap ℝ Bicomplex r` is `(r : ℂ)`. -/
@[simp] theorem idemComp₁_algebraMap_real (r : ℝ) : idemComp₁ (algebraMap ℝ Bicomplex r) = r :=
  AlgHom.commutes (Multicomplex.projℂ 1 0) r

/-- Second idempotent component of a real scalar `algebraMap ℝ Bicomplex r` is `(r : ℂ)`. -/
@[simp] theorem idemComp₂_algebraMap_real (r : ℝ) : idemComp₂ (algebraMap ℝ Bicomplex r) = r :=
  AlgHom.commutes (Multicomplex.projℂ 1 1) r

/-- First idempotent component of a complex scalar `algebraMap ℂ Bicomplex z` is `z`. -/
@[simp] theorem idemComp₁_algebraMap_complex (z : ℂ) : idemComp₁ (algebraMap ℂ Bicomplex z) = z :=
  Multicomplex.projℂ_complexToMulticomplex 1 0 z

/-- Second idempotent component of a complex scalar `algebraMap ℂ Bicomplex z` is `z`. -/
@[simp] theorem idemComp₂_algebraMap_complex (z : ℂ) : idemComp₂ (algebraMap ℂ Bicomplex z) = z :=
  Multicomplex.projℂ_complexToMulticomplex 1 1 z

/-- First idempotent component of `i₁` is `Complex.I`. -/
@[simp] theorem idemComp₁_i₁ : idemComp₁ i₁ = Complex.I :=
  Multicomplex.projℂ_complexToMulticomplex 1 0 Complex.I

/-- Second idempotent component of `i₁` is `Complex.I`. -/
@[simp] theorem idemComp₂_i₁ : idemComp₂ i₁ = Complex.I :=
  Multicomplex.projℂ_complexToMulticomplex 1 1 Complex.I

/-- First idempotent component of `i₂` is `-Complex.I`. -/
@[simp] theorem idemComp₁_i₂ : idemComp₁ i₂ = -Complex.I := by
  have hmul : i₂ * e₁ = (-i₁) * e₁ := by
    rw [e₁_def, mul_smul_comm, mul_smul_comm, mul_add, mul_one, i₂_mul_j₁, neg_mul, mul_add,
      mul_one, i₁_mul_j₁, neg_add, neg_neg, add_comm]
  exact by simpa using congrArg idemComp₁ hmul

/-- Second idempotent component of `i₂` is `Complex.I`. -/
@[simp] theorem idemComp₂_i₂ : idemComp₂ i₂ = Complex.I := by
  have hmul : i₂ * e₂ = i₁ * e₂ := by
    rw [e₂_def, mul_smul_comm, mul_smul_comm, mul_sub, mul_one, i₂_mul_j₁, mul_sub, mul_one,
      i₁_mul_j₁]
    simp only [sub_neg_eq_add, add_comm]
  exact by simpa using congrArg idemComp₂ hmul

/-- First idempotent component of `j₁` is `1`. -/
@[simp] theorem idemComp₁_j₁ : idemComp₁ j₁ = 1 := by
  rw [← i₁_mul_i₂, idemComp₁_mul, idemComp₁_i₁, idemComp₁_i₂]; norm_num

/-- Second idempotent component of `j₁` is `-1`. -/
@[simp] theorem idemComp₂_j₁ : idemComp₂ j₁ = -1 := by
  rw [← i₁_mul_i₂, idemComp₂_mul, idemComp₂_i₁, idemComp₂_i₂]; norm_num

/-- First idempotent component of `mkComplex z₁ z₂` is `z₁ - z₂ * Complex.I`. -/
@[simp] theorem idemComp₁_mkComplex (z₁ z₂ : ℂ) :
    idemComp₁ (mkComplex z₁ z₂) = z₁ - z₂ * Complex.I := by
  simp [mkComplex, sub_eq_add_neg]

/-- Second idempotent component of `mkComplex z₁ z₂` is `z₁ + z₂ * Complex.I`. -/
@[simp] theorem idemComp₂_mkComplex (z₁ z₂ : ℂ) :
    idemComp₂ (mkComplex z₁ z₂) = z₁ + z₂ * Complex.I := by
  simp [mkComplex]

/-- First idempotent component of `mkIdem w₁ w₂` is `w₁`. -/
@[simp] theorem idemComp₁_mkIdem (w₁ w₂ : ℂ) : idemComp₁ (mkIdem w₁ w₂) = w₁ := by
  simp [mkIdem]

/-- Second idempotent component of `mkIdem w₁ w₂` is `w₂`. -/
@[simp] theorem idemComp₂_mkIdem (w₁ w₂ : ℂ) : idemComp₂ (mkIdem w₁ w₂) = w₂ := by
  simp [mkIdem]

/-- Reconstructing a bicomplex number from `idemComp₁ s` and `idemComp₂ s` yields `s`. -/
@[simp] theorem mkIdem_idemComp (s : Bicomplex) : mkIdem (idemComp₁ s) (idemComp₂ s) = s := by
  have hs : s = ∑ k : Fin 2, Multicomplex.projℂ 1 k s • Multicomplex.canonIdem ℝ 1 k :=
    Multicomplex.canonIdem_repr 1 s
  rw [Fin.sum_univ_two] at hs
  change s = idemComp₁ s • e₁ + idemComp₂ s • e₂ at hs
  rw [Algebra.smul_def, Algebra.smul_def] at hs
  exact hs.symm

/-- Multiplying `s` by `e₁` extracts its first idempotent component. -/
theorem mul_e₁ (s : Bicomplex) : s * e₁ = algebraMap ℂ Bicomplex (idemComp₁ s) * e₁ := by
  calc s * e₁
      = mkIdem (idemComp₁ s) (idemComp₂ s) * e₁ := by rw [mkIdem_idemComp]
    _ = algebraMap ℂ Bicomplex (idemComp₁ s) * e₁ := by
        rw [mkIdem, add_mul, mul_assoc, e₁_mul_e₁, mul_assoc, e₂_mul_e₁, mul_zero, add_zero]

/-- Multiplying `s` by `e₂` extracts its second idempotent component. -/
theorem mul_e₂ (s : Bicomplex) : s * e₂ = algebraMap ℂ Bicomplex (idemComp₂ s) * e₂ := by
  calc s * e₂
      = mkIdem (idemComp₁ s) (idemComp₂ s) * e₂ := by rw [mkIdem_idemComp]
    _ = algebraMap ℂ Bicomplex (idemComp₂ s) * e₂ := by
        rw [mkIdem, add_mul, mul_assoc, e₁_mul_e₂, mul_zero, zero_add, mul_assoc, e₂_mul_e₂]

/-- Idempotent representation `s = idemComp₁ s * e₁ + idemComp₂ s * e₂`. -/
theorem idem_repr (s : Bicomplex) :
    s = algebraMap ℂ Bicomplex (idemComp₁ s) * e₁ + algebraMap ℂ Bicomplex (idemComp₂ s) * e₂ :=
  (mkIdem_idemComp s).symm

/-- Extensionality for bicomplex numbers via `idemComp₁` and `idemComp₂`. -/
theorem ext_idemComp {s t : Bicomplex}
    (h₁ : idemComp₁ s = idemComp₁ t) (h₂ : idemComp₂ s = idemComp₂ t) : s = t := by
  rw [← mkIdem_idemComp s, ← mkIdem_idemComp t, h₁, h₂]

/-- `mkIdem 0 0` equals `0`. -/
@[simp] theorem mkIdem_zero : mkIdem 0 0 = 0 := by apply ext_idemComp <;> simp

/-- `mkIdem 1 1` equals `1`. -/
@[simp] theorem mkIdem_one : mkIdem 1 1 = 1 := by apply ext_idemComp <;> simp

/-- Addition in the idempotent representation. -/
@[simp] theorem mkIdem_add (w₁ w₂ u₁ u₂ : ℂ) :
    mkIdem w₁ w₂ + mkIdem u₁ u₂ = mkIdem (w₁ + u₁) (w₂ + u₂) := by
  apply ext_idemComp <;> simp

/-- Negation in the idempotent representation. -/
@[simp] theorem mkIdem_neg (w₁ w₂ : ℂ) : -mkIdem w₁ w₂ = mkIdem (-w₁) (-w₂) := by
  apply ext_idemComp <;> simp

/-- Subtraction in the idempotent representation. -/
@[simp] theorem mkIdem_sub (w₁ w₂ u₁ u₂ : ℂ) :
    mkIdem w₁ w₂ - mkIdem u₁ u₂ = mkIdem (w₁ - u₁) (w₂ - u₂) := by
  apply ext_idemComp <;> simp

/-- Real scalar multiplication in the idempotent representation. -/
@[simp] theorem mkIdem_smul (r : ℝ) (w₁ w₂ : ℂ) :
    r • mkIdem w₁ w₂ = mkIdem (r • w₁) (r • w₂) := by
  apply ext_idemComp <;> simp

/-- Complex scalar multiplication in the idempotent representation. -/
@[simp] theorem mkIdem_complex_smul (c w₁ w₂ : ℂ) :
    c • mkIdem w₁ w₂ = mkIdem (c * w₁) (c * w₂) := by
  apply ext_idemComp <;> simp

/-- Componentwise multiplication in the idempotent representation. -/
@[simp] theorem mkIdem_mul (w₁ w₂ u₁ u₂ : ℂ) :
    mkIdem w₁ w₂ * mkIdem u₁ u₂ = mkIdem (w₁ * u₁) (w₂ * u₂) := by
  apply ext_idemComp <;> simp

/-- A bicomplex number is zero iff both of its idempotent components vanish. -/
theorem eq_zero_iff_idemComp (s : Bicomplex) : s = 0 ↔ idemComp₁ s = 0 ∧ idemComp₂ s = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩; exact ext_idemComp (by simp [h1]) (by simp [h2])

/-- Canonical `ℂ`-algebra isomorphism `Bicomplex ≃ₐ[ℂ] ℂ × ℂ` via idempotent components. -/
noncomputable def idemPairEquiv : Bicomplex ≃ₐ[ℂ] ℂ × ℂ where
  toFun s := (idemComp₁ s, idemComp₂ s)
  invFun p := mkIdem p.1 p.2
  left_inv := mkIdem_idemComp
  right_inv p := Prod.ext (idemComp₁_mkIdem p.1 p.2) (idemComp₂_mkIdem p.1 p.2)
  map_mul' s t := Prod.ext (idemComp₁_mul s t) (idemComp₂_mul s t)
  map_add' s t := Prod.ext (idemComp₁_add s t) (idemComp₂_add s t)
  commutes' z := Prod.ext (idemComp₁_algebraMap_complex z) (idemComp₂_algebraMap_complex z)

/-- Forward evaluation of `idemPairEquiv`. -/
@[simp] theorem idemPairEquiv_apply (s : Bicomplex) :
    idemPairEquiv s = (idemComp₁ s, idemComp₂ s) := rfl

/-- Inverse evaluation of `idemPairEquiv`. -/
@[simp] theorem idemPairEquiv_symm_apply (p : ℂ × ℂ) :
    idemPairEquiv.symm p = mkIdem p.1 p.2 := rfl

end IdempotentRepresentation

section Invertibility

/-- Invertibility criterion for bicomplex numbers: `s` is a unit iff both `idemComp₁ s` and
`idemComp₂ s` are nonzero. -/
theorem isUnit_iff_idemComp_ne_zero (s : Bicomplex) :
    IsUnit s ↔ idemComp₁ s ≠ 0 ∧ idemComp₂ s ≠ 0 := by
  have h : IsUnit s ↔ ∀ k : Fin 2, Multicomplex.projℂ 1 k s ≠ 0 :=
    Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 s
  rw [h, Fin.forall_fin_two]; rfl

/-- Non-invertibility criterion for bicomplex numbers: `s` is not a unit iff at least one of
`idemComp₁ s` or `idemComp₂ s` is zero. -/
theorem not_isUnit_iff_idemComp_eq_zero (s : Bicomplex) :
    ¬ IsUnit s ↔ idemComp₁ s = 0 ∨ idemComp₂ s = 0 := by
  rw [isUnit_iff_idemComp_ne_zero, not_and_or, not_not, not_not]

/-- Explicit inverse of a unit `s : Bicomplex` in the idempotent representation. -/
theorem ringInverse_eq_mkIdem_of_isUnit {s : Bicomplex} (hs : IsUnit s) :
    Ring.inverse s = mkIdem (idemComp₁ s)⁻¹ (idemComp₂ s)⁻¹ := by
  have hproj : ∀ k : Fin (2 ^ 1), Multicomplex.projℂ 1 k s ≠ 0 :=
    (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 s).mp hs
  have hinv : Ring.inverse s =
      ∑ k : Fin 2, (Multicomplex.projℂ 1 k s)⁻¹ • Multicomplex.canonIdem ℝ 1 k :=
    Multicomplex.ringInverse_eq_sum_canonIdem 1 hproj
  rw [hinv, Fin.sum_univ_two]
  change (idemComp₁ s)⁻¹ • e₁ + (idemComp₂ s)⁻¹ • e₂ = mkIdem (idemComp₁ s)⁻¹ (idemComp₂ s)⁻¹
  rw [Algebra.smul_def, Algebra.smul_def, mkIdem]

/-- Non-degenerate structural witness for `Bicomplex`: `ℝ`-dimension `4`, `ℂ`-dimension `2`,
nontrivial zero-divisor relation `e₁ * e₂ = 0`, non-invertibility of `1 + j₁`, invertibility and
explicit inverse of `2 + j₁`, and proper containment of `hyperbolicSubalgebra`. -/
theorem bicomplex_structure_witness :
    Module.finrank ℝ Bicomplex = 4 ∧
      Module.finrank ℂ Bicomplex = 2 ∧
      (e₁ * e₂ = 0 ∧ e₁ ≠ 0 ∧ e₂ ≠ 0) ∧
      ¬ IsUnit (1 + j₁) ∧
      (IsUnit (2 + j₁) ∧ Ring.inverse (2 + j₁) = mkIdem (3⁻¹ : ℂ) 1) ∧
      (1 + j₁ ∈ hyperbolicSubalgebra ∧ i₁ ∉ hyperbolicSubalgebra) := by
  have hrdim : Module.finrank ℝ Bicomplex = 4 := by
    simpa using Multicomplex.finrank_eq_two_pow (R := ℝ) 2
  have hcdim : Module.finrank ℂ Bicomplex = 2 := by
    simpa using Multicomplex.finrank_complex_eq_two_pow 1
  have hnonunit : ¬ IsUnit (1 + j₁) := by
    rw [not_isUnit_iff_idemComp_eq_zero]; right; simp
  have h2 : (2 : Bicomplex) = algebraMap ℂ Bicomplex 2 :=
    (map_ofNat (algebraMap ℂ Bicomplex) 2).symm
  have hunit2j : IsUnit (2 + j₁) := by
    rw [isUnit_iff_idemComp_ne_zero, h2]; simp; constructor <;> norm_num
  have hinv2j : Ring.inverse (2 + j₁) = mkIdem (3⁻¹ : ℂ) 1 := by
    rw [ringInverse_eq_mkIdem_of_isUnit hunit2j, h2]; simp; norm_num
  have hhyp1 : 1 + j₁ ∈ hyperbolicSubalgebra :=
    (mem_hyperbolicSubalgebra_iff _).mpr ⟨1, 1, by simp⟩
  have hhyp2 : i₁ ∉ hyperbolicSubalgebra := by
    rw [mem_hyperbolicSubalgebra_iff_realCoords]; simp
  exact ⟨hrdim, hcdim, ⟨e₁_mul_e₂, e₁_ne_zero, e₂_ne_zero⟩, hnonunit, ⟨hunit2j, hinv2j⟩,
    ⟨hhyp1, hhyp2⟩⟩

end Invertibility

end Papers.arxiv_2207_06636
