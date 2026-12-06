module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_04589.LinearDeformations
public import Papers.arxiv_2210_04589.LeibnizAlgebraBridge
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Small-Field and Non-Lie Counterexamples for `arXiv:2210.04589v1`

Explicit finite-dimensional counterexamples and non-Lie witnesses documenting the sharp field-size
and cochain hypotheses required across Sections 3, 5, and 6 of *Deformations of relative
Rota-Baxter operators on Leibniz Triple Systems* (`arXiv:2210.04589v1`):

- **Section 3 (`char F = 2` and `|F| = 2`)**:
  - `not_twoDimLTS_classification_zmod2`: over `ZMod 2`, the identity operator
    `mat2Lin (ZMod 2) 1 0 0 1` is a Rota–Baxter operator on `twoDimLTS (ZMod 2)` yet lies outside
    both matrix families listed in Example 3.2.
  - `not_isCompatibilityPair_of_areCompatible_zmod2`: over `ZMod 2`, `compatT₁` and `compatT₂` are
    compatible relative Rota–Baxter operators on `compatCounterexampleLTS` with respect to the
    trivial representation, yet Eq. (3.2) (`IsCompatibilityPair`) of Lemma 3.9 fails.
  - `not_isNijenhuis_of_areCompatible_zmod2`: over `ZMod 2`, `nijCounterexampleOp` and
    `LinearEquiv.refl` are compatible relative Rota–Baxter operators on `nijCounterexampleLTS`
    with respect to `nijCounterexampleRep`, yet `T₁ ∘ T₂⁻¹` is not a Nijenhuis operator
    (Proposition 3.10).
- **Section 5 (`|F| = 3` and `|F| = 2`)**:
  - `not_isLinearDeformationCoeffs_zmod3`: over `ZMod 3` (`|F| = 3`), `zmod3PerturbOp` generates a
    linear deformation of `zmod3BaseOp` on `zmod3DeformLTS` (because `t³ - t = 0` on `ZMod 3`), yet
    `zmod3PerturbOp` is not relative Rota–Baxter and `(zmod3BaseOp, zmod3PerturbOp)` fails
    Eq. (5.1), showing sharpness of `|F| ≥ 4` in
    `isLinearDeformation_iff_coeffs_of_three_nonzero`.
  - `not_sub_eq_innerCocycle_of_linearDeformationEquiv_zmod2`: over `ZMod 2` (`|F| = 2`),
    `zmod2EquivT₁` and `zmod2EquivT₂` generate equivalent linear deformations of `0` on
    `zmod2EquivLTS` (because `t² = t` on `ZMod 2`), yet `zmod2EquivT₂ - zmod2EquivT₁` is not an
    inner `1`-cocycle `δ(a, b)`, showing sharpness of `|F| ≥ 3` in
    `linearDeformationEquiv_coeff_eqs` and `sub_eq_innerCocycle_of_linearDeformationEquiv`.
- **Section 6 (non-alternating right Leibniz cochains)**:
  - `rightLeibnizWitness_exists_d1_diag_ne_zero`: concrete `ℚ`-witness on `RightLeibnizWitness ℚ`
    with `d¹ f x x ≠ 0`, showing that Section 6 right Leibniz cochains cannot be restricted to
    alternating maps `Hom(\wedge^n V, L)`.

## Main declarations

- `Papers.arxiv_2210_04589.not_twoDimLTS_classification_zmod2`.
- `Papers.arxiv_2210_04589.mkCompatTriple`,
  `Papers.arxiv_2210_04589.compatCounterexampleLTS`, `Papers.arxiv_2210_04589.compatT₁`,
  `Papers.arxiv_2210_04589.compatT₂`,
  `Papers.arxiv_2210_04589.not_isCompatibilityPair_of_areCompatible_zmod2`.
- `Papers.arxiv_2210_04589.mkNijTriple`, `Papers.arxiv_2210_04589.nijCounterexampleLTS`,
  `Papers.arxiv_2210_04589.nijCounterexampleRep`,
  `Papers.arxiv_2210_04589.nijCounterexampleOp`,
  `Papers.arxiv_2210_04589.not_isNijenhuis_of_areCompatible_zmod2`.
- `Papers.arxiv_2210_04589.mkZMod3Triple`, `Papers.arxiv_2210_04589.zmod3DeformLTS`,
  `Papers.arxiv_2210_04589.zmod3BaseOp`, `Papers.arxiv_2210_04589.zmod3PerturbOp`,
  `Papers.arxiv_2210_04589.not_isLinearDeformationCoeffs_zmod3`.
- `Papers.arxiv_2210_04589.mkZMod2EquivTriple`, `Papers.arxiv_2210_04589.zmod2EquivLTS`,
  `Papers.arxiv_2210_04589.zmod2EquivT₁`, `Papers.arxiv_2210_04589.zmod2EquivT₂`,
  `Papers.arxiv_2210_04589.not_sub_eq_innerCocycle_of_linearDeformationEquiv_zmod2`.
- `Papers.arxiv_2210_04589.rightLeibnizWitness_exists_d1_diag_ne_zero`.

## Source correspondence

- `main.tex`, Section 3, Example 3.2 (lines 203–250):
  `not_twoDimLTS_classification_zmod2`.
- Section 3, Lemma 3.9 (lines 353–386, Eq. (3.2)):
  `compatCounterexampleLTS`, `compatT₁`, `compatT₂`,
  `not_isCompatibilityPair_of_areCompatible_zmod2`.
- Section 3, Proposition 3.10 (lines 388–429): `nijCounterexampleLTS`, `nijCounterexampleRep`,
  `nijCounterexampleOp`, `not_isNijenhuis_of_areCompatible_zmod2`.
- Section 5, lines 655–679 (Eq. (5.1)): `zmod3DeformLTS`, `zmod3BaseOp`,
  `zmod3PerturbOp`, `not_isLinearDeformationCoeffs_zmod3`.
- Section 5, lines 703–740 (and Theorem 5.4): `zmod2EquivLTS`, `zmod2EquivT₁`, `zmod2EquivT₂`,
  `not_sub_eq_innerCocycle_of_linearDeformationEquiv_zmod2`.
- Section 6, lines 950–956 and 993: `rightLeibnizWitness_exists_d1_diag_ne_zero`.

## Formalization Notes

- Example 3.2 (`arXiv:2210.04589v1`): `not_twoDimLTS_classification_zmod2` witnesses failure of
  the two-family classification in characteristic `2`.
- Lemma 3.9 and Proposition 3.10 (`arXiv:2210.04589v1`): `ZMod 2` counterexamples
  `not_isCompatibilityPair_of_areCompatible_zmod2` and `not_isNijenhuis_of_areCompatible_zmod2`
  demonstrate necessity of `|F| ≥ 3`.
- Section 5 (`arXiv:2210.04589v1`): `not_isLinearDeformationCoeffs_zmod3` and
  `not_sub_eq_innerCocycle_of_linearDeformationEquiv_zmod2` demonstrate necessity of `|F| ≥ 4` for
  cubic linear-deformation coefficient extraction and `|F| ≥ 3` for quadratic equivalence
  coefficient extraction.
- Section 6, line 993 (`arXiv:2210.04589v1`): `rightLeibnizWitness_exists_d1_diag_ne_zero`
  demonstrates that right Leibniz cochains cannot be restricted to alternating maps `∧^n V → L`.
-/

public section

namespace Papers.arxiv_2210_04589

open LeibnizTriple hiding Algebra
open LeibnizTriple.Algebra

/-! ### Section 3 `ZMod 2` counterexamples (Example 3.2, Lemma 3.9, Proposition 3.10) -/

section Section3ZMod2

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Counterexample showing the classification in Example 3.2 is incomplete over `𝔽₂` (`ZMod 2`):
the identity operator `mat2Lin (ZMod 2) 1 0 0 1` is a Rota–Baxter operator on `twoDimLTS (ZMod 2)`
but lies outside both listed families. -/
theorem not_twoDimLTS_classification_zmod2 :
    IsRotaBaxter (twoDimLTS (ZMod 2)) (mat2Lin (ZMod 2) 1 0 0 1) ∧
      ¬(((0 : ZMod 2) = 0 ∧ (1 : ZMod 2) = 0) ∨
        ((1 : ZMod 2) = 0 ∧ (0 : ZMod 2) = 0 ∧ (1 : ZMod 2) = -(0 : ZMod 2))) := by
  constructor
  · have hmat : mat2Lin (ZMod 2) 1 0 0 1 = LinearMap.id := by
      apply LinearMap.ext
      rintro ⟨u₁, u₂⟩
      ext <;> simp
    rw [hmat]
    exact isRotaBaxter_id_of_char_two (twoDimLTS (ZMod 2)) (by decide)
  · decide

/-- Ternary bracket `{(u₀, u₁, u₂), (v₀, v₁, v₂), (w₀, w₁, w₂)} = (0, 0, u₀ v₀ w₁ + u₀ v₁ w₁)`
on `Fin 3 → ZMod 2`. -/
def mkCompatTriple (u v w : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := fun i ↦
  if i = 2 then u 0 * v 0 * w 1 + u 0 * v 1 * w 1 else 0

/-- Definitional unfolding of `mkCompatTriple`. -/
theorem mkCompatTriple_def :
    mkCompatTriple = fun (u v w : Fin 3 → ZMod 2) (i : Fin 3) ↦
      if i = 2 then u 0 * v 0 * w 1 + u 0 * v 1 * w 1 else 0 := by rfl

@[simp]
theorem mkCompatTriple_apply (u v w : Fin 3 → ZMod 2) (i : Fin 3) :
    mkCompatTriple u v w i = if i = 2 then u 0 * v 0 * w 1 + u 0 * v 1 * w 1 else 0 := by rfl

/-- Carrier `Fin 3 → ZMod 2` with a 2-step nilpotent Leibniz triple system bracket
`{(u₀, u₁, u₂), (v₀, v₁, v₂), (w₀, w₁, w₂)} = (0, 0, u₀ v₀ w₁ + u₀ v₁ w₁)`. -/
def compatCounterexampleLTS : LeibnizTriple.Algebra (ZMod 2) (Fin 3 → ZMod 2) where
  triple :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            { toFun := fun w ↦ mkCompatTriple u v w
              map_add' := fun _ _ ↦ by
                funext i; by_cases h : i = 2 <;> simp [mkCompatTriple, h]; ring
              map_smul' := fun _ _ ↦ by
                funext i; by_cases h : i = 2 <;> simp [mkCompatTriple, h]; ring }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            funext i; by_cases h : i = 2 <;> simp [mkCompatTriple, h]; ring
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            funext i; by_cases h : i = 2 <;> simp [mkCompatTriple, h]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        funext i; by_cases h : i = 2 <;> simp [mkCompatTriple, h]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        funext i; by_cases h : i = 2 <;> simp [mkCompatTriple, h]; ring }
  triple_right _ _ _ _ _ := by
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = 2 <;> simp [mkCompatTriple, h]
  triple_mid _ _ _ _ _ := by
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = 2 <;> simp [mkCompatTriple, h]

/-- Definitional unfolding of `compatCounterexampleLTS.triple`. -/
theorem compatCounterexampleLTS_triple_def (u v w : Fin 3 → ZMod 2) :
    compatCounterexampleLTS.triple u v w = mkCompatTriple u v w := by rfl

@[simp]
theorem compatCounterexampleLTS_triple (u v w : Fin 3 → ZMod 2) (i : Fin 3) :
    compatCounterexampleLTS.triple u v w i =
      if i = 2 then u 0 * v 0 * w 1 + u 0 * v 1 * w 1 else 0 := by rfl

/-- First relative Rota–Baxter operator `T₁(t) = (t, 0, 0)` on `compatCounterexampleLTS`. -/
def compatT₁ : ZMod 2 →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun t i := if i = 0 then t else 0
  map_add' x y := by funext i; by_cases h : i = 0 <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i = 0 <;> simp [h]

@[simp]
theorem compatT₁_apply (t : ZMod 2) (i : Fin 3) :
    compatT₁ t i = if i = 0 then t else 0 := by rfl

/-- Second relative Rota–Baxter operator `T₂(t) = (0, t, 0)` on `compatCounterexampleLTS`. -/
def compatT₂ : ZMod 2 →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun t i := if i = 1 then t else 0
  map_add' x y := by funext i; by_cases h : i = 1 <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i = 1 <;> simp [h]

@[simp]
theorem compatT₂_apply (t : ZMod 2) (i : Fin 3) :
    compatT₂ t i = if i = 1 then t else 0 := by rfl

/-- Counterexample to Lemma 3.9 over `𝔽₂` (`ZMod 2`): `compatT₁` and `compatT₂` are compatible
relative Rota–Baxter operators on `compatCounterexampleLTS` with respect to the trivial
representation on `ZMod 2`, yet Eq. (3.2) fails at `u = v = w = 1`. -/
theorem not_isCompatibilityPair_of_areCompatible_zmod2 :
    let ρ := Rep.trivial compatCounterexampleLTS (ZMod 2)
    IsRelRotaBaxter ρ compatT₁ ∧
      IsRelRotaBaxter ρ compatT₂ ∧
      AreCompatible ρ compatT₁ compatT₂ ∧
      ¬IsCompatibilityPair ρ compatT₁ compatT₂ := by
  dsimp only
  have h1 : IsRelRotaBaxter (Rep.trivial compatCounterexampleLTS (ZMod 2)) compatT₁ := by
    rw [isRelRotaBaxter_iff]
    intro u v w
    funext i
    simp [compatCounterexampleLTS_triple, compatT₁_apply]
  have h2 : IsRelRotaBaxter (Rep.trivial compatCounterexampleLTS (ZMod 2)) compatT₂ := by
    rw [isRelRotaBaxter_iff]
    intro u v w
    funext i
    simp [compatCounterexampleLTS_triple, compatT₂_apply]
  have hcomp :
      AreCompatible (Rep.trivial compatCounterexampleLTS (ZMod 2)) compatT₁ compatT₂ := by
    rw [areCompatible_iff]
    intro a b
    rw [isRelRotaBaxter_iff]
    intro u v w
    funext i
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp
    · simp only [zero_smul, one_smul, zero_add]
      exact congrFun ((isRelRotaBaxter_iff _ _).mp h2 u v w) i
    · simp only [zero_smul, one_smul, add_zero]
      exact congrFun ((isRelRotaBaxter_iff _ _).mp h1 u v w) i
    · simp only [one_smul, Rep.trivial_l, Rep.trivial_m, Rep.trivial_r, LinearMap.zero_apply,
        add_zero, map_zero, Pi.zero_apply, compatCounterexampleLTS_triple, LinearMap.add_apply,
        Pi.add_apply, compatT₁_apply, compatT₂_apply]
      by_cases hi : i = 2
      · simp only [hi, ↓reduceIte]
        rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one w with rfl | rfl <;> decide
      · simp [hi]
  have hnot :
      ¬IsCompatibilityPair (Rep.trivial compatCounterexampleLTS (ZMod 2)) compatT₁ compatT₂ := by
    rw [isCompatibilityPair_iff, isCompatibilityEq_iff]
    rintro ⟨hc12, _⟩
    have hval := congrFun (hc12 1 1 1) 2
    simp only [compatCounterexampleLTS_triple, compatT₁_apply, compatT₂_apply,
      Rep.trivial_l, Rep.trivial_m, Rep.trivial_r, LinearMap.zero_apply, add_zero, map_zero,
      Pi.add_apply, Pi.zero_apply] at hval
    revert hval
    decide
  exact ⟨h1, h2, hcomp, hnot⟩

/-- Raw ternary bracket `{u, v, w} = (0, 0, u₀ v₁ w₀, 0)` on `Fin 4 → ZMod 2`. -/
def mkNijTriple (u v w : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := fun i ↦
  if i = 2 then u 0 * v 1 * w 0 else 0

/-- Definitional unfolding of `mkNijTriple`. -/
theorem mkNijTriple_def :
    mkNijTriple = fun (u v w : Fin 4 → ZMod 2) (i : Fin 4) ↦
      if i = 2 then u 0 * v 1 * w 0 else 0 := by rfl

@[simp]
theorem mkNijTriple_apply (u v w : Fin 4 → ZMod 2) (i : Fin 4) :
    mkNijTriple u v w i = if i = 2 then u 0 * v 1 * w 0 else 0 := by rfl

/-- A 4-dimensional 2-step nilpotent Leibniz triple system over `ZMod 2` (`Fin 4 → ZMod 2`) with
bracket `{u, v, w} = (0, 0, u₀ v₁ w₀, 0)` (nonzero only in coordinate `2`, and vanishing whenever
any argument lies in coordinates `2, 3`). -/
def nijCounterexampleLTS : LeibnizTriple.Algebra (ZMod 2) (Fin 4 → ZMod 2) where
  triple :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            { toFun := fun w ↦ mkNijTriple u v w
              map_add' := fun _ _ ↦ by
                funext i; by_cases h : i = 2 <;> simp [mkNijTriple, h]; ring
              map_smul' := fun _ _ ↦ by
                funext i; by_cases h : i = 2 <;> simp [mkNijTriple, h]; ring }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            funext i; by_cases h : i = 2 <;> simp [mkNijTriple, h]; ring
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            funext i; by_cases h : i = 2 <;> simp [mkNijTriple, h]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        funext i; by_cases h : i = 2 <;> simp [mkNijTriple, h]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        funext i; by_cases h : i = 2 <;> simp [mkNijTriple, h]; ring }
  triple_right _ _ _ _ _ := by
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = 2 <;> simp [mkNijTriple, h]
  triple_mid _ _ _ _ _ := by
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = 2 <;> simp [mkNijTriple, h]

/-- Definitional unfolding of `nijCounterexampleLTS.triple`. -/
theorem nijCounterexampleLTS_triple_def (u v w : Fin 4 → ZMod 2) :
    nijCounterexampleLTS.triple u v w = mkNijTriple u v w := by rfl

@[simp]
theorem nijCounterexampleLTS_triple (u v w : Fin 4 → ZMod 2) (i : Fin 4) :
    nijCounterexampleLTS.triple u v w i = if i = 2 then u 0 * v 1 * w 0 else 0 := by rfl

/-- Representation of `nijCounterexampleLTS` on `Fin 4 → ZMod 2` with `l = triple`, `m = 0`,
`r = 0`. All ten representation axioms vanish identically because all compositions and brackets
into `l` vanish. -/
def nijCounterexampleRep : nijCounterexampleLTS.Rep (Fin 4 → ZMod 2) where
  l := nijCounterexampleLTS.triple
  m := 0
  r := 0
  ax1 a b c d v := by funext i; fin_cases i <;> simp
  ax2 a b c d v := by simp
  ax3 a b c d v := by simp
  ax4 a b c d v := by simp
  ax5 a b c d v := by simp
  ax6 a b c d v := by funext i; fin_cases i <;> simp
  ax7 a b c d v := by funext i; fin_cases i <;> simp
  ax8 a b c d v := by funext i; fin_cases i <;> simp
  ax9 a b c d v := by simp
  ax10 a b c d v := by simp

@[simp]
theorem nijCounterexampleRep_l :
    nijCounterexampleRep.l = nijCounterexampleLTS.triple := by rfl

@[simp]
theorem nijCounterexampleRep_m : nijCounterexampleRep.m = 0 := by rfl

@[simp]
theorem nijCounterexampleRep_r : nijCounterexampleRep.r = 0 := by rfl

/-- Block-diagonal operator `N` on `Fin 4 → ZMod 2` acting as `(0, x₁, x₃, x₂ + x₃)`. -/
def nijCounterexampleOp : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x i := match i with
    | 0 => 0
    | 1 => x 1
    | 2 => x 3
    | 3 => x 2 + x 3
  map_add' x y := by funext i; fin_cases i <;> simp; ring
  map_smul' c x := by funext i; fin_cases i <;> simp; ring

/-- Definitional unfolding of `nijCounterexampleOp`. -/
theorem nijCounterexampleOp_def :
    ⇑nijCounterexampleOp = fun (x : Fin 4 → ZMod 2) (i : Fin 4) ↦ match i with
      | 0 => 0
      | 1 => x 1
      | 2 => x 3
      | 3 => x 2 + x 3 := by rfl

@[simp]
theorem nijCounterexampleOp_apply_0 (x : Fin 4 → ZMod 2) : nijCounterexampleOp x 0 = 0 := by rfl

@[simp]
theorem nijCounterexampleOp_apply_1 (x : Fin 4 → ZMod 2) : nijCounterexampleOp x 1 = x 1 := by rfl

@[simp]
theorem nijCounterexampleOp_apply_2 (x : Fin 4 → ZMod 2) : nijCounterexampleOp x 2 = x 3 := by rfl

@[simp]
theorem nijCounterexampleOp_apply_3 (x : Fin 4 → ZMod 2) :
    nijCounterexampleOp x 3 = x 2 + x 3 := by rfl

/-- Counterexample to Proposition 3.10 over `𝔽₂` (`ZMod 2`): `T₁ = nijCounterexampleOp` and
`T₂ = LinearEquiv.refl` are compatible relative Rota–Baxter operators on `nijCounterexampleLTS`
with respect to `nijCounterexampleRep`, yet `N = T₁ ∘ T₂⁻¹ = T₁` is not a Nijenhuis operator. -/
theorem not_isNijenhuis_of_areCompatible_zmod2 :
    IsRelRotaBaxter nijCounterexampleRep nijCounterexampleOp ∧
      IsRelRotaBaxter nijCounterexampleRep
        (LinearEquiv.refl (ZMod 2) (Fin 4 → ZMod 2)).toLinearMap ∧
      AreCompatible nijCounterexampleRep nijCounterexampleOp
        (LinearEquiv.refl (ZMod 2) (Fin 4 → ZMod 2)).toLinearMap ∧
      ¬IsNijenhuis nijCounterexampleLTS
        (nijCounterexampleOp.comp
          (LinearEquiv.refl (ZMod 2) (Fin 4 → ZMod 2)).symm.toLinearMap) := by
  have h1 : IsRelRotaBaxter nijCounterexampleRep nijCounterexampleOp := by
    rw [isRelRotaBaxter_iff]
    intro u v w
    funext i
    fin_cases i <;> simp
  have h2 :
      IsRelRotaBaxter nijCounterexampleRep
        (LinearEquiv.refl (ZMod 2) (Fin 4 → ZMod 2)).toLinearMap := by
    rw [isRelRotaBaxter_iff]
    intro u v w
    funext i
    fin_cases i <;> simp
  have hcomp :
      AreCompatible nijCounterexampleRep nijCounterexampleOp
        (LinearEquiv.refl (ZMod 2) (Fin 4 → ZMod 2)).toLinearMap := by
    rw [areCompatible_iff]
    intro a b
    rw [isRelRotaBaxter_iff]
    intro u v w
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp
    · simp
    · simp [(isRelRotaBaxter_iff _ _).mp h1 u v w]
    · funext i
      have hchar : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by
        rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide
      fin_cases i
      · simp [LinearMap.add_apply]
      · simp [LinearMap.add_apply, hchar]
      · simp [LinearMap.add_apply, hchar]
      · simp [LinearMap.add_apply, hchar]
  have hnot :
      ¬IsNijenhuis nijCounterexampleLTS
        (nijCounterexampleOp.comp
          (LinearEquiv.refl (ZMod 2) (Fin 4 → ZMod 2)).symm.toLinearMap) := by
    rw [isNijenhuis_iff]
    intro hN
    let e0 : Fin 4 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
    let e1 : Fin 4 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
    have hval := congrFun (hN e0 e1 e0) 3
    have he00 : e0 0 = 1 := rfl
    have he11 : e1 1 = 1 := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.refl_symm,
      LinearEquiv.refl_apply, nijCounterexampleLTS_triple, nijCounterexampleOp_apply_0,
      nijCounterexampleOp_apply_1, nijCounterexampleOp_apply_2, nijCounterexampleOp_apply_3,
      Pi.add_apply, Pi.sub_apply, he00, he11] at hval
    revert hval
    decide
  exact ⟨h1, h2, hcomp, hnot⟩

end Section3ZMod2

/-! ### Section 5 `ZMod 3` counterexample to linear-deformation coefficient extraction -/

section Section5ZMod3

/-- Raw ternary bracket `{u, v, w} = (0, 0, u₁ v₁ w₁ - u₀ v₀ w₁)` on `Fin 3 → ZMod 3`. -/
def mkZMod3Triple (u v w : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 := fun i ↦
  if i = 2 then u 1 * v 1 * w 1 - u 0 * v 0 * w 1 else 0

/-- Definitional unfolding of `mkZMod3Triple`. -/
theorem mkZMod3Triple_def :
    mkZMod3Triple = fun (u v w : Fin 3 → ZMod 3) (i : Fin 3) ↦
      if i = 2 then u 1 * v 1 * w 1 - u 0 * v 0 * w 1 else 0 := by rfl

@[simp]
theorem mkZMod3Triple_apply (u v w : Fin 3 → ZMod 3) (i : Fin 3) :
    mkZMod3Triple u v w i = if i = 2 then u 1 * v 1 * w 1 - u 0 * v 0 * w 1 else 0 := by rfl

/-- A 3-dimensional 2-step nilpotent Leibniz triple system over `ZMod 3` (`Fin 3 → ZMod 3`) with
bracket `{u, v, w} = (0, 0, u₁ v₁ w₁ - u₀ v₀ w₁)`. Because output lies strictly in coordinate `2`
and inputs only read coordinates `0` and `1`, all nested triple brackets vanish identically. -/
def zmod3DeformLTS : LeibnizTriple.Algebra (ZMod 3) (Fin 3 → ZMod 3) where
  triple :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            { toFun := fun w ↦ mkZMod3Triple u v w
              map_add' := fun _ _ ↦ by
                funext i; by_cases h : i = 2 <;> simp [mkZMod3Triple, h]; ring
              map_smul' := fun _ _ ↦ by
                funext i; by_cases h : i = 2 <;> simp [mkZMod3Triple, h]; ring }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            funext i; by_cases h : i = 2 <;> simp [mkZMod3Triple, h]; ring
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            funext i; by_cases h : i = 2 <;> simp [mkZMod3Triple, h]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        funext i; by_cases h : i = 2 <;> simp [mkZMod3Triple, h]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        funext i; by_cases h : i = 2 <;> simp [mkZMod3Triple, h]; ring }
  triple_right _ _ _ _ _ := by
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = 2 <;> simp [mkZMod3Triple, h]
  triple_mid _ _ _ _ _ := by
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = 2 <;> simp [mkZMod3Triple, h]

/-- Definitional unfolding of `zmod3DeformLTS.triple`. -/
theorem zmod3DeformLTS_triple_def (u v w : Fin 3 → ZMod 3) :
    zmod3DeformLTS.triple u v w = mkZMod3Triple u v w := by rfl

@[simp]
theorem zmod3DeformLTS_triple (u v w : Fin 3 → ZMod 3) (i : Fin 3) :
    zmod3DeformLTS.triple u v w i =
      if i = 2 then u 1 * v 1 * w 1 - u 0 * v 0 * w 1 else 0 := by rfl

/-- Base relative Rota–Baxter operator `T(u) = (u, 0, 0)` on `zmod3DeformLTS`. -/
def zmod3BaseOp : ZMod 3 →ₗ[ZMod 3] (Fin 3 → ZMod 3) where
  toFun u i := if i = 0 then u else 0
  map_add' x y := by funext i; by_cases h : i = 0 <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i = 0 <;> simp [h]

/-- Definitional unfolding of `zmod3BaseOp`. -/
theorem zmod3BaseOp_def :
    ⇑zmod3BaseOp = fun (u : ZMod 3) (i : Fin 3) ↦ if i = 0 then u else 0 := by rfl

@[simp]
theorem zmod3BaseOp_apply (u : ZMod 3) (i : Fin 3) :
    zmod3BaseOp u i = if i = 0 then u else 0 := by rfl

/-- Linear perturbation `T₁(u) = (0, u, 0)` on `zmod3DeformLTS`. -/
def zmod3PerturbOp : ZMod 3 →ₗ[ZMod 3] (Fin 3 → ZMod 3) where
  toFun u i := if i = 1 then u else 0
  map_add' x y := by funext i; by_cases h : i = 1 <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i = 1 <;> simp [h]

/-- Definitional unfolding of `zmod3PerturbOp`. -/
theorem zmod3PerturbOp_def :
    ⇑zmod3PerturbOp = fun (u : ZMod 3) (i : Fin 3) ↦ if i = 1 then u else 0 := by rfl

@[simp]
theorem zmod3PerturbOp_apply (u : ZMod 3) (i : Fin 3) :
    zmod3PerturbOp u i = if i = 1 then u else 0 := by rfl

/-- Counterexample over `𝔽₃` (`ZMod 3`, `|F| = 3`) showing sharpness of `|F| ≥ 4` in
`isLinearDeformation_iff_coeffs_of_three_nonzero`: `zmod3PerturbOp` generates a linear deformation
of `zmod3BaseOp` with respect to the trivial representation on `ZMod 3` (since `t³ - t = 0` for
all `t : ZMod 3`), yet `zmod3PerturbOp` is not a relative Rota–Baxter operator and
`IsCompatibilityEq` fails at `(1, 1, 1)`. -/
theorem not_isLinearDeformationCoeffs_zmod3 :
    let ρ := Rep.trivial zmod3DeformLTS (ZMod 3)
    IsRelRotaBaxter ρ zmod3BaseOp ∧
      IsLinearDeformation ρ zmod3BaseOp zmod3PerturbOp ∧
      ¬IsRelRotaBaxter ρ zmod3PerturbOp ∧
      ¬IsCompatibilityEq ρ zmod3BaseOp zmod3PerturbOp ∧
      ¬IsLinearDeformationCoeffs ρ zmod3BaseOp zmod3PerturbOp := by
  dsimp only
  have hBase : IsRelRotaBaxter (Rep.trivial zmod3DeformLTS (ZMod 3)) zmod3BaseOp := by
    rw [isRelRotaBaxter_iff]
    intro u v w
    funext i
    simp [zmod3DeformLTS_triple, zmod3BaseOp_apply]
  have hDef :
      IsLinearDeformation (Rep.trivial zmod3DeformLTS (ZMod 3)) zmod3BaseOp zmod3PerturbOp := by
    rw [isLinearDeformation_iff]
    intro t
    rw [isRelRotaBaxter_iff]
    intro u v w
    funext i
    simp only [Rep.trivial_l, Rep.trivial_m, Rep.trivial_r, LinearMap.zero_apply, add_zero,
      map_zero, Pi.zero_apply, zmod3DeformLTS_triple, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, zmod3BaseOp_apply, zmod3PerturbOp_apply]
    by_cases hi : i = 2
    · have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      simp only [hi, ↓reduceIte, h10, h01, mul_zero, zero_add, add_zero]
      have ht3 : t * t * t - t = 0 := by fin_cases t <;> decide
      calc
        t * u * (t * v) * (t * w) - u * v * (t * w) = (t * t * t - t) * (u * v * w) := by ring
        _ = 0 := by rw [ht3, zero_mul]
    · simp [hi]
  have hPerturb : ¬IsRelRotaBaxter (Rep.trivial zmod3DeformLTS (ZMod 3)) zmod3PerturbOp := by
    rw [isRelRotaBaxter_iff]
    intro h
    have hval := congrFun (h 1 1 1) 2
    simp only [Rep.trivial_l, Rep.trivial_m, Rep.trivial_r, LinearMap.zero_apply, add_zero,
      zmod3DeformLTS_triple, zmod3PerturbOp_apply] at hval
    revert hval
    decide
  have hCompat :
      ¬IsCompatibilityEq (Rep.trivial zmod3DeformLTS (ZMod 3)) zmod3BaseOp zmod3PerturbOp := by
    rw [isCompatibilityEq_iff]
    intro h
    have hval := congrFun (h 1 1 1) 2
    simp only [Rep.trivial_l, Rep.trivial_m, Rep.trivial_r, LinearMap.zero_apply, add_zero,
      Pi.add_apply, zmod3DeformLTS_triple, zmod3BaseOp_apply, zmod3PerturbOp_apply] at hval
    revert hval
    decide
  have hCoeffs :
      ¬IsLinearDeformationCoeffs (Rep.trivial zmod3DeformLTS (ZMod 3))
        zmod3BaseOp zmod3PerturbOp := by
    rw [isLinearDeformationCoeffs_iff]
    exact fun hc ↦ hCompat hc.1
  exact ⟨hBase, hDef, hPerturb, hCompat, hCoeffs⟩

end Section5ZMod3

/-! ### Section 5 `ZMod 2` counterexample to equivalence coefficient extraction -/

section Section5ZMod2Equiv

/-- Raw ternary bracket `{u, v, w} = (0, 0, u₀ v₀ w₁)` on `Fin 3 → ZMod 2`. -/
def mkZMod2EquivTriple (u v w : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := fun i ↦
  if i = 2 then u 0 * v 0 * w 1 else 0

/-- Definitional unfolding of `mkZMod2EquivTriple`. -/
theorem mkZMod2EquivTriple_def :
    mkZMod2EquivTriple = fun (u v w : Fin 3 → ZMod 2) (i : Fin 3) ↦
      if i = 2 then u 0 * v 0 * w 1 else 0 := by rfl

@[simp]
theorem mkZMod2EquivTriple_apply (u v w : Fin 3 → ZMod 2) (i : Fin 3) :
    mkZMod2EquivTriple u v w i = if i = 2 then u 0 * v 0 * w 1 else 0 := by rfl

/-- A 3-dimensional 2-step nilpotent Leibniz triple system over `ZMod 2` (`Fin 3 → ZMod 2`) with
bracket `{u, v, w} = (0, 0, u₀ v₀ w₁)`. -/
def zmod2EquivLTS : LeibnizTriple.Algebra (ZMod 2) (Fin 3 → ZMod 2) where
  triple :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            { toFun := fun w ↦ mkZMod2EquivTriple u v w
              map_add' := fun _ _ ↦ by
                funext i; by_cases h : i = 2 <;> simp [mkZMod2EquivTriple, h]; ring
              map_smul' := fun _ _ ↦ by
                funext i; by_cases h : i = 2 <;> simp [mkZMod2EquivTriple, h]; ring }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            funext i; by_cases h : i = 2 <;> simp [mkZMod2EquivTriple, h]; ring
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            funext i; by_cases h : i = 2 <;> simp [mkZMod2EquivTriple, h]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        funext i; by_cases h : i = 2 <;> simp [mkZMod2EquivTriple, h]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        funext i; by_cases h : i = 2 <;> simp [mkZMod2EquivTriple, h]; ring }
  triple_right _ _ _ _ _ := by
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = 2 <;> simp [mkZMod2EquivTriple, h]
  triple_mid _ _ _ _ _ := by
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = 2 <;> simp [mkZMod2EquivTriple, h]

/-- Definitional unfolding of `zmod2EquivLTS.triple`. -/
theorem zmod2EquivLTS_triple_def (u v w : Fin 3 → ZMod 2) :
    zmod2EquivLTS.triple u v w = mkZMod2EquivTriple u v w := by rfl

@[simp]
theorem zmod2EquivLTS_triple (u v w : Fin 3 → ZMod 2) (i : Fin 3) :
    zmod2EquivLTS.triple u v w i = if i = 2 then u 0 * v 0 * w 1 else 0 := by rfl

/-- First linear-deformation infinitesimal `T₁(v) = (v, 0, v)` on `zmod2EquivLTS`. -/
def zmod2EquivT₁ : ZMod 2 →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun v i := if i = 1 then 0 else v
  map_add' x y := by funext i; by_cases h : i = 1 <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i = 1 <;> simp [h]

@[simp]
theorem zmod2EquivT₁_apply (v : ZMod 2) (i : Fin 3) :
    zmod2EquivT₁ v i = if i = 1 then 0 else v := by rfl

/-- Second linear-deformation infinitesimal `T₂(v) = (v, 0, 0)` on `zmod2EquivLTS`. -/
def zmod2EquivT₂ : ZMod 2 →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun v i := if i = 0 then v else 0
  map_add' x y := by funext i; by_cases h : i = 0 <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i = 0 <;> simp [h]

@[simp]
theorem zmod2EquivT₂_apply (v : ZMod 2) (i : Fin 3) :
    zmod2EquivT₂ v i = if i = 0 then v else 0 := by rfl

/-- Counterexample over `𝔽₂` (`ZMod 2`, `|F| = 2`) showing sharpness of `|F| ≥ 3` in
`linearDeformationEquiv_coeff_eqs` and `sub_eq_innerCocycle_of_linearDeformationEquiv`:
`zmod2EquivT₁` and `zmod2EquivT₂` generate equivalent linear deformations of `0` via the witness
`(x, y) = (e₀, e₁)` (using `t² = t` on `ZMod 2`), yet `zmod2EquivT₂ - zmod2EquivT₁` is not an
inner `1`-cocycle `innerCocycle ρ 0 a b`. -/
theorem not_sub_eq_innerCocycle_of_linearDeformationEquiv_zmod2 :
    let ρ := Rep.trivial zmod2EquivLTS (ZMod 2)
    IsRelRotaBaxter ρ (0 : ZMod 2 →ₗ[ZMod 2] (Fin 3 → ZMod 2)) ∧
      IsLinearDeformation ρ 0 zmod2EquivT₁ ∧
      IsLinearDeformation ρ 0 zmod2EquivT₂ ∧
      LinearDeformationEquiv ρ 0 zmod2EquivT₁ zmod2EquivT₂ ∧
      ¬∃ a b : Fin 3 → ZMod 2, zmod2EquivT₂ - zmod2EquivT₁ = innerCocycle ρ 0 a b := by
  dsimp only
  have h0 : IsRelRotaBaxter (Rep.trivial zmod2EquivLTS (ZMod 2))
      (0 : ZMod 2 →ₗ[ZMod 2] (Fin 3 → ZMod 2)) :=
    isRelRotaBaxter_zero _
  have hDef1 : IsLinearDeformation (Rep.trivial zmod2EquivLTS (ZMod 2)) 0 zmod2EquivT₁ := by
    rw [isLinearDeformation_iff]
    intro t
    rw [isRelRotaBaxter_iff]
    intro u v w
    funext i
    simp [zmod2EquivLTS_triple, zmod2EquivT₁_apply]
  have hDef2 : IsLinearDeformation (Rep.trivial zmod2EquivLTS (ZMod 2)) 0 zmod2EquivT₂ := by
    rw [isLinearDeformation_iff]
    intro t
    rw [isRelRotaBaxter_iff]
    intro u v w
    funext i
    simp [zmod2EquivLTS_triple, zmod2EquivT₂_apply]
  have hEquiv :
      LinearDeformationEquiv (Rep.trivial zmod2EquivLTS (ZMod 2)) 0 zmod2EquivT₁ zmod2EquivT₂ := by
    rw [linearDeformationEquiv_iff_eqs]
    let e0 : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
    let e1 : Fin 3 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
    refine ⟨e0, e1, fun t ↦ ?_⟩
    dsimp only
    have hDL : ∀ (z : Fin 3 → ZMod 2) (i : Fin 3),
        (zmod2EquivLTS.rightMul e0 e1 - zmod2EquivLTS.rightMul e1 e0) z i =
          if i = 2 then z 0 else 0 := fun z i ↦ by
      simp [LinearMap.sub_apply, rightMul_apply, zmod2EquivLTS_triple, e0, e1]
    refine ⟨fun a b c ↦ ?_, ?_, fun a b v ↦ ?_, fun a b v ↦ ?_, fun a b v ↦ ?_⟩
    · funext i
      simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hDL, zmod2EquivLTS_triple]
      by_cases hi : i = 2 <;> simp [hi]
    · ext i
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, zero_add, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Rep.trivial_r, sub_self, smul_zero, add_zero, hDL, zmod2EquivT₁_apply,
        zmod2EquivT₂_apply]
      fin_cases i
      · simp
      · simp
      · simp only [↓reduceIte]
        fin_cases t <;> decide
    · simp
    · simp
    · simp
  have hNot :
      ¬∃ a b : Fin 3 → ZMod 2,
        zmod2EquivT₂ - zmod2EquivT₁ =
          innerCocycle (Rep.trivial zmod2EquivLTS (ZMod 2)) 0 a b := by
    rintro ⟨a, b, hab⟩
    have hval := congrFun (DFunLike.congr_fun hab 1) 2
    simp only [LinearMap.sub_apply, Pi.sub_apply, zmod2EquivT₂_apply, zmod2EquivT₁_apply,
      innerCocycle_apply, LinearMap.zero_apply, map_zero, zero_sub, add_zero] at hval
    revert hval
    decide
  exact ⟨h0, hDef1, hDef2, hEquiv, hNot⟩

end Section5ZMod2Equiv

/-! ### Section 6 non-Lie coboundary diagonal witness -/

section Section6Witness

/-- Concrete non-Lie diagonal witness for Section 6 (`main.tex:950–956, 993`): over `ℚ`, the
`1`-coboundary operator `d¹` of the adjoint bimodule on the non-Lie right Leibniz algebra
`RightLeibnizWitness ℚ` does not vanish identically on the diagonal `(x, x)`, showing that
Section 6 cochains cannot be restricted to alternating maps `∧^n V → L`. -/
theorem rightLeibnizWitness_exists_d1_diag_ne_zero :
    ∃ (f : RightLeibnizWitness ℚ →ₗ[ℚ] RightLeibnizWitness ℚ) (x : RightLeibnizWitness ℚ),
      (RightLeibnizAlgebra.Bimodule.adjoint ℚ (RightLeibnizWitness ℚ)).d1 f x x ≠ 0 :=
  RightLeibnizAlgebra.Bimodule.exists_d1_diag_ne_zero (R := ℚ)

end Section6Witness

attribute [nolint defsWithUnderscore]
  compatCounterexampleLTS compatT₁ compatT₂ mkCompatTriple mkNijTriple
  mkZMod2EquivTriple mkZMod3Triple nijCounterexampleLTS nijCounterexampleOp
  nijCounterexampleRep zmod2EquivLTS zmod2EquivT₁ zmod2EquivT₂ zmod3BaseOp
  zmod3DeformLTS zmod3PerturbOp

end Papers.arxiv_2210_04589
