module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Malcev Yang-Baxter equation, weighted $\mathcal{O}$-operators on Malcev algebras
   and post-Malcev algebras", arXiv:2206.03629v1, https://arxiv.org/abs/2206.03629. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2206_03629.PostMalcev

import Mathlib.Tactic.FinCases

/-!
# Seven-Dimensional Simple Malcev Algebra, Rota–Baxter Family, and Post-Malcev Tables

Formalization under standard Lean axioms of the concrete 7-dimensional simple non-Lie Malcev
algebra, its five-parameter family of `(-1)`-weighted Rota–Baxter operators, the induced
post-Malcev algebra multiplication tables, and explicit counterexamples witnessing two source
discrepancies in Harrathi, Mabrouk, Ncib, and Silvestrov (`arXiv:2206.03629v1`):

1. **Seven-dimensional simple non-Lie Malcev algebra `SimpleMalcev7 R`**: realized over any
   commutative ring `R` with explicit 7-coordinate bracket, standard basis `e1..e7` and
   `Module.Basis (Fin 7) R`, `Module.finrank R (SimpleMalcev7 R) = 7`, injective
   bracket-preserving embedding `toAltOctonion` into `AltMalcev (TauCeti.Octonion R)`,
   characteristic-free `SatisfiesSagle`, `MalcevRing`, and `MalcevAlgebra R`, full 49-entry
   bracket table, non-Lie witness `malcevJacobian e2 e3 e4 = (6 : R) • e4`, and simplicity over
   fields of char `≠ 2`.
2. **Five-parameter family of `(-1)`-weighted Rota–Baxter operators `goncharovRB`**: defined over
   any commutative ring `R` with `2` invertible and verified via
   `goncharovRB_isMalcevRotaBaxterOp`.
3. **Induced post-Malcev algebra `goncharovPostMalcev` and 49-entry `▷` table**: built via
   `RotaBaxterPostMalcev`, with bracket `{x, y} = -⁅x, y⁆` (`λ = -1`), all 49 basis products
   `e_i ▷ e_j` verified row by row (`goncharovPostMalcev_tri_e1`–`goncharovPostMalcev_tri_e7`),
   and explicit `ℂ` specialization (`goncharovPostMalcev_complex`).
4. **Counterexamples on `SimpleMalcev7`**:
   - `not_satisfiesLiteralPostMalcevFour_simpleMalcev7` and
     `exists_postMalcevAlgebra_not_satisfiesLiteralPostMalcevFour` refuting the literal unamended
     fourth post-Malcev identity on a 7-dimensional non-Lie post-Malcev `ℂ`-algebra;
   - `not_postMalcevFour_of_ne_neg_one_simpleMalcev7`,
     `not_exists_postMalcevRing_scaledMalcev_of_ne_neg_one`, and
     `not_postMalcevFour_of_ne_neg_one_complex` showing that keeping a free parameter `λ ≠ -1` in
     the post-Malcev bracket table violates the fourth post-Malcev identity.

## Source correspondence

- `main.tex`:
  - Section 4.2, Definition 4.3 (Eq. (4.11), line 1232) —
    `not_satisfiesLiteralPostMalcevFour_simpleMalcev7`,
    `exists_postMalcevAlgebra_not_satisfiesLiteralPostMalcevFour`
  - Section 4.2, Example 4.4 (lines 1530–1606) — `SimpleMalcev7`, `SimpleMalcev7.basis`,
    `SimpleMalcev7.lie_e1_table`–`SimpleMalcev7.lie_e7_table`, `SimpleMalcev7.satisfiesSagle`,
    `SimpleMalcev7.not_lie_jacobian`, `SimpleMalcev7.isSimple_ideal`, `goncharovRB`,
    `goncharovRB_isMalcevRotaBaxterOp`, `goncharovPostMalcev`,
    `goncharovPostMalcev_tri_e1`–`goncharovPostMalcev_tri_e7`, `goncharovPostMalcev_complex`,
    `not_postMalcevFour_of_ne_neg_one_simpleMalcev7`

## Formalization notes

- In Section 4.2, Definition 4.3 (Eq. (4.11), line 1232), the first two terms
  on the right-hand side carry `+` signs instead of `-` signs; on `goncharovPostMalcev 0 0 0 0 0`
  the literal equation has defect `-4 • e3 ≠ 0` at `(e1, e1, e3, e1)`.
- In Section 4.2, Example 4.4 (lines 1558–1576), `\mathcal{R}` is a `(-1)`-weighted Rota–Baxter
  operator, so the induced post-Malcev bracket is `{x, y} = -[x, y]` (`\lambda = -1`), whereas the
  displayed bracket table retains an unspecialized `\lambda`; for every `\lambda ≠ -1`, the fourth
  post-Malcev identity fails at `(e1, e1, e3, e1)` with defect `4 (\lambda + 1) e_3 ≠ 0`.
-/

public section

namespace Papers.arxiv_2206_03629

universe u

/-! ### 1. The seven-dimensional simple non-Lie Malcev algebra `SimpleMalcev7` -/

/-- Seven-dimensional simple non-Lie Malcev algebra over a commutative ring `R`, represented by
its seven coordinates in the split basis `e1, ..., e7`. -/
@[ext]
structure SimpleMalcev7 (R : Type u) where
  /-- Coordinate along `e1`. -/
  x1 : R
  /-- Coordinate along `e2`. -/
  x2 : R
  /-- Coordinate along `e3`. -/
  x3 : R
  /-- Coordinate along `e4`. -/
  x4 : R
  /-- Coordinate along `e5`. -/
  x5 : R
  /-- Coordinate along `e6`. -/
  x6 : R
  /-- Coordinate along `e7`. -/
  x7 : R

namespace SimpleMalcev7

section AdditiveAndModule

variable {R : Type u}

instance instZero [Zero R] : Zero (SimpleMalcev7 R) := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
instance instInhabited [Zero R] : Inhabited (SimpleMalcev7 R) := ⟨0⟩
instance instAdd [Add R] : Add (SimpleMalcev7 R) :=
  ⟨fun x y ↦ ⟨x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3, x.x4 + y.x4,
    x.x5 + y.x5, x.x6 + y.x6, x.x7 + y.x7⟩⟩
instance instNeg [Neg R] : Neg (SimpleMalcev7 R) :=
  ⟨fun x ↦ ⟨-x.x1, -x.x2, -x.x3, -x.x4, -x.x5, -x.x6, -x.x7⟩⟩
instance instSub [Sub R] : Sub (SimpleMalcev7 R) :=
  ⟨fun x y ↦ ⟨x.x1 - y.x1, x.x2 - y.x2, x.x3 - y.x3, x.x4 - y.x4,
    x.x5 - y.x5, x.x6 - y.x6, x.x7 - y.x7⟩⟩
instance instSMul {S : Type*} [SMul S R] : SMul S (SimpleMalcev7 R) :=
  ⟨fun s x ↦ ⟨s • x.x1, s • x.x2, s • x.x3, s • x.x4, s • x.x5, s • x.x6, s • x.x7⟩⟩

@[simp, grind =] theorem zero_x1 [Zero R] : (0 : SimpleMalcev7 R).x1 = 0 := rfl
@[simp, grind =] theorem zero_x2 [Zero R] : (0 : SimpleMalcev7 R).x2 = 0 := rfl
@[simp, grind =] theorem zero_x3 [Zero R] : (0 : SimpleMalcev7 R).x3 = 0 := rfl
@[simp, grind =] theorem zero_x4 [Zero R] : (0 : SimpleMalcev7 R).x4 = 0 := rfl
@[simp, grind =] theorem zero_x5 [Zero R] : (0 : SimpleMalcev7 R).x5 = 0 := rfl
@[simp, grind =] theorem zero_x6 [Zero R] : (0 : SimpleMalcev7 R).x6 = 0 := rfl
@[simp, grind =] theorem zero_x7 [Zero R] : (0 : SimpleMalcev7 R).x7 = 0 := rfl

@[simp, grind =] theorem add_x1 [Add R] (x y : SimpleMalcev7 R) : (x + y).x1 = x.x1 + y.x1 := rfl
@[simp, grind =] theorem add_x2 [Add R] (x y : SimpleMalcev7 R) : (x + y).x2 = x.x2 + y.x2 := rfl
@[simp, grind =] theorem add_x3 [Add R] (x y : SimpleMalcev7 R) : (x + y).x3 = x.x3 + y.x3 := rfl
@[simp, grind =] theorem add_x4 [Add R] (x y : SimpleMalcev7 R) : (x + y).x4 = x.x4 + y.x4 := rfl
@[simp, grind =] theorem add_x5 [Add R] (x y : SimpleMalcev7 R) : (x + y).x5 = x.x5 + y.x5 := rfl
@[simp, grind =] theorem add_x6 [Add R] (x y : SimpleMalcev7 R) : (x + y).x6 = x.x6 + y.x6 := rfl
@[simp, grind =] theorem add_x7 [Add R] (x y : SimpleMalcev7 R) : (x + y).x7 = x.x7 + y.x7 := rfl

@[simp, grind =] theorem neg_x1 [Neg R] (x : SimpleMalcev7 R) : (-x).x1 = -x.x1 := rfl
@[simp, grind =] theorem neg_x2 [Neg R] (x : SimpleMalcev7 R) : (-x).x2 = -x.x2 := rfl
@[simp, grind =] theorem neg_x3 [Neg R] (x : SimpleMalcev7 R) : (-x).x3 = -x.x3 := rfl
@[simp, grind =] theorem neg_x4 [Neg R] (x : SimpleMalcev7 R) : (-x).x4 = -x.x4 := rfl
@[simp, grind =] theorem neg_x5 [Neg R] (x : SimpleMalcev7 R) : (-x).x5 = -x.x5 := rfl
@[simp, grind =] theorem neg_x6 [Neg R] (x : SimpleMalcev7 R) : (-x).x6 = -x.x6 := rfl
@[simp, grind =] theorem neg_x7 [Neg R] (x : SimpleMalcev7 R) : (-x).x7 = -x.x7 := rfl

@[simp, grind =] theorem sub_x1 [Sub R] (x y : SimpleMalcev7 R) : (x - y).x1 = x.x1 - y.x1 := rfl
@[simp, grind =] theorem sub_x2 [Sub R] (x y : SimpleMalcev7 R) : (x - y).x2 = x.x2 - y.x2 := rfl
@[simp, grind =] theorem sub_x3 [Sub R] (x y : SimpleMalcev7 R) : (x - y).x3 = x.x3 - y.x3 := rfl
@[simp, grind =] theorem sub_x4 [Sub R] (x y : SimpleMalcev7 R) : (x - y).x4 = x.x4 - y.x4 := rfl
@[simp, grind =] theorem sub_x5 [Sub R] (x y : SimpleMalcev7 R) : (x - y).x5 = x.x5 - y.x5 := rfl
@[simp, grind =] theorem sub_x6 [Sub R] (x y : SimpleMalcev7 R) : (x - y).x6 = x.x6 - y.x6 := rfl
@[simp, grind =] theorem sub_x7 [Sub R] (x y : SimpleMalcev7 R) : (x - y).x7 = x.x7 - y.x7 := rfl

@[simp, grind =] theorem smul_x1 {S : Type*} [SMul S R] (s : S) (x : SimpleMalcev7 R) :
    (s • x).x1 = s • x.x1 := rfl
@[simp, grind =] theorem smul_x2 {S : Type*} [SMul S R] (s : S) (x : SimpleMalcev7 R) :
    (s • x).x2 = s • x.x2 := rfl
@[simp, grind =] theorem smul_x3 {S : Type*} [SMul S R] (s : S) (x : SimpleMalcev7 R) :
    (s • x).x3 = s • x.x3 := rfl
@[simp, grind =] theorem smul_x4 {S : Type*} [SMul S R] (s : S) (x : SimpleMalcev7 R) :
    (s • x).x4 = s • x.x4 := rfl
@[simp, grind =] theorem smul_x5 {S : Type*} [SMul S R] (s : S) (x : SimpleMalcev7 R) :
    (s • x).x5 = s • x.x5 := rfl
@[simp, grind =] theorem smul_x6 {S : Type*} [SMul S R] (s : S) (x : SimpleMalcev7 R) :
    (s • x).x6 = s • x.x6 := rfl
@[simp, grind =] theorem smul_x7 {S : Type*} [SMul S R] (s : S) (x : SimpleMalcev7 R) :
    (s • x).x7 = s • x.x7 := rfl

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (SimpleMalcev7 R) :=
  Function.Injective.addCommGroup
    (fun x : SimpleMalcev7 R ↦ (x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7))
    (fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h ↦ by simp_all)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance instModule [Ring R] : Module R (SimpleMalcev7 R) :=
  Function.Injective.module R
    ⟨⟨fun x : SimpleMalcev7 R ↦ (x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7), rfl⟩,
      fun _ _ ↦ rfl⟩
    (fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h ↦ by simp_all)
    fun _ _ ↦ rfl

instance instNontrivial [Zero R] [Nontrivial R] : Nontrivial (SimpleMalcev7 R) := by
  obtain ⟨r, hr⟩ := exists_ne (0 : R)
  exact ⟨⟨r, 0, 0, 0, 0, 0, 0⟩, 0, fun h ↦ hr (congrArg SimpleMalcev7.x1 h)⟩

/-- First standard basis vector `e1` of `SimpleMalcev7 R`. -/
@[expose] def e1 [Zero R] [One R] : SimpleMalcev7 R := ⟨1, 0, 0, 0, 0, 0, 0⟩
/-- Second standard basis vector `e2` of `SimpleMalcev7 R`. -/
@[expose] def e2 [Zero R] [One R] : SimpleMalcev7 R := ⟨0, 1, 0, 0, 0, 0, 0⟩
/-- Third standard basis vector `e3` of `SimpleMalcev7 R`. -/
@[expose] def e3 [Zero R] [One R] : SimpleMalcev7 R := ⟨0, 0, 1, 0, 0, 0, 0⟩
/-- Fourth standard basis vector `e4` of `SimpleMalcev7 R`. -/
@[expose] def e4 [Zero R] [One R] : SimpleMalcev7 R := ⟨0, 0, 0, 1, 0, 0, 0⟩
/-- Fifth standard basis vector `e5` of `SimpleMalcev7 R`. -/
@[expose] def e5 [Zero R] [One R] : SimpleMalcev7 R := ⟨0, 0, 0, 0, 1, 0, 0⟩
/-- Sixth standard basis vector `e6` of `SimpleMalcev7 R`. -/
@[expose] def e6 [Zero R] [One R] : SimpleMalcev7 R := ⟨0, 0, 0, 0, 0, 1, 0⟩
/-- Seventh standard basis vector `e7` of `SimpleMalcev7 R`. -/
@[expose] def e7 [Zero R] [One R] : SimpleMalcev7 R := ⟨0, 0, 0, 0, 0, 0, 1⟩

theorem e1_def [Zero R] [One R] : (e1 : SimpleMalcev7 R) = ⟨1, 0, 0, 0, 0, 0, 0⟩ := rfl
theorem e2_def [Zero R] [One R] : (e2 : SimpleMalcev7 R) = ⟨0, 1, 0, 0, 0, 0, 0⟩ := rfl
theorem e3_def [Zero R] [One R] : (e3 : SimpleMalcev7 R) = ⟨0, 0, 1, 0, 0, 0, 0⟩ := rfl
theorem e4_def [Zero R] [One R] : (e4 : SimpleMalcev7 R) = ⟨0, 0, 0, 1, 0, 0, 0⟩ := rfl
theorem e5_def [Zero R] [One R] : (e5 : SimpleMalcev7 R) = ⟨0, 0, 0, 0, 1, 0, 0⟩ := rfl
theorem e6_def [Zero R] [One R] : (e6 : SimpleMalcev7 R) = ⟨0, 0, 0, 0, 0, 1, 0⟩ := rfl
theorem e7_def [Zero R] [One R] : (e7 : SimpleMalcev7 R) = ⟨0, 0, 0, 0, 0, 0, 1⟩ := rfl

/-- Coordinate expansion of any element of `SimpleMalcev7 R` in the basis `e1, ..., e7`. -/
theorem eq_sum_basis [CommRing R] (x : SimpleMalcev7 R) :
    x = x.x1 • e1 + x.x2 • e2 + x.x3 • e3 + x.x4 • e4 + x.x5 • e5 + x.x6 • e6 + x.x7 • e7 := by
  rcases x with ⟨x1, x2, x3, x4, x5, x6, x7⟩
  ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def]

/-- Linear equivalence identifying `SimpleMalcev7 R` with `Fin 7 → R`. -/
@[expose] def linearEquivFin (R : Type u) [CommRing R] : SimpleMalcev7 R ≃ₗ[R] (Fin 7 → R) where
  toFun x := ![x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6⟩
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl

@[simp] theorem linearEquivFin_apply [CommRing R] (x : SimpleMalcev7 R) :
    linearEquivFin R x = ![x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7] := rfl

@[simp] theorem linearEquivFin_symm_apply [CommRing R] (f : Fin 7 → R) :
    (linearEquivFin R).symm f = ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6⟩ := rfl

/-- Standard `Fin 7`-indexed `R`-basis of `SimpleMalcev7 R`. -/
@[expose]
noncomputable def basis (R : Type u) [CommRing R] : Module.Basis (Fin 7) R (SimpleMalcev7 R) :=
  (Pi.basisFun R (Fin 7)).map (linearEquivFin R).symm

@[simp] theorem basis_zero [CommRing R] : basis R 0 = e1 := by
  ext <;> simp [basis, e1_def, Pi.basisFun_apply]
@[simp] theorem basis_one [CommRing R] : basis R 1 = e2 := by
  ext <;> simp [basis, e2_def, Pi.basisFun_apply]
@[simp] theorem basis_two [CommRing R] : basis R 2 = e3 := by
  ext <;> simp [basis, e3_def, Pi.basisFun_apply]
@[simp] theorem basis_three [CommRing R] : basis R 3 = e4 := by
  ext <;> simp [basis, e4_def, Pi.basisFun_apply]
@[simp] theorem basis_four [CommRing R] : basis R 4 = e5 := by
  ext <;> simp [basis, e5_def, Pi.basisFun_apply]
@[simp] theorem basis_five [CommRing R] : basis R 5 = e6 := by
  ext <;> simp [basis, e6_def, Pi.basisFun_apply]
@[simp] theorem basis_six [CommRing R] : basis R 6 = e7 := by
  ext <;> simp [basis, e7_def, Pi.basisFun_apply]

instance instModuleFree [CommRing R] : Module.Free R (SimpleMalcev7 R) :=
  Module.Free.of_basis (basis R)

instance instModuleFinite [CommRing R] : Module.Finite R (SimpleMalcev7 R) :=
  Module.Finite.of_basis (basis R)

/-- `SimpleMalcev7 R` has rank `7` over any commutative ring `R` with strong rank condition. -/
theorem finrank_eq_seven (R : Type u) [CommRing R] [StrongRankCondition R] :
    Module.finrank R (SimpleMalcev7 R) = 7 := by
  rw [Module.finrank_eq_card_basis (basis R), Fintype.card_fin]

end AdditiveAndModule

section MalcevStructure

variable {R : Type u} [CommRing R]

/-- Skew-symmetric `R`-bilinear bracket on `SimpleMalcev7 R`. -/
instance instBracket : Bracket (SimpleMalcev7 R) (SimpleMalcev7 R) where
  bracket x y :=
    ⟨(x.x2 * y.x3 - x.x3 * y.x2) + (x.x4 * y.x5 - x.x5 * y.x4) + (x.x6 * y.x7 - x.x7 * y.x6),
     2 * (x.x1 * y.x2 - x.x2 * y.x1) - 2 * (x.x5 * y.x7 - x.x7 * y.x5),
     -2 * (x.x1 * y.x3 - x.x3 * y.x1) + 2 * (x.x4 * y.x6 - x.x6 * y.x4),
     2 * (x.x1 * y.x4 - x.x4 * y.x1) + 2 * (x.x3 * y.x7 - x.x7 * y.x3),
     -2 * (x.x1 * y.x5 - x.x5 * y.x1) - 2 * (x.x2 * y.x6 - x.x6 * y.x2),
     2 * (x.x1 * y.x6 - x.x6 * y.x1) - 2 * (x.x3 * y.x5 - x.x5 * y.x3),
     -2 * (x.x1 * y.x7 - x.x7 * y.x1) + 2 * (x.x2 * y.x4 - x.x4 * y.x2)⟩

@[simp, grind =] theorem lie_x1 (x y : SimpleMalcev7 R) :
    ⁅x, y⁆.x1 =
      (x.x2 * y.x3 - x.x3 * y.x2) + (x.x4 * y.x5 - x.x5 * y.x4) + (x.x6 * y.x7 - x.x7 * y.x6) :=
  rfl
@[simp, grind =] theorem lie_x2 (x y : SimpleMalcev7 R) :
    ⁅x, y⁆.x2 = 2 * (x.x1 * y.x2 - x.x2 * y.x1) - 2 * (x.x5 * y.x7 - x.x7 * y.x5) := rfl
@[simp, grind =] theorem lie_x3 (x y : SimpleMalcev7 R) :
    ⁅x, y⁆.x3 = -2 * (x.x1 * y.x3 - x.x3 * y.x1) + 2 * (x.x4 * y.x6 - x.x6 * y.x4) := rfl
@[simp, grind =] theorem lie_x4 (x y : SimpleMalcev7 R) :
    ⁅x, y⁆.x4 = 2 * (x.x1 * y.x4 - x.x4 * y.x1) + 2 * (x.x3 * y.x7 - x.x7 * y.x3) := rfl
@[simp, grind =] theorem lie_x5 (x y : SimpleMalcev7 R) :
    ⁅x, y⁆.x5 = -2 * (x.x1 * y.x5 - x.x5 * y.x1) - 2 * (x.x2 * y.x6 - x.x6 * y.x2) := rfl
@[simp, grind =] theorem lie_x6 (x y : SimpleMalcev7 R) :
    ⁅x, y⁆.x6 = 2 * (x.x1 * y.x6 - x.x6 * y.x1) - 2 * (x.x3 * y.x5 - x.x5 * y.x3) := rfl
@[simp, grind =] theorem lie_x7 (x y : SimpleMalcev7 R) :
    ⁅x, y⁆.x7 = -2 * (x.x1 * y.x7 - x.x7 * y.x1) + 2 * (x.x2 * y.x4 - x.x4 * y.x2) := rfl

/-- Canonical embedding of `SimpleMalcev7 R` as the traceless split octonions inside
`AltMalcev (TauCeti.Octonion R)`. -/
@[expose] def toAltOctonion (x : SimpleMalcev7 R) : AltMalcev (TauCeti.Octonion R) :=
  AltMalcev.of ⟨x.x1, -x.x1, ![x.x2, x.x4, x.x6], ![x.x3, x.x5, x.x7]⟩

theorem toAltOctonion_apply (x : SimpleMalcev7 R) :
    toAltOctonion x = AltMalcev.of ⟨x.x1, -x.x1, ![x.x2, x.x4, x.x6], ![x.x3, x.x5, x.x7]⟩ := rfl

/-- The traceless split-octonion embedding `toAltOctonion` is injective. -/
theorem toAltOctonion_injective : Function.Injective (toAltOctonion (R := R)) := by
  intro x y h
  have hr : (toAltOctonion x).toRing = (toAltOctonion y).toRing := congrArg AltMalcev.toRing h
  have h1 := congrArg TauCeti.Octonion.a hr
  have hv := congrArg TauCeti.Octonion.v hr
  have hw := congrArg TauCeti.Octonion.w hr
  exact SimpleMalcev7.ext h1 (congrFun hv 0) (congrFun hw 0) (congrFun hv 1) (congrFun hw 1)
    (congrFun hv 2) (congrFun hw 2)

theorem toAltOctonion_zero : toAltOctonion (0 : SimpleMalcev7 R) = 0 := by
  rw [toAltOctonion_apply, ← AltMalcev.of_zero]
  congr 1
  refine TauCeti.Octonion.ext (SimpleMalcev7.zero_x1) neg_zero ?_ ?_ <;>
    (ext i; fin_cases i <;> rfl)

theorem toAltOctonion_add (x y : SimpleMalcev7 R) :
    toAltOctonion (x + y) = toAltOctonion x + toAltOctonion y := by
  rw [toAltOctonion_apply, toAltOctonion_apply, toAltOctonion_apply, ← AltMalcev.of_add]
  congr 1
  refine TauCeti.Octonion.ext rfl (by simp; ring) ?_ ?_ <;> (ext i; fin_cases i <;> rfl)

theorem toAltOctonion_sub (x y : SimpleMalcev7 R) :
    toAltOctonion (x - y) = toAltOctonion x - toAltOctonion y := by
  rw [toAltOctonion_apply, toAltOctonion_apply, toAltOctonion_apply, ← AltMalcev.of_sub]
  congr 1
  refine TauCeti.Octonion.ext rfl (by simp; ring) ?_ ?_ <;> (ext i; fin_cases i <;> rfl)

theorem toAltOctonion_smul (r : R) (x : SimpleMalcev7 R) :
    toAltOctonion (r • x) = r • toAltOctonion x := by
  rcases x with ⟨x1, x2, x3, x4, x5, x6, x7⟩
  rw [toAltOctonion_apply, toAltOctonion_apply, ← AltMalcev.of_smul]
  congr 1
  refine TauCeti.Octonion.ext rfl (by simp) ?_ ?_ <;> (ext i; fin_cases i <;> rfl)

/-- `toAltOctonion` preserves the Malcev bracket over any commutative ring `R`. -/
theorem toAltOctonion_lie (x y : SimpleMalcev7 R) :
    toAltOctonion ⁅x, y⁆ = ⁅toAltOctonion x, toAltOctonion y⁆ := by
  rw [AltMalcev.lie_def, toAltOctonion_apply, toAltOctonion_apply, toAltOctonion_apply,
    AltMalcev.toRing_of, AltMalcev.toRing_of]
  congr 1
  refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
  · simp [dotProduct, Fin.sum_univ_three]; ring
  · simp [dotProduct, Fin.sum_univ_three]; ring
  · ext i; fin_cases i <;> simp [crossProduct] <;> ring
  · ext i; fin_cases i <;> simp [crossProduct] <;> ring

/-- `SimpleMalcev7 R` satisfies Sagle's four-variable identity over any commutative ring `R`. -/
theorem satisfiesSagle : SatisfiesSagle (SimpleMalcev7 R) := by
  intro x y z t
  apply toAltOctonion_injective
  rw [sagleDefect_apply, toAltOctonion_zero, toAltOctonion_sub, toAltOctonion_add,
    toAltOctonion_add, toAltOctonion_add]
  simp only [toAltOctonion_lie]
  exact AltMalcev.satisfiesSagle (toAltOctonion x) (toAltOctonion y)
    (toAltOctonion z) (toAltOctonion t)

/-- `SimpleMalcev7 R` is a `MalcevRing` over any commutative ring `R`. -/
instance instMalcevRing : MalcevRing (SimpleMalcev7 R) :=
  MalcevRing.ofSagle
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ ↦ by ext <;> simp <;> ring)
    satisfiesSagle

/-- `SimpleMalcev7 R` is a `MalcevAlgebra R` over any commutative ring `R`. -/
instance instMalcevAlgebra : MalcevAlgebra R (SimpleMalcev7 R) where
  toModule := instModule
  smul_lie _ _ _ := by ext <;> simp <;> ring
  lie_smul _ _ _ := by ext <;> simp <;> ring

/-- Bundled `MalcevHom` embedding `SimpleMalcev7 R` into `AltMalcev (TauCeti.Octonion R)`. -/
@[expose]
def toAltOctonionHom : MalcevHom R (SimpleMalcev7 R) (AltMalcev (TauCeti.Octonion R)) where
  toFun := toAltOctonion
  map_add' := toAltOctonion_add
  map_smul' := toAltOctonion_smul
  map_lie' := toAltOctonion_lie

@[simp] theorem toAltOctonionHom_apply (x : SimpleMalcev7 R) :
    toAltOctonionHom x = toAltOctonion x := rfl

/-! #### Full 49-entry bracket table for `SimpleMalcev7 R` -/

/-- Row `e1` of the multiplication table of `SimpleMalcev7 R`. -/
theorem lie_e1_table :
    ⁅(e1 : SimpleMalcev7 R), (e1 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e1 : SimpleMalcev7 R), (e2 : SimpleMalcev7 R)⁆ = (2 : R) • e2 ∧
    ⁅(e1 : SimpleMalcev7 R), (e3 : SimpleMalcev7 R)⁆ = (-2 : R) • e3 ∧
    ⁅(e1 : SimpleMalcev7 R), (e4 : SimpleMalcev7 R)⁆ = (2 : R) • e4 ∧
    ⁅(e1 : SimpleMalcev7 R), (e5 : SimpleMalcev7 R)⁆ = (-2 : R) • e5 ∧
    ⁅(e1 : SimpleMalcev7 R), (e6 : SimpleMalcev7 R)⁆ = (2 : R) • e6 ∧
    ⁅(e1 : SimpleMalcev7 R), (e7 : SimpleMalcev7 R)⁆ = (-2 : R) • e7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def])

/-- Row `e2` of the multiplication table of `SimpleMalcev7 R`. -/
theorem lie_e2_table :
    ⁅(e2 : SimpleMalcev7 R), (e1 : SimpleMalcev7 R)⁆ = (-2 : R) • e2 ∧
    ⁅(e2 : SimpleMalcev7 R), (e2 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e2 : SimpleMalcev7 R), (e3 : SimpleMalcev7 R)⁆ = e1 ∧
    ⁅(e2 : SimpleMalcev7 R), (e4 : SimpleMalcev7 R)⁆ = (2 : R) • e7 ∧
    ⁅(e2 : SimpleMalcev7 R), (e5 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e2 : SimpleMalcev7 R), (e6 : SimpleMalcev7 R)⁆ = (-2 : R) • e5 ∧
    ⁅(e2 : SimpleMalcev7 R), (e7 : SimpleMalcev7 R)⁆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def])

/-- Row `e3` of the multiplication table of `SimpleMalcev7 R`. -/
theorem lie_e3_table :
    ⁅(e3 : SimpleMalcev7 R), (e1 : SimpleMalcev7 R)⁆ = (2 : R) • e3 ∧
    ⁅(e3 : SimpleMalcev7 R), (e2 : SimpleMalcev7 R)⁆ = -e1 ∧
    ⁅(e3 : SimpleMalcev7 R), (e3 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e3 : SimpleMalcev7 R), (e4 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e3 : SimpleMalcev7 R), (e5 : SimpleMalcev7 R)⁆ = (-2 : R) • e6 ∧
    ⁅(e3 : SimpleMalcev7 R), (e6 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e3 : SimpleMalcev7 R), (e7 : SimpleMalcev7 R)⁆ = (2 : R) • e4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def])

/-- Row `e4` of the multiplication table of `SimpleMalcev7 R`. -/
theorem lie_e4_table :
    ⁅(e4 : SimpleMalcev7 R), (e1 : SimpleMalcev7 R)⁆ = (-2 : R) • e4 ∧
    ⁅(e4 : SimpleMalcev7 R), (e2 : SimpleMalcev7 R)⁆ = (-2 : R) • e7 ∧
    ⁅(e4 : SimpleMalcev7 R), (e3 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e4 : SimpleMalcev7 R), (e4 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e4 : SimpleMalcev7 R), (e5 : SimpleMalcev7 R)⁆ = e1 ∧
    ⁅(e4 : SimpleMalcev7 R), (e6 : SimpleMalcev7 R)⁆ = (2 : R) • e3 ∧
    ⁅(e4 : SimpleMalcev7 R), (e7 : SimpleMalcev7 R)⁆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def])

/-- Row `e5` of the multiplication table of `SimpleMalcev7 R`. -/
theorem lie_e5_table :
    ⁅(e5 : SimpleMalcev7 R), (e1 : SimpleMalcev7 R)⁆ = (2 : R) • e5 ∧
    ⁅(e5 : SimpleMalcev7 R), (e2 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e5 : SimpleMalcev7 R), (e3 : SimpleMalcev7 R)⁆ = (2 : R) • e6 ∧
    ⁅(e5 : SimpleMalcev7 R), (e4 : SimpleMalcev7 R)⁆ = -e1 ∧
    ⁅(e5 : SimpleMalcev7 R), (e5 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e5 : SimpleMalcev7 R), (e6 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e5 : SimpleMalcev7 R), (e7 : SimpleMalcev7 R)⁆ = (-2 : R) • e2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def])

/-- Row `e6` of the multiplication table of `SimpleMalcev7 R`. -/
theorem lie_e6_table :
    ⁅(e6 : SimpleMalcev7 R), (e1 : SimpleMalcev7 R)⁆ = (-2 : R) • e6 ∧
    ⁅(e6 : SimpleMalcev7 R), (e2 : SimpleMalcev7 R)⁆ = (2 : R) • e5 ∧
    ⁅(e6 : SimpleMalcev7 R), (e3 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e6 : SimpleMalcev7 R), (e4 : SimpleMalcev7 R)⁆ = (-2 : R) • e3 ∧
    ⁅(e6 : SimpleMalcev7 R), (e5 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e6 : SimpleMalcev7 R), (e6 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e6 : SimpleMalcev7 R), (e7 : SimpleMalcev7 R)⁆ = e1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def])

/-- Row `e7` of the multiplication table of `SimpleMalcev7 R`. -/
theorem lie_e7_table :
    ⁅(e7 : SimpleMalcev7 R), (e1 : SimpleMalcev7 R)⁆ = (2 : R) • e7 ∧
    ⁅(e7 : SimpleMalcev7 R), (e2 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e7 : SimpleMalcev7 R), (e3 : SimpleMalcev7 R)⁆ = (-2 : R) • e4 ∧
    ⁅(e7 : SimpleMalcev7 R), (e4 : SimpleMalcev7 R)⁆ = 0 ∧
    ⁅(e7 : SimpleMalcev7 R), (e5 : SimpleMalcev7 R)⁆ = (2 : R) • e2 ∧
    ⁅(e7 : SimpleMalcev7 R), (e6 : SimpleMalcev7 R)⁆ = -e1 ∧
    ⁅(e7 : SimpleMalcev7 R), (e7 : SimpleMalcev7 R)⁆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def])

/-! #### Non-Lie Jacobian witness and simplicity -/

/-- On `SimpleMalcev7 R`, `malcevJacobian e2 e3 e4 = 6 • e4`, witnessing that `SimpleMalcev7 R`
is non-Lie whenever `(6 : R) ≠ 0`. -/
theorem not_lie_jacobian :
    malcevJacobian (e2 : SimpleMalcev7 R) e3 e4 = (6 : R) • e4 := by
  show malcevJacobian (e2 : SimpleMalcev7 R) e3 e4 = (6 : R) • e4
  ext <;> simp [malcevJacobian_apply, e2_def, e3_def, e4_def]
  norm_num

/-- Whenever `(6 : R) ≠ 0`, `SimpleMalcev7 R` has nonzero Jacobian at `(e2, e3, e4)`. -/
theorem malcevJacobian_e2_e3_e4_ne_zero (h6 : (6 : R) ≠ 0) :
    malcevJacobian (e2 : SimpleMalcev7 R) e3 e4 ≠ 0 := by
  rw [not_lie_jacobian]
  intro h
  have hx4 := congrArg SimpleMalcev7.x4 h
  simp only [smul_x4, zero_x4, e4_def, smul_eq_mul, mul_one] at hx4
  exact h6 hx4

/-- `SimpleMalcev7 ℂ` is genuinely non-Lie (`malcevJacobian e2 e3 e4 ≠ 0`). -/
theorem malcevJacobian_e2_e3_e4_ne_zero_complex :
    malcevJacobian (e2 : SimpleMalcev7 ℂ) e3 e4 ≠ 0 := by
  show malcevJacobian (e2 : SimpleMalcev7 ℂ) e3 e4 ≠ 0
  exact malcevJacobian_e2_e3_e4_ne_zero (by norm_num)

/-- `SimpleMalcev7 ℚ` is genuinely non-Lie (`malcevJacobian e2 e3 e4 ≠ 0`). -/
theorem malcevJacobian_e2_e3_e4_ne_zero_rat :
    malcevJacobian (e2 : SimpleMalcev7 ℚ) e3 e4 ≠ 0 := by
  show malcevJacobian (e2 : SimpleMalcev7 ℚ) e3 e4 ≠ 0
  exact malcevJacobian_e2_e3_e4_ne_zero (by norm_num)

/-- Whenever `(6 : R) ≠ 0`, `SimpleMalcev7 R` fails the Leibniz (Jacobi) identity. -/
theorem not_leibniz_lie (h6 : (6 : R) ≠ 0) :
    ¬ ∀ x y z : SimpleMalcev7 R, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  rw [MalcevRing.leibniz_lie_iff_malcevJacobian_eq_zero]
  exact fun h ↦ malcevJacobian_e2_e3_e4_ne_zero h6 (h e2 e3 e4)

/-- Over any field `K` with `(2 : K) ≠ 0`, `SimpleMalcev7 K` is simple: every bracket-invariant
`K`-submodule is `⊥` or `⊤`. -/
theorem isSimple_ideal {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    (I : Submodule K (SimpleMalcev7 K))
    (hI : ∀ a : SimpleMalcev7 K, ∀ x ∈ I, ⁅a, x⁆ ∈ I) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have h2m : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2
    have he1_of_x1 : ∀ z ∈ I, z.x1 ≠ 0 → (e1 : SimpleMalcev7 K) ∈ I := by
      intro z hz hz1
      have hzz : z - (4 : K)⁻¹ • ⁅(e1 : SimpleMalcev7 K), ⁅(e1 : SimpleMalcev7 K), z⁆⁆ ∈ I :=
        I.sub_mem hz (I.smul_mem _ (hI e1 _ (hI e1 z hz)))
      have heq : z - (4 : K)⁻¹ • ⁅(e1 : SimpleMalcev7 K), ⁅(e1 : SimpleMalcev7 K), z⁆⁆ =
          z.x1 • e1 := by
        ext
        · simp [e1_def]
        all_goals
          simp only [sub_x2, sub_x3, sub_x4, sub_x5, sub_x6, sub_x7,
            smul_x2, smul_x3, smul_x4, smul_x5, smul_x6, smul_x7,
            lie_x1, lie_x2, lie_x3, lie_x4, lie_x5, lie_x6, lie_x7,
            e1_def, smul_eq_mul, mul_zero, zero_mul, sub_zero, add_zero]
          field_simp [h4]
          ring
      rw [heq] at hzz
      simpa [hz1] using I.smul_mem z.x1⁻¹ hzz
    have htop_of_e1 : (e1 : SimpleMalcev7 K) ∈ I → I = ⊤ := by
      intro he1
      have hvec : ∀ (v : SimpleMalcev7 K) (c : K), c ≠ 0 → ⁅v, e1⁆ = c • v → v ∈ I := by
        intro v c hc hv
        have h := I.smul_mem c⁻¹ (hI v e1 he1)
        rwa [hv, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
      have he2 : (e2 : SimpleMalcev7 K) ∈ I := hvec e2 (-2) h2m lie_e2_table.1
      have he3 : (e3 : SimpleMalcev7 K) ∈ I := hvec e3 2 h2 lie_e3_table.1
      have he4 : (e4 : SimpleMalcev7 K) ∈ I := hvec e4 (-2) h2m lie_e4_table.1
      have he5 : (e5 : SimpleMalcev7 K) ∈ I := hvec e5 2 h2 lie_e5_table.1
      have he6 : (e6 : SimpleMalcev7 K) ∈ I := hvec e6 (-2) h2m lie_e6_table.1
      have he7 : (e7 : SimpleMalcev7 K) ∈ I := hvec e7 2 h2 lie_e7_table.1
      rw [eq_top_iff]; intro v _; rw [eq_sum_basis v]
      exact I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem
        (I.smul_mem _ he1) (I.smul_mem _ he2)) (I.smul_mem _ he3))
        (I.smul_mem _ he4)) (I.smul_mem _ he5)) (I.smul_mem _ he6)) (I.smul_mem _ he7)
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbot (eq_bot_iff.mpr fun x hx ↦ by simp [hall x hx])
    apply htop_of_e1
    by_cases h1 : x.x1 ≠ 0
    · exact he1_of_x1 x hxI h1
    by_cases h2c : x.x2 ≠ 0
    · exact he1_of_x1 ⁅e3, x⁆ (hI e3 x hxI) (by simp [e3_def, h2c])
    by_cases h3c : x.x3 ≠ 0
    · exact he1_of_x1 ⁅e2, x⁆ (hI e2 x hxI) (by simp [e2_def, h3c])
    by_cases h4c : x.x4 ≠ 0
    · exact he1_of_x1 ⁅e5, x⁆ (hI e5 x hxI) (by simp [e5_def, h4c])
    by_cases h5c : x.x5 ≠ 0
    · exact he1_of_x1 ⁅e4, x⁆ (hI e4 x hxI) (by simp [e4_def, h5c])
    by_cases h6c : x.x6 ≠ 0
    · exact he1_of_x1 ⁅e7, x⁆ (hI e7 x hxI) (by simp [e7_def, h6c])
    by_cases h7c : x.x7 ≠ 0
    · exact he1_of_x1 ⁅e6, x⁆ (hI e6 x hxI) (by simp [e6_def, h7c])
    push Not at h1 h2c h3c h4c h5c h6c h7c
    exact False.elim (hx0 (SimpleMalcev7.ext h1 h2c h3c h4c h5c h6c h7c))

/-- `SimpleMalcev7 ℂ` is simple as a complex Malcev algebra. -/
theorem isSimple_complex (I : Submodule ℂ (SimpleMalcev7 ℂ))
    (hI : ∀ a : SimpleMalcev7 ℂ, ∀ x ∈ I, ⁅a, x⁆ ∈ I) : I = ⊥ ∨ I = ⊤ :=
  isSimple_ideal (by norm_num) I hI

end MalcevStructure

end SimpleMalcev7

/-! ### 2. Five-parameter family of `(-1)`-weighted Rota–Baxter operators -/

section GoncharovRotaBaxter

variable {R : Type u} [CommRing R] [Invertible (2 : R)]

/-- Five-parameter linear operator `goncharovRB α β γ δ μ` on `SimpleMalcev7 R`, defining a
`(-1)`-weighted Rota–Baxter operator over any commutative ring `R` with `2` invertible. -/
@[expose] def goncharovRB (α β γ δ μ : R) : SimpleMalcev7 R →ₗ[R] SimpleMalcev7 R where
  toFun x :=
    ⟨⅟(2 : R) * x.x1 - α * x.x3 - β * x.x4 - γ * x.x7,
     2 * α * x.x1 - δ * x.x4 + 2 * β * x.x7,
     x.x3,
     x.x4,
     2 * β * x.x1 + δ * x.x3 - μ * x.x7,
     2 * γ * x.x1 - 2 * β * x.x3 + μ * x.x4,
     x.x7⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

@[simp, grind =] theorem goncharovRB_x1 (α β γ δ μ : R) (x : SimpleMalcev7 R) :
    (goncharovRB α β γ δ μ x).x1 = ⅟(2 : R) * x.x1 - α * x.x3 - β * x.x4 - γ * x.x7 := rfl
@[simp, grind =] theorem goncharovRB_x2 (α β γ δ μ : R) (x : SimpleMalcev7 R) :
    (goncharovRB α β γ δ μ x).x2 = 2 * α * x.x1 - δ * x.x4 + 2 * β * x.x7 := rfl
@[simp, grind =] theorem goncharovRB_x3 (α β γ δ μ : R) (x : SimpleMalcev7 R) :
    (goncharovRB α β γ δ μ x).x3 = x.x3 := rfl
@[simp, grind =] theorem goncharovRB_x4 (α β γ δ μ : R) (x : SimpleMalcev7 R) :
    (goncharovRB α β γ δ μ x).x4 = x.x4 := rfl
@[simp, grind =] theorem goncharovRB_x5 (α β γ δ μ : R) (x : SimpleMalcev7 R) :
    (goncharovRB α β γ δ μ x).x5 = 2 * β * x.x1 + δ * x.x3 - μ * x.x7 := rfl
@[simp, grind =] theorem goncharovRB_x6 (α β γ δ μ : R) (x : SimpleMalcev7 R) :
    (goncharovRB α β γ δ μ x).x6 = 2 * γ * x.x1 - 2 * β * x.x3 + μ * x.x4 := rfl
@[simp, grind =] theorem goncharovRB_x7 (α β γ δ μ : R) (x : SimpleMalcev7 R) :
    (goncharovRB α β γ δ μ x).x7 = x.x7 := rfl

@[simp] theorem goncharovRB_e1 (α β γ δ μ : R) :
    goncharovRB α β γ δ μ SimpleMalcev7.e1 =
      ⅟(2 : R) • SimpleMalcev7.e1 + (2 * α) • SimpleMalcev7.e2 +
        (2 * β) • SimpleMalcev7.e5 + (2 * γ) • SimpleMalcev7.e6 := by
  ext <;> simp [SimpleMalcev7.e1_def, SimpleMalcev7.e2_def, SimpleMalcev7.e5_def,
    SimpleMalcev7.e6_def]

@[simp] theorem goncharovRB_e2 (α β γ δ μ : R) :
    goncharovRB α β γ δ μ SimpleMalcev7.e2 = 0 := by
  ext <;> simp [SimpleMalcev7.e2_def]

@[simp] theorem goncharovRB_e3 (α β γ δ μ : R) :
    goncharovRB α β γ δ μ SimpleMalcev7.e3 =
      SimpleMalcev7.e3 - α • SimpleMalcev7.e1 + δ • SimpleMalcev7.e5 -
        (2 * β) • SimpleMalcev7.e6 := by
  ext <;> simp [SimpleMalcev7.e1_def, SimpleMalcev7.e3_def, SimpleMalcev7.e5_def,
    SimpleMalcev7.e6_def]

@[simp] theorem goncharovRB_e4 (α β γ δ μ : R) :
    goncharovRB α β γ δ μ SimpleMalcev7.e4 =
      SimpleMalcev7.e4 - β • SimpleMalcev7.e1 - δ • SimpleMalcev7.e2 +
        μ • SimpleMalcev7.e6 := by
  ext <;> simp [SimpleMalcev7.e1_def, SimpleMalcev7.e2_def, SimpleMalcev7.e4_def,
    SimpleMalcev7.e6_def]

@[simp] theorem goncharovRB_e5 (α β γ δ μ : R) :
    goncharovRB α β γ δ μ SimpleMalcev7.e5 = 0 := by
  ext <;> simp [SimpleMalcev7.e5_def]

@[simp] theorem goncharovRB_e6 (α β γ δ μ : R) :
    goncharovRB α β γ δ μ SimpleMalcev7.e6 = 0 := by
  ext <;> simp [SimpleMalcev7.e6_def]

@[simp] theorem goncharovRB_e7 (α β γ δ μ : R) :
    goncharovRB α β γ δ μ SimpleMalcev7.e7 =
      SimpleMalcev7.e7 - γ • SimpleMalcev7.e1 + (2 * β) • SimpleMalcev7.e2 -
        μ • SimpleMalcev7.e5 := by
  ext <;> simp [SimpleMalcev7.e1_def, SimpleMalcev7.e2_def, SimpleMalcev7.e5_def,
    SimpleMalcev7.e7_def]

private lemma eq_of_two_mul_eq {a b : R} (h : (2 : R) * a = 2 * b) : a = b := by
  simpa [← mul_assoc] using congrArg (⅟(2 : R) * ·) h

/-- Every operator `goncharovRB α β γ δ μ` in the five-parameter family is a `(-1)`-weighted
Rota–Baxter operator on `SimpleMalcev7 R`. -/
theorem goncharovRB_isMalcevRotaBaxterOp (α β γ δ μ : R) :
    IsMalcevRotaBaxterOp (-1 : R) (goncharovRB α β γ δ μ) := by
  intro x y
  rcases x with ⟨x1, x2, x3, x4, x5, x6, x7⟩
  rcases y with ⟨y1, y2, y3, y4, y5, y6, y7⟩
  have hx1 : x1 = 2 * (⅟(2 : R) * x1) := by rw [← mul_assoc, mul_invOf_self, one_mul]
  have hy1 : y1 = 2 * (⅟(2 : R) * y1) := by rw [← mul_assoc, mul_invOf_self, one_mul]
  set u := ⅟(2 : R) * x1
  set v := ⅟(2 : R) * y1
  rw [hx1, hy1]
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  have h2' : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
  ext
  all_goals
    apply eq_of_two_mul_eq
    simp only [SimpleMalcev7.lie_x1, SimpleMalcev7.lie_x2, SimpleMalcev7.lie_x3,
      SimpleMalcev7.lie_x4, SimpleMalcev7.lie_x5, SimpleMalcev7.lie_x6, SimpleMalcev7.lie_x7,
      SimpleMalcev7.add_x1, SimpleMalcev7.add_x3, SimpleMalcev7.add_x4, SimpleMalcev7.add_x7,
      SimpleMalcev7.smul_x1, SimpleMalcev7.smul_x3, SimpleMalcev7.smul_x4, SimpleMalcev7.smul_x7,
      goncharovRB_x1, goncharovRB_x2, goncharovRB_x3, goncharovRB_x4,
      goncharovRB_x5, goncharovRB_x6, goncharovRB_x7, smul_eq_mul,
      ← mul_assoc, h2', one_mul, mul_sub, h2]
    ring

end GoncharovRotaBaxter

/-! ### 3. Induced post-Malcev algebra and full 49-entry table verification -/

section GoncharovPostMalcev

variable {R : Type u} [CommRing R] [Invertible (2 : R)]

/-- The five-parameter post-Malcev algebra induced on `SimpleMalcev7 R` by the `(-1)`-weighted
Rota–Baxter operator `goncharovRB α β γ δ μ`. -/
abbrev goncharovPostMalcev (α β γ δ μ : R) : Type u :=
  RotaBaxterPostMalcev (-1 : R) (goncharovRB α β γ δ μ)
    (adRep_isMalcevModuleAlgebra_of_sagle (R := R) SimpleMalcev7.satisfiesSagle)
    (goncharovRB_isMalcevRotaBaxterOp α β γ δ μ)

/-- Induced Malcev bracket on `goncharovPostMalcev α β γ δ μ`: `{x, y} = -⁅x, y⁆` (`λ = -1`). -/
theorem goncharovPostMalcev_lie (α β γ δ μ : R) (x y : SimpleMalcev7 R) :
    let of : SimpleMalcev7 R → goncharovPostMalcev α β γ δ μ := WeightedOOpPostMalcev.of
    ⁅of x, of y⁆ = of (-⁅x, y⁆) := by
  simp [WeightedOOpPostMalcev.lie_def]

/-- Induced post-Malcev product on `goncharovPostMalcev α β γ δ μ`:
`x ▷ y = ⁅goncharovRB α β γ δ μ x, y⁆`. -/
theorem goncharovPostMalcev_tri (α β γ δ μ : R) (x y : SimpleMalcev7 R) :
    let of : SimpleMalcev7 R → goncharovPostMalcev α β γ δ μ := WeightedOOpPostMalcev.of
    PostMalcevRing.tri (of x) (of y) = of ⁅goncharovRB α β γ δ μ x, y⁆ := rfl

private lemma tri_of_eq_of (α β γ δ μ : R) {x y z : SimpleMalcev7 R}
    (h : ⁅goncharovRB α β γ δ μ x, y⁆ = z) :
    PostMalcevRing.tri (WeightedOOpPostMalcev.of x : goncharovPostMalcev α β γ δ μ)
      (WeightedOOpPostMalcev.of y) = WeightedOOpPostMalcev.of z :=
  congrArg WeightedOOpPostMalcev.of h

open SimpleMalcev7 in
/-- Row `e1` of the `▷` table on `goncharovPostMalcev α β γ δ μ`. -/
theorem goncharovPostMalcev_tri_e1 (α β γ δ μ : R) :
    let of : SimpleMalcev7 R → goncharovPostMalcev α β γ δ μ := WeightedOOpPostMalcev.of
    PostMalcevRing.tri (of e1) (of e1) =
      of ((4 * β) • e5 - (4 * α) • e2 - (4 * γ) • e6) ∧
    PostMalcevRing.tri (of e1) (of e2) = of (e2 + (4 * γ) • e5) ∧
    PostMalcevRing.tri (of e1) (of e3) = of ((2 * α) • e1 - e3 + (4 * β) • e6) ∧
    PostMalcevRing.tri (of e1) (of e4) =
      of (e4 + (4 * α) • e7 - (2 * β) • e1 - (4 * γ) • e3) ∧
    PostMalcevRing.tri (of e1) (of e5) = of (-e5) ∧
    PostMalcevRing.tri (of e1) (of e6) = of (e6 - (4 * α) • e5) ∧
    PostMalcevRing.tri (of e1) (of e7) = of ((2 * γ) • e1 - e7 - (4 * β) • e2) := by
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply tri_of_eq_of; ext <;>
      simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def, ← mul_assoc, h2] <;> ring)

open SimpleMalcev7 in
/-- Row `e2` of the `▷` table on `goncharovPostMalcev α β γ δ μ` (identically zero). -/
theorem goncharovPostMalcev_tri_e2 (α β γ δ μ : R) :
    let of : SimpleMalcev7 R → goncharovPostMalcev α β γ δ μ := WeightedOOpPostMalcev.of
    PostMalcevRing.tri (of e2) (of e1) = 0 ∧ PostMalcevRing.tri (of e2) (of e2) = 0 ∧
    PostMalcevRing.tri (of e2) (of e3) = 0 ∧ PostMalcevRing.tri (of e2) (of e4) = 0 ∧
    PostMalcevRing.tri (of e2) (of e5) = 0 ∧ PostMalcevRing.tri (of e2) (of e6) = 0 ∧
    PostMalcevRing.tri (of e2) (of e7) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [goncharovPostMalcev_tri, goncharovRB_e2, MalcevRing.zero_lie]; rfl)

open SimpleMalcev7 in
/-- Row `e3` of the `▷` table on `goncharovPostMalcev α β γ δ μ`. -/
theorem goncharovPostMalcev_tri_e3 (α β γ δ μ : R) :
    let of : SimpleMalcev7 R → goncharovPostMalcev α β γ δ μ := WeightedOOpPostMalcev.of
    PostMalcevRing.tri (of e3) (of e1) = of ((2 : R) • e3 + (2 * δ) • e5 + (4 * β) • e6) ∧
    PostMalcevRing.tri (of e3) (of e2) = of (-e1 - (2 * α) • e2 - (4 * β) • e5) ∧
    PostMalcevRing.tri (of e3) (of e3) = of ((2 * α) • e3 + (2 * δ) • e6) ∧
    PostMalcevRing.tri (of e3) (of e4) = of ((4 * β) • e3 - (2 * α) • e4 - δ • e1) ∧
    PostMalcevRing.tri (of e3) (of e5) = of ((2 * α) • e5 - (2 : R) • e6) ∧
    PostMalcevRing.tri (of e3) (of e6) = of ((-2 * α) • e6) ∧
    PostMalcevRing.tri (of e3) (of e7) =
      of ((2 : R) • e4 + (2 * α) • e7 - (2 * δ) • e2 - (2 * β) • e1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply tri_of_eq_of; ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def])
  all_goals ring

open SimpleMalcev7 in
/-- Row `e4` of the `▷` table on `goncharovPostMalcev α β γ δ μ`. -/
theorem goncharovPostMalcev_tri_e4 (α β γ δ μ : R) :
    let of : SimpleMalcev7 R → goncharovPostMalcev α β γ δ μ := WeightedOOpPostMalcev.of
    PostMalcevRing.tri (of e4) (of e1) = of ((2 * δ) • e2 - (2 : R) • e4 - (2 * μ) • e6) ∧
    PostMalcevRing.tri (of e4) (of e2) = of ((2 * μ) • e5 - (2 : R) • e7 - (2 * β) • e2) ∧
    PostMalcevRing.tri (of e4) (of e3) = of ((2 * β) • e3 - δ • e1) ∧
    PostMalcevRing.tri (of e4) (of e4) =
      of ((-2 * β) • e4 - (2 * δ) • e7 - (2 * μ) • e3) ∧
    PostMalcevRing.tri (of e4) (of e5) = of (e1 + (2 * β) • e5) ∧
    PostMalcevRing.tri (of e4) (of e6) = of ((2 : R) • e3 + (2 * δ) • e5 - (2 * β) • e6) ∧
    PostMalcevRing.tri (of e4) (of e7) = of ((2 * β) • e7 + μ • e1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply tri_of_eq_of; ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def])

open SimpleMalcev7 in
/-- Row `e5` of the `▷` table on `goncharovPostMalcev α β γ δ μ` (identically zero). -/
theorem goncharovPostMalcev_tri_e5 (α β γ δ μ : R) :
    let of : SimpleMalcev7 R → goncharovPostMalcev α β γ δ μ := WeightedOOpPostMalcev.of
    PostMalcevRing.tri (of e5) (of e1) = 0 ∧ PostMalcevRing.tri (of e5) (of e2) = 0 ∧
    PostMalcevRing.tri (of e5) (of e3) = 0 ∧ PostMalcevRing.tri (of e5) (of e4) = 0 ∧
    PostMalcevRing.tri (of e5) (of e5) = 0 ∧ PostMalcevRing.tri (of e5) (of e6) = 0 ∧
    PostMalcevRing.tri (of e5) (of e7) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [goncharovPostMalcev_tri, goncharovRB_e5, MalcevRing.zero_lie]; rfl)

open SimpleMalcev7 in
/-- Row `e6` of the `▷` table on `goncharovPostMalcev α β γ δ μ` (identically zero). -/
theorem goncharovPostMalcev_tri_e6 (α β γ δ μ : R) :
    let of : SimpleMalcev7 R → goncharovPostMalcev α β γ δ μ := WeightedOOpPostMalcev.of
    PostMalcevRing.tri (of e6) (of e1) = 0 ∧ PostMalcevRing.tri (of e6) (of e2) = 0 ∧
    PostMalcevRing.tri (of e6) (of e3) = 0 ∧ PostMalcevRing.tri (of e6) (of e4) = 0 ∧
    PostMalcevRing.tri (of e6) (of e5) = 0 ∧ PostMalcevRing.tri (of e6) (of e6) = 0 ∧
    PostMalcevRing.tri (of e6) (of e7) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [goncharovPostMalcev_tri, goncharovRB_e6, MalcevRing.zero_lie]; rfl)

open SimpleMalcev7 in
/-- Row `e7` of the `▷` table on `goncharovPostMalcev α β γ δ μ`. -/
theorem goncharovPostMalcev_tri_e7 (α β γ δ μ : R) :
    let of : SimpleMalcev7 R → goncharovPostMalcev α β γ δ μ := WeightedOOpPostMalcev.of
    PostMalcevRing.tri (of e7) (of e1) = of ((2 : R) • e7 - (4 * β) • e2 - (2 * μ) • e5) ∧
    PostMalcevRing.tri (of e7) (of e2) = of ((-2 * γ) • e2) ∧
    PostMalcevRing.tri (of e7) (of e3) =
      of ((2 * β) • e1 + (2 * γ) • e3 - (2 : R) • e4 - (2 * μ) • e6) ∧
    PostMalcevRing.tri (of e7) (of e4) = of (μ • e1 - (2 * γ) • e4 + (4 * β) • e7) ∧
    PostMalcevRing.tri (of e7) (of e5) = of ((2 : R) • e2 + (2 * γ) • e5) ∧
    PostMalcevRing.tri (of e7) (of e6) = of (-e1 - (2 * γ) • e6 - (4 * β) • e5) ∧
    PostMalcevRing.tri (of e7) (of e7) = of ((2 * γ) • e7 + (2 * μ) • e2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply tri_of_eq_of; ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def])
  all_goals ring

/-- Complex specialization: over `ℂ`, `SimpleMalcev7 ℂ` is a `7`-dimensional simple non-Lie Malcev
algebra, and for every `(α, β, γ, δ, μ) ∈ ℂ⁵`, `goncharovRB α β γ δ μ` is a `(-1)`-weighted
Rota–Baxter operator inducing the complex post-Malcev algebra `goncharovPostMalcev α β γ δ μ`. -/
theorem goncharovPostMalcev_complex (α β γ δ μ : ℂ) :
    let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
    let of : SimpleMalcev7 ℂ → goncharovPostMalcev α β γ δ μ := WeightedOOpPostMalcev.of
    Module.finrank ℂ (SimpleMalcev7 ℂ) = 7 ∧
      malcevJacobian (SimpleMalcev7.e2 : SimpleMalcev7 ℂ) SimpleMalcev7.e3 SimpleMalcev7.e4 ≠ 0 ∧
      IsMalcevRotaBaxterOp (-1 : ℂ) (goncharovRB α β γ δ μ) ∧
      (∀ x y : SimpleMalcev7 ℂ,
        ⁅of x, of y⁆ = of (-⁅x, y⁆) ∧
        PostMalcevRing.tri (of x) (of y) = of ⁅goncharovRB α β γ δ μ x, y⁆) := by
  intro _ _
  exact ⟨SimpleMalcev7.finrank_eq_seven ℂ, SimpleMalcev7.malcevJacobian_e2_e3_e4_ne_zero_complex,
    goncharovRB_isMalcevRotaBaxterOp α β γ δ μ,
    fun x y ↦ ⟨goncharovPostMalcev_lie α β γ δ μ x y, rfl⟩⟩

end GoncharovPostMalcev

/-! ### 4. Counterexamples to the literal fourth axiom and free-`λ` bracket table -/

section Counterexamples

private lemma zeroRB_tri_e1_e1 {R : Type u} [CommRing R] [Invertible (2 : R)] :
    ⁅goncharovRB (0 : R) 0 0 0 0 SimpleMalcev7.e1, (SimpleMalcev7.e1 : SimpleMalcev7 R)⁆ =
      (0 : SimpleMalcev7 R) := by
  simp

private lemma zeroRB_tri_e1_e3 {R : Type u} [CommRing R] [Invertible (2 : R)] :
    ⁅goncharovRB (0 : R) 0 0 0 0 SimpleMalcev7.e1, (SimpleMalcev7.e3 : SimpleMalcev7 R)⁆ =
      -SimpleMalcev7.e3 := by
  have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
  rw [goncharovRB_e1]; simp [SimpleMalcev7.lie_e1_table.2.2.1, smul_smul, h2]

private lemma zeroRB_tri_e3_e1 {R : Type u} [CommRing R] [Invertible (2 : R)] :
    ⁅goncharovRB (0 : R) 0 0 0 0 SimpleMalcev7.e3, (SimpleMalcev7.e1 : SimpleMalcev7 R)⁆ =
      (2 : R) • SimpleMalcev7.e3 := by
  rw [goncharovRB_e3]; simp [SimpleMalcev7.lie_e3_table.1]

private lemma eq_zero_of_four_mul_eq_zero {R : Type u} [CommRing R] [Invertible (2 : R)] {r : R}
    (h : (4 : R) * r = 0) : r = 0 := by
  have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self 2
  calc r = (⅟(2 : R) * 2) * ((⅟(2 : R) * 2) * r) := by rw [h2, one_mul, one_mul]
    _ = ⅟(2 : R) * (⅟(2 : R) * ((4 : R) * r)) := by ring
    _ = 0 := by rw [h, mul_zero, mul_zero]

/-- Over any nontrivial commutative ring `R` with `2` invertible, the post-Malcev algebra
`goncharovPostMalcev 0 0 0 0 0` violates `SatisfiesLiteralPostMalcevFour`: at `(e1, e1, e3, e1)`,
the defect in the `e3` coordinate is `-4 ≠ 0`. -/
theorem not_satisfiesLiteralPostMalcevFour_simpleMalcev7 {R : Type u} [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] :
    ¬ SatisfiesLiteralPostMalcevFour
      (PostMalcevRing.tri :
        goncharovPostMalcev (0 : R) 0 0 0 0 →
          goncharovPostMalcev (0 : R) 0 0 0 0 →
          goncharovPostMalcev (0 : R) 0 0 0 0) := by
  intro hlit
  let of : SimpleMalcev7 R → goncharovPostMalcev (0 : R) 0 0 0 0 := WeightedOOpPostMalcev.of
  have h := hlit (of SimpleMalcev7.e1) (of SimpleMalcev7.e1) (of SimpleMalcev7.e3)
    (of SimpleMalcev7.e1)
  simp only [of, goncharovPostMalcev_tri, goncharovPostMalcev_lie,
    ← WeightedOOpPostMalcev.of_sub, ← WeightedOOpPostMalcev.of_add] at h
  replace h := congrArg WeightedOOpPostMalcev.toMod h
  simp only [WeightedOOpPostMalcev.toMod_of, zeroRB_tri_e1_e1, zeroRB_tri_e1_e3, zeroRB_tri_e3_e1,
    SimpleMalcev7.lie_e1_table.1, SimpleMalcev7.lie_e1_table.2.2.1,
    sub_self, neg_zero, add_zero, map_zero, MalcevRing.zero_lie, MalcevRing.lie_zero,
    sub_zero, zero_add] at h
  have hs13 : (-(SimpleMalcev7.e3 : SimpleMalcev7 R) - (2 : R) • SimpleMalcev7.e3 +
      -((-2 : R) • SimpleMalcev7.e3)) = -SimpleMalcev7.e3 := by
    rw [← neg_smul, neg_neg, ← neg_one_smul R SimpleMalcev7.e3, ← sub_smul, ← add_smul]
    congr 1; ring
  rw [hs13, map_neg, MalcevRing.neg_lie, zeroRB_tri_e3_e1, MalcevRing.lie_neg,
    MalcevAlgebra.lie_smul, zeroRB_tri_e1_e3, MalcevAlgebra.lie_smul,
    MalcevRing.lie_neg, zeroRB_tri_e1_e3, neg_neg, smul_neg, neg_neg] at h
  have hx3 := congrArg SimpleMalcev7.x3 h
  simp only [SimpleMalcev7.zero_x3, SimpleMalcev7.add_x3, SimpleMalcev7.smul_x3,
    SimpleMalcev7.e3_def, smul_eq_mul, mul_one] at hx3
  have h4 : (4 : R) * (1 : R) = 0 := by
    rw [mul_one, show (4 : R) = 2 + 2 by norm_num]; exact hx3.symm
  exact one_ne_zero (eq_zero_of_four_mul_eq_zero h4)

/-- Concrete complex counterexample: there exists a `7`-dimensional finite-dimensional non-Lie
post-Malcev `ℂ`-algebra violating `SatisfiesLiteralPostMalcevFour`. -/
theorem exists_postMalcevAlgebra_not_satisfiesLiteralPostMalcevFour :
    ∃ (A : Type) (_ : PostMalcevRing A) (_ : PostMalcevAlgebra ℂ A),
      Module.Finite ℂ A ∧ Module.finrank ℂ A = 7 ∧
        (∃ x y z : A, malcevJacobian x y z ≠ 0) ∧
        ¬ SatisfiesLiteralPostMalcevFour (PostMalcevRing.tri : A → A → A) := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  let A := goncharovPostMalcev (0 : ℂ) 0 0 0 0
  let of : SimpleMalcev7 ℂ → A := WeightedOOpPostMalcev.of
  let eA : A ≃ₗ[ℂ] SimpleMalcev7 ℂ :=
    { toFun := WeightedOOpPostMalcev.toMod, invFun := of,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨A, inferInstance, inferInstance, Module.Finite.equiv eA.symm, ?_, ?_,
    not_satisfiesLiteralPostMalcevFour_simpleMalcev7⟩
  · rw [eA.finrank_eq, SimpleMalcev7.finrank_eq_seven ℂ]
  · refine ⟨of SimpleMalcev7.e2, of SimpleMalcev7.e3, of SimpleMalcev7.e4, fun h ↦ ?_⟩
    have hlie : ∀ u v : SimpleMalcev7 ℂ, ⁅of u, of v⁆ = of (-⁅u, v⁆) :=
      goncharovPostMalcev_lie 0 0 0 0 0
    rw [malcevJacobian_apply, hlie, hlie, hlie, hlie, hlie, hlie] at h
    have hj := congrArg WeightedOOpPostMalcev.toMod h
    simp only [of, MalcevRing.neg_lie, neg_neg] at hj
    exact SimpleMalcev7.malcevJacobian_e2_e3_e4_ne_zero_complex hj

/-- The fourth post-Malcev identity for a binary product `tri` paired with the `lam`-scaled
bracket `lam • ⁅·, ·⁆` on `SimpleMalcev7 R`. -/
@[expose] def SatisfiesScaledPostMalcevFour {R : Type u} [CommRing R] (lam : R)
    (tri : SimpleMalcev7 R → SimpleMalcev7 R → SimpleMalcev7 R) : Prop :=
  ∀ x y z t : SimpleMalcev7 R,
    let s := fun u v ↦ tri u v - tri v u + lam • ⁅u, v⁆
    tri (s y z) (tri x t) =
      -tri (s (s x y) z) t - tri y (tri (s x z) t) + tri x (tri y (tri z t)) -
        tri z (tri x (tri y t))

theorem satisfiesScaledPostMalcevFour_def {R : Type u} [CommRing R] (lam : R)
    (tri : SimpleMalcev7 R → SimpleMalcev7 R → SimpleMalcev7 R) :
    SatisfiesScaledPostMalcevFour lam tri = ∀ x y z t : SimpleMalcev7 R,
      let s := fun u v ↦ tri u v - tri v u + lam • ⁅u, v⁆
      tri (s y z) (tri x t) =
        -tri (s (s x y) z) t - tri y (tri (s x z) t) + tri x (tri y (tri z t)) -
          tri z (tri x (tri y t)) := rfl

@[simp, grind =] theorem satisfiesScaledPostMalcevFour_iff {R : Type u} [CommRing R] {lam : R}
    {tri : SimpleMalcev7 R → SimpleMalcev7 R → SimpleMalcev7 R} :
    SatisfiesScaledPostMalcevFour lam tri ↔ ∀ x y z t : SimpleMalcev7 R,
      let s := fun u v ↦ tri u v - tri v u + lam • ⁅u, v⁆
      tri (s y z) (tri x t) =
        -tri (s (s x y) z) t - tri y (tri (s x z) t) + tri x (tri y (tri z t)) -
          tri z (tri x (tri y t)) := Iff.rfl

/-- Over any commutative ring `R` with `2` invertible, for any `lam ≠ -1`, pairing the scaled
bracket `{x, y} = lam • ⁅x, y⁆` with `x ▷ y = ⁅goncharovRB 0 0 0 0 0 x, y⁆` on `SimpleMalcev7 R`
violates the fourth post-Malcev identity at `(e1, e1, e3, e1)` with defect
`4 * (lam + 1) • e3 ≠ 0`. -/
theorem not_postMalcevFour_of_ne_neg_one_simpleMalcev7 {R : Type u} [CommRing R]
    [Invertible (2 : R)] {lam : R} (hlam : lam ≠ -1) :
    let tri : SimpleMalcev7 R → SimpleMalcev7 R → SimpleMalcev7 R :=
      fun x y ↦ ⁅goncharovRB (0 : R) 0 0 0 0 x, y⁆
    let s : SimpleMalcev7 R → SimpleMalcev7 R → SimpleMalcev7 R :=
      fun u v ↦ tri u v - tri v u + lam • ⁅u, v⁆
    tri (s SimpleMalcev7.e1 SimpleMalcev7.e3) (tri SimpleMalcev7.e1 SimpleMalcev7.e1) ≠
      -tri (s (s SimpleMalcev7.e1 SimpleMalcev7.e1) SimpleMalcev7.e3) SimpleMalcev7.e1 -
        tri SimpleMalcev7.e1 (tri (s SimpleMalcev7.e1 SimpleMalcev7.e3) SimpleMalcev7.e1) +
        tri SimpleMalcev7.e1
          (tri SimpleMalcev7.e1 (tri SimpleMalcev7.e3 SimpleMalcev7.e1)) -
        tri SimpleMalcev7.e3
          (tri SimpleMalcev7.e1 (tri SimpleMalcev7.e1 SimpleMalcev7.e1)) := by
  intro tri s heq
  have hs11 : s SimpleMalcev7.e1 SimpleMalcev7.e1 = 0 := by simp [s, tri]
  have hs13 : s SimpleMalcev7.e1 SimpleMalcev7.e3 = (-3 - 2 * lam) • SimpleMalcev7.e3 := by
    simp only [s, tri, zeroRB_tri_e1_e3, zeroRB_tri_e3_e1, SimpleMalcev7.lie_e1_table.2.2.1,
      smul_smul, ← neg_one_smul R SimpleMalcev7.e3, ← sub_smul, ← add_smul]
    congr 1; ring
  have hts : tri (s SimpleMalcev7.e1 SimpleMalcev7.e3) SimpleMalcev7.e1 =
      ((-3 - 2 * lam) * 2) • SimpleMalcev7.e3 := by
    rw [hs13]; simp only [tri, map_smul, MalcevAlgebra.smul_lie, zeroRB_tri_e3_e1, smul_smul]
  have h1ts : tri SimpleMalcev7.e1 (tri (s SimpleMalcev7.e1 SimpleMalcev7.e3) SimpleMalcev7.e1) =
      (6 + 4 * lam) • SimpleMalcev7.e3 := by
    rw [hts]; simp only [tri, MalcevAlgebra.lie_smul, zeroRB_tri_e1_e3, smul_neg, ← neg_smul]
    congr 1; ring
  have h1131 : tri SimpleMalcev7.e1 (tri SimpleMalcev7.e1
      (tri SimpleMalcev7.e3 SimpleMalcev7.e1)) = (2 : R) • SimpleMalcev7.e3 := by
    simp only [tri, zeroRB_tri_e3_e1, MalcevAlgebra.lie_smul, zeroRB_tri_e1_e3, smul_neg,
      MalcevRing.lie_neg, neg_neg]
  have h01 : tri SimpleMalcev7.e1 SimpleMalcev7.e1 = 0 := zeroRB_tri_e1_e1
  have h0s : s 0 SimpleMalcev7.e3 = 0 := by
    simp [s, tri, MalcevRing.zero_lie, MalcevRing.lie_zero]
  rw [h01, hs11, h0s, h1ts, h1131] at heq
  simp only [tri, map_zero, MalcevRing.zero_lie, MalcevRing.lie_zero, neg_zero, zero_sub,
    sub_zero] at heq
  have hx3 := congrArg SimpleMalcev7.x3 heq
  simp only [SimpleMalcev7.zero_x3, SimpleMalcev7.add_x3, SimpleMalcev7.neg_x3,
    SimpleMalcev7.smul_x3, SimpleMalcev7.e3_def, smul_eq_mul, mul_one] at hx3
  have h4 : (4 : R) * (lam + 1) = 0 := by
    calc (4 : R) * (lam + 1) = -(-(6 + 4 * lam) + 2) := by ring
      _ = 0 := by rw [← hx3, neg_zero]
  exact hlam (eq_neg_of_add_eq_zero_left (eq_zero_of_four_mul_eq_zero h4))

/-- For any `lam ≠ -1`, `SatisfiesScaledPostMalcevFour lam` fails for `goncharovRB 0 0 0 0 0` on
`SimpleMalcev7 R`. -/
theorem not_satisfiesScaledPostMalcevFour_of_ne_neg_one {R : Type u} [CommRing R]
    [Invertible (2 : R)] {lam : R} (hlam : lam ≠ -1) :
    ¬ SatisfiesScaledPostMalcevFour lam
      (fun x y : SimpleMalcev7 R ↦ ⁅goncharovRB (0 : R) 0 0 0 0 x, y⁆) :=
  fun h ↦ not_postMalcevFour_of_ne_neg_one_simpleMalcev7 hlam
    (h SimpleMalcev7.e1 SimpleMalcev7.e1 SimpleMalcev7.e3 SimpleMalcev7.e1)

/-- Equivalently, on `ScaledMalcev lam (SimpleMalcev7 R)` (whose bracket is `lam • ⁅·, ·⁆`), no
`PostMalcevRing` structure extending its `MalcevRing` structure can have product
`x ▷ y = ⁅goncharovRB 0 0 0 0 0 x, y⁆` when `lam ≠ -1`. -/
theorem not_exists_postMalcevRing_scaledMalcev_of_ne_neg_one {R : Type u} [CommRing R]
    [Invertible (2 : R)] {lam : R} (hlam : lam ≠ -1) :
    ¬ ∃ (P : PostMalcevRing (ScaledMalcev lam (SimpleMalcev7 R))),
      P.toMalcevRing = ScaledMalcev.instMalcevRing ∧
        ∀ x y : ScaledMalcev lam (SimpleMalcev7 R),
          P.tri x y =
            ScaledMalcev.of lam ⁅goncharovRB (0 : R) 0 0 0 0 x.toMalcev, y.toMalcev⁆ := by
  rintro ⟨P, hMR, htri⟩
  cases P with
  | mk _ _ _ _ _ _ hpm4 =>
    dsimp only at hMR htri
    subst hMR
    have h4 := congrArg ScaledMalcev.toMalcev
      (hpm4 (ScaledMalcev.of lam SimpleMalcev7.e1) (ScaledMalcev.of lam SimpleMalcev7.e1)
        (ScaledMalcev.of lam SimpleMalcev7.e3) (ScaledMalcev.of lam SimpleMalcev7.e1))
    dsimp only at h4
    simp only [htri, ScaledMalcev.lie_def, ← ScaledMalcev.of_sub, ← ScaledMalcev.of_add,
      ← ScaledMalcev.of_neg, ScaledMalcev.toMalcev_of] at h4
    exact not_postMalcevFour_of_ne_neg_one_simpleMalcev7 hlam h4

/-- Complex specialization of the free-`λ` bracket table counterexample: over `ℂ`, any `lam ≠ -1`
violates `SatisfiesScaledPostMalcevFour lam` on `SimpleMalcev7 ℂ` with `goncharovRB 0 0 0 0 0`. -/
theorem not_postMalcevFour_of_ne_neg_one_complex {lam : ℂ} (hlam : lam ≠ -1) :
    let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
    ¬ SatisfiesScaledPostMalcevFour lam
      (fun x y : SimpleMalcev7 ℂ ↦ ⁅goncharovRB (0 : ℂ) 0 0 0 0 x, y⁆) := by
  intro inst
  exact @not_satisfiesScaledPostMalcevFour_of_ne_neg_one ℂ _ inst lam hlam

end Counterexamples

end Papers.arxiv_2206_03629
