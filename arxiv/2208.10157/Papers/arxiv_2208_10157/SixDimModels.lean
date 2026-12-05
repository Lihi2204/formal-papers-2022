module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Shamsaki, P. Niroomand, "Characterizing
   nilpotent Lie algebras that satisfy on converse of the Schur's theorem", arXiv:2208.10157,
   https://arxiv.org/abs/2208.10157, DOI: https://doi.org/10.1007/s13398-023-01448-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10157.Models

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Nilpotent Models ($\dim \le 6$) and `UpperSixAlg` Framework

This module constructs the five-dimensional nilpotent Lie algebras `L53`, `L58`, `L59`, the
decomposable six-dimensional algebras `L6_3`, `L6_5`, `L6_6`, `L6_7`, `L6_8`, `L6_9`, and the
general `6`-dimensional strictly upper-triangular structure-constant framework (`UpperSixSpec`,
`UpperSixSpec.IsJacobi`, `UpperSixAlg`) underlying Section 1 (`main.tex`, lines 97--146) of
A. Shamsaki and P. Niroomand (`arXiv:2208.10157v1`).

## Main declarations

* `Papers.arxiv_2208_10157.L53`, `Papers.arxiv_2208_10157.L58`, `Papers.arxiv_2208_10157.L59`,
  `Papers.arxiv_2208_10157.L6_3`, `Papers.arxiv_2208_10157.L6_5`,
  `Papers.arxiv_2208_10157.L6_6`, `Papers.arxiv_2208_10157.L6_7`,
  `Papers.arxiv_2208_10157.L6_8`, `Papers.arxiv_2208_10157.L6_9`.
* `Papers.arxiv_2208_10157.UpperSixSpec`, `Papers.arxiv_2208_10157.UpperSixSpec.IsJacobi`,
  `Papers.arxiv_2208_10157.UpperSixAlg`.

## Source correspondence

* `main.tex` (`arXiv:2208.10157v1`), lines 96--146.
-/

public section

namespace Papers.arxiv_2208_10157

open LieAlgebra

/-! ### 1. Five-Dimensional Algebras `L_{5,3}`, `L_{5,8}`, `L_{5,9}` and Decomposable `L_{6,k}` -/

/-- **The 5-dimensional nilpotent Lie algebra $L_{5,3} = L_{4,3} \oplus A(1)$** (`main.tex`, line
97). -/
abbrev L53 (R : Type*) := L43 R × AbelianLieAlg R 1

/-- **The 5-dimensional stem nilpotent Lie algebra $L_{5,8}$** (`main.tex`, line 101):
$\langle x_1, x_2, x_3, x_4, x_5 \mid [x_1, x_2] = x_4,\; [x_1, x_3] = x_5 \rangle$. -/
@[ext]
structure L58 (R : Type*) where
  /-- Coordinate along $x_1$. -/
  x1 : R
  /-- Coordinate along $x_2$. -/
  x2 : R
  /-- Coordinate along $x_3$. -/
  x3 : R
  /-- Coordinate along $x_4 = [x_1, x_2]$. -/
  x4 : R
  /-- Coordinate along $x_5 = [x_1, x_3]$. -/
  x5 : R

namespace L58

/-- Coordinate bijection `L58 R ≃ (R × R) × (R × (R × R))`. -/
@[expose] def toProdEquiv (R : Type*) : L58 R ≃ (R × R) × (R × (R × R)) where
  toFun u := ((u.x1, u.x2), (u.x3, (u.x4, u.x5)))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Ring

variable {R : Type*} [CommRing R]

/-- Componentwise additive commutative group structure on `L58 R`. -/
instance instAddCommGroup : AddCommGroup (L58 R) := (toProdEquiv R).addCommGroup

/-- Componentwise `R`-module structure on `L58 R`. -/
instance instModule : Module R (L58 R) :=
  ({ toProdEquiv R with map_add' := fun _ _ ↦ rfl } :
    L58 R ≃+ (R × R) × (R × (R × R))).module R

variable (R) in
/-- Canonical `R`-linear equivalence `L58 R ≃ₗ[R] (R × R) × (R × (R × R))`. -/
@[expose] def toProdLinearEquiv : L58 R ≃ₗ[R] (R × R) × (R × (R × R)) where
  toEquiv := toProdEquiv R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `L58 R` is finitely generated as an `R`-module. -/
instance instModuleFinite : Module.Finite R (L58 R) :=
  Module.Finite.equiv (toProdLinearEquiv R).symm

@[simp] theorem zero_x1 : (0 : L58 R).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : L58 R).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : L58 R).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : L58 R).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : L58 R).x5 = 0 := rfl
@[simp] theorem add_x1 (a b : L58 R) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : L58 R) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : L58 R) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : L58 R) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem add_x5 (a b : L58 R) : (a + b).x5 = a.x5 + b.x5 := rfl
@[simp] theorem smul_x1 (r : R) (a : L58 R) : (r • a).x1 = r * a.x1 := rfl
@[simp] theorem smul_x2 (r : R) (a : L58 R) : (r • a).x2 = r * a.x2 := rfl
@[simp] theorem smul_x3 (r : R) (a : L58 R) : (r • a).x3 = r * a.x3 := rfl
@[simp] theorem smul_x4 (r : R) (a : L58 R) : (r • a).x4 = r * a.x4 := rfl
@[simp] theorem smul_x5 (r : R) (a : L58 R) : (r • a).x5 = r * a.x5 := rfl

/-- Lie ring structure on `L58 R`. -/
instance instLieRing : LieRing (L58 R) where
  bracket a b := ⟨0, 0, 0, a.x1 * b.x2 - b.x1 * a.x2, a.x1 * b.x3 - b.x1 * a.x3⟩
  add_lie a b c := L58.ext (by simp) (by simp) (by simp) (by simp; ring) (by simp; ring)
  lie_add a b c := L58.ext (by simp) (by simp) (by simp) (by simp; ring) (by simp; ring)
  lie_self a := by ext <;> simp
  leibniz_lie a b c := L58.ext (by simp) (by simp) (by simp) (by simp) (by simp)

@[simp] theorem lie_x1 (a b : L58 R) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem lie_x2 (a b : L58 R) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem lie_x3 (a b : L58 R) : ⁅a, b⁆.x3 = 0 := rfl
@[simp] theorem lie_x4 (a b : L58 R) : ⁅a, b⁆.x4 = a.x1 * b.x2 - b.x1 * a.x2 := rfl
@[simp] theorem lie_x5 (a b : L58 R) : ⁅a, b⁆.x5 = a.x1 * b.x3 - b.x1 * a.x3 := rfl

/-- `R`-Lie algebra structure on `L58 R`. -/
instance instLieAlgebra : LieAlgebra R (L58 R) where
  lie_smul r a b := L58.ext (by simp) (by simp) (by simp) (by simp; ring) (by simp; ring)

/-- `L58 R` is `2`-step nilpotent. -/
instance instIsNilpotent : LieRing.IsNilpotent (L58 R) := by
  refine (LieModule.isNilpotent_iff R (L58 R) (L58 R)).mpr ⟨2, ?_⟩
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro a _ b hb
  have hb' : b ∈ (LieModule.lowerCentralSeries R (L58 R) (L58 R) 1).toSubmodule := hb
  clear hb
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hb'
  have hc : b.x1 = 0 ∧ b.x2 = 0 ∧ b.x3 = 0 := by
    induction hb' using Submodule.span_induction with
    | mem _ h => rcases h with ⟨u, -, v, -, rfl⟩; simp
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul r _ _ h1 => simp [h1]
  ext <;> simp [hc.1, hc.2.1, hc.2.2]

end Ring

end L58

/-- **The 5-dimensional stem nilpotent Lie algebra $L_{5,9}$** (`main.tex`, line 102):
$\langle x_1, x_2, x_3, x_4, x_5 \mid [x_1, x_2] = x_3,\; [x_1, x_3] = x_4,\;
[x_2, x_3] = x_5 \rangle$. -/
@[ext]
structure L59 (R : Type*) where
  /-- Coordinate along $x_1$. -/
  x1 : R
  /-- Coordinate along $x_2$. -/
  x2 : R
  /-- Coordinate along $x_3 = [x_1, x_2]$. -/
  x3 : R
  /-- Coordinate along $x_4 = [x_1, x_3]$. -/
  x4 : R
  /-- Coordinate along $x_5 = [x_2, x_3]$. -/
  x5 : R

namespace L59

/-- Coordinate bijection `L59 R ≃ (R × R) × (R × (R × R))`. -/
@[expose] def toProdEquiv (R : Type*) : L59 R ≃ (R × R) × (R × (R × R)) where
  toFun u := ((u.x1, u.x2), (u.x3, (u.x4, u.x5)))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Ring

variable {R : Type*} [CommRing R]

/-- Componentwise additive commutative group structure on `L59 R`. -/
instance instAddCommGroup : AddCommGroup (L59 R) := (toProdEquiv R).addCommGroup

/-- Componentwise `R`-module structure on `L59 R`. -/
instance instModule : Module R (L59 R) :=
  ({ toProdEquiv R with map_add' := fun _ _ ↦ rfl } :
    L59 R ≃+ (R × R) × (R × (R × R))).module R

variable (R) in
/-- Canonical `R`-linear equivalence `L59 R ≃ₗ[R] (R × R) × (R × (R × R))`. -/
@[expose] def toProdLinearEquiv : L59 R ≃ₗ[R] (R × R) × (R × (R × R)) where
  toEquiv := toProdEquiv R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `L59 R` is finitely generated as an `R`-module. -/
instance instModuleFinite : Module.Finite R (L59 R) :=
  Module.Finite.equiv (toProdLinearEquiv R).symm

@[simp] theorem zero_x1 : (0 : L59 R).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : L59 R).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : L59 R).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : L59 R).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : L59 R).x5 = 0 := rfl
@[simp] theorem add_x1 (a b : L59 R) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : L59 R) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : L59 R) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : L59 R) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem add_x5 (a b : L59 R) : (a + b).x5 = a.x5 + b.x5 := rfl
@[simp] theorem smul_x1 (r : R) (a : L59 R) : (r • a).x1 = r * a.x1 := rfl
@[simp] theorem smul_x2 (r : R) (a : L59 R) : (r • a).x2 = r * a.x2 := rfl
@[simp] theorem smul_x3 (r : R) (a : L59 R) : (r • a).x3 = r * a.x3 := rfl
@[simp] theorem smul_x4 (r : R) (a : L59 R) : (r • a).x4 = r * a.x4 := rfl
@[simp] theorem smul_x5 (r : R) (a : L59 R) : (r • a).x5 = r * a.x5 := rfl

/-- Lie ring structure on `L59 R`. -/
instance instLieRing : LieRing (L59 R) where
  bracket a b :=
    ⟨0, 0, a.x1 * b.x2 - b.x1 * a.x2, a.x1 * b.x3 - b.x1 * a.x3, a.x2 * b.x3 - b.x2 * a.x3⟩
  add_lie a b c := L59.ext (by simp) (by simp) (by simp; ring) (by simp; ring) (by simp; ring)
  lie_add a b c := L59.ext (by simp) (by simp) (by simp; ring) (by simp; ring) (by simp; ring)
  lie_self a := by ext <;> simp
  leibniz_lie a b c := L59.ext (by simp) (by simp) (by simp) (by simp; ring) (by simp; ring)

@[simp] theorem lie_x1 (a b : L59 R) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem lie_x2 (a b : L59 R) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem lie_x3 (a b : L59 R) : ⁅a, b⁆.x3 = a.x1 * b.x2 - b.x1 * a.x2 := rfl
@[simp] theorem lie_x4 (a b : L59 R) : ⁅a, b⁆.x4 = a.x1 * b.x3 - b.x1 * a.x3 := rfl
@[simp] theorem lie_x5 (a b : L59 R) : ⁅a, b⁆.x5 = a.x2 * b.x3 - b.x2 * a.x3 := rfl

/-- `R`-Lie algebra structure on `L59 R`. -/
instance instLieAlgebra : LieAlgebra R (L59 R) where
  lie_smul r a b := L59.ext (by simp) (by simp) (by simp; ring) (by simp; ring) (by simp; ring)

/-- `L59 R` is `3`-step nilpotent. -/
instance instIsNilpotent : LieRing.IsNilpotent (L59 R) := by
  refine (LieModule.isNilpotent_iff R (L59 R) (L59 R)).mpr ⟨3, ?_⟩
  have hlcs1 : ∀ u ∈ LieModule.lowerCentralSeries R (L59 R) (L59 R) 1,
      u.x1 = 0 ∧ u.x2 = 0 := by
    intro u hu
    have hu' : u ∈ (LieModule.lowerCentralSeries R (L59 R) (L59 R) 1).toSubmodule := hu
    clear hu
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
    induction hu' using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; simp
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul r _ _ h1 => simp [h1]
  have hlcs2 : ∀ u ∈ LieModule.lowerCentralSeries R (L59 R) (L59 R) 2,
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 := by
    intro u hu
    have hu' : u ∈ (LieModule.lowerCentralSeries R (L59 R) (L59 R) 2).toSubmodule := hu
    clear hu
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
    induction hu' using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, -, b, hb, rfl⟩
      obtain ⟨h1, h2⟩ := hlcs1 b hb
      simp [h1, h2]
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul r _ _ h1 => simp [h1]
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro a _ b hb
  obtain ⟨h1, h2, h3⟩ := hlcs2 b hb
  ext <;> simp [h1, h2, h3]

end Ring

end L59

/-- **Decomposable 6-dimensional nilpotent Lie algebras $L_{6,k} = L_{5,k} \oplus A(1)$**
(`main.tex`, line 103, for $k = 3, 5, 6, 7, 8, 9$). -/
abbrev L6_3 (R : Type*) := L53 R × AbelianLieAlg R 1

/-- $L_{6,5} = L_{5,5} \oplus A(1)$ (`main.tex`, line 103). -/
abbrev L6_5 (R : Type*) := L55 R × AbelianLieAlg R 1

/-- $L_{6,6} = L_{5,6} \oplus A(1)$ (`main.tex`, line 103). -/
abbrev L6_6 (R : Type*) := L56 R × AbelianLieAlg R 1

/-- $L_{6,7} = L_{5,7} \oplus A(1)$ (`main.tex`, line 103). -/
abbrev L6_7 (R : Type*) := L57 R × AbelianLieAlg R 1

/-- $L_{6,8} = L_{5,8} \oplus A(1)$ (`main.tex`, line 103). -/
abbrev L6_8 (R : Type*) := L58 R × AbelianLieAlg R 1

/-- $L_{6,9} = L_{5,9} \oplus A(1)$ (`main.tex`, line 103). -/
abbrev L6_9 (R : Type*) := L59 R × AbelianLieAlg R 1

/-! ### 2. Strictly Upper-Triangular 6-Dimensional Structure-Constant Framework -/

/-- Structure-constant specification for a `6`-dimensional strictly upper-triangular algebra on
basis $x_1, \dots, x_6$ with $x_6$ central (`main.tex`, lines 104--146). -/
structure UpperSixSpec (R : Type*) [Zero R] where
  /-- Coefficient of $x_3$ in $[x_1, x_2]$. -/
  c12_3 : R := 0
  /-- Coefficient of $x_4$ in $[x_1, x_2]$. -/
  c12_4 : R := 0
  /-- Coefficient of $x_5$ in $[x_1, x_2]$. -/
  c12_5 : R := 0
  /-- Coefficient of $x_4$ in $[x_1, x_3]$. -/
  c13_4 : R := 0
  /-- Coefficient of $x_5$ in $[x_1, x_3]$. -/
  c13_5 : R := 0
  /-- Coefficient of $x_6$ in $[x_1, x_3]$. -/
  c13_6 : R := 0
  /-- Coefficient of $x_5$ in $[x_1, x_4]$. -/
  c14_5 : R := 0
  /-- Coefficient of $x_6$ in $[x_1, x_4]$. -/
  c14_6 : R := 0
  /-- Coefficient of $x_6$ in $[x_1, x_5]$. -/
  c15_6 : R := 0
  /-- Coefficient of $x_5$ in $[x_2, x_3]$. -/
  c23_5 : R := 0
  /-- Coefficient of $x_6$ in $[x_2, x_3]$. -/
  c23_6 : R := 0
  /-- Coefficient of $x_5$ in $[x_2, x_4]$. -/
  c24_5 : R := 0
  /-- Coefficient of $x_6$ in $[x_2, x_4]$. -/
  c24_6 : R := 0
  /-- Coefficient of $x_6$ in $[x_2, x_5]$. -/
  c25_6 : R := 0
  /-- Coefficient of $x_5$ in $[x_3, x_4]$. -/
  c34_5 : R := 0
  /-- Coefficient of $x_6$ in $[x_3, x_4]$. -/
  c34_6 : R := 0
  /-- Coefficient of $x_6$ in $[x_3, x_5]$. -/
  c35_6 : R := 0
  /-- Coefficient of $x_6$ in $[x_4, x_5]$. -/
  c45_6 : R := 0

/-- Exact polynomial Jacobi conditions on `S : UpperSixSpec R`. -/
class UpperSixSpec.IsJacobi {R : Type*} [CommRing R] (S : UpperSixSpec R) : Prop where
  /-- Jacobi identity on $(x_1, x_2, x_3)$ along $x_5$. -/
  x5_123 : S.c12_4 * S.c34_5 - S.c13_4 * S.c24_5 = 0
  /-- Jacobi identity on $(x_1, x_2, x_4)$ along $x_5$. -/
  x5_124 : S.c12_3 * S.c34_5 = 0
  /-- Jacobi identity on $(x_1, x_2, x_3)$ along $x_6$. -/
  x6_123 : S.c15_6 * S.c23_5 - S.c24_6 * S.c13_4 - S.c25_6 * S.c13_5 +
    S.c34_6 * S.c12_4 + S.c35_6 * S.c12_5 = 0
  /-- Jacobi identity on $(x_1, x_2, x_4)$ along $x_6$. -/
  x6_124 : S.c15_6 * S.c24_5 - S.c25_6 * S.c14_5 - S.c34_6 * S.c12_3 +
    S.c45_6 * S.c12_5 = 0
  /-- Jacobi identity on $(x_1, x_2, x_5)$ along $x_6$. -/
  x6_125 : S.c12_3 * S.c35_6 + S.c12_4 * S.c45_6 = 0
  /-- Jacobi identity on $(x_1, x_3, x_4)$ along $x_6$. -/
  x6_134 : S.c15_6 * S.c34_5 - S.c35_6 * S.c14_5 + S.c45_6 * S.c13_5 = 0
  /-- Jacobi identity on $(x_1, x_3, x_5)$ along $x_6$. -/
  x6_135 : S.c13_4 * S.c45_6 = 0
  /-- Jacobi identity on $(x_2, x_3, x_4)$ along $x_6$. -/
  x6_234 : S.c25_6 * S.c34_5 - S.c35_6 * S.c24_5 + S.c45_6 * S.c23_5 = 0

/-- Six-dimensional carrier equipped with the skew-symmetric bilinear bracket determined by
`S : UpperSixSpec R`. -/
@[ext]
structure UpperSixAlg {R : Type*} [Zero R] (S : UpperSixSpec R) where
  /-- Coordinate along $x_1$. -/
  x1 : R
  /-- Coordinate along $x_2$. -/
  x2 : R
  /-- Coordinate along $x_3$. -/
  x3 : R
  /-- Coordinate along $x_4$. -/
  x4 : R
  /-- Coordinate along $x_5$. -/
  x5 : R
  /-- Coordinate along $x_6$. -/
  x6 : R

namespace UpperSixAlg

/-- Coordinate bijection `UpperSixAlg S ≃ ((R × R) × (R × R)) × (R × R)`. -/
@[expose] def toProdEquiv {R : Type*} [Zero R] (S : UpperSixSpec R) :
    UpperSixAlg S ≃ ((R × R) × (R × R)) × (R × R) where
  toFun u := (((u.x1, u.x2), (u.x3, u.x4)), (u.x5, u.x6))
  invFun p := ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Ring

variable {R : Type*} [CommRing R] {S : UpperSixSpec R}

/-- Componentwise additive commutative group structure on `UpperSixAlg S`. -/
instance instAddCommGroup : AddCommGroup (UpperSixAlg S) := (toProdEquiv S).addCommGroup

/-- Componentwise `R`-module structure on `UpperSixAlg S`. -/
instance instModule : Module R (UpperSixAlg S) :=
  ({ toProdEquiv S with map_add' := fun _ _ ↦ rfl } :
    UpperSixAlg S ≃+ ((R × R) × (R × R)) × (R × R)).module R

variable (S) in
/-- Canonical `R`-linear equivalence `UpperSixAlg S ≃ₗ[R] ((R × R) × (R × R)) × (R × R)`. -/
@[expose] def toProdLinearEquiv : UpperSixAlg S ≃ₗ[R] ((R × R) × (R × R)) × (R × R) where
  toEquiv := toProdEquiv S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `UpperSixAlg S` is finitely generated as an `R`-module. -/
instance instModuleFinite : Module.Finite R (UpperSixAlg S) :=
  Module.Finite.equiv (toProdLinearEquiv S).symm

/-- `UpperSixAlg S` is free as an `R`-module. -/
instance instModuleFree : Module.Free R (UpperSixAlg S) :=
  Module.Free.of_equiv (toProdLinearEquiv S).symm

@[simp] theorem zero_x1 : (0 : UpperSixAlg S).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : UpperSixAlg S).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : UpperSixAlg S).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : UpperSixAlg S).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : UpperSixAlg S).x5 = 0 := rfl
@[simp] theorem zero_x6 : (0 : UpperSixAlg S).x6 = 0 := rfl
@[simp] theorem add_x1 (a b : UpperSixAlg S) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : UpperSixAlg S) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : UpperSixAlg S) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : UpperSixAlg S) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem add_x5 (a b : UpperSixAlg S) : (a + b).x5 = a.x5 + b.x5 := rfl
@[simp] theorem add_x6 (a b : UpperSixAlg S) : (a + b).x6 = a.x6 + b.x6 := rfl
@[simp] theorem neg_x1 (a : UpperSixAlg S) : (-a).x1 = -a.x1 := rfl
@[simp] theorem neg_x2 (a : UpperSixAlg S) : (-a).x2 = -a.x2 := rfl
@[simp] theorem neg_x3 (a : UpperSixAlg S) : (-a).x3 = -a.x3 := rfl
@[simp] theorem neg_x4 (a : UpperSixAlg S) : (-a).x4 = -a.x4 := rfl
@[simp] theorem neg_x5 (a : UpperSixAlg S) : (-a).x5 = -a.x5 := rfl
@[simp] theorem neg_x6 (a : UpperSixAlg S) : (-a).x6 = -a.x6 := rfl
@[simp] theorem sub_x1 (a b : UpperSixAlg S) : (a - b).x1 = a.x1 - b.x1 := rfl
@[simp] theorem sub_x2 (a b : UpperSixAlg S) : (a - b).x2 = a.x2 - b.x2 := rfl
@[simp] theorem sub_x3 (a b : UpperSixAlg S) : (a - b).x3 = a.x3 - b.x3 := rfl
@[simp] theorem sub_x4 (a b : UpperSixAlg S) : (a - b).x4 = a.x4 - b.x4 := rfl
@[simp] theorem sub_x5 (a b : UpperSixAlg S) : (a - b).x5 = a.x5 - b.x5 := rfl
@[simp] theorem sub_x6 (a b : UpperSixAlg S) : (a - b).x6 = a.x6 - b.x6 := rfl
@[simp] theorem smul_x1 (r : R) (a : UpperSixAlg S) : (r • a).x1 = r * a.x1 := rfl
@[simp] theorem smul_x2 (r : R) (a : UpperSixAlg S) : (r • a).x2 = r * a.x2 := rfl
@[simp] theorem smul_x3 (r : R) (a : UpperSixAlg S) : (r • a).x3 = r * a.x3 := rfl
@[simp] theorem smul_x4 (r : R) (a : UpperSixAlg S) : (r • a).x4 = r * a.x4 := rfl
@[simp] theorem smul_x5 (r : R) (a : UpperSixAlg S) : (r • a).x5 = r * a.x5 := rfl
@[simp] theorem smul_x6 (r : R) (a : UpperSixAlg S) : (r • a).x6 = r * a.x6 := rfl

/-- Raw skew-symmetric bracket on `UpperSixAlg S` (defined even before imposing `S.IsJacobi`). -/
instance instBracket : Bracket (UpperSixAlg S) (UpperSixAlg S) where
  bracket a b :=
    let d12 := a.x1 * b.x2 - b.x1 * a.x2
    let d13 := a.x1 * b.x3 - b.x1 * a.x3
    let d14 := a.x1 * b.x4 - b.x1 * a.x4
    let d15 := a.x1 * b.x5 - b.x1 * a.x5
    let d23 := a.x2 * b.x3 - b.x2 * a.x3
    let d24 := a.x2 * b.x4 - b.x2 * a.x4
    let d25 := a.x2 * b.x5 - b.x2 * a.x5
    let d34 := a.x3 * b.x4 - b.x3 * a.x4
    let d35 := a.x3 * b.x5 - b.x3 * a.x5
    let d45 := a.x4 * b.x5 - b.x4 * a.x5
    { x1 := 0
      x2 := 0
      x3 := S.c12_3 * d12
      x4 := S.c12_4 * d12 + S.c13_4 * d13
      x5 := S.c12_5 * d12 + S.c13_5 * d13 + S.c14_5 * d14 +
        S.c23_5 * d23 + S.c24_5 * d24 + S.c34_5 * d34
      x6 := S.c13_6 * d13 + S.c14_6 * d14 + S.c15_6 * d15 +
        S.c23_6 * d23 + S.c24_6 * d24 + S.c25_6 * d25 +
        S.c34_6 * d34 + S.c35_6 * d35 + S.c45_6 * d45 }

@[simp] theorem lie_x1 (a b : UpperSixAlg S) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem lie_x2 (a b : UpperSixAlg S) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem lie_x3 (a b : UpperSixAlg S) :
    ⁅a, b⁆.x3 = S.c12_3 * (a.x1 * b.x2 - b.x1 * a.x2) := rfl
@[simp] theorem lie_x4 (a b : UpperSixAlg S) :
    ⁅a, b⁆.x4 = S.c12_4 * (a.x1 * b.x2 - b.x1 * a.x2) +
      S.c13_4 * (a.x1 * b.x3 - b.x1 * a.x3) := rfl
@[simp] theorem lie_x5 (a b : UpperSixAlg S) :
    ⁅a, b⁆.x5 = S.c12_5 * (a.x1 * b.x2 - b.x1 * a.x2) +
      S.c13_5 * (a.x1 * b.x3 - b.x1 * a.x3) + S.c14_5 * (a.x1 * b.x4 - b.x1 * a.x4) +
      S.c23_5 * (a.x2 * b.x3 - b.x2 * a.x3) + S.c24_5 * (a.x2 * b.x4 - b.x2 * a.x4) +
      S.c34_5 * (a.x3 * b.x4 - b.x3 * a.x4) := rfl
@[simp] theorem lie_x6 (a b : UpperSixAlg S) :
    ⁅a, b⁆.x6 = S.c13_6 * (a.x1 * b.x3 - b.x1 * a.x3) +
      S.c14_6 * (a.x1 * b.x4 - b.x1 * a.x4) + S.c15_6 * (a.x1 * b.x5 - b.x1 * a.x5) +
      S.c23_6 * (a.x2 * b.x3 - b.x2 * a.x3) + S.c24_6 * (a.x2 * b.x4 - b.x2 * a.x4) +
      S.c25_6 * (a.x2 * b.x5 - b.x2 * a.x5) + S.c34_6 * (a.x3 * b.x4 - b.x3 * a.x4) +
      S.c35_6 * (a.x3 * b.x5 - b.x3 * a.x5) + S.c45_6 * (a.x4 * b.x5 - b.x4 * a.x5) := rfl

private def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : R) : R :=
  a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)

/-- When `S.IsJacobi` holds, `UpperSixAlg S` is a Lie ring. -/
instance instLieRing [hJ : S.IsJacobi] : LieRing (UpperSixAlg S) where
  add_lie a b c := UpperSixAlg.ext (by simp) (by simp) (by simp; ring) (by simp; ring)
    (by simp; ring) (by simp; ring)
  lie_add a b c := UpperSixAlg.ext (by simp) (by simp) (by simp; ring) (by simp; ring)
    (by simp; ring) (by simp; ring)
  lie_self a := UpperSixAlg.ext rfl rfl (by simp) (by simp) (by simp) (by simp)
  leibniz_lie a b c := by
    refine UpperSixAlg.ext (by simp) (by simp) (by simp) (by simp; ring) ?_ ?_
    · rw [← sub_eq_zero]
      have hid : ⁅a, ⁅b, c⁆⁆.x5 - (⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆).x5 =
          (S.c12_4 * S.c34_5 - S.c13_4 * S.c24_5) *
            det3 a.x1 a.x2 a.x3 b.x1 b.x2 b.x3 c.x1 c.x2 c.x3 -
          (S.c12_3 * S.c34_5) *
            det3 a.x1 a.x2 a.x4 b.x1 b.x2 b.x4 c.x1 c.x2 c.x4 := by
        simp only [lie_x1, lie_x2, lie_x3, lie_x4, lie_x5, add_x5, det3]
        ring
      rw [hid, hJ.x5_123, hJ.x5_124]
      simp
    · rw [← sub_eq_zero]
      have hid : ⁅a, ⁅b, c⁆⁆.x6 - (⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆).x6 =
          (S.c15_6 * S.c23_5 - S.c24_6 * S.c13_4 - S.c25_6 * S.c13_5 +
              S.c34_6 * S.c12_4 + S.c35_6 * S.c12_5) *
            det3 a.x1 a.x2 a.x3 b.x1 b.x2 b.x3 c.x1 c.x2 c.x3 +
          (S.c15_6 * S.c24_5 - S.c25_6 * S.c14_5 - S.c34_6 * S.c12_3 +
              S.c45_6 * S.c12_5) *
            det3 a.x1 a.x2 a.x4 b.x1 b.x2 b.x4 c.x1 c.x2 c.x4 -
          (S.c12_3 * S.c35_6 + S.c12_4 * S.c45_6) *
            det3 a.x1 a.x2 a.x5 b.x1 b.x2 b.x5 c.x1 c.x2 c.x5 +
          (S.c15_6 * S.c34_5 - S.c35_6 * S.c14_5 + S.c45_6 * S.c13_5) *
            det3 a.x1 a.x3 a.x4 b.x1 b.x3 b.x4 c.x1 c.x3 c.x4 -
          (S.c13_4 * S.c45_6) *
            det3 a.x1 a.x3 a.x5 b.x1 b.x3 b.x5 c.x1 c.x3 c.x5 +
          (S.c25_6 * S.c34_5 - S.c35_6 * S.c24_5 + S.c45_6 * S.c23_5) *
            det3 a.x2 a.x3 a.x4 b.x2 b.x3 b.x4 c.x2 c.x3 c.x4 := by
        simp only [lie_x1, lie_x2, lie_x3, lie_x4, lie_x5, lie_x6, add_x6, det3]
        ring
      rw [hid, hJ.x6_123, hJ.x6_124, hJ.x6_125, hJ.x6_134, hJ.x6_135, hJ.x6_234]
      simp

/-- When `S.IsJacobi` holds, `UpperSixAlg S` is an `R`-Lie algebra. -/
instance instLieAlgebra [S.IsJacobi] : LieAlgebra R (UpperSixAlg S) where
  lie_smul r a b := UpperSixAlg.ext (by simp) (by simp) (by simp; ring) (by simp; ring)
    (by simp; ring) (by simp; ring)

private lemma lcs_succ_ind [S.IsJacobi] {k : ℕ} (P : UpperSixAlg S → Prop)
    {u : UpperSixAlg S}
    (hu : u ∈ LieModule.lowerCentralSeries R (UpperSixAlg S) (UpperSixAlg S) (k + 1))
    (hmem : ∀ a b : UpperSixAlg S,
      b ∈ LieModule.lowerCentralSeries R (UpperSixAlg S) (UpperSixAlg S) k → P ⁅a, b⁆)
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) (x : UpperSixAlg S), P x → P (r • x)) : P u := by
  have hu' : u ∈
      (LieModule.lowerCentralSeries R (UpperSixAlg S) (UpperSixAlg S) (k + 1)).toSubmodule := hu
  clear hu
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
  induction hu' using Submodule.span_induction with
  | mem _ h => rcases h with ⟨a, -, b, hb, rfl⟩; exact hmem a b hb
  | zero => exact hzero
  | add _ _ _ _ ha hb => exact hadd _ _ ha hb
  | smul r _ _ ha => exact hsmul r _ ha

/-- Every `UpperSixAlg S` (with `S.IsJacobi`) is nilpotent (of class at most `5`). -/
instance instIsNilpotent [S.IsJacobi] : LieRing.IsNilpotent (UpperSixAlg S) := by
  refine (LieModule.isNilpotent_iff R (UpperSixAlg S) (UpperSixAlg S)).mpr ⟨5, ?_⟩
  have h1 : ∀ u ∈ LieModule.lowerCentralSeries R (UpperSixAlg S) (UpperSixAlg S) 1,
      u.x1 = 0 ∧ u.x2 = 0 := fun u hu ↦
    lcs_succ_ind (fun v ↦ v.x1 = 0 ∧ v.x2 = 0) hu (fun _ _ _ ↦ by simp) (by simp)
      (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha])
  have h2 : ∀ u ∈ LieModule.lowerCentralSeries R (UpperSixAlg S) (UpperSixAlg S) 2,
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 := fun u hu ↦
    lcs_succ_ind (fun v ↦ v.x1 = 0 ∧ v.x2 = 0 ∧ v.x3 = 0) hu
      (fun _ b hb ↦ by obtain ⟨b1, b2⟩ := h1 b hb; simp [b1, b2]) (by simp)
      (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha])
  have h3 : ∀ u ∈ LieModule.lowerCentralSeries R (UpperSixAlg S) (UpperSixAlg S) 3,
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 := fun u hu ↦
    lcs_succ_ind (fun v ↦ v.x1 = 0 ∧ v.x2 = 0 ∧ v.x3 = 0 ∧ v.x4 = 0) hu
      (fun _ b hb ↦ by obtain ⟨b1, b2, b3⟩ := h2 b hb; simp [b1, b2, b3]) (by simp)
      (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha])
  have h4 : ∀ u ∈ LieModule.lowerCentralSeries R (UpperSixAlg S) (UpperSixAlg S) 4,
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 ∧ u.x5 = 0 := fun u hu ↦
    lcs_succ_ind (fun v ↦ v.x1 = 0 ∧ v.x2 = 0 ∧ v.x3 = 0 ∧ v.x4 = 0 ∧ v.x5 = 0) hu
      (fun _ b hb ↦ by obtain ⟨b1, b2, b3, b4⟩ := h3 b hb; simp [b1, b2, b3, b4])
      (by simp) (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha])
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro a _ b hb
  obtain ⟨b1, b2, b3, b4, b5⟩ := h4 b hb
  ext <;> simp [b1, b2, b3, b4, b5]

/-- Standard basis vector $x_1$ of `UpperSixAlg S`. -/
@[expose] def e1 (S : UpperSixSpec R) : UpperSixAlg S := ⟨1, 0, 0, 0, 0, 0⟩
/-- Standard basis vector $x_2$ of `UpperSixAlg S`. -/
@[expose] def e2 (S : UpperSixSpec R) : UpperSixAlg S := ⟨0, 1, 0, 0, 0, 0⟩
/-- Standard basis vector $x_3$ of `UpperSixAlg S`. -/
@[expose] def e3 (S : UpperSixSpec R) : UpperSixAlg S := ⟨0, 0, 1, 0, 0, 0⟩
/-- Standard basis vector $x_4$ of `UpperSixAlg S`. -/
@[expose] def e4 (S : UpperSixSpec R) : UpperSixAlg S := ⟨0, 0, 0, 1, 0, 0⟩
/-- Standard basis vector $x_5$ of `UpperSixAlg S`. -/
@[expose] def e5 (S : UpperSixSpec R) : UpperSixAlg S := ⟨0, 0, 0, 0, 1, 0⟩
/-- Standard basis vector $x_6$ of `UpperSixAlg S`. -/
@[expose] def e6 (S : UpperSixSpec R) : UpperSixAlg S := ⟨0, 0, 0, 0, 0, 1⟩

/-- Coordinate formula for `e1 S`. -/
theorem e1_def : e1 S = ⟨1, 0, 0, 0, 0, 0⟩ := rfl
/-- Coordinate formula for `e2 S`. -/
theorem e2_def : e2 S = ⟨0, 1, 0, 0, 0, 0⟩ := rfl
/-- Coordinate formula for `e3 S`. -/
theorem e3_def : e3 S = ⟨0, 0, 1, 0, 0, 0⟩ := rfl
/-- Coordinate formula for `e4 S`. -/
theorem e4_def : e4 S = ⟨0, 0, 0, 1, 0, 0⟩ := rfl
/-- Coordinate formula for `e5 S`. -/
theorem e5_def : e5 S = ⟨0, 0, 0, 0, 1, 0⟩ := rfl
/-- Coordinate formula for `e6 S`. -/
theorem e6_def : e6 S = ⟨0, 0, 0, 0, 0, 1⟩ := rfl

end Ring

/-- Over any field `K`, `UpperSixAlg S` has dimension `6`. -/
@[simp]
theorem finrank_eq {K : Type*} [Field K] (S : UpperSixSpec K) :
    Module.finrank K (UpperSixAlg S) = 6 := by
  rw [(toProdLinearEquiv S).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

end UpperSixAlg

end Papers.arxiv_2208_10157
