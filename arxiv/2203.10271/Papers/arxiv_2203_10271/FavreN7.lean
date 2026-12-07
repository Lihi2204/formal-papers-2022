module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V Gorbatsevich, "On maximal
   extensions of nilpotent Lie algebras", arXiv:2203.10271, https://arxiv.org/abs/2203.10271.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OuterDerivation.Characteristic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.Algebra.Lie.Nilradical

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Favre's 7-Dimensional Characteristically Nilpotent Lie Algebra

This module constructs Favre's 7-dimensional characteristically nilpotent Lie algebra
$\mathfrak{n}_7$ (`FavreN7 K`) over a commutative ring `K` and establishes its structural,
derivation-algebra, and outer-derivation invariants over characteristic-zero fields `K`.

In the basis $(e_1, e_2, e_3, e_4, e_5, e_6, e_7)$, the nonvanishing Lie brackets ($i < j$) are
$$[e_1, e_2] = e_3, \quad [e_1, e_3] = e_4, \quad [e_1, e_4] = e_5, \quad [e_1, e_5] = e_6,
  \quad [e_1, e_6] = e_7,$$
$$[e_2, e_3] = e_6, \quad [e_2, e_4] = e_7, \quad [e_2, e_5] = -e_7, \quad [e_3, e_4] = e_7.$$

## Main declarations

* `FavreN7`: Favre's 7-dimensional nilpotent Lie algebra over a commutative ring `K`, together with
  canonical basis vectors `e1` through `e7`, `basis`, and `finrank_favreN7`.
* `instIsNilpotent_favreN7`, `lowerCentralSeries_six_eq_bot_favreN7`,
  `lowerCentralSeries_five_ne_bot_favreN7`, `nilradical_favreN7`: nilpotency of class `6`.
* `mem_center_favreN7_iff`, `finrank_center_favreN7`: 1-dimensional center spanned by `e7`.
* `mem_derivedSeries_one_favreN7_iff`, `finrank_abelianization_favreN7`: 5-dimensional derived
  ideal and 2-dimensional abelianization.
* `favreDerivEquiv`, `finrank_derivation_favreN7`, `instIsNilpotent_derivation_favreN7`: explicit
  10-parameter description of $\mathrm{Der}(\mathfrak{n}_7)$ and proof that it is nilpotent
  (strictly lower triangular in the basis $(e_1, \dots, e_7)$), making $\mathfrak{n}_7$
  characteristically nilpotent.
* `mem_innerIdeal_favreN7_iff`: 6-dimensional inner derivation ideal
  $\mathrm{IDer}(\mathfrak{n}_7)$.
* `favreCentralDeriv1`, `favreCentralDeriv2`, `favreOuterNonCentralDeriv`: the central map
  $e_1 \mapsto e_7$ is inner ($\mathrm{ad}(-e_6)$), whereas $e_2 \mapsto e_7$ is outer with inner
  commutator $[D, d_2] \in \mathrm{IDer}(\mathfrak{n}_7)$ for every derivation $D$, and
  $d_3 : e_2 \mapsto e_6,\, e_3 \mapsto e_7$ is outer with 1-dimensional outer adjoint image
  (9-dimensional kernel).

## Source correspondence

* Section 3 of V. V. Gorbatsevich, *On maximal extensions of nilpotent Lie algebras*,
  `arXiv:2203.10271` (counterexample to Šnobl's conjecture using $K \oplus \mathfrak{n}_7$ and
  B. Omirov's derivation-dimension calculation for Favre's 7-dimensional algebra).

## Formalization Notes

* In Section 3 of `arXiv:2203.10271`, the text suggests taking the central derivation sending the
  first basis vector $X_1$ to $X_7$ (and all other basis vectors to $0$) to construct the
  non-split extension $R_2$ with $\dim \mathrm{Der}(R_2) = 12$. For Favre's 7-dimensional Lie
  algebra, `favreCentralDeriv1` ($e_1 \mapsto e_7$) is inner (`favreCentralDeriv1_eq_ad`), and
  `favreCentralDeriv2` ($e_2 \mapsto e_7$) is outer but satisfies
  $[D, d_2] \in \mathrm{IDer}(\mathfrak{n}_7)$ for all $D \in \mathrm{Der}(\mathfrak{n}_7)$
  (`lie_favreCentralDeriv2_mem_innerIdeal`), leaving $\dim \mathrm{Der}(R_2) = 13$. Using the
  non-central outer derivation `favreOuterNonCentralDeriv` ($e_2 \mapsto e_6,\, e_3 \mapsto e_7$)
  gives a 1-dimensional outer bracket image (`finrank_range_outerBracketNonCentralMap`) and the
  claimed dimension drop to `12`.
-/

public section

namespace Papers.arxiv_2203_10271

/-! ### 1. Carrier and module structure of `FavreN7` -/

/-- Favre's 7-dimensional characteristically nilpotent Lie algebra $\mathfrak{n}_7$ over `K`. -/
@[ext]
structure FavreN7 (K : Type*) where
  /-- Coordinate along `e1`. -/
  x1 : K
  /-- Coordinate along `e2`. -/
  x2 : K
  /-- Coordinate along `e3`. -/
  x3 : K
  /-- Coordinate along `e4`. -/
  x4 : K
  /-- Coordinate along `e5`. -/
  x5 : K
  /-- Coordinate along `e6`. -/
  x6 : K
  /-- Coordinate along the central generator `e7`. -/
  x7 : K

namespace FavreN7

section ModuleStructure

/-- Componentwise scalar multiplication on `FavreN7 K`. -/
instance {S K : Type*} [SMul S K] : SMul S (FavreN7 K) :=
  ⟨fun s a ↦ ⟨s • a.x1, s • a.x2, s • a.x3, s • a.x4, s • a.x5, s • a.x6, s • a.x7⟩⟩

@[simp, grind =] theorem smul_x1 {S K : Type*} [SMul S K] (s : S) (a : FavreN7 K) :
    (s • a).x1 = s • a.x1 := rfl
@[simp, grind =] theorem smul_x2 {S K : Type*} [SMul S K] (s : S) (a : FavreN7 K) :
    (s • a).x2 = s • a.x2 := rfl
@[simp, grind =] theorem smul_x3 {S K : Type*} [SMul S K] (s : S) (a : FavreN7 K) :
    (s • a).x3 = s • a.x3 := rfl
@[simp, grind =] theorem smul_x4 {S K : Type*} [SMul S K] (s : S) (a : FavreN7 K) :
    (s • a).x4 = s • a.x4 := rfl
@[simp, grind =] theorem smul_x5 {S K : Type*} [SMul S K] (s : S) (a : FavreN7 K) :
    (s • a).x5 = s • a.x5 := rfl
@[simp, grind =] theorem smul_x6 {S K : Type*} [SMul S K] (s : S) (a : FavreN7 K) :
    (s • a).x6 = s • a.x6 := rfl
@[simp, grind =] theorem smul_x7 {S K : Type*} [SMul S K] (s : S) (a : FavreN7 K) :
    (s • a).x7 = s • a.x7 := rfl

variable {K : Type*} [AddCommGroup K]

/-- Zero element of `FavreN7 K`. -/
instance : Zero (FavreN7 K) := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
/-- Componentwise addition on `FavreN7 K`. -/
instance : Add (FavreN7 K) :=
  ⟨fun a b ↦ ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4, a.x5 + b.x5, a.x6 + b.x6,
    a.x7 + b.x7⟩⟩
/-- Componentwise negation on `FavreN7 K`. -/
instance : Neg (FavreN7 K) :=
  ⟨fun a ↦ ⟨-a.x1, -a.x2, -a.x3, -a.x4, -a.x5, -a.x6, -a.x7⟩⟩
/-- Componentwise subtraction on `FavreN7 K`. -/
instance : Sub (FavreN7 K) :=
  ⟨fun a b ↦ ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4, a.x5 - b.x5, a.x6 - b.x6,
    a.x7 - b.x7⟩⟩

@[simp, grind =] theorem zero_x1 : (0 : FavreN7 K).x1 = 0 := rfl
@[simp, grind =] theorem zero_x2 : (0 : FavreN7 K).x2 = 0 := rfl
@[simp, grind =] theorem zero_x3 : (0 : FavreN7 K).x3 = 0 := rfl
@[simp, grind =] theorem zero_x4 : (0 : FavreN7 K).x4 = 0 := rfl
@[simp, grind =] theorem zero_x5 : (0 : FavreN7 K).x5 = 0 := rfl
@[simp, grind =] theorem zero_x6 : (0 : FavreN7 K).x6 = 0 := rfl
@[simp, grind =] theorem zero_x7 : (0 : FavreN7 K).x7 = 0 := rfl
@[simp, grind =] theorem add_x1 (a b : FavreN7 K) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp, grind =] theorem add_x2 (a b : FavreN7 K) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp, grind =] theorem add_x3 (a b : FavreN7 K) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp, grind =] theorem add_x4 (a b : FavreN7 K) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp, grind =] theorem add_x5 (a b : FavreN7 K) : (a + b).x5 = a.x5 + b.x5 := rfl
@[simp, grind =] theorem add_x6 (a b : FavreN7 K) : (a + b).x6 = a.x6 + b.x6 := rfl
@[simp, grind =] theorem add_x7 (a b : FavreN7 K) : (a + b).x7 = a.x7 + b.x7 := rfl
@[simp, grind =] theorem neg_x1 (a : FavreN7 K) : (-a).x1 = -a.x1 := rfl
@[simp, grind =] theorem neg_x2 (a : FavreN7 K) : (-a).x2 = -a.x2 := rfl
@[simp, grind =] theorem neg_x3 (a : FavreN7 K) : (-a).x3 = -a.x3 := rfl
@[simp, grind =] theorem neg_x4 (a : FavreN7 K) : (-a).x4 = -a.x4 := rfl
@[simp, grind =] theorem neg_x5 (a : FavreN7 K) : (-a).x5 = -a.x5 := rfl
@[simp, grind =] theorem neg_x6 (a : FavreN7 K) : (-a).x6 = -a.x6 := rfl
@[simp, grind =] theorem neg_x7 (a : FavreN7 K) : (-a).x7 = -a.x7 := rfl
@[simp, grind =] theorem sub_x1 (a b : FavreN7 K) : (a - b).x1 = a.x1 - b.x1 := rfl
@[simp, grind =] theorem sub_x2 (a b : FavreN7 K) : (a - b).x2 = a.x2 - b.x2 := rfl
@[simp, grind =] theorem sub_x3 (a b : FavreN7 K) : (a - b).x3 = a.x3 - b.x3 := rfl
@[simp, grind =] theorem sub_x4 (a b : FavreN7 K) : (a - b).x4 = a.x4 - b.x4 := rfl
@[simp, grind =] theorem sub_x5 (a b : FavreN7 K) : (a - b).x5 = a.x5 - b.x5 := rfl
@[simp, grind =] theorem sub_x6 (a b : FavreN7 K) : (a - b).x6 = a.x6 - b.x6 := rfl
@[simp, grind =] theorem sub_x7 (a b : FavreN7 K) : (a - b).x7 = a.x7 - b.x7 := rfl

/-- Componentwise additive commutative group structure on `FavreN7 K`. -/
instance : AddCommGroup (FavreN7 K) :=
  Function.Injective.addCommGroup
    (fun a : FavreN7 K ↦ (a.x1, a.x2, a.x3, a.x4, a.x5, a.x6, a.x7))
    (fun a b h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `FavreN7 K`. -/
instance {S : Type*} [Semiring S] [Module S K] : Module S (FavreN7 K) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add]
  add_smul r s a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

end ModuleStructure

/-! ### 2. Lie algebra structure on `FavreN7 K` -/

section LieStructure

variable {K : Type*} [CommRing K]

/-- Lie bracket on Favre's 7-dimensional Lie algebra `FavreN7 K`. -/
instance : Bracket (FavreN7 K) (FavreN7 K) where
  bracket a b :=
    { x1 := 0
      x2 := 0
      x3 := a.x1 * b.x2 - a.x2 * b.x1
      x4 := a.x1 * b.x3 - a.x3 * b.x1
      x5 := a.x1 * b.x4 - a.x4 * b.x1
      x6 := (a.x1 * b.x5 - a.x5 * b.x1) + (a.x2 * b.x3 - a.x3 * b.x2)
      x7 := (a.x1 * b.x6 - a.x6 * b.x1) + (a.x2 * b.x4 - a.x4 * b.x2) -
        (a.x2 * b.x5 - a.x5 * b.x2) + (a.x3 * b.x4 - a.x4 * b.x3) }

@[simp, grind =] theorem lie_x1 (a b : FavreN7 K) : ⁅a, b⁆.x1 = 0 := rfl
@[simp, grind =] theorem lie_x2 (a b : FavreN7 K) : ⁅a, b⁆.x2 = 0 := rfl
@[simp, grind =] theorem lie_x3 (a b : FavreN7 K) :
    ⁅a, b⁆.x3 = a.x1 * b.x2 - a.x2 * b.x1 := rfl
@[simp, grind =] theorem lie_x4 (a b : FavreN7 K) :
    ⁅a, b⁆.x4 = a.x1 * b.x3 - a.x3 * b.x1 := rfl
@[simp, grind =] theorem lie_x5 (a b : FavreN7 K) :
    ⁅a, b⁆.x5 = a.x1 * b.x4 - a.x4 * b.x1 := rfl
@[simp, grind =] theorem lie_x6 (a b : FavreN7 K) :
    ⁅a, b⁆.x6 = (a.x1 * b.x5 - a.x5 * b.x1) + (a.x2 * b.x3 - a.x3 * b.x2) := rfl
@[simp, grind =] theorem lie_x7 (a b : FavreN7 K) :
    ⁅a, b⁆.x7 = (a.x1 * b.x6 - a.x6 * b.x1) + (a.x2 * b.x4 - a.x4 * b.x2) -
      (a.x2 * b.x5 - a.x5 * b.x2) + (a.x3 * b.x4 - a.x4 * b.x3) := rfl

/-- Lie ring structure on `FavreN7 K`. -/
instance : LieRing (FavreN7 K) where
  add_lie a b c := by ext <;> simp <;> ring
  lie_add a b c := by ext <;> simp <;> ring
  lie_self a := by ext <;> simp [mul_comm]
  leibniz_lie a b c := by ext <;> simp <;> ring

/-- `K`-Lie algebra structure on `FavreN7 K`. -/
instance : LieAlgebra K (FavreN7 K) where
  lie_smul r a b := by ext <;> simp <;> ring

end LieStructure

end FavreN7

section BasisAndInvariants

variable (K : Type*) [CommRing K]

/-- First canonical basis vector `e1` of `FavreN7 K`. -/
def e1 : FavreN7 K := ⟨1, 0, 0, 0, 0, 0, 0⟩
/-- Second canonical basis vector `e2` of `FavreN7 K`. -/
def e2 : FavreN7 K := ⟨0, 1, 0, 0, 0, 0, 0⟩
/-- Third canonical basis vector `e3` of `FavreN7 K`. -/
def e3 : FavreN7 K := ⟨0, 0, 1, 0, 0, 0, 0⟩
/-- Fourth canonical basis vector `e4` of `FavreN7 K`. -/
def e4 : FavreN7 K := ⟨0, 0, 0, 1, 0, 0, 0⟩
/-- Fifth canonical basis vector `e5` of `FavreN7 K`. -/
def e5 : FavreN7 K := ⟨0, 0, 0, 0, 1, 0, 0⟩
/-- Sixth canonical basis vector `e6` of `FavreN7 K`. -/
def e6 : FavreN7 K := ⟨0, 0, 0, 0, 0, 1, 0⟩
/-- Seventh canonical basis vector `e7` of `FavreN7 K` (central generator). -/
def e7 : FavreN7 K := ⟨0, 0, 0, 0, 0, 0, 1⟩

theorem e1_def : e1 K = ⟨1, 0, 0, 0, 0, 0, 0⟩ := (rfl)
theorem e2_def : e2 K = ⟨0, 1, 0, 0, 0, 0, 0⟩ := (rfl)
theorem e3_def : e3 K = ⟨0, 0, 1, 0, 0, 0, 0⟩ := (rfl)
theorem e4_def : e4 K = ⟨0, 0, 0, 1, 0, 0, 0⟩ := (rfl)
theorem e5_def : e5 K = ⟨0, 0, 0, 0, 1, 0, 0⟩ := (rfl)
theorem e6_def : e6 K = ⟨0, 0, 0, 0, 0, 1, 0⟩ := (rfl)
theorem e7_def : e7 K = ⟨0, 0, 0, 0, 0, 0, 1⟩ := (rfl)

@[simp] theorem lie_e1_e2 : ⁅e1 K, e2 K⁆ = e3 K := by ext <;> simp [e1_def, e2_def, e3_def]
@[simp] theorem lie_e1_e3 : ⁅e1 K, e3 K⁆ = e4 K := by ext <;> simp [e1_def, e3_def, e4_def]
@[simp] theorem lie_e1_e4 : ⁅e1 K, e4 K⁆ = e5 K := by ext <;> simp [e1_def, e4_def, e5_def]
@[simp] theorem lie_e1_e5 : ⁅e1 K, e5 K⁆ = e6 K := by ext <;> simp [e1_def, e5_def, e6_def]
@[simp] theorem lie_e1_e6 : ⁅e1 K, e6 K⁆ = e7 K := by ext <;> simp [e1_def, e6_def, e7_def]
@[simp] theorem lie_e2_e3 : ⁅e2 K, e3 K⁆ = e6 K := by ext <;> simp [e2_def, e3_def, e6_def]
@[simp] theorem lie_e2_e4 : ⁅e2 K, e4 K⁆ = e7 K := by ext <;> simp [e2_def, e4_def, e7_def]
@[simp] theorem lie_e2_e5 : ⁅e2 K, e5 K⁆ = -e7 K := by ext <;> simp [e2_def, e5_def, e7_def]
@[simp] theorem lie_e3_e4 : ⁅e3 K, e4 K⁆ = e7 K := by ext <;> simp [e3_def, e4_def, e7_def]
@[simp] theorem e7_lie (x : FavreN7 K) : ⁅e7 K, x⁆ = 0 := by
  cases x; ext <;> simp [e7_def]
@[simp] theorem lie_e7 (x : FavreN7 K) : ⁅x, e7 K⁆ = 0 := by
  cases x; ext <;> simp [e7_def]

/-- Coordinate `K`-linear equivalence `FavreN7 K ≃ₗ[K] (Fin 7 → K)`. -/
def favreN7EquivFun : FavreN7 K ≃ₗ[K] (Fin 7 → K) where
  toFun a := ![a.x1, a.x2, a.x3, a.x4, a.x5, a.x6, a.x7]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem favreN7EquivFun_def (a : FavreN7 K) :
    favreN7EquivFun K a = ![a.x1, a.x2, a.x3, a.x4, a.x5, a.x6, a.x7] := by rfl
@[simp, grind =] theorem favreN7EquivFun_apply (a : FavreN7 K) :
    favreN7EquivFun K a = ![a.x1, a.x2, a.x3, a.x4, a.x5, a.x6, a.x7] := (rfl)
@[simp, grind =] theorem favreN7EquivFun_symm_apply (v : Fin 7 → K) :
    (favreN7EquivFun K).symm v = ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩ := (rfl)

/-- Canonical `K`-basis `(e1, e2, e3, e4, e5, e6, e7)` of `FavreN7 K`. -/
noncomputable def basis : Module.Basis (Fin 7) K (FavreN7 K) :=
  Module.Basis.ofEquivFun (favreN7EquivFun K)

theorem basis_def : basis K = Module.Basis.ofEquivFun (favreN7EquivFun K) := (rfl)
@[simp] theorem basis_equivFun : (basis K).equivFun = favreN7EquivFun K :=
  Module.Basis.equivFun_ofEquivFun _
@[simp] theorem basis_zero : basis K 0 = e1 K := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e1_def]
@[simp] theorem basis_one : basis K 1 = e2 K := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e2_def]
@[simp] theorem basis_two : basis K 2 = e3 K := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e3_def]
@[simp] theorem basis_three : basis K 3 = e4 K := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e4_def]
@[simp] theorem basis_four : basis K 4 = e5 K := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e5_def]
@[simp] theorem basis_five : basis K 5 = e6 K := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e6_def]
@[simp] theorem basis_six : basis K 6 = e7 K := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e7_def]

/-- `FavreN7 K` is a free `K`-module of rank `7`. -/
instance : Module.Free K (FavreN7 K) := Module.Free.of_equiv (favreN7EquivFun K).symm
/-- `FavreN7 K` is a finite `K`-module. -/
instance : Module.Finite K (FavreN7 K) := Module.Finite.equiv (favreN7EquivFun K).symm
/-- `FavreN7 K` is nontrivial whenever `K` is nontrivial. -/
instance [Nontrivial K] : Nontrivial (FavreN7 K) := (favreN7EquivFun K).symm.injective.nontrivial

/-- Over any field `K`, `FavreN7 K` has dimension `7`. -/
theorem finrank_favreN7 (F : Type*) [Field F] : Module.finrank F (FavreN7 F) = 7 := by
  rw [(favreN7EquivFun F).finrank_eq, Module.finrank_fin_fun]

variable {K}

/-- Exact coordinate characterization of the derived ideal `[FavreN7 K, FavreN7 K]`:
`y ∈ LieAlgebra.derivedSeries K (FavreN7 K) 1 ↔ y.x1 = 0 ∧ y.x2 = 0`. -/
theorem mem_derivedSeries_one_favreN7_iff (y : FavreN7 K) :
    y ∈ LieAlgebra.derivedSeries K (FavreN7 K) 1 ↔ y.x1 = 0 ∧ y.x2 = 0 := by
  constructor
  · intro hy
    rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
    refine Submodule.span_induction (p := fun z _ ↦ z.x1 = 0 ∧ z.x2 = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, -, b, -, rfl⟩; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩; simp [hu1, hu2, hv1, hv2]
    · rintro r u _ ⟨hu1, hu2⟩; simp [hu1, hu2]
  · rintro ⟨hy1, hy2⟩
    have hy : y = y.x3 • ⁅e1 K, e2 K⁆ + y.x4 • ⁅e1 K, e3 K⁆ + y.x5 • ⁅e1 K, e4 K⁆ +
        y.x6 • ⁅e1 K, e5 K⁆ + y.x7 • ⁅e1 K, e6 K⁆ := by
      rw [lie_e1_e2, lie_e1_e3, lie_e1_e4, lie_e1_e5, lie_e1_e6]
      ext <;> simp [e3_def, e4_def, e5_def, e6_def, e7_def, hy1, hy2]
    rw [hy, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial)

variable (K)

/-- The derived ideal of `FavreN7 K` is linearly isomorphic to `Fin 5 → K`. -/
def derivedSeriesOneEquivFun :
    (LieAlgebra.derivedSeries K (FavreN7 K) 1) ≃ₗ[K] (Fin 5 → K) where
  toFun y := ![y.1.x3, y.1.x4, y.1.x5, y.1.x6, y.1.x7]
  invFun v := ⟨⟨0, 0, v 0, v 1, v 2, v 3, v 4⟩,
    (mem_derivedSeries_one_favreN7_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv y := Subtype.ext (by
    obtain ⟨hy1, hy2⟩ := (mem_derivedSeries_one_favreN7_iff y.1).mp y.2
    ext <;> simp [hy1, hy2])
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Over any field `K`, the derived ideal of `FavreN7 K` has dimension `5`. -/
theorem finrank_derivedSeries_one_favreN7 (F : Type*) [Field F] :
    Module.finrank F (LieAlgebra.derivedSeries F (FavreN7 F) 1) = 5 := by
  rw [(derivedSeriesOneEquivFun F).finrank_eq, Module.finrank_fin_fun]

/-- Over any field `K`, the abelianization `FavreN7 K ⧸ [FavreN7 K, FavreN7 K]` has
dimension `2`. -/
theorem finrank_abelianization_favreN7 (F : Type*) [Field F] :
    Module.finrank F (FavreN7 F ⧸ LieAlgebra.derivedSeries F (FavreN7 F) 1) = 2 := by
  have h := Submodule.finrank_quotient_add_finrank
    (LieAlgebra.derivedSeries F (FavreN7 F) 1).toSubmodule
  have h1 : Module.finrank F (LieAlgebra.derivedSeries F (FavreN7 F) 1).toSubmodule = 5 :=
    finrank_derivedSeries_one_favreN7 F
  have h2 : Module.finrank F (FavreN7 F) = 7 := finrank_favreN7 F
  change Module.finrank F (FavreN7 F ⧸ (LieAlgebra.derivedSeries F (FavreN7 F) 1).toSubmodule) = 2
  omega

variable {K}

private theorem lcs_step_vanish (P Q : FavreN7 K → Prop)
    (hP_zero : P 0) (hP_add : ∀ u v, P u → P v → P (u + v))
    (hP_smul : ∀ (r : K) u, P u → P (r • u))
    (h_bracket : ∀ a b : FavreN7 K, Q b → P ⁅a, b⁆)
    {k : ℕ} (hk : ∀ b ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) k, Q b)
    {y : FavreN7 K}
    (hy : y ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) (k + 1)) : P y := by
  rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  refine Submodule.span_induction (p := fun z _ ↦ P z) ?_ hP_zero (fun u v _ _ ↦ hP_add u v)
    (fun r u _ ↦ hP_smul r u) hy
  rintro _ ⟨a, -, b, hb, rfl⟩
  exact h_bracket a b (hk b hb)

private theorem mem_lcs_one_imp {y : FavreN7 K}
    (hy : y ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 1) :
    y.x1 = 0 ∧ y.x2 = 0 := by
  refine lcs_step_vanish (fun z ↦ z.x1 = 0 ∧ z.x2 = 0) (fun _ ↦ True)
    ⟨rfl, rfl⟩
    (fun u v hu hv ↦ ⟨by rw [FavreN7.add_x1, hu.1, hv.1, add_zero],
      by rw [FavreN7.add_x2, hu.2, hv.2, add_zero]⟩)
    (fun r u hu ↦ ⟨by rw [FavreN7.smul_x1, hu.1, smul_zero],
      by rw [FavreN7.smul_x2, hu.2, smul_zero]⟩)
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ ↦ trivial) hy

private theorem mem_lcs_two_imp {y : FavreN7 K}
    (hy : y ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 2) :
    y.x1 = 0 ∧ y.x2 = 0 ∧ y.x3 = 0 := by
  refine lcs_step_vanish (fun z ↦ z.x1 = 0 ∧ z.x2 = 0 ∧ z.x3 = 0)
    (fun b ↦ b.x1 = 0 ∧ b.x2 = 0)
    ⟨rfl, rfl, rfl⟩
    (fun u v hu hv ↦ ⟨by rw [FavreN7.add_x1, hu.1, hv.1, add_zero],
      by rw [FavreN7.add_x2, hu.2.1, hv.2.1, add_zero],
      by rw [FavreN7.add_x3, hu.2.2, hv.2.2, add_zero]⟩)
    (fun r u hu ↦ ⟨by rw [FavreN7.smul_x1, hu.1, smul_zero],
      by rw [FavreN7.smul_x2, hu.2.1, smul_zero],
      by rw [FavreN7.smul_x3, hu.2.2, smul_zero]⟩)
    (fun a b hb ↦ ⟨rfl, rfl,
      by rw [FavreN7.lie_x3, hb.1, hb.2]; ring⟩)
    (fun _ ↦ mem_lcs_one_imp) hy

private theorem mem_lcs_three_imp {y : FavreN7 K}
    (hy : y ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 3) :
    y.x1 = 0 ∧ y.x2 = 0 ∧ y.x3 = 0 ∧ y.x4 = 0 := by
  refine lcs_step_vanish (fun z ↦ z.x1 = 0 ∧ z.x2 = 0 ∧ z.x3 = 0 ∧ z.x4 = 0)
    (fun b ↦ b.x1 = 0 ∧ b.x2 = 0 ∧ b.x3 = 0)
    ⟨rfl, rfl, rfl, rfl⟩
    (fun u v hu hv ↦ ⟨by rw [FavreN7.add_x1, hu.1, hv.1, add_zero],
      by rw [FavreN7.add_x2, hu.2.1, hv.2.1, add_zero],
      by rw [FavreN7.add_x3, hu.2.2.1, hv.2.2.1, add_zero],
      by rw [FavreN7.add_x4, hu.2.2.2, hv.2.2.2, add_zero]⟩)
    (fun r u hu ↦ ⟨by rw [FavreN7.smul_x1, hu.1, smul_zero],
      by rw [FavreN7.smul_x2, hu.2.1, smul_zero],
      by rw [FavreN7.smul_x3, hu.2.2.1, smul_zero],
      by rw [FavreN7.smul_x4, hu.2.2.2, smul_zero]⟩)
    (fun a b hb ↦ ⟨rfl, rfl,
      by rw [FavreN7.lie_x3, hb.1, hb.2.1]; ring,
      by rw [FavreN7.lie_x4, hb.1, hb.2.2]; ring⟩)
    (fun _ ↦ mem_lcs_two_imp) hy

private theorem mem_lcs_four_imp {y : FavreN7 K}
    (hy : y ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 4) :
    y.x1 = 0 ∧ y.x2 = 0 ∧ y.x3 = 0 ∧ y.x4 = 0 ∧ y.x5 = 0 := by
  refine lcs_step_vanish (fun z ↦ z.x1 = 0 ∧ z.x2 = 0 ∧ z.x3 = 0 ∧ z.x4 = 0 ∧ z.x5 = 0)
    (fun b ↦ b.x1 = 0 ∧ b.x2 = 0 ∧ b.x3 = 0 ∧ b.x4 = 0)
    ⟨rfl, rfl, rfl, rfl, rfl⟩
    (fun u v hu hv ↦ ⟨by rw [FavreN7.add_x1, hu.1, hv.1, add_zero],
      by rw [FavreN7.add_x2, hu.2.1, hv.2.1, add_zero],
      by rw [FavreN7.add_x3, hu.2.2.1, hv.2.2.1, add_zero],
      by rw [FavreN7.add_x4, hu.2.2.2.1, hv.2.2.2.1, add_zero],
      by rw [FavreN7.add_x5, hu.2.2.2.2, hv.2.2.2.2, add_zero]⟩)
    (fun r u hu ↦ ⟨by rw [FavreN7.smul_x1, hu.1, smul_zero],
      by rw [FavreN7.smul_x2, hu.2.1, smul_zero],
      by rw [FavreN7.smul_x3, hu.2.2.1, smul_zero],
      by rw [FavreN7.smul_x4, hu.2.2.2.1, smul_zero],
      by rw [FavreN7.smul_x5, hu.2.2.2.2, smul_zero]⟩)
    (fun a b hb ↦ ⟨rfl, rfl,
      by rw [FavreN7.lie_x3, hb.1, hb.2.1]; ring,
      by rw [FavreN7.lie_x4, hb.1, hb.2.2.1]; ring,
      by rw [FavreN7.lie_x5, hb.1, hb.2.2.2]; ring⟩)
    (fun _ ↦ mem_lcs_three_imp) hy

private theorem mem_lcs_five_imp {y : FavreN7 K}
    (hy : y ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 5) :
    y.x1 = 0 ∧ y.x2 = 0 ∧ y.x3 = 0 ∧ y.x4 = 0 ∧ y.x5 = 0 ∧ y.x6 = 0 := by
  refine lcs_step_vanish
    (fun z ↦ z.x1 = 0 ∧ z.x2 = 0 ∧ z.x3 = 0 ∧ z.x4 = 0 ∧ z.x5 = 0 ∧ z.x6 = 0)
    (fun b ↦ b.x1 = 0 ∧ b.x2 = 0 ∧ b.x3 = 0 ∧ b.x4 = 0 ∧ b.x5 = 0)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun u v hu hv ↦ ⟨by rw [FavreN7.add_x1, hu.1, hv.1, add_zero],
      by rw [FavreN7.add_x2, hu.2.1, hv.2.1, add_zero],
      by rw [FavreN7.add_x3, hu.2.2.1, hv.2.2.1, add_zero],
      by rw [FavreN7.add_x4, hu.2.2.2.1, hv.2.2.2.1, add_zero],
      by rw [FavreN7.add_x5, hu.2.2.2.2.1, hv.2.2.2.2.1, add_zero],
      by rw [FavreN7.add_x6, hu.2.2.2.2.2, hv.2.2.2.2.2, add_zero]⟩)
    (fun r u hu ↦ ⟨by rw [FavreN7.smul_x1, hu.1, smul_zero],
      by rw [FavreN7.smul_x2, hu.2.1, smul_zero],
      by rw [FavreN7.smul_x3, hu.2.2.1, smul_zero],
      by rw [FavreN7.smul_x4, hu.2.2.2.1, smul_zero],
      by rw [FavreN7.smul_x5, hu.2.2.2.2.1, smul_zero],
      by rw [FavreN7.smul_x6, hu.2.2.2.2.2, smul_zero]⟩)
    (fun a b hb ↦ ⟨rfl, rfl,
      by rw [FavreN7.lie_x3, hb.1, hb.2.1]; ring,
      by rw [FavreN7.lie_x4, hb.1, hb.2.2.1]; ring,
      by rw [FavreN7.lie_x5, hb.1, hb.2.2.2.1]; ring,
      by rw [FavreN7.lie_x6, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2]; ring⟩)
    (fun _ ↦ mem_lcs_four_imp) hy

variable (K)

/-- The sixth term of the lower central series of `FavreN7 K` vanishes. -/
theorem lowerCentralSeries_six_eq_bot_favreN7 :
    LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 6 = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro y hy
  refine lcs_step_vanish (fun z ↦ z = (0 : FavreN7 K))
    (fun b ↦ b.x1 = 0 ∧ b.x2 = 0 ∧ b.x3 = 0 ∧ b.x4 = 0 ∧ b.x5 = 0 ∧ b.x6 = 0)
    rfl (fun u v hu hv ↦ by rw [hu, hv, add_zero]) (fun r u hu ↦ by rw [hu, smul_zero])
    (fun a b hb ↦ by
      ext <;> simp [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2])
    (fun _ ↦ mem_lcs_five_imp) hy

/-- Over any nontrivial commutative ring `K`, the fifth term of the lower central series of
`FavreN7 K` is nonzero (so `FavreN7 K` has nilpotency class `6`). -/
theorem lowerCentralSeries_five_ne_bot_favreN7 [Nontrivial K] :
    LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 5 ≠ ⊥ := by
  have h0 : e2 K ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 0 := by
    rw [LieModule.lowerCentralSeries_zero]; trivial
  have h1 : e3 K ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 1 := by
    rw [← lie_e1_e2, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial h0
  have h2 : e4 K ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 2 := by
    rw [← lie_e1_e3, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial h1
  have h3 : e5 K ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 3 := by
    rw [← lie_e1_e4, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial h2
  have h4 : e6 K ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 4 := by
    rw [← lie_e1_e5, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial h3
  have h5 : e7 K ∈ LieModule.lowerCentralSeries K (FavreN7 K) (FavreN7 K) 5 := by
    rw [← lie_e1_e6, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial h4
  intro hbot
  rw [hbot, LieSubmodule.mem_bot] at h5
  exact one_ne_zero (congrArg FavreN7.x7 h5)

section

variable {K}

/-- `FavreN7 K` is nilpotent (of class `6`). -/
instance instIsNilpotent_favreN7 : LieRing.IsNilpotent (FavreN7 K) :=
  (LieModule.isNilpotent_iff K (FavreN7 K) (FavreN7 K)).mpr
    ⟨6, lowerCentralSeries_six_eq_bot_favreN7 K⟩

end

/-- The nilradical of `FavreN7 K` is the whole algebra `⊤`. -/
theorem nilradical_favreN7 : TauCeti.LieAlgebra.nilradical K (FavreN7 K) = ⊤ :=
  TauCeti.LieAlgebra.nilradical_eq_top_of_isNilpotent K (FavreN7 K)

variable {K}

/-- Exact characterization of the center of `FavreN7 K`:
`y ∈ LieAlgebra.center K (FavreN7 K) ↔ ∃ c : K, y = c • e7 K`. -/
theorem mem_center_favreN7_iff (y : FavreN7 K) :
    y ∈ LieAlgebra.center K (FavreN7 K) ↔ ∃ c : K, y = c • e7 K := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hy
    have h1 := hy (e1 K)
    have h2 := hy (e2 K)
    refine ⟨y.x7, ?_⟩
    have hx1 : y.x1 = 0 := by simpa [e2_def] using congrArg FavreN7.x3 h2
    have hx2 : y.x2 = 0 := by simpa [e1_def] using congrArg FavreN7.x3 h1
    have hx3 : y.x3 = 0 := by simpa [e1_def] using congrArg FavreN7.x4 h1
    have hx4 : y.x4 = 0 := by simpa [e1_def] using congrArg FavreN7.x5 h1
    have hx5 : y.x5 = 0 := by simpa [e1_def] using congrArg FavreN7.x6 h1
    have hx6 : y.x6 = 0 := by simpa [e1_def] using congrArg FavreN7.x7 h1
    ext <;> simp [e7_def, hx1, hx2, hx3, hx4, hx5, hx6]
  · rintro ⟨c, rfl⟩ z
    ext <;> simp [e7_def]

variable (K)

/-- The center of `FavreN7 K` is linearly isomorphic to `K`. -/
def centerEquivFun :
    LieAlgebra.center K (FavreN7 K) ≃ₗ[K] K where
  toFun y := y.1.x7
  invFun c := ⟨c • e7 K, (mem_center_favreN7_iff _).mpr ⟨c, rfl⟩⟩
  left_inv y := Subtype.ext (by
    obtain ⟨c, hc⟩ := (mem_center_favreN7_iff y.1).mp y.2
    ext <;> simp [hc, e7_def])
  right_inv c := by simp [e7_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over any field `K`, the center of `FavreN7 K` has dimension `1`. -/
theorem finrank_center_favreN7 (F : Type*) [Field F] :
    Module.finrank F (LieAlgebra.center F (FavreN7 F)) = 1 := by
  rw [(centerEquivFun F).finrank_eq, Module.finrank_self]

end BasisAndInvariants

/-! ### 3. The 10-dimensional nilpotent derivation algebra `Der(FavreN7 K)` -/

section Derivations

/-- Construct a Lie derivation of `FavreN7 K` from 10 scalar parameters
`v = (a3, a4, a5, a6, a7, b3, b4, b5, b6, b7)`. -/
def favreDerivOfVec (K : Type*) [CommRing K] :
    (Fin 10 → K) →ₗ[K] LieDerivation K (FavreN7 K) (FavreN7 K) where
  toFun v :=
    { toFun := fun x ↦
        { x1 := 0
          x2 := 2 * v 6 * x.x1
          x3 := v 0 * x.x1 + v 5 * x.x2
          x4 := v 1 * x.x1 + v 6 * x.x2 + v 5 * x.x3
          x5 := v 2 * x.x1 + v 7 * x.x2 + v 6 * x.x3 + v 5 * x.x4
          x6 := v 3 * x.x1 + v 8 * x.x2 + (v 7 - v 0) * x.x3 + 3 * v 6 * x.x4 + v 5 * x.x5
          x7 := v 4 * x.x1 + v 9 * x.x2 + (v 8 + v 2 - v 1) * x.x3 +
            (v 7 - v 0 - v 1) * x.x4 + (5 * v 6 + v 0) * x.x5 + (v 5 - 2 * v 6) * x.x6 }
      map_add' := fun a b ↦ by ext <;> simp <;> ring
      map_smul' := fun c a ↦ by ext <;> simp <;> ring
      leibniz' := fun a b ↦ by ext <;> simp <;> ring }
  map_add' v w := by ext x <;> simp <;> ring
  map_smul' c v := by ext x <;> simp <;> ring

section DerivOfVecSimp

variable {K : Type*} [CommRing K]

private theorem favreDerivOfVec_apply_x1 (v : Fin 10 → K) (x : FavreN7 K) :
    (favreDerivOfVec K v x).x1 = 0 := (rfl)
private theorem favreDerivOfVec_apply_x2 (v : Fin 10 → K) (x : FavreN7 K) :
    (favreDerivOfVec K v x).x2 = 2 * v 6 * x.x1 := (rfl)
private theorem favreDerivOfVec_apply_x3 (v : Fin 10 → K) (x : FavreN7 K) :
    (favreDerivOfVec K v x).x3 = v 0 * x.x1 + v 5 * x.x2 := (rfl)
private theorem favreDerivOfVec_apply_x4 (v : Fin 10 → K) (x : FavreN7 K) :
    (favreDerivOfVec K v x).x4 = v 1 * x.x1 + v 6 * x.x2 + v 5 * x.x3 := (rfl)
private theorem favreDerivOfVec_apply_x5 (v : Fin 10 → K) (x : FavreN7 K) :
    (favreDerivOfVec K v x).x5 = v 2 * x.x1 + v 7 * x.x2 + v 6 * x.x3 + v 5 * x.x4 := (rfl)
private theorem favreDerivOfVec_apply_x6 (v : Fin 10 → K) (x : FavreN7 K) :
    (favreDerivOfVec K v x).x6 =
      v 3 * x.x1 + v 8 * x.x2 + (v 7 - v 0) * x.x3 + 3 * v 6 * x.x4 + v 5 * x.x5 := (rfl)
private theorem favreDerivOfVec_apply_x7 (v : Fin 10 → K) (x : FavreN7 K) :
    (favreDerivOfVec K v x).x7 =
      v 4 * x.x1 + v 9 * x.x2 + (v 8 + v 2 - v 1) * x.x3 +
        (v 7 - v 0 - v 1) * x.x4 + (5 * v 6 + v 0) * x.x5 + (v 5 - 2 * v 6) * x.x6 := (rfl)

@[simp] theorem favreDerivOfVec_e1 (v : Fin 10 → K) :
    favreDerivOfVec K v (e1 K) =
      (2 * v 6) • e2 K + v 0 • e3 K + v 1 • e4 K + v 2 • e5 K + v 3 • e6 K + v 4 • e7 K := by
  ext <;> simp [favreDerivOfVec_apply_x1, favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3,
    favreDerivOfVec_apply_x4, favreDerivOfVec_apply_x5, favreDerivOfVec_apply_x6,
    favreDerivOfVec_apply_x7, e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def]

@[simp] theorem favreDerivOfVec_e2 (v : Fin 10 → K) :
    favreDerivOfVec K v (e2 K) =
      v 5 • e3 K + v 6 • e4 K + v 7 • e5 K + v 8 • e6 K + v 9 • e7 K := by
  ext <;> simp [favreDerivOfVec_apply_x1, favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3,
    favreDerivOfVec_apply_x4, favreDerivOfVec_apply_x5, favreDerivOfVec_apply_x6,
    favreDerivOfVec_apply_x7, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def]

@[simp] theorem favreDerivOfVec_e3 (v : Fin 10 → K) :
    favreDerivOfVec K v (e3 K) =
      v 5 • e4 K + v 6 • e5 K + (v 7 - v 0) • e6 K + (v 8 + v 2 - v 1) • e7 K := by
  ext <;> simp [favreDerivOfVec_apply_x1, favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3,
    favreDerivOfVec_apply_x4, favreDerivOfVec_apply_x5, favreDerivOfVec_apply_x6,
    favreDerivOfVec_apply_x7, e3_def, e4_def, e5_def, e6_def, e7_def]

@[simp] theorem favreDerivOfVec_e4 (v : Fin 10 → K) :
    favreDerivOfVec K v (e4 K) =
      v 5 • e5 K + (3 * v 6) • e6 K + (v 7 - v 0 - v 1) • e7 K := by
  ext <;> simp [favreDerivOfVec_apply_x1, favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3,
    favreDerivOfVec_apply_x4, favreDerivOfVec_apply_x5, favreDerivOfVec_apply_x6,
    favreDerivOfVec_apply_x7, e4_def, e5_def, e6_def, e7_def]

@[simp] theorem favreDerivOfVec_e5 (v : Fin 10 → K) :
    favreDerivOfVec K v (e5 K) = v 5 • e6 K + (5 * v 6 + v 0) • e7 K := by
  ext <;> simp [favreDerivOfVec_apply_x1, favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3,
    favreDerivOfVec_apply_x4, favreDerivOfVec_apply_x5, favreDerivOfVec_apply_x6,
    favreDerivOfVec_apply_x7, e5_def, e6_def, e7_def]

@[simp] theorem favreDerivOfVec_e6 (v : Fin 10 → K) :
    favreDerivOfVec K v (e6 K) = (v 5 - 2 * v 6) • e7 K := by
  ext <;> simp [favreDerivOfVec_apply_x1, favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3,
    favreDerivOfVec_apply_x4, favreDerivOfVec_apply_x5, favreDerivOfVec_apply_x6,
    favreDerivOfVec_apply_x7, e6_def, e7_def]

@[simp] theorem favreDerivOfVec_e7 (v : Fin 10 → K) :
    favreDerivOfVec K v (e7 K) = 0 := by
  ext <;> simp [favreDerivOfVec_apply_x1, favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3,
    favreDerivOfVec_apply_x4, favreDerivOfVec_apply_x5, favreDerivOfVec_apply_x6,
    favreDerivOfVec_apply_x7, e7_def]

end DerivOfVecSimp

section DerivEquiv

variable (K : Type*) [CommRing K]

private def derivParams (D : LieDerivation K (FavreN7 K) (FavreN7 K)) : Fin 10 → K :=
  ![(D (e1 K)).x3, (D (e1 K)).x4, (D (e1 K)).x5, (D (e1 K)).x6, (D (e1 K)).x7,
    (D (e2 K)).x3, (D (e2 K)).x4, (D (e2 K)).x5, (D (e2 K)).x6, (D (e2 K)).x7]

private theorem favreN7_decompose (x : FavreN7 K) :
    x = x.x1 • e1 K + x.x2 • e2 K + x.x3 • e3 K + x.x4 • e4 K +
      x.x5 • e5 K + x.x6 • e6 K + x.x7 • e7 K := by
  ext <;> simp [e1_def, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def]

private theorem lie_e1_apply (y : FavreN7 K) :
    ⁅e1 K, y⁆ = ⟨0, 0, y.x2, y.x3, y.x4, y.x5, y.x6⟩ := by
  ext <;> simp [e1_def]

private theorem lie_apply_e2 (y : FavreN7 K) :
    ⁅y, e2 K⁆ = ⟨0, 0, y.x1, 0, 0, -y.x3, y.x5 - y.x4⟩ := by
  ext
  · rfl
  · rfl
  · simp [e2_def]
  · simp [e2_def]
  · simp [e2_def]
  · simp [e2_def]
  · simp [e2_def]; ring

private theorem lie_e2_apply (y : FavreN7 K) :
    ⁅e2 K, y⁆ = ⟨0, 0, -y.x1, 0, 0, y.x3, y.x4 - y.x5⟩ := by
  ext
  · rfl
  · rfl
  · simp [e2_def]
  · simp [e2_def]
  · simp [e2_def]
  · simp [e2_def]
  · simp [e2_def]

private theorem lie_apply_e3 (y : FavreN7 K) :
    ⁅y, e3 K⁆ = ⟨0, 0, 0, y.x1, 0, y.x2, -y.x4⟩ := by
  ext <;> simp [e3_def]

private theorem lie_apply_e4 (y : FavreN7 K) :
    ⁅y, e4 K⁆ = ⟨0, 0, 0, 0, y.x1, 0, y.x2 + y.x3⟩ := by
  ext <;> simp [e4_def]

private theorem lie_apply_e5 (y : FavreN7 K) :
    ⁅y, e5 K⁆ = ⟨0, 0, 0, 0, 0, y.x1, -y.x2⟩ := by
  ext <;> simp [e5_def]

private theorem lie_apply_e6 (y : FavreN7 K) :
    ⁅y, e6 K⁆ = ⟨0, 0, 0, 0, 0, 0, y.x1⟩ := by
  ext <;> simp [e6_def]

private theorem eq_favreDerivOfVec_derivParams
    (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    D = favreDerivOfVec K (derivParams K D) := by
  have h12 : D (e3 K) = ⁅e1 K, D (e2 K)⁆ + ⁅D (e1 K), e2 K⁆ := by
    rw [← lie_e1_e2, D.apply_lie_eq_add]
  have h13 : D (e4 K) = ⁅e1 K, D (e3 K)⁆ + ⁅D (e1 K), e3 K⁆ := by
    rw [← lie_e1_e3, D.apply_lie_eq_add]
  have h14 : D (e5 K) = ⁅e1 K, D (e4 K)⁆ + ⁅D (e1 K), e4 K⁆ := by
    rw [← lie_e1_e4, D.apply_lie_eq_add]
  have h15 : D (e6 K) = ⁅e1 K, D (e5 K)⁆ + ⁅D (e1 K), e5 K⁆ := by
    rw [← lie_e1_e5, D.apply_lie_eq_add]
  have h16 : D (e7 K) = ⁅e1 K, D (e6 K)⁆ + ⁅D (e1 K), e6 K⁆ := by
    rw [← lie_e1_e6, D.apply_lie_eq_add]
  have h23 : D (e6 K) = ⁅e2 K, D (e3 K)⁆ + ⁅D (e2 K), e3 K⁆ := by
    rw [← lie_e2_e3, D.apply_lie_eq_add]
  have h25 : -D (e7 K) = ⁅e2 K, D (e5 K)⁆ + ⁅D (e2 K), e5 K⁆ := by
    rw [← map_neg, ← lie_e2_e5, D.apply_lie_eq_add]
  have h12' := h12
  rw [lie_e1_apply, lie_apply_e2] at h12'
  have h13' := h13
  rw [lie_e1_apply, lie_apply_e3] at h13'
  have h14' := h14
  rw [lie_e1_apply, lie_apply_e4] at h14'
  have h15' := h15
  rw [lie_e1_apply, lie_apply_e5] at h15'
  have h16' := h16
  rw [lie_e1_apply, lie_apply_e6] at h16'
  have h23' := h23
  rw [lie_e2_apply, lie_apply_e3] at h23'
  have h25' := h25
  rw [lie_e2_apply, lie_apply_e5] at h25'
  have h4_2 : (D (e4 K)).x2 = 0 := by simpa using congrArg FavreN7.x2 h13'
  have h5_3 : (D (e5 K)).x3 = 0 := by
    have h : (D (e5 K)).x3 = (D (e4 K)).x2 := by simpa using congrArg FavreN7.x3 h14'
    exact h.trans h4_2
  have hb1 : (D (e2 K)).x1 = 0 := by
    have h6a : (D (e6 K)).x4 = (D (e5 K)).x3 := by simpa using congrArg FavreN7.x4 h15'
    have h6b : (D (e6 K)).x4 = (D (e2 K)).x1 := by simpa using congrArg FavreN7.x4 h23'
    exact h6b.symm.trans (h6a.trans h5_3)
  have h3_2 : (D (e3 K)).x2 = 0 := by simpa using congrArg FavreN7.x2 h12'
  have h4_3 : (D (e4 K)).x3 = 0 := by
    have h : (D (e4 K)).x3 = (D (e3 K)).x2 := by simpa using congrArg FavreN7.x3 h13'
    exact h.trans h3_2
  have h5_4 : (D (e5 K)).x4 = 0 := by
    have h : (D (e5 K)).x4 = (D (e4 K)).x3 := by simpa using congrArg FavreN7.x4 h14'
    exact h.trans h4_3
  have h3_3 : (D (e3 K)).x3 = (D (e1 K)).x1 + (D (e2 K)).x2 := by
    simpa [add_comm] using congrArg FavreN7.x3 h12'
  have h4_4 : (D (e4 K)).x4 = 2 * (D (e1 K)).x1 + (D (e2 K)).x2 := by
    have h : (D (e4 K)).x4 = (D (e3 K)).x3 + (D (e1 K)).x1 := by
      simpa using congrArg FavreN7.x4 h13'
    rw [h, h3_3]; ring
  have h5_5 : (D (e5 K)).x5 = 3 * (D (e1 K)).x1 + (D (e2 K)).x2 := by
    have h : (D (e5 K)).x5 = (D (e4 K)).x4 + (D (e1 K)).x1 := by
      simpa using congrArg FavreN7.x5 h14'
    rw [h, h4_4]; ring
  have h6_6 : (D (e6 K)).x6 = 4 * (D (e1 K)).x1 + (D (e2 K)).x2 := by
    have h : (D (e6 K)).x6 = (D (e5 K)).x5 + (D (e1 K)).x1 := by
      simpa using congrArg FavreN7.x6 h15'
    rw [h, h5_5]; ring
  have h3a2 : (D (e2 K)).x2 = 3 * (D (e1 K)).x1 := by
    have h6b : (D (e6 K)).x6 = (D (e3 K)).x3 + (D (e2 K)).x2 := by
      simpa using congrArg FavreN7.x6 h23'
    have heq : 4 * (D (e1 K)).x1 + (D (e2 K)).x2 =
        (D (e1 K)).x1 + (D (e2 K)).x2 + (D (e2 K)).x2 := by
      rw [← h6_6, h6b, h3_3]
    calc (D (e2 K)).x2
        = (D (e1 K)).x1 + (D (e2 K)).x2 + (D (e2 K)).x2 - ((D (e1 K)).x1 + (D (e2 K)).x2) := by
            ring
      _ = 4 * (D (e1 K)).x1 + (D (e2 K)).x2 - ((D (e1 K)).x1 + (D (e2 K)).x2) := by rw [← heq]
      _ = 3 * (D (e1 K)).x1 := by ring
  have h2a2 : (D (e2 K)).x2 = 2 * (D (e1 K)).x1 := by
    have h7a : (D (e7 K)).x7 = (D (e6 K)).x6 + (D (e1 K)).x1 := by
      simpa using congrArg FavreN7.x7 h16'
    have h7b : -(D (e7 K)).x7 = ((D (e5 K)).x4 - (D (e5 K)).x5) - (D (e2 K)).x2 := by
      simpa [sub_eq_add_neg] using congrArg FavreN7.x7 h25'
    have heq : 5 * (D (e1 K)).x1 + (D (e2 K)).x2 = 3 * (D (e1 K)).x1 + 2 * (D (e2 K)).x2 := by
      calc 5 * (D (e1 K)).x1 + (D (e2 K)).x2
          = (D (e7 K)).x7 := by rw [h7a, h6_6]; ring
        _ = -(-(D (e7 K)).x7) := by ring
        _ = 3 * (D (e1 K)).x1 + 2 * (D (e2 K)).x2 := by rw [h7b, h5_4, h5_5]; ring
    calc (D (e2 K)).x2
        = (3 * (D (e1 K)).x1 + 2 * (D (e2 K)).x2) - (3 * (D (e1 K)).x1 + (D (e2 K)).x2) := by
            ring
      _ = (5 * (D (e1 K)).x1 + (D (e2 K)).x2) - (3 * (D (e1 K)).x1 + (D (e2 K)).x2) := by
            rw [← heq]
      _ = 2 * (D (e1 K)).x1 := by ring
  have ha1 : (D (e1 K)).x1 = 0 := by
    calc (D (e1 K)).x1
        = 3 * (D (e1 K)).x1 - 2 * (D (e1 K)).x1 := by ring
      _ = (D (e2 K)).x2 - (D (e2 K)).x2 := by rw [← h3a2, ← h2a2]
      _ = 0 := sub_self _
  have hb2 : (D (e2 K)).x2 = 0 := by rw [h3a2, ha1, mul_zero]
  have ha2 : (D (e1 K)).x2 = 2 * (D (e2 K)).x4 := by
    have h6a : (D (e6 K)).x7 = (D (e5 K)).x6 - (D (e1 K)).x2 := by
      simpa [sub_eq_add_neg] using congrArg FavreN7.x7 h15'
    have h6b : (D (e6 K)).x7 = ((D (e3 K)).x4 - (D (e3 K)).x5) - (D (e2 K)).x4 := by
      simpa [sub_eq_add_neg] using congrArg FavreN7.x7 h23'
    have h3_4 : (D (e3 K)).x4 = (D (e2 K)).x3 := by
      simpa using congrArg FavreN7.x4 h12'
    have h3_5 : (D (e3 K)).x5 = (D (e2 K)).x4 := by
      simpa using congrArg FavreN7.x5 h12'
    have h4_5 : (D (e4 K)).x5 = (D (e2 K)).x3 := by
      have h : (D (e4 K)).x5 = (D (e3 K)).x4 := by simpa using congrArg FavreN7.x5 h13'
      exact h.trans h3_4
    have h5_6 : (D (e5 K)).x6 = (D (e2 K)).x3 := by
      have h : (D (e5 K)).x6 = (D (e4 K)).x5 := by simpa using congrArg FavreN7.x6 h14'
      exact h.trans h4_5
    have heq : (D (e2 K)).x3 - (D (e1 K)).x2 = (D (e2 K)).x3 - 2 * (D (e2 K)).x4 := by
      calc (D (e2 K)).x3 - (D (e1 K)).x2
          = (D (e6 K)).x7 := by rw [h6a, h5_6]
        _ = (D (e2 K)).x3 - 2 * (D (e2 K)).x4 := by rw [h6b, h3_4, h3_5]; ring
    calc (D (e1 K)).x2
        = (D (e2 K)).x3 - ((D (e2 K)).x3 - (D (e1 K)).x2) := by ring
      _ = (D (e2 K)).x3 - ((D (e2 K)).x3 - 2 * (D (e2 K)).x4) := by rw [heq]
      _ = 2 * (D (e2 K)).x4 := by ring
  set E := favreDerivOfVec K (derivParams K D)
  have he1 : D (e1 K) = E (e1 K) := by
    have hE : E (e1 K) = (2 * (D (e2 K)).x4) • e2 K + (D (e1 K)).x3 • e3 K +
        (D (e1 K)).x4 • e4 K + (D (e1 K)).x5 • e5 K +
        (D (e1 K)).x6 • e6 K + (D (e1 K)).x7 • e7 K := by
      simp [E, derivParams]
    rw [hE]
    ext <;> simp [e2_def, e3_def, e4_def, e5_def, e6_def, e7_def, ha1, ha2]
  have he2 : D (e2 K) = E (e2 K) := by
    have hE : E (e2 K) = (D (e2 K)).x3 • e3 K + (D (e2 K)).x4 • e4 K +
        (D (e2 K)).x5 • e5 K + (D (e2 K)).x6 • e6 K + (D (e2 K)).x7 • e7 K := by
      simp [E, derivParams]
    rw [hE]
    ext <;> simp [e3_def, e4_def, e5_def, e6_def, e7_def, hb1, hb2]
  have he3 : D (e3 K) = E (e3 K) := by
    rw [h12, he1, he2, ← lie_e1_e2, E.apply_lie_eq_add]
  have he4 : D (e4 K) = E (e4 K) := by
    rw [h13, he1, he3, ← lie_e1_e3, E.apply_lie_eq_add]
  have he5 : D (e5 K) = E (e5 K) := by
    rw [h14, he1, he4, ← lie_e1_e4, E.apply_lie_eq_add]
  have he6 : D (e6 K) = E (e6 K) := by
    rw [h15, he1, he5, ← lie_e1_e5, E.apply_lie_eq_add]
  have he7 : D (e7 K) = E (e7 K) := by
    rw [h16, he1, he6, ← lie_e1_e6, E.apply_lie_eq_add]
  have hpoint : ∀ x : FavreN7 K, D x = E x := fun x ↦ by
    conv_lhs => rw [favreN7_decompose K x]
    conv_rhs => rw [favreN7_decompose K x]
    simp only [map_add, map_smul, he1, he2, he3, he4, he5, he6, he7]
  exact DFunLike.ext D E hpoint

/-- Explicit `K`-linear equivalence `LieDerivation K (FavreN7 K) (FavreN7 K) ≃ₗ[K] (Fin 10 → K)`
parametrizing all derivations of `FavreN7 K`. -/
def favreDerivEquiv :
    LieDerivation K (FavreN7 K) (FavreN7 K) ≃ₗ[K] (Fin 10 → K) where
  toFun := derivParams K
  invFun := favreDerivOfVec K
  left_inv D := (eq_favreDerivOfVec_derivParams K D).symm
  right_inv v := by
    ext i
    fin_cases i
    · simp [derivParams, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def]
    · simp [derivParams, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def]
    · simp [derivParams, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def]
    · simp [derivParams, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def]
    · simp [derivParams, e2_def, e3_def, e4_def, e5_def, e6_def, e7_def]
    · simp [derivParams, e3_def, e4_def, e5_def, e6_def, e7_def]
    · simp [derivParams, e3_def, e4_def, e5_def, e6_def, e7_def]
    · simp [derivParams, e3_def, e4_def, e5_def, e6_def, e7_def]
    · simp [derivParams, e3_def, e4_def, e5_def, e6_def, e7_def]
    · simp [derivParams, e3_def, e4_def, e5_def, e6_def, e7_def]
  map_add' D₁ D₂ := by
    ext i
    fin_cases i <;> simp [derivParams]
  map_smul' c D := by
    ext i
    fin_cases i <;> simp [derivParams]

theorem favreDerivEquiv_def (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    favreDerivEquiv K D =
      ![(D (e1 K)).x3, (D (e1 K)).x4, (D (e1 K)).x5, (D (e1 K)).x6, (D (e1 K)).x7,
        (D (e2 K)).x3, (D (e2 K)).x4, (D (e2 K)).x5, (D (e2 K)).x6, (D (e2 K)).x7] := (rfl)

@[simp, grind =] theorem favreDerivEquiv_apply (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    favreDerivEquiv K D =
      ![(D (e1 K)).x3, (D (e1 K)).x4, (D (e1 K)).x5, (D (e1 K)).x6, (D (e1 K)).x7,
        (D (e2 K)).x3, (D (e2 K)).x4, (D (e2 K)).x5, (D (e2 K)).x6, (D (e2 K)).x7] := (rfl)

@[simp, grind =] theorem favreDerivEquiv_symm_apply (v : Fin 10 → K) :
    (favreDerivEquiv K).symm v = favreDerivOfVec K v := (rfl)

/-- Over any field `F`, the derivation algebra of `FavreN7 F` has dimension `10`. -/
theorem finrank_derivation_favreN7 (F : Type*) [Field F] :
    Module.finrank F (LieDerivation F (FavreN7 F) (FavreN7 F)) = 10 := by
  rw [(favreDerivEquiv F).finrank_eq, Module.finrank_fin_fun]

end DerivEquiv

section FiltrationNilpotent

private def filtMem {K : Type*} [Zero K] (k : ℕ) (x : FavreN7 K) : Prop :=
  (k ≥ 1 → x.x1 = 0) ∧ (k ≥ 2 → x.x2 = 0) ∧ (k ≥ 3 → x.x3 = 0) ∧
    (k ≥ 4 → x.x4 = 0) ∧ (k ≥ 5 → x.x5 = 0) ∧ (k ≥ 6 → x.x6 = 0) ∧
    (k ≥ 7 → x.x7 = 0)

private theorem filtMem_zero_vec {K : Type*} [CommRing K] (k : ℕ) :
    filtMem k (0 : FavreN7 K) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem filtMem_sub {K : Type*} [CommRing K] {k : ℕ} {x y : FavreN7 K}
    (hx : filtMem k x) (hy : filtMem k y) : filtMem k (x - y) :=
  ⟨fun h ↦ by rw [FavreN7.sub_x1, hx.1 h, hy.1 h, sub_zero],
   fun h ↦ by rw [FavreN7.sub_x2, hx.2.1 h, hy.2.1 h, sub_zero],
   fun h ↦ by rw [FavreN7.sub_x3, hx.2.2.1 h, hy.2.2.1 h, sub_zero],
   fun h ↦ by rw [FavreN7.sub_x4, hx.2.2.2.1 h, hy.2.2.2.1 h, sub_zero],
   fun h ↦ by rw [FavreN7.sub_x5, hx.2.2.2.2.1 h, hy.2.2.2.2.1 h, sub_zero],
   fun h ↦ by rw [FavreN7.sub_x6, hx.2.2.2.2.2.1 h, hy.2.2.2.2.2.1 h, sub_zero],
   fun h ↦ by rw [FavreN7.sub_x7, hx.2.2.2.2.2.2 h, hy.2.2.2.2.2.2 h, sub_zero]⟩

private theorem filtMem_add {K : Type*} [CommRing K] {k : ℕ} {x y : FavreN7 K}
    (hx : filtMem k x) (hy : filtMem k y) : filtMem k (x + y) :=
  ⟨fun h ↦ by rw [FavreN7.add_x1, hx.1 h, hy.1 h, add_zero],
   fun h ↦ by rw [FavreN7.add_x2, hx.2.1 h, hy.2.1 h, add_zero],
   fun h ↦ by rw [FavreN7.add_x3, hx.2.2.1 h, hy.2.2.1 h, add_zero],
   fun h ↦ by rw [FavreN7.add_x4, hx.2.2.2.1 h, hy.2.2.2.1 h, add_zero],
   fun h ↦ by rw [FavreN7.add_x5, hx.2.2.2.2.1 h, hy.2.2.2.2.1 h, add_zero],
   fun h ↦ by rw [FavreN7.add_x6, hx.2.2.2.2.2.1 h, hy.2.2.2.2.2.1 h, add_zero],
   fun h ↦ by rw [FavreN7.add_x7, hx.2.2.2.2.2.2 h, hy.2.2.2.2.2.2 h, add_zero]⟩

private theorem filtMem_smul {K : Type*} [CommRing K] {k : ℕ} (c : K) {x : FavreN7 K}
    (hx : filtMem k x) : filtMem k (c • x) :=
  ⟨fun h ↦ by rw [FavreN7.smul_x1, hx.1 h, smul_zero],
   fun h ↦ by rw [FavreN7.smul_x2, hx.2.1 h, smul_zero],
   fun h ↦ by rw [FavreN7.smul_x3, hx.2.2.1 h, smul_zero],
   fun h ↦ by rw [FavreN7.smul_x4, hx.2.2.2.1 h, smul_zero],
   fun h ↦ by rw [FavreN7.smul_x5, hx.2.2.2.2.1 h, smul_zero],
   fun h ↦ by rw [FavreN7.smul_x6, hx.2.2.2.2.2.1 h, smul_zero],
   fun h ↦ by rw [FavreN7.smul_x7, hx.2.2.2.2.2.2 h, smul_zero]⟩

private theorem filtMem_derivOfVec {K : Type*} [CommRing K] (v : Fin 10 → K)
    (k : ℕ) (x : FavreN7 K) (hx : filtMem k x) :
    filtMem (k + 1) (favreDerivOfVec K v x) :=
  ⟨fun _ ↦ rfl,
   fun h ↦ by rw [favreDerivOfVec_apply_x2, hx.1 (by omega), mul_zero],
   fun h ↦ by rw [favreDerivOfVec_apply_x3, hx.1 (by omega), hx.2.1 (by omega)]; ring,
   fun h ↦ by rw [favreDerivOfVec_apply_x4, hx.1 (by omega), hx.2.1 (by omega),
     hx.2.2.1 (by omega)]; ring,
   fun h ↦ by rw [favreDerivOfVec_apply_x5, hx.1 (by omega), hx.2.1 (by omega),
     hx.2.2.1 (by omega), hx.2.2.2.1 (by omega)]; ring,
   fun h ↦ by rw [favreDerivOfVec_apply_x6, hx.1 (by omega), hx.2.1 (by omega),
     hx.2.2.1 (by omega), hx.2.2.2.1 (by omega), hx.2.2.2.2.1 (by omega)]; ring,
   fun h ↦ by rw [favreDerivOfVec_apply_x7, hx.1 (by omega), hx.2.1 (by omega),
     hx.2.2.1 (by omega), hx.2.2.2.1 (by omega), hx.2.2.2.2.1 (by omega),
     hx.2.2.2.2.2.1 (by omega)]; ring⟩

private theorem filtMem_deriv {K : Type*} [CommRing K]
    (D : LieDerivation K (FavreN7 K) (FavreN7 K))
    (k : ℕ) (x : FavreN7 K) (hx : filtMem k x) : filtMem (k + 1) (D x) := by
  obtain ⟨v, rfl⟩ : ∃ v, D = favreDerivOfVec K v :=
    ⟨favreDerivEquiv K D, eq_favreDerivOfVec_derivParams K D⟩
  exact filtMem_derivOfVec v k x hx

private theorem filtMem_lcs_deriv {K : Type*} [CommRing K] (r : ℕ)
    (E : LieDerivation K (FavreN7 K) (FavreN7 K))
    (hE : E ∈ LieModule.lowerCentralSeries K
      (LieDerivation K (FavreN7 K) (FavreN7 K))
      (LieDerivation K (FavreN7 K) (FavreN7 K)) r)
    (k : ℕ) (x : FavreN7 K) (hx : filtMem k x) : filtMem (k + r + 1) (E x) := by
  induction r generalizing E k x with
  | zero =>
    simpa using filtMem_deriv E k x hx
  | succ r ih =>
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hE
    refine Submodule.span_induction (p := fun G _ ↦ filtMem (k + (r + 1) + 1) (G x))
      ?_ ?_ ?_ ?_ hE
    · rintro _ ⟨D, -, F, hF, rfl⟩
      rw [LieDerivation.lie_apply]
      have h1 : filtMem (k + r + 2) (D (F x)) :=
        filtMem_deriv D (k + r + 1) (F x) (ih F hF k x hx)
      have h2 : filtMem (k + 1 + r + 1) (F (D x)) :=
        ih F hF (k + 1) (D x) (filtMem_deriv D k x hx)
      rw [Nat.add_right_comm k 1 r] at h2
      exact filtMem_sub h1 h2
    · exact filtMem_zero_vec (k + (r + 1) + 1)
    · intro G₁ G₂ _ _ h₁ h₂
      exact filtMem_add h₁ h₂
    · intro c G _ hG
      exact filtMem_smul c hG

private theorem eq_zero_of_filtMem_seven {K : Type*} [CommRing K] {x : FavreN7 K}
    (hx : filtMem 7 x) : x = 0 := by
  ext
  · exact hx.1 (by omega)
  · exact hx.2.1 (by omega)
  · exact hx.2.2.1 (by omega)
  · exact hx.2.2.2.1 (by omega)
  · exact hx.2.2.2.2.1 (by omega)
  · exact hx.2.2.2.2.2.1 (by omega)
  · exact hx.2.2.2.2.2.2 (by omega)

/-- The derivation algebra `LieDerivation K (FavreN7 K) (FavreN7 K)` is nilpotent, so
`FavreN7 K` is characteristically nilpotent. -/
instance instIsNilpotent_derivation_favreN7 {K : Type*} [CommRing K] :
    LieRing.IsNilpotent (LieDerivation K (FavreN7 K) (FavreN7 K)) := by
  refine (LieModule.isNilpotent_iff K
    (LieDerivation K (FavreN7 K) (FavreN7 K))
    (LieDerivation K (FavreN7 K) (FavreN7 K))).mpr ⟨6, ?_⟩
  rw [LieSubmodule.eq_bot_iff]
  intro E hE
  exact DFunLike.ext E 0 fun x ↦ eq_zero_of_filtMem_seven (filtMem_lcs_deriv 6 E hE 0 x
    ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩)

end FiltrationNilpotent

end Derivations

/-! ### 4. Inner and outer derivations of `FavreN7 K` -/

section InnerAndOuter

section SpecialDerivations

variable (K : Type*) [CommRing K]

/-- Central derivation `favreCentralDeriv1` mapping `e1 ↦ e7` and all other basis vectors to `0`.
Despite being a central derivation, it is inner (`favreCentralDeriv1_eq_ad`). -/
def favreCentralDeriv1 : LieDerivation K (FavreN7 K) (FavreN7 K) :=
  favreDerivOfVec K ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

theorem favreCentralDeriv1_def :
    favreCentralDeriv1 K = favreDerivOfVec K ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := (rfl)

@[simp] theorem favreCentralDeriv1_e1 : favreCentralDeriv1 K (e1 K) = e7 K := by
  simp [favreCentralDeriv1_def]
@[simp] theorem favreCentralDeriv1_e2 : favreCentralDeriv1 K (e2 K) = 0 := by
  simp [favreCentralDeriv1_def]
@[simp] theorem favreCentralDeriv1_e3 : favreCentralDeriv1 K (e3 K) = 0 := by
  simp [favreCentralDeriv1_def]
@[simp] theorem favreCentralDeriv1_e4 : favreCentralDeriv1 K (e4 K) = 0 := by
  simp [favreCentralDeriv1_def]
@[simp] theorem favreCentralDeriv1_e5 : favreCentralDeriv1 K (e5 K) = 0 := by
  simp [favreCentralDeriv1_def]
@[simp] theorem favreCentralDeriv1_e6 : favreCentralDeriv1 K (e6 K) = 0 := by
  simp [favreCentralDeriv1_def]
@[simp] theorem favreCentralDeriv1_e7 : favreCentralDeriv1 K (e7 K) = 0 := by
  simp [favreCentralDeriv1_def]

/-- `favreCentralDeriv1` is the inner derivation `LieDerivation.ad K (FavreN7 K) (-e6 K)`. -/
theorem favreCentralDeriv1_eq_ad :
    favreCentralDeriv1 K = LieDerivation.ad K (FavreN7 K) (-e6 K) := by
  ext x <;> simp [favreCentralDeriv1_def, favreDerivOfVec_apply_x1, favreDerivOfVec_apply_x2,
    favreDerivOfVec_apply_x3, favreDerivOfVec_apply_x4, favreDerivOfVec_apply_x5,
    favreDerivOfVec_apply_x6, favreDerivOfVec_apply_x7, e6_def]

/-- In Mathlib's `LieDerivation.inner` convention (`x ↦ ⁅x, m⁆`), `favreCentralDeriv1` equals
`LieDerivation.inner K (FavreN7 K) (FavreN7 K) (e6 K)`. -/
theorem favreCentralDeriv1_eq_inner :
    favreCentralDeriv1 K = LieDerivation.inner K (FavreN7 K) (FavreN7 K) (e6 K) := by
  ext x <;> simp [favreCentralDeriv1_def, favreDerivOfVec_apply_x1, favreDerivOfVec_apply_x2,
    favreDerivOfVec_apply_x3, favreDerivOfVec_apply_x4, favreDerivOfVec_apply_x5,
    favreDerivOfVec_apply_x6, favreDerivOfVec_apply_x7, e6_def]

/-- `favreCentralDeriv1` lies in the inner derivation ideal. -/
theorem favreCentralDeriv1_mem_innerIdeal :
    favreCentralDeriv1 K ∈ LieDerivation.innerIdeal K (FavreN7 K) := by
  rw [favreCentralDeriv1_eq_ad]
  exact LieDerivation.ad_mem_innerIdeal (-e6 K)

/-- Central derivation `favreCentralDeriv2` mapping `e2 ↦ e7` and all other basis vectors to `0`.
This derivation is outer, yet its commutator with every derivation of `FavreN7 K` is inner. -/
def favreCentralDeriv2 : LieDerivation K (FavreN7 K) (FavreN7 K) :=
  favreDerivOfVec K ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem favreCentralDeriv2_def :
    favreCentralDeriv2 K = favreDerivOfVec K ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := (rfl)

@[simp] theorem favreCentralDeriv2_e1 : favreCentralDeriv2 K (e1 K) = 0 := by
  simp [favreCentralDeriv2_def]
@[simp] theorem favreCentralDeriv2_e2 : favreCentralDeriv2 K (e2 K) = e7 K := by
  simp [favreCentralDeriv2_def]
@[simp] theorem favreCentralDeriv2_e3 : favreCentralDeriv2 K (e3 K) = 0 := by
  simp [favreCentralDeriv2_def]
@[simp] theorem favreCentralDeriv2_e4 : favreCentralDeriv2 K (e4 K) = 0 := by
  simp [favreCentralDeriv2_def]
@[simp] theorem favreCentralDeriv2_e5 : favreCentralDeriv2 K (e5 K) = 0 := by
  simp [favreCentralDeriv2_def]
@[simp] theorem favreCentralDeriv2_e6 : favreCentralDeriv2 K (e6 K) = 0 := by
  simp [favreCentralDeriv2_def]
@[simp] theorem favreCentralDeriv2_e7 : favreCentralDeriv2 K (e7 K) = 0 := by
  simp [favreCentralDeriv2_def]

/-- Non-central outer derivation `favreOuterNonCentralDeriv` mapping `e2 ↦ e6`, `e3 ↦ e7`, and all
other basis vectors to `0` (`b6 = 1`, all other 9 parameters `0`). -/
def favreOuterNonCentralDeriv : LieDerivation K (FavreN7 K) (FavreN7 K) :=
  favreDerivOfVec K ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

theorem favreOuterNonCentralDeriv_def :
    favreOuterNonCentralDeriv K = favreDerivOfVec K ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0] := (rfl)

@[simp] theorem favreOuterNonCentralDeriv_e1 : favreOuterNonCentralDeriv K (e1 K) = 0 := by
  simp [favreOuterNonCentralDeriv_def]
@[simp] theorem favreOuterNonCentralDeriv_e2 : favreOuterNonCentralDeriv K (e2 K) = e6 K := by
  simp [favreOuterNonCentralDeriv_def]
@[simp] theorem favreOuterNonCentralDeriv_e3 : favreOuterNonCentralDeriv K (e3 K) = e7 K := by
  simp [favreOuterNonCentralDeriv_def]
@[simp] theorem favreOuterNonCentralDeriv_e4 : favreOuterNonCentralDeriv K (e4 K) = 0 := by
  simp [favreOuterNonCentralDeriv_def]
@[simp] theorem favreOuterNonCentralDeriv_e5 : favreOuterNonCentralDeriv K (e5 K) = 0 := by
  simp [favreOuterNonCentralDeriv_def]
@[simp] theorem favreOuterNonCentralDeriv_e6 : favreOuterNonCentralDeriv K (e6 K) = 0 := by
  simp [favreOuterNonCentralDeriv_def]
@[simp] theorem favreOuterNonCentralDeriv_e7 : favreOuterNonCentralDeriv K (e7 K) = 0 := by
  simp [favreOuterNonCentralDeriv_def]

/-- `K`-linear map sending a derivation `D` of `FavreN7 K` to the outer class of
`⁅D, favreOuterNonCentralDeriv K⁆`. -/
def outerBracketNonCentralMap :
    LieDerivation K (FavreN7 K) (FavreN7 K) →ₗ[K]
      LieDerivation.OuterDerivation K (FavreN7 K) where
  toFun D := LieDerivation.outerMk K (FavreN7 K) ⁅D, favreOuterNonCentralDeriv K⁆
  map_add' D₁ D₂ := by rw [add_lie, map_add]
  map_smul' c D := by rw [smul_lie, map_smul]; rfl

theorem outerBracketNonCentralMap_def (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    outerBracketNonCentralMap K D =
      LieDerivation.outerMk K (FavreN7 K) ⁅D, favreOuterNonCentralDeriv K⁆ := (rfl)

@[simp, grind =] theorem outerBracketNonCentralMap_apply
    (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    outerBracketNonCentralMap K D =
      LieDerivation.outerMk K (FavreN7 K) ⁅D, favreOuterNonCentralDeriv K⁆ := (rfl)

end SpecialDerivations

section OuterDerivTheorems

/-- Exact characterization of inner derivations of `FavreN7 K` in terms of the 10-parameter
coordinates `v = favreDerivEquiv K D = (a3, a4, a5, a6, a7, b3, b4, b5, b6, b7)`:
`D` is inner if and only if `b4 = 0`, `b5 = 0`, `b6 = a4`, and `b7 = a5 - a6`. -/
theorem mem_innerIdeal_favreN7_iff {K : Type*} [CommRing K]
    (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    D ∈ LieDerivation.innerIdeal K (FavreN7 K) ↔
      (favreDerivEquiv K D) 6 = 0 ∧ (favreDerivEquiv K D) 7 = 0 ∧
        (favreDerivEquiv K D) 8 = (favreDerivEquiv K D) 1 ∧
        (favreDerivEquiv K D) 9 = (favreDerivEquiv K D) 2 - (favreDerivEquiv K D) 3 := by
  rw [LieDerivation.mem_innerIdeal_iff]
  constructor
  · rintro ⟨y, rfl⟩
    simp [favreDerivEquiv_apply, e1_def, e2_def]
  · rintro ⟨h6, h7, h8, h9⟩
    let v := favreDerivEquiv K D
    refine ⟨⟨v 5, -v 0, -v 1, -v 2, -v 3, -v 4, 0⟩, ?_⟩
    apply (favreDerivEquiv K).injective
    ext i
    fin_cases i <;> simp [v, favreDerivEquiv_apply, e1_def, e2_def, h6, h7, h8, h9]

/-- `favreCentralDeriv2` (`e2 ↦ e7`, rest `0`) is not an inner derivation of `FavreN7 K`. -/
theorem favreCentralDeriv2_notMem_innerIdeal (K : Type*) [CommRing K] [Nontrivial K] :
    favreCentralDeriv2 K ∉ LieDerivation.innerIdeal K (FavreN7 K) := by
  rw [mem_innerIdeal_favreN7_iff]
  simp [favreCentralDeriv2_def, e7_def]

/-- The outer derivation class of `favreCentralDeriv2` is nonzero. -/
theorem outerMk_favreCentralDeriv2_ne_zero (K : Type*) [CommRing K] [Nontrivial K] :
    LieDerivation.outerMk K (FavreN7 K) (favreCentralDeriv2 K) ≠ 0 := by
  rw [ne_eq, ← LieHom.mem_ker, LieDerivation.ker_outerMk]
  exact favreCentralDeriv2_notMem_innerIdeal K

/-- Explicit formula showing that for every derivation `D` of `FavreN7 K`, the commutator
`⁅D, favreCentralDeriv2 K⁆` is the inner derivation `ad((2 * b4) • e6 K)`. -/
theorem lie_favreCentralDeriv2_eq_ad {K : Type*} [CommRing K]
    (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    ⁅D, favreCentralDeriv2 K⁆ =
      LieDerivation.ad K (FavreN7 K) ((2 * (favreDerivEquiv K D) 6) • e6 K) := by
  obtain ⟨v, rfl⟩ : ∃ v, D = favreDerivOfVec K v :=
    ⟨favreDerivEquiv K D, eq_favreDerivOfVec_derivParams K D⟩
  have hv : (favreDerivEquiv K (favreDerivOfVec K v)) 6 = v 6 :=
    congrFun ((favreDerivEquiv K).apply_symm_apply v) 6
  rw [hv]
  ext x <;> simp [favreCentralDeriv2_def, favreDerivOfVec_apply_x1, favreDerivOfVec_apply_x2,
    favreDerivOfVec_apply_x3, favreDerivOfVec_apply_x4, favreDerivOfVec_apply_x5,
    favreDerivOfVec_apply_x6, favreDerivOfVec_apply_x7, e6_def]

/-- For every derivation `D` of `FavreN7 K`, `⁅D, favreCentralDeriv2 K⁆` lies in the inner
derivation ideal. -/
theorem lie_favreCentralDeriv2_mem_innerIdeal {K : Type*} [CommRing K]
    (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    ⁅D, favreCentralDeriv2 K⁆ ∈ LieDerivation.innerIdeal K (FavreN7 K) := by
  rw [lie_favreCentralDeriv2_eq_ad]
  exact LieDerivation.ad_mem_innerIdeal _

/-- `favreOuterNonCentralDeriv` (`e2 ↦ e6, e3 ↦ e7`, rest `0`) is not an inner derivation of
`FavreN7 K`. -/
theorem favreOuterNonCentralDeriv_notMem_innerIdeal (K : Type*) [CommRing K] [Nontrivial K] :
    favreOuterNonCentralDeriv K ∉ LieDerivation.innerIdeal K (FavreN7 K) := by
  rw [mem_innerIdeal_favreN7_iff]
  simp [favreOuterNonCentralDeriv_def, e6_def, e7_def]

private theorem lie_favreOuterNonCentralDeriv_eq {K : Type*} [CommRing K]
    (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    ⁅D, favreOuterNonCentralDeriv K⁆ =
      (-4 * (favreDerivEquiv K D) 6) • favreCentralDeriv2 K +
        LieDerivation.ad K (FavreN7 K)
          ((2 * (favreDerivEquiv K D) 6) • e5 K + (favreDerivEquiv K D) 0 • e6 K) := by
  obtain ⟨v, rfl⟩ : ∃ v, D = favreDerivOfVec K v :=
    ⟨favreDerivEquiv K D, eq_favreDerivOfVec_derivParams K D⟩
  have hv6 : (favreDerivEquiv K (favreDerivOfVec K v)) 6 = v 6 :=
    congrFun ((favreDerivEquiv K).apply_symm_apply v) 6
  have hv0 : (favreDerivEquiv K (favreDerivOfVec K v)) 0 = v 0 :=
    congrFun ((favreDerivEquiv K).apply_symm_apply v) 0
  rw [hv6, hv0]
  ext x
  · simp [favreOuterNonCentralDeriv_def, favreCentralDeriv2_def, favreDerivOfVec_apply_x1]
  · simp [favreOuterNonCentralDeriv_def, favreCentralDeriv2_def, favreDerivOfVec_apply_x1,
      favreDerivOfVec_apply_x2, e5_def, e6_def]
  · simp [favreOuterNonCentralDeriv_def, favreCentralDeriv2_def, favreDerivOfVec_apply_x1,
      favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3, e5_def, e6_def]
  · simp [favreOuterNonCentralDeriv_def, favreCentralDeriv2_def, favreDerivOfVec_apply_x1,
      favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3, favreDerivOfVec_apply_x4,
      e5_def, e6_def]
  · simp [favreOuterNonCentralDeriv_def, favreCentralDeriv2_def, favreDerivOfVec_apply_x1,
      favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3, favreDerivOfVec_apply_x4,
      favreDerivOfVec_apply_x5, e5_def, e6_def]
  · simp [favreOuterNonCentralDeriv_def, favreCentralDeriv2_def, favreDerivOfVec_apply_x1,
      favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3, favreDerivOfVec_apply_x4,
      favreDerivOfVec_apply_x5, favreDerivOfVec_apply_x6, e5_def, e6_def]
  · simp [favreOuterNonCentralDeriv_def, favreCentralDeriv2_def, favreDerivOfVec_apply_x1,
      favreDerivOfVec_apply_x2, favreDerivOfVec_apply_x3, favreDerivOfVec_apply_x4,
      favreDerivOfVec_apply_x5, favreDerivOfVec_apply_x6, favreDerivOfVec_apply_x7,
      e5_def, e6_def]; ring

/-- In `OuterDerivation K (FavreN7 K)`, the commutator `⁅D, favreOuterNonCentralDeriv K⁆` projects
to `(-4 * b4) • outerMk (favreCentralDeriv2 K)`. -/
theorem outerBracketNonCentralMap_eq_smul {K : Type*} [CommRing K]
    (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    outerBracketNonCentralMap K D =
      (-4 * (favreDerivEquiv K D) 6) •
        LieDerivation.outerMk K (FavreN7 K) (favreCentralDeriv2 K) := by
  rw [outerBracketNonCentralMap_apply, lie_favreOuterNonCentralDeriv_eq, map_add,
    LieDerivation.outerMk_ad, add_zero, map_smul]

variable (K : Type*) [Field K] [CharZero K]

/-- Kernel characterization of `D ↦ outerMk ⁅D, favreOuterNonCentralDeriv K⁆`: `D` lies in the
kernel if and only if its `b4`-coordinate `(favreDerivEquiv K D) 6` vanishes. -/
theorem mem_ker_outerBracketNonCentralMap_iff
    (D : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    D ∈ LinearMap.ker (outerBracketNonCentralMap K) ↔ (favreDerivEquiv K D) 6 = 0 := by
  rw [LinearMap.mem_ker, outerBracketNonCentralMap_eq_smul, smul_eq_zero]
  simp [outerMk_favreCentralDeriv2_ne_zero K]

/-- The image of `D ↦ outerMk ⁅D, favreOuterNonCentralDeriv K⁆` is the 1-dimensional subspace
spanned by `outerMk (favreCentralDeriv2 K)`. -/
theorem range_outerBracketNonCentralMap_eq_span :
    LinearMap.range (outerBracketNonCentralMap K) =
      Submodule.span K {LieDerivation.outerMk K (FavreN7 K) (favreCentralDeriv2 K)} := by
  apply le_antisymm
  · rintro _ ⟨D, rfl⟩
    rw [outerBracketNonCentralMap_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    let D₀ := favreDerivOfVec K ![0, 0, 0, 0, 0, 0, (-4 : K)⁻¹, 0, 0, 0]
    refine ⟨D₀, ?_⟩
    rw [outerBracketNonCentralMap_eq_smul]
    have h6 : (favreDerivEquiv K D₀) 6 = (-4 : K)⁻¹ := by
      simp [D₀, favreDerivEquiv_apply, e4_def]
    rw [h6, mul_inv_cancel₀ (by norm_num), one_smul]

/-- The linear map `D ↦ outerMk ⁅D, favreOuterNonCentralDeriv K⁆` has 1-dimensional range. -/
theorem finrank_range_outerBracketNonCentralMap :
    Module.finrank K (LinearMap.range (outerBracketNonCentralMap K)) = 1 := by
  rw [range_outerBracketNonCentralMap_eq_span]
  exact finrank_span_singleton (outerMk_favreCentralDeriv2_ne_zero K)

/-- The linear map `D ↦ outerMk ⁅D, favreOuterNonCentralDeriv K⁆` has 9-dimensional kernel. -/
theorem finrank_ker_outerBracketNonCentralMap :
    Module.finrank K (LinearMap.ker (outerBracketNonCentralMap K)) = 9 := by
  let _ : Module.Finite K (LieDerivation K (FavreN7 K) (FavreN7 K)) :=
    Module.Finite.equiv (favreDerivEquiv K).symm
  have h := Submodule.finrank_quotient_add_finrank
    (LinearMap.ker (outerBracketNonCentralMap K))
  rw [(outerBracketNonCentralMap K).quotKerEquivRange.finrank_eq,
    finrank_range_outerBracketNonCentralMap K, finrank_derivation_favreN7 K] at h
  omega

end OuterDerivTheorems

end InnerAndOuter

end Papers.arxiv_2203_10271

end
