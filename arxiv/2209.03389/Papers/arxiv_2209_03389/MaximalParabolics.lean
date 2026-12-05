module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuantong Qu, "On explicit computation of
   Curtis homomorphisms for $GL(n,\mathbb{F}_q)$", arXiv:2209.03389 (v1),
   https://arxiv.org/abs/2209.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2209_03389.Minors
public import Papers.arxiv_2209_03389.PrincipalSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Group

/-!
# Gelfand–Tsetlin Recursion and Split-Torus Curtis Formulas for Maximal Parabolics

This module formalizes in `arXiv:2209.03389v1` under standard Lean axioms:
1. **Bessel support** (Section 1.1, Theorem 1.1): `support_besselFunction`.
2. **Torus determinant-fiber bijections and arrow sums** (Section 2.2, eqs. (2.6)–(2.15)):
   `gMaxITorusTuple`, `gMaxITorusParam`, `gMaxITorusParamEquiv`, `trace_inv_gMaxITorusParam`,
   `gMaxIITorusTuple`, `gMaxIITorusParam`, `gMaxIITorusParamEquiv`, `neg_trace_gMaxIITorusParam`.
3. **Maximal-parabolic minors and Gauss–Bruhat LU** (Section 3, eqs. (3.1)–(3.2)):
   `coe_w1GL_eq_cyclicShiftMatrix`, `leadingPrincipalMinor_upperUnitriangular_mul_gMaxI`,
   `shiftedPrincipalMinor_upperUnitriangular_mul_gMaxI`,
   `mem_borel_mul_unipotent_upperUnitriangular_mul_gMaxI_iff`, and
   `whittakerVector_upperUnitriangular_mul_gMaxI_mul_star_unipotentChar_of_ne_zero`.
4. **Whittaker & split-torus Curtis formulas** (Section 2.2 Theorems 2.1–2.2, Remark 2.1;
   Section 3 Theorems 3.1–3.2): `whittakerFunction_gMaxI_eq_sum`,
   `whittakerFunction_gAntiDiag_finTwo`, `whittakerFunction_gMaxI_succ`,
   `whittakerFunction_gMaxII_succ`, `whittakerFunction_gMaxII_eq_sum`,
   `curtisHomSplitTorus_gMaxI`, `curtisHomSplitTorus_gMaxII`,
   `curtisHomSplitTorus_doubleCosetIndex_smul_gMaxII`, and $\mathbb{F}_3$ witnesses.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2209_03389

open scoped BigOperators Matrix ComplexConjugate Pointwise
open CategoryTheory TauCeti
open Matrix (leadingPrincipalMinor lowerTriangularGroup)

private abbrev SqMat (n : ℕ) (F : Type*) := Matrix (Fin n) (Fin n) F
private abbrev GLn (n : ℕ) (F : Type*) [CommRing F] := GL (Fin n) F
private abbrev DiagTorus (n : ℕ) (F : Type*) [CommRing F] := TauCeti.diagonalTorus F n
private abbrev UniGrp (n : ℕ) (F : Type*) [CommRing F] := upperUnitriangularGroup (Fin n) F

/-! ### 1. Support of the Bessel Function (Section 1.1, Theorem 1.1) -/

section BesselSupport
/-- Every Bessel function of a generic simple representation of $\mathrm{GL}_n(F)$ (for $\psi \ne
1$) is supported on the $(U_n, U_n)$-double cosets of block anti-diagonal matrices. -/
theorem support_besselFunction (n : ℕ) {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ)
    (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F)) [Simple π] (hπ : IsGeneric n ψ π) {g : GL (Fin n) F}
    (hg : (besselFunction n ψ hψ π hπ : GL (Fin n) F → ℂ) g ≠ 0) :
    ∃ (blocks : List ℕ) (hb : ∀ b ∈ blocks, 0 < b) (hsum : blocks.sum = n)
      (c : Fin blocks.length → Fˣ), g ∈ DoubleCoset.doubleCoset
        ((finCongr hsum).reindexGL F (blockAntiDiagGL blocks hb c))
        (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F))
        (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) :=
  support_of_mem_unipotentHecke n ψ hψ
    ⟨(besselFunction n ψ hψ π hπ : GL (Fin n) F → ℂ), besselFunction_biEquiv n ψ hψ π hπ⟩ hg

end BesselSupport

/-! ### 2. Torus Determinant-Fiber Parametrizations and Gelfand–Tsetlin Arrow Sums -/

section TorusParametrization
/-- Coordinate tuple $(y_0, -y_1 / y_0, \dots, -a / y_{m-1}) \in (F^\times)^{m+1}$ parameterizing
diagonal torus elements of determinant $(-1)^m a$. -/
def gMaxITorusTuple {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ)
    (j : Fin (m + 1)) : Fˣ :=
  -(Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) j.succ /
    Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) j.castSucc)
theorem gMaxITorusTuple_def {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    gMaxITorusTuple m a y = fun j : Fin (m + 1) ↦
      -(Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) j.succ /
        Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) j.castSucc) := by rfl
@[simp] theorem gMaxITorusTuple_apply {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ)
    (j : Fin (m + 1)) : gMaxITorusTuple m a y j =
      -(Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) j.succ /
        Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) j.castSucc) := by rfl
theorem gMaxITorusTuple_zero {F : Type*} [CommRing F] {m : ℕ} (hm : 1 ≤ m) (a : Fˣ)
    (y : Fin m → Fˣ) : gMaxITorusTuple m a y 0 = y ⟨0, hm⟩ := by
  rw [gMaxITorusTuple_apply, show (0 : Fin (m + 1)).succ = (⟨0, hm⟩ : Fin m).castSucc.succ from
      Fin.ext rfl, show (0 : Fin (m + 1)).castSucc = 0 from Fin.ext rfl, Fin.cons_succ,
    Fin.snoc_castSucc, Fin.cons_zero, div_neg, div_one, neg_neg]
theorem gMaxITorusTuple_succ_lt {F : Type*} [CommRing F] {m : ℕ} (a : Fˣ) (y : Fin m → Fˣ)
    {k : ℕ} (hk : k + 1 < m) :
    gMaxITorusTuple m a y ⟨k + 1, by omega⟩ = -(y ⟨k + 1, hk⟩ / y ⟨k, by omega⟩) := by
  rw [gMaxITorusTuple_apply, show (⟨k + 1, by omega⟩ : Fin (m + 1)).succ =
      (⟨k + 1, hk⟩ : Fin m).castSucc.succ from Fin.ext rfl,
    show (⟨k + 1, by omega⟩ : Fin (m + 1)).castSucc = (⟨k, by omega⟩ : Fin m).castSucc.succ from
      Fin.ext rfl, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
theorem gMaxITorusTuple_last {F : Type*} [CommRing F] {m : ℕ} (hm : 1 ≤ m) (a : Fˣ)
    (y : Fin m → Fˣ) : gMaxITorusTuple m a y (Fin.last m) = -(a / y ⟨m - 1, by omega⟩) := by
  rw [gMaxITorusTuple_apply, show (Fin.last m).castSucc =
      (⟨m - 1, by omega⟩ : Fin m).castSucc.succ from Fin.ext (by dsimp; omega),
    Fin.cons_succ, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc]
theorem gMaxITorusTuple_snoc_castSucc {F : Type*} [CommRing F] (m : ℕ) (a t : Fˣ)
    (y : Fin m → Fˣ) (i : Fin (m + 1)) :
    gMaxITorusTuple (m + 1) a (Fin.snoc (α := fun _ ↦ Fˣ) y t) i.castSucc =
      gMaxITorusTuple m t y i := by
  have hE : ∀ r : Fin (m + 2), Fin.cons (α := fun _ ↦ Fˣ) (-1)
      (Fin.snoc (α := fun _ ↦ Fˣ) (Fin.snoc (α := fun _ ↦ Fˣ) y t) a) r.castSucc =
      Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y t) r :=
    Fin.cases rfl fun s ↦ by rw [show s.succ.castSucc = s.castSucc.succ from Fin.ext rfl,
      Fin.cons_succ, Fin.snoc_castSucc, Fin.cons_succ]
  rw [gMaxITorusTuple_apply, gMaxITorusTuple_apply,
    show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl, hE i.succ, hE i.castSucc]
theorem gMaxITorusTuple_snoc_last {F : Type*} [CommRing F] (m : ℕ) (a t : Fˣ) (y : Fin m → Fˣ) :
    gMaxITorusTuple (m + 1) a (Fin.snoc (α := fun _ ↦ Fˣ) y t) (Fin.last (m + 1)) = -(a / t) := by
  rw [gMaxITorusTuple_last (Nat.succ_pos m) a (Fin.snoc (α := fun _ ↦ Fˣ) y t),
    show (⟨m + 1 - 1, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp), Fin.snoc_last]
private lemma prod_neg_div_succ_units {F : Type*} [CommRing F] : ∀ (n : ℕ) (E : Fin (n + 1) → Fˣ),
      (∏ j : Fin n, -(E j.succ / E j.castSucc)) = (-1 : Fˣ) ^ n * (E (Fin.last n) / E 0)
  | 0, _ => by simp
  | n + 1, E => by
    rw [Fin.prod_univ_castSucc, show (∏ i : Fin n, -(E i.castSucc.succ / E i.castSucc.castSucc)) =
      ∏ j : Fin n, -(E j.succ.castSucc / E j.castSucc.castSucc) from rfl,
      prod_neg_div_succ_units n (fun k : Fin (n + 1) ↦ E k.castSucc)]; apply Units.ext
    simp only [Fin.castSucc_zero, Fin.succ_last, pow_succ, Units.val_mul, Units.val_neg,
      Units.val_pow_eq_pow_val, Units.val_one, div_eq_mul_inv]
    calc ((-1 : F) ^ n * ((E (Fin.last n).castSucc : F) * ((E 0)⁻¹ : Fˣ))) *
            -((E (Fin.last (n + 1)) : F) * ((E (Fin.last n).castSucc)⁻¹ : Fˣ))
        = ((-1 : F) ^ n * -1) * ((E (Fin.last (n + 1)) : F) *
            ((E (Fin.last n).castSucc : F) * ((E (Fin.last n).castSucc)⁻¹ : Fˣ)) *
            ((E 0)⁻¹ : Fˣ)) := by ring
      _ = ((-1 : F) ^ n * -1) * ((E (Fin.last (n + 1)) : F) * ((E 0)⁻¹ : Fˣ)) := by
          rw [Units.mul_inv, mul_one]
/-- The product of the coordinates of `gMaxITorusTuple m a y` equals `(-1)^m * a`. -/
theorem prod_gMaxITorusTuple {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    ∏ j : Fin (m + 1), gMaxITorusTuple m a y j = (-1 : Fˣ) ^ m * a := by
  rw [gMaxITorusTuple_def, prod_neg_div_succ_units, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last,
    Fin.cons_zero]; apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, div_neg,
    div_one]; ring
/-- Diagonal torus element $\mathrm{diag}(y_0, -y_1 / y_0, \dots, -a / y_{m-1}) \in T_{m+1}(F)$
associated to the horizontal Gelfand–Tsetlin parameters $y \in (F^\times)^m$. -/
noncomputable def gMaxITorusParam {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    TauCeti.diagonalTorus F (m + 1) :=
  TauCeti.diagonalTorusEquiv F (m + 1) (gMaxITorusTuple m a y)
theorem gMaxITorusParam_def {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    gMaxITorusParam m a y = TauCeti.diagonalTorusEquiv F (m + 1) (gMaxITorusTuple m a y) := by rfl
@[simp] theorem coe_gMaxITorusParam {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    ((gMaxITorusParam m a y : TauCeti.diagonalTorus F (m + 1)) : GL (Fin (m + 1)) F) =
      TauCeti.diagGL (gMaxITorusTuple m a y) := by simp [gMaxITorusParam_def]
theorem det_gMaxITorusParam {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    (((gMaxITorusParam m a y : TauCeti.diagonalTorus F (m + 1)) : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = (-1 : F) ^ m * (a : F) := by
  rw [coe_gMaxITorusParam, TauCeti.diagGL_coe, Matrix.det_diagonal, ← Units.coe_prod,
    prod_gMaxITorusTuple]; simp
private def gMaxITorusInvTuple {F : Type*} [CommRing F] (m : ℕ) (d : Fin (m + 1) → Fˣ)
    (k : Fin m) : Fˣ := (-1 : Fˣ) ^ k.1 * ∏ i : Fin (k.1 + 1), d ⟨i.1, by omega⟩
private lemma gMaxITorusInvTuple_left_inv {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ)
    (y : Fin m → Fˣ) : gMaxITorusInvTuple m (gMaxITorusTuple m a y) = y := by
  funext k; rw [gMaxITorusInvTuple]; have _ : k.1 < m := k.isLt
  let E : Fin (k.1 + 2) → Fˣ := fun r ↦ Fin.cons (α := fun _ ↦ Fˣ) (-1)
    (Fin.snoc (α := fun _ ↦ Fˣ) y a) ⟨r.1, by have := r.isLt; omega⟩
  have hElast : E (Fin.last (k.1 + 1)) = y k := by
    change Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) k.castSucc.succ = y k
    rw [Fin.cons_succ, Fin.snoc_castSucc]
  rw [show (∏ i : Fin (k.1 + 1), gMaxITorusTuple m a y ⟨i.1, by omega⟩) =
      ∏ i : Fin (k.1 + 1), -(E i.succ / E i.castSucc) from rfl, prod_neg_div_succ_units, hElast,
    show E 0 = -1 from rfl]; apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, div_neg,
    div_one]
  calc (-1 : F) ^ k.1 * ((-1 : F) ^ (k.1 + 1) * -(y k : F))
      = ((-1 : F) * -1) ^ k.1 * (y k : F) := by rw [pow_succ, mul_pow]; ring
    _ = (y k : F) := by simp
private lemma gMaxITorusTuple_right_inv {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ)
    (d : Fin (m + 1) → Fˣ) (hd : ∏ j : Fin (m + 1), d j = (-1 : Fˣ) ^ m * a) :
    gMaxITorusTuple m a (gMaxITorusInvTuple m d) = d := by
  let y := gMaxITorusInvTuple m d; have hE : ∀ r : Fin (m + 2),
      Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) r =
        -((-1 : Fˣ) ^ r.1 * ∏ i : Fin r.1, d ⟨i.1, by have := r.isLt; omega⟩) := fun r ↦ by
    induction r using Fin.cases with
    | zero => change (-1 : Fˣ) = -((-1 : Fˣ) ^ 0 * ∏ i : Fin 0, d ⟨i.1, by omega⟩); simp
    | succ s =>
      rw [Fin.cons_succ]; induction s using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, show (∏ i : Fin (Fin.last m).succ.1, d ⟨i.1, by omega⟩) =
          ∏ j : Fin (m + 1), d j from rfl, hd, Fin.val_succ, Fin.val_last]; apply Units.ext
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        symm; calc -((-1 : F) ^ (m + 1) * ((-1 : F) ^ m * (a : F)))
            = ((-1 : F) * -1) ^ m * (a : F) := by rw [pow_succ, mul_pow]; ring
          _ = (a : F) := by simp
      | cast k =>
        rw [Fin.snoc_castSucc]
        change y k = -((-1 : Fˣ) ^ (k.1 + 1) * ∏ i : Fin (k.1 + 1), d ⟨i.1, by omega⟩)
        rw [pow_succ, mul_neg, mul_one, neg_mul, neg_neg]; rfl
  funext j; rw [gMaxITorusTuple_apply, hE j.succ, hE j.castSucc, neg_div_neg_eq]
  have hsplit : (∏ i : Fin j.succ.1, d ⟨i.1, by have := j.succ.isLt; omega⟩) =
      (∏ i : Fin j.1, d ⟨i.1, by omega⟩) * d j := by
    change (∏ i : Fin (j.1 + 1), d ⟨i.1, by omega⟩) = _; rw [Fin.prod_univ_castSucc]; rfl
  rw [hsplit, show (∏ i : Fin j.castSucc.1, d ⟨i.1, by have := j.castSucc.isLt; omega⟩) =
      ∏ i : Fin j.1, d ⟨i.1, by omega⟩ from rfl, Fin.val_succ, Fin.val_castSucc, pow_succ]
  let P : Fˣ := (-1 : Fˣ) ^ j.1 * ∏ i : Fin j.1, d ⟨i.1, by omega⟩
  calc -(((-1 : Fˣ) ^ j.1 * -1 * ((∏ i : Fin j.1, d ⟨i.1, by omega⟩) * d j)) / P)
      = -((-d j * P) * P⁻¹) := by
          rw [div_eq_mul_inv]; congr 2; simp only [P, mul_neg, mul_one, neg_mul]; congr 1; ac_rfl
    _ = d j := by rw [mul_inv_cancel_right, neg_neg]
/-- Bijection between Gelfand–Tsetlin tuples `Fin m → Fˣ` and diagonal torus elements in
`diagonalTorus F (m + 1)` of determinant `(-1)^m * a`. -/
noncomputable def gMaxITorusParamEquiv {F : Type*} [Field F] (m : ℕ) (a : Fˣ) :
    (Fin m → Fˣ) ≃ {t : TauCeti.diagonalTorus F (m + 1) //
      ((t : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
        (-1 : F) ^ m * (a : F)} where
  toFun y := ⟨gMaxITorusParam m a y, det_gMaxITorusParam m a y⟩
  invFun t := gMaxITorusInvTuple m ((TauCeti.diagonalTorusEquiv F (m + 1)).symm t.1)
  left_inv y := by simp only [gMaxITorusParam_def, MulEquiv.symm_apply_apply]
                   exact gMaxITorusInvTuple_left_inv m a y
  right_inv t := by
    apply Subtype.ext; dsimp only; rw [gMaxITorusParam_def]
    have hdet : ∏ j : Fin (m + 1), (TauCeti.diagonalTorusEquiv F (m + 1)).symm t.1 j =
        (-1 : Fˣ) ^ m * a := by
      apply Units.ext; have ht := t.2; rw [show ((t.1 : GLn (m + 1) F) : SqMat (m + 1) F) =
          (TauCeti.diagGL ((TauCeti.diagonalTorusEquiv F (m + 1)).symm t.1) : Matrix _ _ F) by
        rw [← TauCeti.coe_diagonalTorusEquiv_apply, MulEquiv.apply_symm_apply],
        TauCeti.diagGL_coe, Matrix.det_diagonal] at ht
      simpa [Units.coe_prod] using ht
    rw [gMaxITorusTuple_right_inv m a _ hdet, MulEquiv.apply_symm_apply]
@[simp] theorem coe_gMaxITorusParamEquiv_apply {F : Type*} [Field F] (m : ℕ) (a : Fˣ)
    (y : Fin m → Fˣ) : ((gMaxITorusParamEquiv m a y).1 : TauCeti.diagonalTorus F (m + 1)) =
      gMaxITorusParam m a y := by rfl
/-- Trace of `(gMaxITorusParam m a y)⁻¹` as a Gelfand–Tsetlin arrow sum. -/
theorem trace_inv_gMaxITorusParam {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) (a : Fˣ)
    (y : Fin m → Fˣ) :
    Matrix.trace ((((gMaxITorusParam m a y)⁻¹ : TauCeti.diagonalTorus F (m + 1)) :
        GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      (1 : F) / (y ⟨0, hm⟩ : F) -
        (∑ j : Fin (m - 1), (y ⟨j.1, by omega⟩ : F) / (y ⟨j.1 + 1, by omega⟩ : F)) -
        (y ⟨m - 1, by omega⟩ : F) / (a : F) := by
  rw [gMaxITorusParam_def, ← map_inv, TauCeti.coe_diagonalTorusEquiv_apply, TauCeti.trace_diagGL]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
  rw [show (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) from rfl, gMaxITorusTuple_zero hm a y,
    gMaxITorusTuple_last hm a y]
  have hmid : (∑ j : Fin k, (((gMaxITorusTuple (k + 1) a y j.succ.castSucc : Fˣ) : F))⁻¹) =
      -(∑ j : Fin k, (y ⟨j.1, by omega⟩ : F) / (y ⟨j.1 + 1, by omega⟩ : F)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j.succ.castSucc = (⟨j.1 + 1, by omega⟩ : Fin (k + 2)) from Fin.ext rfl,
      gMaxITorusTuple_succ_lt a y (by omega : j.1 + 1 < k + 1), Units.val_neg,
      Units.val_div_eq_div_val, inv_neg, inv_div]
  change ((y ⟨0, hm⟩ : F))⁻¹ + (∑ j : Fin k, (((gMaxITorusTuple (k + 1) a y
      j.succ.castSucc : Fˣ) : F))⁻¹) + ((-(a / y ⟨k, by omega⟩) : Fˣ) : F)⁻¹ =
    (1 : F) / (y ⟨0, hm⟩ : F) - (∑ j : Fin k, (y ⟨j.1, by omega⟩ : F) /
      (y ⟨j.1 + 1, by omega⟩ : F)) - (y ⟨k, by omega⟩ : F) / (a : F)
  rw [hmid, Units.val_neg, Units.val_div_eq_div_val, inv_neg, inv_div, one_div]; ring
/-- Coordinate tuple $(y_0, -y_1 / y_0, \dots, -a / y_{m-1}) \in (F^\times)^{m+1}$ associated to
the vertical Gelfand–Tsetlin column parameters for `gMaxII m a`. -/
def gMaxIITorusTuple {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    Fin (m + 1) → Fˣ := gMaxITorusTuple m a y
theorem gMaxIITorusTuple_def {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    gMaxIITorusTuple m a y = gMaxITorusTuple m a y := by rfl
@[simp] theorem gMaxIITorusTuple_apply {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ)
    (j : Fin (m + 1)) : gMaxIITorusTuple m a y j =
      -(Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) j.succ /
        Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) j.castSucc) := by rfl
theorem inv_gMaxITorusTuple_inv {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    (gMaxITorusTuple m a⁻¹ y⁻¹)⁻¹ = gMaxIITorusTuple m a y := by
  funext j; have hcons : ∀ r : Fin (m + 2),
      Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y⁻¹ a⁻¹) r =
        (Fin.cons (α := fun _ ↦ Fˣ) (-1) (Fin.snoc (α := fun _ ↦ Fˣ) y a) r)⁻¹ := fun r ↦ by
    induction r using Fin.cases with
    | zero => simp
    | succ s => rw [Fin.cons_succ, Fin.cons_succ]; induction s using Fin.lastCases <;> simp
  rw [Pi.inv_apply, gMaxITorusTuple_apply, gMaxIITorusTuple_apply, hcons j.succ, hcons j.castSucc,
    inv_div_inv, inv_neg, inv_div]
/-- Diagonal torus element $\mathrm{diag}(y_0, -y_1 / y_0, \dots, -a / y_{m-1}) \in T_{m+1}(F)$
associated to the vertical Gelfand–Tsetlin parameters for `gMaxII m a`. -/
noncomputable def gMaxIITorusParam {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    TauCeti.diagonalTorus F (m + 1) :=
  TauCeti.diagonalTorusEquiv F (m + 1) (gMaxIITorusTuple m a y)
theorem gMaxIITorusParam_def {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    gMaxIITorusParam m a y =
      TauCeti.diagonalTorusEquiv F (m + 1) (gMaxIITorusTuple m a y) := by rfl
@[simp] theorem coe_gMaxIITorusParam {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    ((gMaxIITorusParam m a y : TauCeti.diagonalTorus F (m + 1)) : GL (Fin (m + 1)) F) =
      TauCeti.diagGL (gMaxIITorusTuple m a y) := by simp [gMaxIITorusParam_def]
theorem det_gMaxIITorusParam {F : Type*} [CommRing F] (m : ℕ) (a : Fˣ) (y : Fin m → Fˣ) :
    (((gMaxIITorusParam m a y : TauCeti.diagonalTorus F (m + 1)) : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = (-1 : F) ^ m * (a : F) :=
  det_gMaxITorusParam m a y
/-- Bijection between vertical Gelfand–Tsetlin tuples `Fin m → Fˣ` and diagonal torus elements in
`diagonalTorus F (m + 1)` of determinant `(-1)^m * a`. -/
noncomputable def gMaxIITorusParamEquiv {F : Type*} [Field F] (m : ℕ) (a : Fˣ) :
    (Fin m → Fˣ) ≃ {t : TauCeti.diagonalTorus F (m + 1) //
      ((t : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
        (-1 : F) ^ m * (a : F)} := gMaxITorusParamEquiv m a
@[simp] theorem coe_gMaxIITorusParamEquiv_apply {F : Type*} [Field F] (m : ℕ) (a : Fˣ)
    (y : Fin m → Fˣ) : ((gMaxIITorusParamEquiv m a y).1 : TauCeti.diagonalTorus F (m + 1)) =
      gMaxIITorusParam m a y := by rfl
/-- Negated trace $-\mathrm{Tr}(t)$ of `t = gMaxIITorusParam m a y` as a Gelfand–Tsetlin arrow
sum. -/
theorem neg_trace_gMaxIITorusParam {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m) (a : Fˣ)
    (y : Fin m → Fˣ) :
    -Matrix.trace (((gMaxIITorusParam m a y : TauCeti.diagonalTorus F (m + 1)) :
        GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      -(y ⟨0, hm⟩ : F) +
        (∑ j : Fin (m - 1), (y ⟨j.1 + 1, by omega⟩ : F) / (y ⟨j.1, by omega⟩ : F)) +
        (a : F) / (y ⟨m - 1, by omega⟩ : F) := by
  have hp : ((gMaxITorusParam m a⁻¹ y⁻¹)⁻¹ : DiagTorus (m + 1) F) = gMaxIITorusParam m a y := by
    rw [gMaxITorusParam_def, ← map_inv, inv_gMaxITorusTuple_inv, gMaxIITorusParam_def]
  rw [← hp, trace_inv_gMaxITorusParam hm a⁻¹ y⁻¹]
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, div_inv_eq_mul, inv_mul_eq_div]; ring
end TorusParametrization
/-! ### 3. Minors and Gauss–Bruhat LU Factorization of `u * gMaxI m a` (Section 3) -/
section MaximalParabolicMinors
/-- Coercing `w1GL n F` to a matrix recovers `cyclicShiftMatrix n F`. -/
theorem coe_w1GL_eq_cyclicShiftMatrix (n : ℕ) (F : Type*) [Semiring F] :
    (w1GL n F : Matrix (Fin n) (Fin n) F) = cyclicShiftMatrix n F := by
  rcases n with _ | m
  · ext i; exact i.elim0
  · ext i j; rw [coe_w1GL_apply, cyclicShiftMatrix_apply]
    have hrot : (finRotate (m + 1) i).1 = (i.1 + 1) % (m + 1) := by
      rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hi
      · rw [finRotate_last, Fin.val_last, Nat.mod_self]; rfl
      · rw [coe_finRotate_of_ne_last (Fin.ne_of_lt hi),
          Nat.mod_eq_of_lt (Nat.succ_lt_succ (show i.1 < m from hi))]
    exact if_congr (by rw [Fin.ext_iff, hrot, eq_comm]) rfl rfl
theorem coe_mul_gMaxI_apply_zero {F : Type*} [Semiring F] {m : ℕ} (g : GL (Fin (m + 1)) F)
    (a : Fˣ) (r : Fin (m + 1)) :
    (((g * gMaxI m a : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) r 0 =
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) r (Fin.last m) * (a : F) := by
  rw [gMaxI_def, ← mul_assoc, Units.val_mul, coe_w1GL_eq_cyclicShiftMatrix,
    show (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ from rfl,
    mul_cyclicShiftMatrix_apply_zero (Nat.succ_pos m)]
  simp only [Units.val_mul, TauCeti.diagGL_coe, Matrix.mul_diagonal]
  rw [show (⟨m + 1 - 1, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp), Fin.snoc_last]
theorem coe_mul_gMaxI_apply_succ {F : Type*} [Semiring F] {m : ℕ} (g : GL (Fin (m + 1)) F)
    (a : Fˣ) (r : Fin (m + 1)) (c : Fin m) :
    (((g * gMaxI m a : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) r c.succ =
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) r c.castSucc := by
  rw [gMaxI_def, ← mul_assoc, Units.val_mul, coe_w1GL_eq_cyclicShiftMatrix,
    show c.succ = ⟨c.1 + 1, Nat.succ_lt_succ c.isLt⟩ from rfl,
    mul_cyclicShiftMatrix_apply_succ _ r c.1 (Nat.succ_lt_succ c.isLt)]
  simp only [Units.val_mul, TauCeti.diagGL_coe, Matrix.mul_diagonal]
  rw [show (⟨c.1, _⟩ : Fin (m + 1)) = c.castSucc from rfl, Fin.snoc_castSucc, Pi.one_apply,
    Units.val_one, mul_one]
/-- Leading `(i + 1) × (i + 1)` principal minor of `u * gMaxI m a` for `u ∈ U_{m+1}(F)`. -/
theorem leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ {F : Type*} [CommRing F]
    {m : ℕ} (u : upperUnitriangularGroup (Fin (m + 1)) F) (a : Fˣ) (i : Fin (m + 1)) :
    leadingPrincipalMinor (((u : GL (Fin (m + 1)) F) * gMaxI m a : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) (Nat.succ_le_of_lt i.isLt) =
      (-1 : F) ^ i.1 * (a : F) *
        ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i (Fin.last m) := by
  have hu := UpperUnitriangularGroup.isUpperUnitriangular u; let M : SqMat (m + 1) F :=
    ((u : GLn (m + 1) F) * gMaxI m a : GLn (m + 1) F)
  have hM0 : ∀ r, M r 0 = ((u : GLn (m + 1) F) : Matrix _ _ F) r (Fin.last m) * (a : F) :=
    coe_mul_gMaxI_apply_zero _ a
  have hMs : ∀ r (c : Fin m), M r c.succ =
      ((u : GLn (m + 1) F) : Matrix _ _ F) r c.castSucc := coe_mul_gMaxI_apply_succ _ a
  let hle : i.1 + 1 ≤ m + 1 := Nat.succ_le_of_lt i.isLt
  let A : Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) F :=
    M.submatrix (Fin.castLE hle) (Fin.castLE hle)
  rw [Matrix.leadingPrincipalMinor_def, Matrix.leadingPrincipalSubmatrix_def]; change A.det = _
  rw [Matrix.det_succ_row A (Fin.last i.1), Finset.sum_eq_single (0 : Fin (i.1 + 1))]
  · have hA0 : A (Fin.last i.1) 0 =
        ((u : GLn (m + 1) F) : Matrix _ _ F) i (Fin.last m) * (a : F) := by
      change M (Fin.castLE hle (Fin.last i.1)) (Fin.castLE hle 0) = _
      rw [show Fin.castLE hle (Fin.last i.1) = i from Fin.ext rfl,
        show Fin.castLE hle 0 = 0 from rfl, hM0]
    have hsub : A.submatrix (Fin.last i.1).succAbove (0 : Fin (i.1 + 1)).succAbove =
        (((u : GLn (m + 1) F) : Matrix _ _ F)).submatrix
          (Fin.castLE (Nat.le_of_lt i.isLt)) (Fin.castLE (Nat.le_of_lt i.isLt)) := by
      ext r c; simp only [A, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
      rw [show Fin.castLE hle c.succ =
        (⟨c.1, by have := c.isLt; have := i.isLt; omega⟩ : Fin m).succ from Fin.ext rfl, hMs]; rfl
    have hdet1 :
        (A.submatrix (Fin.last i.1).succAbove (0 : Fin (i.1 + 1)).succAbove).det = 1 := by
      rw [hsub, ← Matrix.leadingPrincipalSubmatrix_def, ← Matrix.leadingPrincipalMinor_def,
        hu.isUpperTriangular.leadingPrincipalMinor (Nat.le_of_lt i.isLt)]
      exact Finset.prod_eq_one fun _ _ ↦ hu.apply_diag _
    rw [hA0, hdet1, Fin.val_last, Fin.val_zero, add_zero, mul_one]; ring
  · intro j _ hj0; obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.mpr hj0
    have hAc : A (Fin.last i.1) c.succ = 0 := by
      change M (Fin.castLE hle (Fin.last i.1)) (Fin.castLE hle c.succ) = 0
      rw [show Fin.castLE hle (Fin.last i.1) = i from Fin.ext rfl, show Fin.castLE hle c.succ =
          (⟨c.1, by have := c.isLt; have := i.isLt; omega⟩ : Fin m).succ from Fin.ext rfl, hMs]
      exact hu.isUpperTriangular (Fin.lt_def.mpr c.isLt)
    rw [hAc, mul_zero, zero_mul]
  · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
/-- Full leading-principal-minor formula for `u * gMaxI m a` across all `r ≤ m + 1`. -/
theorem leadingPrincipalMinor_upperUnitriangular_mul_gMaxI {F : Type*} [CommRing F]
    {m : ℕ} (u : upperUnitriangularGroup (Fin (m + 1)) F) (a : Fˣ) {r : ℕ} (hr : r ≤ m + 1) :
    leadingPrincipalMinor (((u : GL (Fin (m + 1)) F) * gMaxI m a : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) hr =
      if hr0 : r = 0 then 1 else (-1 : F) ^ (r - 1) * (a : F) *
        ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
          ⟨r - 1, by omega⟩ (Fin.last m) := by
  rcases r with _ | k
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    exact leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a ⟨k, hr⟩
theorem leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_last {F : Type*} [CommRing F]
    {m : ℕ} (u : upperUnitriangularGroup (Fin (m + 1)) F) (a : Fˣ) :
    leadingPrincipalMinor (((u : GL (Fin (m + 1)) F) * gMaxI m a : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) (le_rfl : m + 1 ≤ m + 1) =
      (-1 : F) ^ m * (a : F) := by
  rw [leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a (Fin.last m), Fin.val_last,
    (UpperUnitriangularGroup.isUpperUnitriangular u).apply_diag (Fin.last m), mul_one]
/-- Shifted `(k + 1) × (k + 1)` principal minor of `u * gMaxI m a` for `u ∈ U_{m+1}(F)`. -/
theorem shiftedPrincipalMinor_upperUnitriangular_mul_gMaxI {F : Type*} [CommRing F]
    {m : ℕ} (u : upperUnitriangularGroup (Fin (m + 1)) F) (a : Fˣ)
    (k : Fin (m + 1)) (hk : k.1 + 1 < m + 1) :
    shiftedPrincipalMinor (((u : GL (Fin (m + 1)) F) * gMaxI m a : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) k hk =
      if hk0 : k.1 = 0 then 1 else (-1 : F) ^ k.1 * (a : F) *
        (((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) k (Fin.last m) *
          ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
            ⟨k.1 - 1, by omega⟩ k -
          ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
            ⟨k.1 - 1, by omega⟩ (Fin.last m)) := by
  have hu := UpperUnitriangularGroup.isUpperUnitriangular u; let M : SqMat (m + 1) F :=
    ((u : GLn (m + 1) F) * gMaxI m a : GLn (m + 1) F)
  let U : SqMat (m + 1) F := (u : GLn (m + 1) F)
  have hM0 : ∀ r, M r 0 = U r (Fin.last m) * (a : F) := coe_mul_gMaxI_apply_zero _ a
  have hMs : ∀ r (c : Fin m), M r c.succ = U r c.castSucc := coe_mul_gMaxI_apply_succ _ a
  split_ifs with hk0
  · rw [shiftedPrincipalMinor_zero M k hk0 hk,
      show (⟨1, by omega⟩ : Fin (m + 1)) = (⟨0, by omega⟩ : Fin m).succ from Fin.ext rfl, hMs]
    exact hu.apply_diag 0
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, k.1 = p + 1 := ⟨k.1 - 1, by omega⟩
    have hkp1 : p + 2 < m + 1 := by omega
    let k' : Fin (m + 1) := ⟨p + 1, by omega⟩; have hkk' : k = k' := Fin.ext hp
    have hk_sub : (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
    let hle : p + 2 ≤ m + 1 := by omega
    let B : Matrix (Fin (p + 2)) (Fin (p + 2)) F :=
      M.submatrix (Fin.castLE hle) (shiftedColEmb k' hkp1)
    have hgoal_eq : shiftedPrincipalMinor M k hk = B.det := by
      rw [shiftedPrincipalMinor_def,
        ← Matrix.det_submatrix_equiv_self (finCongr (by omega : p + 2 = k.1 + 1))]
      congr 1; ext r c; simp only [B, Matrix.submatrix_apply]
      have hcol : shiftedColEmb k hk (finCongr (by omega : p + 2 = k.1 + 1) c) =
          shiftedColEmb k' hkp1 c := by
        by_cases hc : c.1 < p + 1
        · rw [shiftedColEmb_apply_lt k hk _ (by simpa [hp] using hc),
            shiftedColEmb_apply_lt k' hkp1 c hc]; rfl
        · rw [show finCongr (by omega : p + 2 = k.1 + 1) c = Fin.last k.1 from
              Fin.ext (by have := c.isLt; simp [hp]; omega),
            show c = Fin.last (p + 1) from Fin.ext (by have := c.isLt; dsimp; omega),
            shiftedColEmb_apply_last, shiftedColEmb_apply_last]
          exact Fin.ext (by dsimp [k']; omega)
      rw [show Fin.castLE (by omega : k.1 + 1 ≤ m + 1)
        (finCongr (by omega : p + 2 = k.1 + 1) r) = Fin.castLE hle r from Fin.ext rfl, hcol]
    rw [hgoal_eq, Matrix.det_succ_row B (Fin.last (p + 1)),
      Finset.sum_eq_add (0 : Fin (p + 2)) (Fin.last (p + 1)) (by simp [Fin.ext_iff])]
    · have hB0 : B (Fin.last (p + 1)) 0 = U k (Fin.last m) * (a : F) := by
        change M (Fin.castLE hle (Fin.last (p + 1))) (shiftedColEmb k' hkp1 0) = _
        rw [show Fin.castLE hle (Fin.last (p + 1)) = k from Fin.ext hp.symm,
          shiftedColEmb_apply_lt k' hkp1 0 (Nat.succ_pos p), show (⟨(0 : Fin (p + 2)).1,
          _⟩ : Fin (m + 1)) = 0 from rfl, hM0]
      have hBlast : B (Fin.last (p + 1)) (Fin.last (p + 1)) = 1 := by
        change M (Fin.castLE hle (Fin.last (p + 1)))
          (shiftedColEmb k' hkp1 (Fin.last (p + 1))) = 1
        rw [show Fin.castLE hle (Fin.last (p + 1)) = k' from Fin.ext rfl,
          shiftedColEmb_apply_last k' hkp1, show (⟨k'.1 + 1, hkp1⟩ : Fin (m + 1)) =
            (⟨p + 1, by omega⟩ : Fin m).succ from Fin.ext rfl, hMs]
        exact hu.apply_diag k'
      let A0 : Matrix (Fin (p + 1)) (Fin (p + 1)) F :=
        B.submatrix (Fin.last (p + 1)).succAbove (0 : Fin (p + 2)).succAbove
      have hA0_apply : ∀ r c : Fin (p + 1),
          A0 r c = M (Fin.castLE hle r.castSucc) (shiftedColEmb k' hkp1 c.succ) := fun r c ↦ by
        simp only [A0, B, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
      have hA0_tri : A0.IsUpperTriangular := fun r c hcr ↦ by
        have hcr' : c.1 < r.1 := Fin.lt_def.mp hcr; rw [hA0_apply,
          shiftedColEmb_apply_lt k' hkp1 c.succ (by have := r.isLt; dsimp [k']; omega),
          show (⟨c.succ.1, _⟩ : Fin (m + 1)) = (⟨c.1, by omega⟩ : Fin m).succ from Fin.ext rfl,
          hMs]; exact hu.isUpperTriangular (Fin.lt_def.mpr hcr')
      have hA0_det : A0.det = U ⟨p, by omega⟩ k := by
        rw [Matrix.det_of_isUpperTriangular hA0_tri, Fin.prod_univ_castSucc,
          Finset.prod_eq_one fun j _ ↦ by
            rw [hA0_apply, shiftedColEmb_apply_lt k' hkp1 j.castSucc.succ
                (by have := j.isLt; dsimp [k']; omega),
              show (⟨j.castSucc.succ.1, _⟩ : Fin (m + 1)) =
                (⟨j.1, by have := j.isLt; omega⟩ : Fin m).succ from Fin.ext rfl, hMs]
            exact hu.apply_diag ⟨j.1, by have := j.isLt; omega⟩,
          one_mul, hA0_apply, Fin.succ_last, shiftedColEmb_apply_last k' hkp1,
          show (⟨k'.1 + 1, hkp1⟩ : Fin (m + 1)) =
            (⟨p + 1, by omega⟩ : Fin m).succ from Fin.ext rfl, hMs]
        exact congrArg (U ⟨p, by omega⟩) hkk'.symm
      have hAlast_det :
          (B.submatrix (Fin.last (p + 1)).succAbove (Fin.last (p + 1)).succAbove).det =
            (-1 : F) ^ p * (a : F) * U ⟨p, by omega⟩ (Fin.last m) := by
        rw [show B.submatrix (Fin.last (p + 1)).succAbove (Fin.last (p + 1)).succAbove =
            M.submatrix (Fin.castLE (by omega : p + 1 ≤ m + 1))
              (Fin.castLE (by omega : p + 1 ≤ m + 1)) by
          ext r c; simp only [B, Matrix.submatrix_apply, Fin.succAbove_last]
          rw [shiftedColEmb_apply_lt k' hkp1 c.castSucc c.isLt]; rfl,
          ← Matrix.leadingPrincipalSubmatrix_def, ← Matrix.leadingPrincipalMinor_def]
        exact leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a ⟨p, by omega⟩
      have hsign : (-1 : F) ^ ((p + 1) + (p + 1)) = 1 := by
        rw [show (p + 1) + (p + 1) = 2 * (p + 1) by omega, pow_mul, neg_one_sq, one_pow]
      change (-1 : F) ^ ((Fin.last (p + 1)).1 + (0 : Fin (p + 2)).1) *
          B (Fin.last (p + 1)) 0 * A0.det +
        (-1 : F) ^ ((Fin.last (p + 1)).1 + (Fin.last (p + 1)).1) *
          B (Fin.last (p + 1)) (Fin.last (p + 1)) *
          (B.submatrix (Fin.last (p + 1)).succAbove (Fin.last (p + 1)).succAbove).det = _
      simp only [Fin.val_last, Fin.val_zero, add_zero]
      rw [hB0, hA0_det, hsign, hBlast, hAlast_det, hk_sub, hp, pow_succ]; ring
    · intro j _ ⟨hj0, hjlast⟩; obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.mpr hj0
      have hclt : c.1 < p := by
        have := c.isLt; have : c.1 + 1 ≠ p + 1 := fun h ↦ hjlast (Fin.ext h); omega
      have hBj : B (Fin.last (p + 1)) c.succ = 0 := by
        change M (Fin.castLE hle (Fin.last (p + 1))) (shiftedColEmb k' hkp1 c.succ) = 0
        rw [show Fin.castLE hle (Fin.last (p + 1)) = k' from Fin.ext rfl,
          shiftedColEmb_apply_lt k' hkp1 c.succ (by dsimp [k']; omega),
          show (⟨c.succ.1, _⟩ : Fin (m + 1)) =
            (⟨c.1, by omega⟩ : Fin m).succ from Fin.ext rfl, hMs]
        exact hu.isUpperTriangular (Fin.lt_def.mpr (by dsimp [k']; omega))
      rw [hBj, mul_zero, zero_mul]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
    · exact fun hl ↦ absurd (Finset.mem_univ _) hl
private lemma leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_ne_zero_iff
    {F : Type*} [Field F] {m : ℕ} (u : UniGrp (m + 1) F) (a : Fˣ) :
    (∀ (r : ℕ) (hr : r ≤ m + 1),
      leadingPrincipalMinor (((u : GLn (m + 1) F) * gMaxI m a : GLn (m + 1) F) :
        SqMat (m + 1) F) hr ≠ 0) ↔
      ∀ k : Fin m, ((u : GLn (m + 1) F) : SqMat (m + 1) F) k.castSucc (Fin.last m) ≠ 0 := by
  have hsign_a : ∀ p : ℕ, (-1 : F) ^ p * (a : F) ≠ 0 := fun p ↦
    mul_ne_zero (pow_ne_zero p (neg_ne_zero.mpr one_ne_zero)) a.ne_zero
  refine ⟨fun hminors k ↦ ?_, fun hcol r hr ↦ ?_⟩
  · have hk := hminors (k.1 + 1) (by omega)
    rw [leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a k.castSucc] at hk
    exact right_ne_zero_of_mul hk
  · rcases r with _ | k
    · simp [Matrix.leadingPrincipalMinor_zero]
    · by_cases hkm : k = m
      · subst k; rw [leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_last]; exact hsign_a m
      · have hk_lt : k < m := by omega
        rw [leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a
          (⟨k, hk_lt⟩ : Fin m).castSucc]
        exact mul_ne_zero (hsign_a k) (hcol ⟨k, hk_lt⟩)
/-- Gauss–Bruhat cell membership criterion for `u * gMaxI m a`. -/
theorem mem_borel_mul_unipotent_upperUnitriangular_mul_gMaxI_iff {F : Type*} [Field F]
    {m : ℕ} (u : upperUnitriangularGroup (Fin (m + 1)) F) (a : Fˣ) :
    (u : GL (Fin (m + 1)) F) * gMaxI m a ∈
        (lowerTriangularGroup (Fin (m + 1)) F : Set (GL (Fin (m + 1)) F)) *
          (upperUnitriangularGroup (Fin (m + 1)) F : Set (GL (Fin (m + 1)) F)) ↔
      ∀ k : Fin m, ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
        k.castSucc (Fin.last m) ≠ 0 := by
  rw [← leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_ne_zero_iff u a,
    ← exists_lu_iff_leadingPrincipalMinor_ne_zero]; refine ⟨?_, ?_⟩
  · rintro ⟨b, hb, u', hu', heq⟩
    have hbtri : (b : SqMat (m + 1) F).IsLowerTriangular :=
      Matrix.LowerTriangularGroup.mem_iff.mp hb
    have hdet : (b : SqMat (m + 1) F).det ≠ 0 := b.det.ne_zero
    rw [Matrix.det_of_isLowerTriangular _ hbtri] at hdet
    exact ⟨b, u', hbtri, fun i ↦ Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i),
      UpperUnitriangularGroup.mem_iff.mp hu',
      by simpa only [Units.val_mul] using congrArg Units.val heq.symm⟩
  · rintro ⟨L, U, hL, hLd, hU, hM⟩; have hLunit : IsUnit L := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L hL]
      exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hLd i)
    exact ⟨hLunit.unit,
      Matrix.LowerTriangularGroup.mem_iff.mpr (by simpa [IsUnit.unit_spec] using hL),
      hU.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU,
      Units.ext (by simpa [IsUnit.unit_spec] using hM.symm)⟩
/-- Explicit evaluation of $\psi_{m+1}(u \cdot g_{m,1}(1, a)) \cdot \overline{\psi_{U_{m+1}}(u)}$
when $m \ge 1$ and the last-column entries of $u$ are nonzero, exhibiting the cancellation of all
non-last-column superdiagonal entries. -/
theorem whittakerVector_upperUnitriangular_mul_gMaxI_mul_star_unipotentChar_of_ne_zero
    {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 1 ≤ m) (ψ : AddChar F ℂ)
    (χ : Fin (m + 1) → Fˣ →* ℂˣ) (u : upperUnitriangularGroup (Fin (m + 1)) F) (a : Fˣ)
    (hu : ∀ k : Fin m, ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
      k.castSucc (Fin.last m) ≠ 0) :
    let y : Fin m → Fˣ := fun k ↦
      a * Units.mk0 (((u : GL (Fin (m + 1)) F) : Matrix _ _ F) k.castSucc (Fin.last m)) (hu k)
    (whittakerVector (m + 1) ψ χ : GL (Fin (m + 1)) F → ℂ)
        ((u : GL (Fin (m + 1)) F) * gMaxI m a) * star (unipotentChar (m + 1) ψ u) =
      (∏ j : Fin (m + 1), ((χ j (gMaxITorusTuple m a y j) : ℂˣ) : ℂ)) *
        ψ (Matrix.trace ((((gMaxITorusParam m a y)⁻¹ : TauCeti.diagonalTorus F (m + 1)) :
            GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) := by
  rw [star_unipotentChar]; obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩; dsimp only
  let U : SqMat (r + 2) F := (u : GLn (r + 2) F)
  let y : Fin (r + 1) → Fˣ := fun k ↦ a * Units.mk0 (U k.castSucc (Fin.last (r + 1))) (hu k)
  have hminors := (leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_ne_zero_iff u a).mpr hu
  obtain ⟨L, U', hL, hLd, hU', hM⟩ := exists_lu_of_leadingPrincipalMinor_ne_zero _ hminors
  have hLunit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L hL]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hLd i)
  let b : lowerTriangularGroup (Fin (r + 2)) F :=
    ⟨hLunit.unit, Matrix.LowerTriangularGroup.mem_iff.mpr (by simpa [IsUnit.unit_spec] using hL)⟩
  let u' : UniGrp (r + 2) F :=
    ⟨hU'.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU'⟩
  have hfac : (u : GLn (r + 2) F) * gMaxI (r + 1) a =
      (b : GLn (r + 2) F) * (u' : GLn (r + 2) F) :=
    Units.ext (by simpa [b, u', IsUnit.unit_spec] using hM)
  rw [hfac, (whittakerVector (r + 2) ψ χ).2 b (u' : GLn (r + 2) F),
    whittakerVector_apply_upperUnitriangular, mul_assoc]; have ha_ne : (a : F) ≠ 0 := a.ne_zero
  have hdiag : lowerTriangularDiag b = gMaxITorusTuple (r + 1) a y := by
    funext j; apply Units.ext; rw [lowerTriangularDiag_apply_val,
      show ((b : GLn (r + 2) F) : SqMat (r + 2) F) j j = L j j by simp [b, IsUnit.unit_spec],
      lu_diag_eq_div hL hLd hU' hM j]
    induction j using Fin.cases with
    | zero =>
      have h0 := leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a (0 : Fin (r + 2))
      have hz : (((u : GLn (r + 2) F) * gMaxI (r + 1) a : GLn (r + 2) F) :
          SqMat (r + 2) F).leadingPrincipalMinor (0 : Fin (r + 2)).isLt.le = 1 :=
        Matrix.leadingPrincipalMinor_zero _ _
      change leadingPrincipalMinor _ _ / leadingPrincipalMinor _ _ = _
      rw [h0, hz, div_one, gMaxITorusTuple_zero hm a y]; simp [y, U]
    | succ i =>
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last,
          leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a (Fin.last (r + 1)),
          leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a (Fin.last r).castSucc,
          gMaxITorusTuple_last hm a y,
          (UpperUnitriangularGroup.isUpperUnitriangular u).apply_diag (Fin.last (r + 1)), mul_one,
          show (⟨r + 1 - 1, by omega⟩ : Fin (r + 1)) = Fin.last r from Fin.ext rfl]
        have hu_ne := hu (Fin.last r)
        simp only [y, U, Fin.val_castSucc, Units.val_neg, Units.val_div_eq_div_val, Units.val_mul,
          Units.val_mk0]
        rw [show (-1 : F) ^ (Fin.last (r + 1) : Fin (r + 2)).1 =
            -((-1 : F) ^ (Fin.last r : Fin (r + 1)).1) by
          rw [Fin.val_last, Fin.val_last, pow_succ]; ring]; field_simp [hu_ne, ha_ne]
      | cast k =>
        have hk1 := leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a k.castSucc.succ
        have hk0 := leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a k.castSucc.castSucc
        change leadingPrincipalMinor _ _ / leadingPrincipalMinor _ _ = _
        rw [hk1, hk0, show k.castSucc.succ = (⟨k.1 + 1, by omega⟩ : Fin (r + 2)) from Fin.ext rfl,
          gMaxITorusTuple_succ_lt a y (by omega : k.1 + 1 < r + 1),
          show (⟨k.1 + 1, by omega⟩ : Fin (r + 2)) = k.succ.castSucc from Fin.ext rfl,
          show (⟨k.1 + 1, by omega⟩ : Fin (r + 1)) = k.succ from Fin.ext rfl,
          show (⟨k.1, by omega⟩ : Fin (r + 1)) = k.castSucc from Fin.ext rfl]
        have hu_ne := hu k.castSucc
        simp only [y, U, Fin.val_castSucc, Fin.val_succ, pow_succ, Units.val_neg,
          Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0]; field_simp [hu_ne, ha_ne]
  have hunip : unipotentChar (r + 2) ψ u' * (unipotentChar (r + 2) ψ u)⁻¹ =
      ψ (Matrix.trace ((((gMaxITorusParam (r + 1) a y)⁻¹ : DiagTorus (r + 2) F) :
        GLn (r + 2) F) : SqMat (r + 2) F)) := by
    rw [← unipotentChar_inv, ← map_mul, trace_inv_gMaxITorusParam hm a y]
    change ψ (unipotentSuperdiagSum (r + 2) (u' * u⁻¹)) = _
    rw [unipotentSuperdiagSum_mul, unipotentSuperdiagSum_inv, ← sub_eq_add_neg]; congr 1
    rw [unipotentSuperdiagSum_def, unipotentSuperdiagSum_def]
    have hsum_u' : (∑ i : Fin (r + 2 - 1), ((u' : GLn (r + 2) F) : SqMat (r + 2) F)
            ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) =
        U' 0 1 + ∑ j : Fin r, U' ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ := by
      rw [show (∑ i : Fin (r + 2 - 1), ((u' : GLn (r + 2) F) : SqMat (r + 2) F)
              ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) =
          ∑ i : Fin (r + 1), U' ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ from
        Finset.sum_congr rfl fun i _ ↦ by rw [hU'.coe_toGL], Fin.sum_univ_succ]; rfl
    have hsum_u : (∑ i : Fin (r + 2 - 1), U ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) =
        (∑ j : Fin r, U ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩) +
          U (Fin.last r : Fin (r + 1)).castSucc (Fin.last (r + 1)) :=
      Fin.sum_univ_castSucc fun i : Fin (r + 1) ↦ U ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
    have hu'0 : U' 0 1 = (1 : F) / (y ⟨0, hm⟩ : F) := by
      have hdiv := lu_superdiag_eq_div hL hLd hU' hM 0 (Nat.succ_lt_succ (Nat.succ_pos r))
      rw [shiftedPrincipalMinor_upperUnitriangular_mul_gMaxI,
        leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a 0] at hdiv
      simp only [Fin.val_zero, ↓reduceDIte, pow_zero, one_mul] at hdiv
      rw [show (⟨0 + 1, Nat.succ_lt_succ (Nat.succ_pos r)⟩ : Fin (r + 2)) = 1 from Fin.ext rfl]
        at hdiv
      rw [hdiv, show (0 : Fin (r + 2)) = (⟨0, hm⟩ : Fin (r + 1)).castSucc from Fin.ext rfl]
      simp [y, U, mul_comm (a : F)]
    have hu'_succ : ∀ j : Fin r, U' ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ =
        U ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ -
          (y ⟨j.1, by omega⟩ : F) / (y ⟨j.1 + 1, by omega⟩ : F) := fun j ↦ by
      let kj : Fin (r + 2) := ⟨j.1 + 1, by omega⟩
      have hkj : kj.1 + 1 < r + 2 := by dsimp [kj]; omega
      have hdiv := lu_superdiag_eq_div hL hLd hU' hM kj hkj
      rw [shiftedPrincipalMinor_upperUnitriangular_mul_gMaxI,
        leadingPrincipalMinor_upperUnitriangular_mul_gMaxI_succ u a kj] at hdiv
      simp only [show kj.1 ≠ 0 by dsimp [kj]; omega, ↓reduceDIte] at hdiv
      have hu_j1 := hu ⟨j.1 + 1, by omega⟩
      have hsign_ne : (-1 : F) ^ kj.1 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      change U' kj ⟨kj.1 + 1, hkj⟩ = _; rw [hdiv]
      change (-1 : F) ^ kj.1 * (a : F) *
          (U (⟨j.1 + 1, by omega⟩ : Fin (r + 1)).castSucc (Fin.last (r + 1)) *
            U ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ -
            U (⟨j.1, by omega⟩ : Fin (r + 1)).castSucc (Fin.last (r + 1))) /
          ((-1 : F) ^ kj.1 * (a : F) *
            U (⟨j.1 + 1, by omega⟩ : Fin (r + 1)).castSucc (Fin.last (r + 1))) = _
      dsimp only [y, U]; simp only [Units.val_mul, Units.val_mk0]
      field_simp [hu_j1, hsign_ne, ha_ne]
    have hulast : U (Fin.last r : Fin (r + 1)).castSucc (Fin.last (r + 1)) =
        (y ⟨r, by omega⟩ : F) / (a : F) := by
      rw [show (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r from Fin.ext rfl]
      simp only [y, Units.val_mul, Units.val_mk0]; field_simp [ha_ne]
    rw [hsum_u', hsum_u, hu'0, hulast]; simp_rw [hu'_succ, Finset.sum_sub_distrib]
    change (1 : F) / (y ⟨0, hm⟩ : F) + ((∑ j : Fin r, U ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩) -
          ∑ j : Fin r, (y ⟨j.1, by omega⟩ : F) / (y ⟨j.1 + 1, by omega⟩ : F)) -
        ((∑ j : Fin r, U ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩) + (y ⟨r, by omega⟩ : F) / (a : F)) =
      (1 : F) / (y ⟨0, hm⟩ : F) - (∑ j : Fin r, (y ⟨j.1, by omega⟩ : F) /
        (y ⟨j.1 + 1, by omega⟩ : F)) - (y ⟨r, by omega⟩ : F) / (a : F)
    ring
  rw [borelChar_apply, hdiag, hunip]
end MaximalParabolicMinors
/-! ### 4. Closed-Form and Recursive Whittaker Formulas (Section 2.2 & Section 3) -/
section WhittakerMaximalParabolics
private def splitUpperMatrix {F : Type*} [CommRing F] {m : ℕ}
    (v : UniGrp m F) (z : Fin m → F) : SqMat (m + 1) F :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
    (fun r ↦ Fin.lastCases (z r) (fun c ↦ ((v : GLn m F) : SqMat m F) r c) j) i
private lemma isUpperUnitriangular_splitUpperMatrix {F : Type*} [CommRing F] {m : ℕ}
    (v : UniGrp m F) (z : Fin m → F) : (splitUpperMatrix v z).IsUpperUnitriangular := by
  have hv := UpperUnitriangularGroup.isUpperUnitriangular v
  refine (Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hji : j < i := hij
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
              | last => exact absurd hji (lt_irrefl _)
              | cast _ => simp [splitUpperMatrix]
    | cast r => induction j using Fin.lastCases with
                | last => exact absurd hji (not_lt.mpr (Fin.le_last _))
                | cast c => simp only [splitUpperMatrix, Matrix.of_apply, Fin.lastCases_castSucc]
                            exact hv.isUpperTriangular (Fin.castSucc_lt_castSucc_iff.mp hji)
  · induction i using Fin.lastCases with
    | last => simp [splitUpperMatrix]
    | cast r => simp only [splitUpperMatrix, Matrix.of_apply, Fin.lastCases_castSucc]
                exact hv.apply_diag r
private noncomputable def upperUnitriangularSplitEquiv (m : ℕ) (F : Type*) [CommRing F] :
    UniGrp (m + 1) F ≃ UniGrp m F × (Fin m → F) where
  toFun u :=
    let hu := UpperUnitriangularGroup.isUpperUnitriangular u
    let M₀ := (((u : GLn (m + 1) F) : SqMat (m + 1) F)).submatrix Fin.castSucc Fin.castSucc
    have hM₀ : M₀.IsUpperUnitriangular := (Matrix.isUpperUnitriangular_def M₀).mpr
      ⟨fun i j hij ↦ by dsimp only [M₀, Matrix.submatrix_apply]
                        exact hu.isUpperTriangular (Fin.castSucc_lt_castSucc_iff.mpr hij),
        fun i ↦ by dsimp only [M₀, Matrix.submatrix_apply]; exact hu.apply_diag i.castSucc⟩
    (⟨hM₀.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM₀⟩,
      fun k ↦ ((u : GLn (m + 1) F) : SqMat (m + 1) F) k.castSucc (Fin.last m))
  invFun p := let hM := isUpperUnitriangular_splitUpperMatrix p.1 p.2
    ⟨hM.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM⟩
  left_inv u := by
    have hu := UpperUnitriangularGroup.isUpperUnitriangular u
    apply Subtype.ext; apply Units.ext; ext i j
    rw [(isUpperUnitriangular_splitUpperMatrix _ _).coe_toGL]
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
              | last => simp only [splitUpperMatrix, Matrix.of_apply, Fin.lastCases_last]
                        exact (hu.apply_diag _).symm
              | cast c => simp only [splitUpperMatrix, Matrix.of_apply, Fin.lastCases_last,
                            Fin.lastCases_castSucc]
                          exact (hu.isUpperTriangular (Fin.castSucc_lt_last c)).symm
    | cast r => induction j using Fin.lastCases with
                | last => simp [splitUpperMatrix]
                | cast c =>
                  simp only [splitUpperMatrix, Matrix.of_apply, Fin.lastCases_castSucc]
                  exact congrFun (congrFun (Matrix.IsUpperUnitriangular.coe_toGL _) r) c
  right_inv p := by
    rcases p with ⟨v, z⟩
    refine Prod.ext (Subtype.ext (Units.ext (Matrix.ext fun r c ↦ ?_))) (funext fun k ↦ ?_)
    · exact (congrFun (congrFun (Matrix.IsUpperUnitriangular.coe_toGL _) r) c).trans
        (by simp [splitUpperMatrix])
    · change (((isUpperUnitriangular_splitUpperMatrix v z).toGL :
        SqMat (m + 1) F) k.castSucc (Fin.last m)) = z k
      rw [(isUpperUnitriangular_splitUpperMatrix v z).coe_toGL]; simp [splitUpperMatrix]
private lemma star_coe_units_hom {G : Type*} [Group G] [Finite G] (θ : G →* ℂˣ) (x : G) :
    star ((θ x : ℂˣ) : ℂ) = ((θ x⁻¹ : ℂˣ) : ℂ) := by
  let _ : Fintype G := Fintype.ofFinite G; have hnorm : ‖((θ x : ℂˣ) : ℂ)‖ = 1 := by
    have h1 : θ x ^ Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
    have hpow : ((θ x : ℂˣ) : ℂ) ^ Fintype.card G = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
      (by rw [← norm_pow, hpow, norm_one])
  rw [map_inv, Units.val_inv_eq_inv_val]; refine eq_inv_of_mul_eq_one_right ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
    Complex.ofReal_one]
/-- Closed-form sum for the Whittaker function of $\mathrm{GL}_{m+1}(F)$ ($m \ge 1$) at the
maximal parabolic representative $g_{m,1}(1, a)$. -/
theorem whittakerFunction_gMaxI_eq_sum {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 1 ≤ m)
    (ψ : AddChar F ℂ) (χ : Fin (m + 1) → Fˣ →* ℂˣ) (a : Fˣ) :
    let _ : Fintype (Fin m → Fˣ) := Fintype.ofFinite _
    (whittakerFunction (m + 1) ψ χ : GL (Fin (m + 1)) F → ℂ) (gMaxI m a) =
      ((Nat.card (upperUnitriangularGroup (Fin m) F) : ℂ) /
          ((lowerTriangularGroup (Fin (m + 1)) F).index : ℂ)) *
        ∑ y : Fin m → Fˣ, (∏ j : Fin (m + 1), ((χ j (gMaxITorusTuple m a y j) : ℂˣ) : ℂ)) *
          ψ (Matrix.trace ((((gMaxITorusParam m a y)⁻¹ : TauCeti.diagonalTorus F (m + 1)) :
            GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) := by
  classical
  dsimp only; let _ : Fintype (Fin m → Fˣ) := Fintype.ofFinite _
  let _ : Fintype F := Fintype.ofFinite F; let _ : Fintype (UniGrp m F) := Fintype.ofFinite _
  let _ : Fintype (UniGrp (m + 1) F) := Fintype.ofFinite _
  let eqv := (upperUnitriangularSplitEquiv m F).symm
  rw [whittakerFunction_apply, ← Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  let S : (Fin m → Fˣ) → ℂ := fun y ↦ (∏ j : Fin (m + 1), ((χ j (gMaxITorusTuple m a y j) : ℂˣ) :
    ℂ)) * ψ (Matrix.trace ((((gMaxITorusParam m a y)⁻¹ : DiagTorus (m + 1) F) :
      GLn (m + 1) F) : SqMat (m + 1) F))
  have hinner : ∀ v : UniGrp m F, (∑ z : Fin m → F, (whittakerVector (m + 1) ψ χ : GLn (m + 1) F →
      ℂ) ((eqv (v, z) : GLn (m + 1) F) * gMaxI m a) *
      star (unipotentChar (m + 1) ψ (eqv (v, z)))) = ∑ y : Fin m → Fˣ, S y := fun v ↦ by
    let term : (Fin m → F) → ℂ := fun z ↦ (whittakerVector (m + 1) ψ χ : GLn (m + 1) F → ℂ)
      ((eqv (v, z) : GLn (m + 1) F) * gMaxI m a) * star (unipotentChar (m + 1) ψ (eqv (v, z)))
    have hcol : ∀ (z : Fin m → F) (k : Fin m),
        (((eqv (v, z) : UniGrp (m + 1) F) : GLn (m + 1) F) : SqMat (m + 1) F)
          k.castSucc (Fin.last m) = z k := fun z k ↦ by
      change (((isUpperUnitriangular_splitUpperMatrix v z).toGL : SqMat (m + 1) F)
        k.castSucc (Fin.last m)) = z k
      rw [(isUpperUnitriangular_splitUpperMatrix v z).coe_toGL]; simp [splitUpperMatrix]
    have hfilt : (∑ z : Fin m → F, term z) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin m → F ↦ ∀ k : Fin m, z k ≠ 0), term z := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
      have hnot : ¬ ∀ k : Fin m, z k ≠ 0 := fun hall ↦
        hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      have hnotmem : ((eqv (v, z) : GLn (m + 1) F) * gMaxI m a) ∉
          (lowerTriangularGroup (Fin (m + 1)) F : Set (GLn (m + 1) F)) *
            (UniGrp (m + 1) F : Set (GLn (m + 1) F)) := by
        rw [mem_borel_mul_unipotent_upperUnitriangular_mul_gMaxI_iff]
        exact fun hc ↦ hnot fun k ↦ hcol z k ▸ hc k
      dsimp only [term]
      rw [whittakerVector_apply_of_notMem_borel_mul_unipotent (m + 1) ψ χ hnotmem, zero_mul]
    rw [hfilt]; symm
    refine Finset.sum_bij (fun (y : Fin m → Fˣ) _ ↦ fun k ↦ ((a⁻¹ * y k : Fˣ) : F))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ Units.ne_zero _⟩)
      (fun y₁ _ y₂ _ h ↦ funext fun k ↦ mul_left_cancel (Units.ext (congrFun h k)))
      (fun z hz ↦ ⟨fun k ↦ a * Units.mk0 (z k) ((Finset.mem_filter.mp hz).2 k),
        Finset.mem_univ _, funext fun k ↦ by simp [inv_mul_cancel_left]⟩) (fun y _ ↦ ?_)
    dsimp only [term, S]; have hu_ne : ∀ k : Fin m, (((eqv (v, fun k ↦ ((a⁻¹ * y k : Fˣ) : F)) :
        UniGrp (m + 1) F) : GLn (m + 1) F) : SqMat (m + 1) F) k.castSucc (Fin.last m) ≠ 0 :=
      fun k ↦ by rw [hcol]; exact Units.ne_zero _
    rw [whittakerVector_upperUnitriangular_mul_gMaxI_mul_star_unipotentChar_of_ne_zero
      hm ψ χ _ a hu_ne]
    have hy_eq : (fun k : Fin m ↦ a * Units.mk0 ((((eqv (v, fun k ↦ ((a⁻¹ * y k : Fˣ) : F)) :
        UniGrp (m + 1) F) : GLn (m + 1) F) : SqMat (m + 1) F) k.castSucc (Fin.last m))
        (hu_ne k)) = y := funext fun k ↦ Units.ext (by simp [hcol])
    rw [hy_eq]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  ring
/-- Base-case Whittaker evaluation on $\mathrm{GL}_2(F)$ at the anti-diagonal matrix
$\begin{pmatrix} 0 & a_0 \\ a_1 & 0 \end{pmatrix}$. -/
theorem whittakerFunction_gAntiDiag_finTwo {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) (χ : Fin 2 → Fˣ →* ℂˣ) (a : Fin 2 → Fˣ) :
    let _ : Fintype Fˣ := Fintype.ofFinite _
    (whittakerFunction 2 ψ χ : GL (Fin 2) F → ℂ) (gAntiDiag a) = ((Nat.card F : ℂ) + 1)⁻¹ *
        ∑ y : Fˣ, ((χ 0 y : ℂˣ) : ℂ) * ((χ 1 (-(a 0 * a 1 / y)) : ℂˣ) : ℂ) *
          ψ ((a 0 : F) / (y : F) - (y : F) / (a 1 : F)) := by
  dsimp only; let _ : Fintype Fˣ := Fintype.ofFinite _; let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (Fin 1 → Fˣ) := Fintype.ofFinite _
  let _ : Fintype (UniGrp 2 F) := Fintype.ofFinite _
  let z : GLn 2 F := TauCeti.diagGL (fun _ : Fin 2 ↦ a 0)
  have hz_mem : z ∈ lowerTriangularGroup (Fin 2) F := Matrix.LowerTriangularGroup.mem_iff.mpr
    (by rw [TauCeti.diagGL_coe]; exact Matrix.blockTriangular_diagonal _)
  have hz_comm : ∀ h : GLn 2 F, h * z = z * h := fun h ↦ by
    apply Units.ext; ext i j; simp [z, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hg_eq : gAntiDiag a = z * gMaxI 1 (a 1 / a 0) := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j
    · simp [z, Matrix.diagonal_mul, coe_gAntiDiag_apply, coe_gMaxI_apply]
    · simp [z, Matrix.diagonal_mul, coe_gAntiDiag_apply, coe_gMaxI_apply]
    · simp only [Units.val_mul, z, TauCeti.diagGL_coe, Matrix.diagonal_mul, coe_gAntiDiag_apply,
        coe_gMaxI_apply]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h),
        show (⟨1, _⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last, Units.val_div_eq_div_val]
      exact (mul_div_cancel₀ (a 1 : F) (a 0).ne_zero).symm
    · simp [z, Matrix.diagonal_mul, coe_gAntiDiag_apply, coe_gMaxI_apply]
  have hborel_z : borelChar 2 χ ⟨z, hz_mem⟩ =
      ((χ 0 (a 0) : ℂˣ) : ℂ) * ((χ 1 (a 0) : ℂˣ) : ℂ) := by
    rw [borelChar_apply, Fin.prod_univ_two]
    have hd : ∀ i : Fin 2, lowerTriangularDiag ⟨z, hz_mem⟩ i = a 0 := fun i ↦
      Units.ext (by simp [lowerTriangularDiag_apply_val, z])
    rw [hd 0, hd 1]
  have hscalar : (whittakerFunction 2 ψ χ : GLn 2 F → ℂ) (gAntiDiag a) =
      ((χ 0 (a 0) : ℂˣ) : ℂ) * ((χ 1 (a 0) : ℂˣ) : ℂ) *
        (whittakerFunction 2 ψ χ : GLn 2 F → ℂ) (gMaxI 1 (a 1 / a 0)) := by
    rw [hg_eq, whittakerFunction_apply, whittakerFunction_apply, ← mul_assoc,
      mul_comm (((χ 0 (a 0) : ℂˣ) : ℂ) * ((χ 1 (a 0) : ℂˣ) : ℂ)), mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← mul_assoc (u : GLn 2 F), hz_comm (u : GLn 2 F), mul_assoc z,
      (whittakerVector 2 ψ χ).2 ⟨z, hz_mem⟩ _, hborel_z]; ring
  have hind2 : ((lowerTriangularGroup (Fin 2) F).index : ℂ) = (Nat.card F : ℂ) + 1 := by
    rw [index_lowerTriangularGroup_eq_prod_geom, Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
      Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      one_mul, ← Nat.card_eq_fintype_card]; push_cast; ring
  have hcard1 : (Nat.card (UniGrp 1 F) : ℂ) = 1 := by rw [natCard_upperUnitriangularGroup]; simp
  have hW := whittakerFunction_gMaxI_eq_sum (F := F) le_rfl ψ χ (a 1 / a 0); dsimp only at hW
  rw [hscalar, hW, hcard1, hind2, one_div]; let e : Fˣ ≃ (Fin 1 → Fˣ) :=
    { toFun := fun y _ ↦ y / a 0, invFun := fun f ↦ f 0 * a 0
      left_inv := fun y ↦ div_mul_cancel y (a 0)
      right_inv := fun f ↦ funext fun i ↦ by
        rw [Subsingleton.elim i 0]; exact mul_div_cancel_right (f 0) (a 0) }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), ← mul_assoc,
    mul_comm (((χ 0 (a 0) : ℂˣ) : ℂ) * ((χ 1 (a 0) : ℂˣ) : ℂ)), mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hey : e y = fun _ : Fin 1 ↦ y / a 0 := rfl
  rw [hey, Fin.prod_univ_two, gMaxITorusTuple_zero le_rfl, show (1 : Fin 2) = Fin.last 1 from rfl,
    gMaxITorusTuple_last le_rfl, trace_inv_gMaxITorusParam le_rfl,
    show Fin.last 1 = (1 : Fin 2) from rfl,
    show (∑ j : Fin (1 - 1), ((y / a 0 : Fˣ) : F) / ((y / a 0 : Fˣ) : F)) = 0 by simp, sub_zero]
  have h0' : ((χ 0 (a 0) : ℂˣ) : ℂ) * ((χ 0 (y / a 0) : ℂˣ) : ℂ) = ((χ 0 y : ℂˣ) : ℂ) := by
    rw [← Units.val_mul, ← map_mul, mul_div_cancel]
  have h1' : ((χ 1 (a 0) : ℂˣ) : ℂ) * ((χ 1 (-((a 1 / a 0) / (y / a 0))) : ℂˣ) : ℂ) =
      ((χ 1 (-(a 0 * a 1 / y)) : ℂˣ) : ℂ) := by
    rw [← Units.val_mul, ← map_mul, mul_neg, div_div_div_cancel_right, mul_div_assoc]
  have htr : (1 : F) / ((y / a 0 : Fˣ) : F) - ((y / a 0 : Fˣ) : F) / ((a 1 / a 0 : Fˣ) : F) =
      (a 0 : F) / (y : F) - (y : F) / (a 1 : F) := by
    have ha0 := (a 0).ne_zero; have ha1 := (a 1).ne_zero; have hy := y.ne_zero
    simp only [Units.val_div_eq_div_val]; field_simp [ha0, ha1, hy]
  rw [htr, ← h0', ← h1']; ring
/-- Recursive Gelfand–Tsetlin formula for the Whittaker function of $\mathrm{GL}_{m+2}(F)$ ($m \ge
1$) at the first maximal parabolic representative $g_{m+1,1}(1, a)$. -/
theorem whittakerFunction_gMaxI_succ {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    (ψ : AddChar F ℂ) (χ : Fin (m + 2) → Fˣ →* ℂˣ) (a : Fˣ) :
    let _ : Fintype Fˣ := Fintype.ofFinite _
    (whittakerFunction (m + 2) ψ χ : GL (Fin (m + 2)) F → ℂ) (gMaxI (m + 1) a) =
      ((Fintype.card F : ℂ) ^ m * ((Fintype.card F : ℂ) - 1) /
          ((Fintype.card F : ℂ) ^ (m + 2) - 1)) *
        ∑ t : Fˣ, ((χ (Fin.last (m + 1)) (-(a / t)) : ℂˣ) : ℂ) * ψ (-((t : F) / (a : F))) *
          (whittakerFunction (m + 1) ψ (fun i ↦ χ i.castSucc) :
            GL (Fin (m + 1)) F → ℂ) (gMaxI m t) := by
  dsimp only; let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (Fin (m + 1) → Fˣ) := Fintype.ofFinite _
  let _ : Fintype (Fin m → Fˣ) := Fintype.ofFinite _
  have hW1 := whittakerFunction_gMaxI_eq_sum (Nat.succ_pos m) ψ χ a; dsimp only at hW1
  rw [hW1, ← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (m + 1) ↦ Fˣ) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hq_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card; set q : ℂ := (Fintype.card F : ℂ)
  have hqm1_ne : q - 1 ≠ 0 :=
    sub_ne_zero.mpr (by dsimp only [q]; exact_mod_cast (by omega : Fintype.card F ≠ 1))
  have hqpow_ne : q ^ (m + 2) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by dsimp only [q]; exact_mod_cast (Nat.one_lt_pow (by omega) hq_ge).ne')
  have hind_ne : ((lowerTriangularGroup (Fin (m + 1)) F).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.index_pos.ne'
  have hgeom_ne : ((∑ j ∈ Finset.range (m + 2), Fintype.card F ^ j : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.sum_pos (fun j _ ↦ pow_pos (by omega) j) ⟨0, by simp⟩).ne'
  have hgeom : ((∑ j ∈ Finset.range (m + 2), Fintype.card F ^ j : ℕ) : ℂ) * (q - 1) =
      q ^ (m + 2) - 1 := by have h1 := geom_sum_mul q (m + 2); push_cast; exact h1
  have hcardU : (Nat.card (UniGrp (m + 1) F) : ℂ) = q ^ m * (Nat.card (UniGrp m F) : ℂ) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [natCard_upperUnitriangularGroup, natCard_upperUnitriangularGroup,
      Nat.card_eq_fintype_card]; simp only [Nat.add_sub_cancel]
    rw [show (r + 1 + 1) * (r + 1) / 2 = (r + 1) + (r + 1) * r / 2 by
      have : (r + 1 + 1) * (r + 1) = 2 * (r + 1) + (r + 1) * r := by ring
      rw [this]; omega]; push_cast; rw [pow_add]
  have hratio :
      ((Nat.card (UniGrp (m + 1) F) : ℂ) /
          ((lowerTriangularGroup (Fin (m + 2)) F).index : ℂ)) =
        (q ^ m * (q - 1) / (q ^ (m + 2) - 1)) * ((Nat.card (UniGrp m F) : ℂ) /
          ((lowerTriangularGroup (Fin (m + 1)) F).index : ℂ)) := by
    rw [hcardU, index_lowerTriangularGroup_succ, show m + 1 + 1 = m + 2 from rfl, Nat.cast_mul]
    field_simp [hqm1_ne, hqpow_ne, hind_ne, hgeom_ne]; rw [← hgeom]; ring
  rw [hratio, mul_assoc]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hW0 := whittakerFunction_gMaxI_eq_sum hm ψ (fun i ↦ χ i.castSucc) t; dsimp only at hW0
  rw [hW0]; have hterm : ∀ y' : Fin m → Fˣ, (∏ j : Fin (m + 2),
          ((χ j (gMaxITorusTuple (m + 1) a (Fin.snoc (α := fun _ ↦ Fˣ) y' t) j) : ℂˣ) : ℂ)) *
        ψ (Matrix.trace ((((gMaxITorusParam (m + 1) a (Fin.snoc (α := fun _ ↦ Fˣ) y' t))⁻¹ :
          DiagTorus (m + 2) F) : GLn (m + 2) F) : SqMat (m + 2) F)) =
      (((χ (Fin.last (m + 1)) (-(a / t)) : ℂˣ) : ℂ) * ψ (-((t : F) / (a : F)))) *
        ((∏ i : Fin (m + 1), ((χ i.castSucc (gMaxITorusTuple m t y' i) : ℂˣ) : ℂ)) *
          ψ (Matrix.trace ((((gMaxITorusParam m t y')⁻¹ : DiagTorus (m + 1) F) :
            GLn (m + 1) F) : SqMat (m + 1) F))) := fun y' ↦ by
    rw [Fin.prod_univ_castSucc]
    simp_rw [gMaxITorusTuple_snoc_castSucc, gMaxITorusTuple_snoc_last]
    have htr : Matrix.trace ((((gMaxITorusParam (m + 1) a (Fin.snoc (α := fun _ ↦ Fˣ) y' t))⁻¹ :
          DiagTorus (m + 2) F) : GLn (m + 2) F) : SqMat (m + 2) F) =
        Matrix.trace ((((gMaxITorusParam m t y')⁻¹ : DiagTorus (m + 1) F) :
          GLn (m + 1) F) : SqMat (m + 1) F) + (-((t : F) / (a : F))) := by
      rw [gMaxITorusParam_def, gMaxITorusParam_def, ← map_inv, ← map_inv,
        TauCeti.coe_diagonalTorusEquiv_apply, TauCeti.coe_diagonalTorusEquiv_apply,
        TauCeti.trace_diagGL, TauCeti.trace_diagGL, Fin.sum_univ_castSucc]
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, gMaxITorusTuple_snoc_castSucc,
        gMaxITorusTuple_snoc_last, Units.val_neg, Units.val_div_eq_div_val, inv_neg, inv_div]
    rw [htr, ψ.map_add_eq_mul]; ring
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk]; simp_rw [hterm, ← Finset.mul_sum]; ring
/-- Recursive Gelfand–Tsetlin formula for the Whittaker function of $\mathrm{GL}_{m+2}(F)$ ($m \ge
1$) at the dual maximal parabolic representative $g_{1,m+1}(a, 1)$. -/
theorem whittakerFunction_gMaxII_succ {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    (ψ : AddChar F ℂ) (χ : Fin (m + 2) → Fˣ →* ℂˣ) (a : Fˣ) :
    let _ : Fintype Fˣ := Fintype.ofFinite _
    (whittakerFunction (m + 2) ψ χ : GL (Fin (m + 2)) F → ℂ) (gMaxII (m + 1) a) =
      ((Fintype.card F : ℂ) ^ m * ((Fintype.card F : ℂ) - 1) /
          ((Fintype.card F : ℂ) ^ (m + 2) - 1)) *
        ∑ t : Fˣ, ((χ (Fin.last (m + 1)) (-(a / t)) : ℂˣ) : ℂ) * ψ ((a : F) / (t : F)) *
          (whittakerFunction (m + 1) ψ (fun i ↦ χ i.castSucc) :
            GL (Fin (m + 1)) F → ℂ) (gMaxII m t) := by
  dsimp only; let _ : Fintype Fˣ := Fintype.ofFinite _
  have hI := whittakerFunction_gMaxI_succ hm ψ χ a⁻¹; dsimp only at hI
  rw [show gMaxII (m + 1) a = gMaxII (m + 1) (a⁻¹)⁻¹ by rw [inv_inv],
    whittakerFunction_gMaxII_inv, hI, star_mul, mul_comm]
  refine congrArg₂ (· * ·) (by simp) ?_
  rw [star_sum]; refine Fintype.sum_equiv (M := ℂ) (Equiv.inv Fˣ) _ _ fun s ↦ ?_
  simp only [Equiv.inv_apply, star_mul, star_coe_units_hom, star_addChar_eq_inv,
    ← ψ.map_neg_eq_inv, neg_neg, ← whittakerFunction_gMaxII_inv]
  rw [show (-(a⁻¹ / s))⁻¹ = -(a / s⁻¹) by
      rw [inv_neg, inv_div, div_inv_eq_mul, div_inv_eq_mul, mul_comm],
    show ((s : Fˣ) : F) / ((a⁻¹ : Fˣ) : F) = (a : F) / ((s⁻¹ : Fˣ) : F) by
      rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, div_inv_eq_mul, div_inv_eq_mul,
        mul_comm]]; ring
/-- Closed-form sum for the Whittaker function of $\mathrm{GL}_{m+1}(F)$ ($m \ge 1$) at the dual
maximal parabolic representative $g_{1,m}(a, 1)$. -/
theorem whittakerFunction_gMaxII_eq_sum {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 1 ≤ m)
    (ψ : AddChar F ℂ) (χ : Fin (m + 1) → Fˣ →* ℂˣ) (a : Fˣ) :
    let _ : Fintype (Fin m → Fˣ) := Fintype.ofFinite _
    (whittakerFunction (m + 1) ψ χ : GL (Fin (m + 1)) F → ℂ) (gMaxII m a) =
      ((Nat.card (upperUnitriangularGroup (Fin m) F) : ℂ) /
          ((lowerTriangularGroup (Fin (m + 1)) F).index : ℂ)) *
        ∑ y : Fin m → Fˣ, (∏ j : Fin (m + 1), ((χ j (gMaxIITorusTuple m a y j) : ℂˣ) : ℂ)) *
          ψ (-Matrix.trace (((gMaxIITorusParam m a y : TauCeti.diagonalTorus F (m + 1)) :
            GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) := by
  dsimp only; let _ : Fintype (Fin m → Fˣ) := Fintype.ofFinite _
  have hI := whittakerFunction_gMaxI_eq_sum hm ψ χ a⁻¹; dsimp only at hI
  rw [show gMaxII m a = gMaxII m (a⁻¹)⁻¹ by rw [inv_inv], whittakerFunction_gMaxII_inv, hI,
    star_mul, mul_comm]
  refine congrArg₂ (· * ·) (by simp) ?_
  rw [star_sum]; refine Fintype.sum_equiv (M := ℂ) (Equiv.inv (Fin m → Fˣ)) _ _ fun y ↦ ?_
  simp only [Equiv.inv_apply, star_mul, star_prod, star_coe_units_hom, star_addChar_eq_inv,
    ← ψ.map_neg_eq_inv]
  have hinv_tup : ∀ j : Fin (m + 1), (gMaxITorusTuple m a⁻¹ y j)⁻¹ = gMaxIITorusTuple m a y⁻¹ j :=
    fun j ↦ by simpa [inv_inv] using congrFun (inv_gMaxITorusTuple_inv m a y⁻¹) j
  have hinv_param : ((gMaxITorusParam m a⁻¹ y)⁻¹ : DiagTorus (m + 1) F) =
      gMaxIITorusParam m a y⁻¹ := by
    rw [gMaxITorusParam_def, ← map_inv, gMaxIITorusParam_def]
    exact congrArg (TauCeti.diagonalTorusEquiv F (m + 1)) (funext hinv_tup)
  simp_rw [hinv_tup, hinv_param]; ring

end WhittakerMaximalParabolics

/-! ### 5. Split-Torus Curtis Homomorphism on Maximal Parabolics and $\mathbb{F}_3$ Witnesses -/

section CurtisMaximalParabolics
private lemma index_div_mul_card_div_index {F : Type*} [Field F] [Finite F] (m : ℕ) :
    ((lowerTriangularGroup (Fin (m + 1)) F).index : ℂ) / (Nat.card (UniGrp (m + 1) F) : ℂ) *
      ((Nat.card (UniGrp m F) : ℂ) /
        ((lowerTriangularGroup (Fin (m + 1)) F).index : ℂ)) = ((Nat.card F : ℂ) ^ m)⁻¹ := by
  have hind : ((lowerTriangularGroup (Fin (m + 1)) F).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.index_pos.ne'
  have hq : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hpow : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
    rcases m with _ | r
    · rfl
    · have : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
      simp only [Nat.add_sub_cancel]; rw [this]; omega
  rw [natCard_upperUnitriangularGroup, natCard_upperUnitriangularGroup]
  simp only [Nat.add_sub_cancel]
  rw [hpow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; field_simp [hind, hq]
private lemma curtis_sum_det_fiber {F : Type*} [Field F] [Finite F] [DecidableEq F] {m : ℕ}
    (χ : Fin (m + 1) → Fˣ →* ℂˣ) (a : Fˣ) (f : DiagTorus (m + 1) F → ℂ) :
    let _ : Fintype (DiagTorus (m + 1) F) := Fintype.ofFinite _
    let _ : Fintype (Fin m → Fˣ) := Fintype.ofFinite _
    (∑ s : DiagTorus (m + 1) F, (if ((s : GLn (m + 1) F) : SqMat (m + 1) F).det =
          (-1 : F) ^ m * (a : F) then f s else 0) *
        ((torusCharOfTuple (m + 1) χ s : ℂˣ) : ℂ)) =
    ∑ y : Fin m → Fˣ, (∏ j : Fin (m + 1), ((χ j (gMaxITorusTuple m a y j) : ℂˣ) : ℂ)) *
      f (gMaxITorusParam m a y) := by
  dsimp only; let _ : Fintype (DiagTorus (m + 1) F) := Fintype.ofFinite _
  let _ : Fintype (Fin m → Fˣ) := Fintype.ofFinite _
  let P : DiagTorus (m + 1) F → Prop := fun s ↦
    ((s : GLn (m + 1) F) : SqMat (m + 1) F).det = (-1 : F) ^ m * (a : F)
  have hfilt : (∑ s : DiagTorus (m + 1) F,
        (if P s then f s else 0) * ((torusCharOfTuple (m + 1) χ s : ℂˣ) : ℂ)) =
      ∑ s : {s : DiagTorus (m + 1) F // P s},
        f s.1 * ((torusCharOfTuple (m + 1) χ s.1 : ℂˣ) : ℂ) := by
    have hsub : (∑ s : DiagTorus (m + 1) F,
          (if P s then f s else 0) * ((torusCharOfTuple (m + 1) χ s : ℂˣ) : ℂ)) =
        ∑ s ∈ Finset.univ.filter P,
          (if P s then f s else 0) * ((torusCharOfTuple (m + 1) χ s : ℂˣ) : ℂ) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
      have hns : ¬ P s := fun hp ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hp⟩); simp [hns]
    rw [hsub]; symm; refine Finset.sum_bij (fun s _ ↦ s.1)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
      (fun s _ ↦ by simp [s.2])
  change (∑ s, (if P s then f s else 0) * ((torusCharOfTuple (m + 1) χ s : ℂˣ) : ℂ)) = _
  rw [hfilt, ← Fintype.sum_equiv (gMaxITorusParamEquiv m a) _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [coe_gMaxITorusParamEquiv_apply, gMaxITorusParam_def, torusCharOfTuple_apply, Units.coe_prod,
    ← gMaxITorusParam_def]; ring
/-- Explicit split-torus Curtis homomorphism evaluation on the maximal parabolic Hecke generator
$e_{\psi_{m+1}} g_{m,1}(1, a) e_{\psi_{m+1}}$ ($m \ge 1$). -/
theorem curtisHomSplitTorus_gMaxI {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 1 ≤ m)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : Fˣ) (t : TauCeti.diagonalTorus F (m + 1)) :
    let _ : DecidableEq F := Classical.decEq F
    (curtisHomSplitTorus (m + 1) ψ hψ (heckeCornerBasisGen (m + 1) ψ (gMaxI m a))).coeff t =
      if ((t : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
          (-1 : F) ^ m * (a : F) then
        ((Nat.card F : ℂ) ^ m)⁻¹ * ψ (Matrix.trace
          (((t⁻¹ : TauCeti.diagonalTorus F (m + 1)) : GL (Fin (m + 1)) F) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) F))
      else 0 := by
  dsimp only; let _ : DecidableEq F := Classical.decEq F
  let f : DiagTorus (m + 1) F → ℂ := fun s ↦ ((Nat.card F : ℂ) ^ m)⁻¹ *
    ψ (Matrix.trace (((s⁻¹ : DiagTorus (m + 1) F) : GLn (m + 1) F) : SqMat (m + 1) F))
  refine curtisHomSplitTorus_coeff_eq_of_whittakerFunction_sum (m + 1) ψ hψ (gMaxI m a)
    (fun s ↦ if ((s : GLn (m + 1) F) : SqMat (m + 1) F).det =
        (-1 : F) ^ m * (a : F) then f s else 0) (fun χ ↦ ?_) t
  let _ : Fintype (DiagTorus (m + 1) F) := Fintype.ofFinite _
  let _ : Fintype (Fin m → Fˣ) := Fintype.ofFinite _
  have hW := whittakerFunction_gMaxI_eq_sum hm ψ χ a; dsimp only at hW
  have hfib := curtis_sum_det_fiber χ a f; dsimp only [f] at hfib
  rw [hfib, hW, ← mul_assoc, index_div_mul_card_div_index m, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring
/-- Explicit split-torus Curtis homomorphism evaluation on the dual maximal parabolic Hecke
generator $e_{\psi_{m+1}} g_{1,m}(a, 1) e_{\psi_{m+1}}$ ($m \ge 1$). -/
theorem curtisHomSplitTorus_gMaxII {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 1 ≤ m)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : Fˣ) (t : TauCeti.diagonalTorus F (m + 1)) :
    let _ : DecidableEq F := Classical.decEq F
    (curtisHomSplitTorus (m + 1) ψ hψ (heckeCornerBasisGen (m + 1) ψ (gMaxII m a))).coeff t =
      if ((t : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
          (-1 : F) ^ m * (a : F) then
        ((Nat.card F : ℂ) ^ m)⁻¹ * ψ (-Matrix.trace
          (((t : TauCeti.diagonalTorus F (m + 1)) : GL (Fin (m + 1)) F) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) F))
      else 0 := by
  dsimp only; let _ : DecidableEq F := Classical.decEq F
  let f : DiagTorus (m + 1) F → ℂ := fun s ↦ ((Nat.card F : ℂ) ^ m)⁻¹ *
    ψ (-Matrix.trace (((s : DiagTorus (m + 1) F) : GLn (m + 1) F) : SqMat (m + 1) F))
  refine curtisHomSplitTorus_coeff_eq_of_whittakerFunction_sum (m + 1) ψ hψ (gMaxII m a)
    (fun s ↦ if ((s : GLn (m + 1) F) : SqMat (m + 1) F).det =
        (-1 : F) ^ m * (a : F) then f s else 0) (fun χ ↦ ?_) t
  let _ : Fintype (DiagTorus (m + 1) F) := Fintype.ofFinite _
  let _ : Fintype (Fin m → Fˣ) := Fintype.ofFinite _
  have hW := whittakerFunction_gMaxII_eq_sum hm ψ χ a; dsimp only at hW
  have hfib := curtis_sum_det_fiber χ a f; dsimp only [f] at hfib
  rw [hfib, hW, ← mul_assoc, index_div_mul_card_div_index m, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [gMaxIITorusParam_def, gMaxIITorusTuple_def, ← gMaxITorusParam_def]; ring
/-- Double-coset-index normalized Curtis–Shinoda formula for $\mathrm{ind}(g_{1,m}(a, 1)) \cdot
e_{\psi_{m+1}} g_{1,m}(a, 1) e_{\psi_{m+1}}$ ($m \ge 1$). -/
theorem curtisHomSplitTorus_doubleCosetIndex_smul_gMaxII {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 1 ≤ m) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : Fˣ)
    (t : TauCeti.diagonalTorus F (m + 1)) :
    let _ : DecidableEq F := Classical.decEq F
    (curtisHomSplitTorus (m + 1) ψ hψ
        ((doubleCosetIndex (gMaxII m a) : ℂ) • heckeCornerBasisGen (m + 1) ψ (gMaxII m a))).coeff
        t =
      if ((t : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
          (-1 : F) ^ m * (a : F) then
        ψ (-Matrix.trace (((t : TauCeti.diagonalTorus F (m + 1)) : GL (Fin (m + 1)) F) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F))
      else 0 := by
  dsimp only; let _ : DecidableEq F := Classical.decEq F
  have hq : ((Nat.card F : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hII := curtisHomSplitTorus_gMaxII hm ψ hψ a t; dsimp only at hII
  rw [map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, doubleCosetIndex_gMaxII,
    Nat.cast_pow, hII]
  split_ifs
  · rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  · rw [mul_zero]
private lemma det_diagTorus_neg_one_zmodThree :
    (((TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![-1, 1, 1] : DiagTorus 3 (ZMod 3)) :
        GLn 3 (ZMod 3)) : SqMat 3 (ZMod 3)).det ≠
      (-1 : ZMod 3) ^ 2 * ((1 : (ZMod 3)ˣ) : ZMod 3) := by
  rw [TauCeti.coe_diagonalTorusEquiv_apply, TauCeti.diagGL_coe, Matrix.det_diagonal,
    Fin.prod_univ_three]; decide
/-- Concrete non-vacuity witness in $\mathrm{GL}_3(\mathbb{F}_3)$ verifying both the nonzero
determinant-fiber value ($1 / 9$) and the off-fiber vanishing of `curtisHomSplitTorus_gMaxI`. -/
theorem curtisHomSplitTorus_gMaxI_finThree_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let curtis := curtisHomSplitTorus 3 zmod3NontrivialAddChar zmod3NontrivialAddChar_ne_one
    let gen := heckeCornerBasisGen 3 zmod3NontrivialAddChar (gMaxI 2 (1 : (ZMod 3)ˣ))
    (curtis gen).coeff 1 = 1 / 9 ∧
      (curtis gen).coeff (TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![-1, 1, 1]) = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; dsimp only; refine ⟨?_, ?_⟩
  · have h := curtisHomSplitTorus_gMaxI (m := 2) (by omega) zmod3NontrivialAddChar
      zmod3NontrivialAddChar_ne_one 1 1; dsimp only at h; rw [h]; split_ifs with hd
    · have htr : Matrix.trace ((((1 : DiagTorus 3 (ZMod 3))⁻¹ :
          DiagTorus 3 (ZMod 3)) : GLn 3 (ZMod 3)) :
          SqMat 3 (ZMod 3)) = 0 := by simp [Matrix.trace_one]; rfl
      rw [htr, AddChar.map_zero_eq_one, mul_one, Nat.card_zmod]; norm_num
    · exact absurd (by simp) hd
  · have h := curtisHomSplitTorus_gMaxI (m := 2) (by omega) zmod3NontrivialAddChar
      zmod3NontrivialAddChar_ne_one 1 (TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![-1, 1, 1])
    dsimp only at h; rw [h]; split_ifs with hd
    · exact absurd hd det_diagTorus_neg_one_zmodThree
    · rfl
/-- Concrete non-vacuity witness in $\mathrm{GL}_3(\mathbb{F}_3)$ for the index-normalized dual
maximal parabolic Curtis–Shinoda formula. -/
theorem curtisHomSplitTorus_doubleCosetIndex_smul_gMaxII_finThree_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let curtis := curtisHomSplitTorus 3 zmod3NontrivialAddChar zmod3NontrivialAddChar_ne_one
    let g := gMaxII 2 (1 : (ZMod 3)ˣ)
    let elem := (doubleCosetIndex g : ℂ) • heckeCornerBasisGen 3 zmod3NontrivialAddChar g
    (curtis elem).coeff 1 = 1 ∧
      (curtis elem).coeff (TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![-1, 1, 1]) = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; dsimp only; refine ⟨?_, ?_⟩
  · have h := curtisHomSplitTorus_doubleCosetIndex_smul_gMaxII (m := 2) (by omega)
      zmod3NontrivialAddChar zmod3NontrivialAddChar_ne_one 1 1
    dsimp only at h; rw [h]; split_ifs with hd
    · have htr : -Matrix.trace (((1 : DiagTorus 3 (ZMod 3)) : GLn 3 (ZMod 3)) :
          SqMat 3 (ZMod 3)) = 0 := by simp [Matrix.trace_one]; rfl
      rw [htr, AddChar.map_zero_eq_one]
    · exact absurd (by simp) hd
  · have h := curtisHomSplitTorus_doubleCosetIndex_smul_gMaxII (m := 2) (by omega)
      zmod3NontrivialAddChar zmod3NontrivialAddChar_ne_one 1
      (TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![-1, 1, 1])
    dsimp only at h; rw [h]; split_ifs with hd
    · exact absurd hd det_diagTorus_neg_one_zmodThree
    · rfl
/-- Concrete non-vacuity witness in $\mathrm{GL}_3(\mathbb{F}_3)$ instantiating the recursive
Whittaker formula `whittakerFunction_gMaxI_succ`. -/
theorem whittakerFunction_gMaxI_succ_finThree_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fintype (ZMod 3)ˣ := Fintype.ofFinite _
    (whittakerFunction 3 zmod3NontrivialAddChar ![1, zmod3SignChar, 1] :
        GL (Fin 3) (ZMod 3) → ℂ) (gMaxI 2 (1 : (ZMod 3)ˣ)) =
      (3 / 13 : ℂ) * ∑ t : (ZMod 3)ˣ, zmod3NontrivialAddChar (-(t : ZMod 3)) *
        (whittakerFunction 2 zmod3NontrivialAddChar ![1, zmod3SignChar] :
          GL (Fin 2) (ZMod 3) → ℂ) (gMaxI 1 t) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; dsimp only
  have h := whittakerFunction_gMaxI_succ (F := ZMod 3) (m := 1) le_rfl zmod3NontrivialAddChar
    ![1, zmod3SignChar, 1] 1; dsimp only at h; rw [h, ZMod.card 3]
  rw [show (fun i : Fin 2 ↦ (![1, zmod3SignChar, 1] : Fin 3 → (ZMod 3)ˣ →* ℂˣ) i.castSucc) =
      ![1, zmod3SignChar] by funext i; fin_cases i <;> rfl,
    show ((3 : ℕ) : ℂ) ^ 1 * (((3 : ℕ) : ℂ) - 1) / (((3 : ℕ) : ℂ) ^ (1 + 2) - 1) =
      (3 / 13 : ℂ) by norm_num]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ by simp [Fin.last]

end CurtisMaximalParabolics

end Papers.arxiv_2209_03389
