module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Degree

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Transfer Matrices, Properness, and Stability Classes

This module defines real-rational state-space transfer matrices on canonical
`Matrix p m (RatFunc ℝ)` carriers via `Matrix.pencilTransfer`, evaluates them over `ℂ`, and
establishes the algebraic closure properties of properness, strict properness, `RH_∞`, `RL_∞`,
`RH_2`, and `RL_2`.

## Source correspondence

- Notation (`arxiv.tex` Section 1.3): `transferMatrix`, `evalTransfer`, `denomPolyℂ_def`,
  `MemRHInf`, `MemRLInf`, `MemRH2`, `MemRL2`.
-/

@[expose] public section

noncomputable section

open Complex Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Rational Transfer Matrices and Complex Evaluation -/

section RationalTransfer

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Real-rational strictly proper transfer matrix `C (s I - A)⁻¹ B` in `Matrix p m (RatFunc ℝ)`
defined via `Matrix.pencilTransfer`. -/
def transferMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    Matrix p m (RatFunc ℝ) :=
  Matrix.pencilTransfer (1 : Matrix n n (RatFunc ℝ)) (A.map (algebraMap ℝ (RatFunc ℝ)))
    (B.map (algebraMap ℝ (RatFunc ℝ))) (C.map (algebraMap ℝ (RatFunc ℝ))) (RatFunc.X : RatFunc ℝ)

/-- Definitional unfolding of `transferMatrix`. -/
theorem transferMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    transferMatrix A B C =
      C.map (algebraMap ℝ (RatFunc ℝ)) *
        ((RatFunc.X : RatFunc ℝ) • (1 : Matrix n n (RatFunc ℝ)) -
          A.map (algebraMap ℝ (RatFunc ℝ)))⁻¹ *
        B.map (algebraMap ℝ (RatFunc ℝ)) :=
  rfl

/-- Real-rational transfer matrix `C (s I - A)⁻¹ B + D` with feedthrough `D`. -/
def transferMatrixWithFeedthrough (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) : Matrix p m (RatFunc ℝ) :=
  transferMatrix A B C + D.map (algebraMap ℝ (RatFunc ℝ))

/-- Complex evaluation of a scalar `f : RatFunc ℝ` at `s : ℂ` via reduced numerator/denominator. -/
def evalEntry (f : RatFunc ℝ) (s : ℂ) : ℂ :=
  RatFunc.eval Complex.ofRealHom s f

theorem evalEntry_def (f : RatFunc ℝ) (s : ℂ) :
    evalEntry f s = RatFunc.eval Complex.ofRealHom s f :=
  rfl

/-- Complexification of the monic normalized denominator of `f : RatFunc ℝ`. -/
def denomPolyℂ (f : RatFunc ℝ) : Polynomial ℂ :=
  f.denom.map Complex.ofRealHom

theorem denomPolyℂ_def (f : RatFunc ℝ) :
    denomPolyℂ f = f.denom.map Complex.ofRealHom :=
  rfl

@[simp]
theorem denomPolyℂ_zero : denomPolyℂ (0 : RatFunc ℝ) = 1 := by
  simp [denomPolyℂ]

@[simp]
theorem denomPolyℂ_one : denomPolyℂ (1 : RatFunc ℝ) = 1 := by
  simp [denomPolyℂ]

@[simp]
theorem denomPolyℂ_C (r : ℝ) : denomPolyℂ (RatFunc.C r) = 1 := by
  simp [denomPolyℂ]

/-- Matrix-entrywise complex evaluation of `F : Matrix p m (RatFunc ℝ)` at `s : ℂ`. -/
def evalTransfer (F : Matrix p m (RatFunc ℝ)) (s : ℂ) : Matrix p m ℂ :=
  F.map fun f ↦ evalEntry f s

theorem evalTransfer_def (F : Matrix p m (RatFunc ℝ)) (s : ℂ) :
    evalTransfer F s = F.map fun f ↦ evalEntry f s :=
  rfl

@[simp]
theorem evalTransfer_apply (F : Matrix p m (RatFunc ℝ)) (s : ℂ) (i : p) (j : m) :
    evalTransfer F s i j = evalEntry (F i j) s :=
  rfl

@[simp]
theorem evalEntry_zero (s : ℂ) : evalEntry (0 : RatFunc ℝ) s = 0 := by
  simp [evalEntry]

@[simp]
theorem evalEntry_one (s : ℂ) : evalEntry (1 : RatFunc ℝ) s = 1 := by
  simp [evalEntry]

@[simp]
theorem evalEntry_C (r : ℝ) (s : ℂ) :
    evalEntry (RatFunc.C r) s = (r : ℂ) := by
  rw [evalEntry, RatFunc.eval_C]
  rfl

theorem evalEntry_algebraMap_real (r : ℝ) (s : ℂ) :
    evalEntry (algebraMap ℝ (RatFunc ℝ) r) s = (r : ℂ) := by
  rw [RatFunc.algebraMap_eq_C, evalEntry_C]

theorem evalEntry_algebraMap_poly (q : Polynomial ℝ) (s : ℂ) :
    evalEntry (algebraMap ℝ[X] (RatFunc ℝ) q) s = (q.map Complex.ofRealHom).eval s := by
  rw [evalEntry, RatFunc.eval_algebraMap]
  simp [Polynomial.eval_map]

theorem num_neg_ratFunc (f : RatFunc ℝ) : (-f).num = -f.num := by
  refine ((RatFunc.num_eq_and_denom_eq_iff_eq_div
    (RatFunc.isCoprime_num_denom f).neg_left (RatFunc.monic_denom f)).2 ?_).1
  rw [map_neg, neg_div, RatFunc.num_div_denom]

theorem denom_neg_ratFunc (f : RatFunc ℝ) : (-f).denom = f.denom := by
  refine ((RatFunc.num_eq_and_denom_eq_iff_eq_div
    (RatFunc.isCoprime_num_denom f).neg_left (RatFunc.monic_denom f)).2 ?_).2
  rw [map_neg, neg_div, RatFunc.num_div_denom]

@[simp]
theorem denomPolyℂ_neg (f : RatFunc ℝ) : denomPolyℂ (-f) = denomPolyℂ f := by
  simp [denomPolyℂ, denom_neg_ratFunc]

theorem evalEntry_algebraMap_div {a b : Polynomial ℝ} {s : ℂ}
    (hb : (b.map Complex.ofRealHom).eval s ≠ 0) :
    evalEntry (algebraMap ℝ[X] (RatFunc ℝ) a / algebraMap ℝ[X] (RatFunc ℝ) b) s =
      (a.map Complex.ofRealHom).eval s / (b.map Complex.ofRealHom).eval s := by
  set z : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) a / algebraMap ℝ[X] (RatFunc ℝ) b
  have hb0 : b ≠ 0 := by
    intro h0; simp [h0] at hb
  have hmul : z.num * b = a * z.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hb0).mpr rfl
  have hmap := congrArg (fun p : Polynomial ℝ ↦ (p.map Complex.ofRealHom).eval s) hmul
  simp only [Polynomial.map_mul, Polynomial.eval_mul] at hmap
  have hdvd : z.denom ∣ b := (RatFunc.denom_dvd hb0).2 ⟨a, rfl⟩
  have hz_ne : (denomPolyℂ z).eval s ≠ 0 := by
    intro hz0
    obtain ⟨c, hc⟩ := hdvd
    have hc_eval : (b.map Complex.ofRealHom).eval s = 0 := by
      rw [hc, Polynomial.map_mul, Polynomial.eval_mul]
      change (denomPolyℂ z).eval s * (c.map Complex.ofRealHom).eval s = 0
      rw [hz0, zero_mul]
    exact hb hc_eval
  rw [evalEntry, RatFunc.eval]
  simp only [Polynomial.eval₂_eq_eval_map]
  change (z.num.map Complex.ofRealHom).eval s / (denomPolyℂ z).eval s =
    (a.map Complex.ofRealHom).eval s / (b.map Complex.ofRealHom).eval s
  rw [div_eq_div_iff hz_ne hb]
  exact hmap

@[simp]
theorem evalEntry_neg (f : RatFunc ℝ) (s : ℂ) : evalEntry (-f) s = -evalEntry f s := by
  simp only [evalEntry, RatFunc.eval, num_neg_ratFunc, denom_neg_ratFunc, Polynomial.eval₂_neg,
    neg_div]

theorem evalEntry_add {f g : RatFunc ℝ} {s : ℂ}
    (hf : (denomPolyℂ f).eval s ≠ 0) (hg : (denomPolyℂ g).eval s ≠ 0) :
    evalEntry (f + g) s = evalEntry f s + evalEntry g s :=
  RatFunc.eval_add Complex.ofRealHom s
    (by simpa [denomPolyℂ, Polynomial.eval₂_eq_eval_map] using hf)
    (by simpa [denomPolyℂ, Polynomial.eval₂_eq_eval_map] using hg)

theorem evalEntry_sub {f g : RatFunc ℝ} {s : ℂ}
    (hf : (denomPolyℂ f).eval s ≠ 0) (hg : (denomPolyℂ g).eval s ≠ 0) :
    evalEntry (f - g) s = evalEntry f s - evalEntry g s := by
  have hg_neg : (denomPolyℂ (-g)).eval s ≠ 0 := by
    simpa [denomPolyℂ, denom_neg_ratFunc] using hg
  rw [sub_eq_add_neg, evalEntry_add hf hg_neg, evalEntry_neg, ← sub_eq_add_neg]

theorem evalEntry_mul {f g : RatFunc ℝ} {s : ℂ}
    (hf : (denomPolyℂ f).eval s ≠ 0) (hg : (denomPolyℂ g).eval s ≠ 0) :
    evalEntry (f * g) s = evalEntry f s * evalEntry g s :=
  RatFunc.eval_mul Complex.ofRealHom s
    (by simpa [denomPolyℂ, Polynomial.eval₂_eq_eval_map] using hf)
    (by simpa [denomPolyℂ, Polynomial.eval₂_eq_eval_map] using hg)

theorem evalEntry_div {f g : RatFunc ℝ} {s : ℂ}
    (hf : (denomPolyℂ f).eval s ≠ 0) (hg : (denomPolyℂ g).eval s ≠ 0)
    (hg_val : evalEntry g s ≠ 0) :
    evalEntry (f / g) s = evalEntry f s / evalEntry g s := by
  have hg_num : (g.num.map Complex.ofRealHom).eval s ≠ 0 := by
    intro h0
    apply hg_val
    simp only [evalEntry, RatFunc.eval, Polynomial.eval₂_eq_eval_map]
    rw [h0, zero_div]
  have hinv_denom : (denomPolyℂ g⁻¹).eval s ≠ 0 := by
    intro h0
    have hdvd : (g⁻¹).denom ∣ g.num := by
      have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg_val
      have hnum0 : g.num ≠ 0 := RatFunc.num_ne_zero hg0
      refine (RatFunc.denom_dvd hnum0).2 ⟨g.denom, ?_⟩
      conv_lhs => rw [← RatFunc.num_div_denom g, inv_div]
    obtain ⟨c, hc⟩ := hdvd
    apply hg_num
    rw [hc, Polynomial.map_mul, Polynomial.eval_mul]
    change (denomPolyℂ g⁻¹).eval s * (c.map Complex.ofRealHom).eval s = 0
    rw [h0, zero_mul]
  have hmul := evalEntry_mul hf hinv_denom
  have hgg : evalEntry (g * g⁻¹) s = evalEntry g s * evalEntry g⁻¹ s :=
    evalEntry_mul hg hinv_denom
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg_val
  rw [mul_inv_cancel₀ hg0, evalEntry_one] at hgg
  have hinv_eq : evalEntry g⁻¹ s = (evalEntry g s)⁻¹ :=
    eq_inv_of_mul_eq_one_right hgg.symm
  rw [div_eq_mul_inv, hmul, hinv_eq, ← div_eq_mul_inv]

theorem evalEntry_denom_dvd {f : RatFunc ℝ} {q : Polynomial ℝ}
    (hdvd : f.denom ∣ q) {s : ℂ} (hs : (q.map Complex.ofRealHom).eval s ≠ 0) :
    (denomPolyℂ f).eval s ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := hdvd
  apply hs
  rw [hc, Polynomial.map_mul, Polynomial.eval_mul]
  change (denomPolyℂ f).eval s * (c.map Complex.ofRealHom).eval s = 0
  rw [h0, zero_mul]

private lemma smul_one_sub_eq_charmatrix (A : Matrix n n ℝ) :
    ((Polynomial.X : Polynomial ℝ) • (1 : Matrix n n ℝ[X]) - A.map Polynomial.C) =
      Matrix.charmatrix A := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]

/-- Determinant of `X • 1 - A` over `RatFunc ℝ` equals `algebraMap ℝ[X] (RatFunc ℝ) A.charpoly`. -/
theorem det_X_smul_one_sub_eq_charpoly (A : Matrix n n ℝ) :
    ((RatFunc.X : RatFunc ℝ) • (1 : Matrix n n (RatFunc ℝ)) -
      A.map (algebraMap ℝ (RatFunc ℝ))).det =
      algebraMap ℝ[X] (RatFunc ℝ) A.charpoly := by
  set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  have hmap : (RatFunc.X : RatFunc ℝ) • (1 : Matrix n n (RatFunc ℝ)) -
      A.map (algebraMap ℝ (RatFunc ℝ)) =
      (Matrix.charmatrix A).map φ := by
    rw [← smul_one_sub_eq_charmatrix A]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [φ, RatFunc.algebraMap_X]
    · simp [φ, hij]
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

theorem isUnit_X_smul_one_sub_det (A : Matrix n n ℝ) :
    IsUnit ((RatFunc.X : RatFunc ℝ) • (1 : Matrix n n (RatFunc ℝ)) -
      A.map (algebraMap ℝ (RatFunc ℝ))).det := by
  rw [det_X_smul_one_sub_eq_charpoly]
  exact isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero A.charpoly_monic.ne_zero)

/-- Polynomial numerator matrix `C * adj(X I - A) * B` for `(A, B, C)`. -/
def charPolyNumMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) : Matrix p m ℝ[X] :=
  C.map Polynomial.C *
    ((Polynomial.X : Polynomial ℝ) • (1 : Matrix n n ℝ[X]) - A.map Polynomial.C).adjugate *
    B.map Polynomial.C

private lemma map_mul_hom_matrix {a b c : Type*} [Fintype b] {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix a b R) (N : Matrix b c R) :
    (M * N).map f = M.map f * N.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

theorem transferMatrix_eq_charPolyNum_div_charpoly (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (i : p) (j : m) :
    transferMatrix A B C i j =
      algebraMap ℝ[X] (RatFunc ℝ) (charPolyNumMatrix A B C i j) /
        algebraMap ℝ[X] (RatFunc ℝ) A.charpoly := by
  set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  set M_poly : Matrix n n ℝ[X] :=
    (Polynomial.X : Polynomial ℝ) • (1 : Matrix n n ℝ[X]) - A.map Polynomial.C
  set M : Matrix n n (RatFunc ℝ) :=
    (RatFunc.X : RatFunc ℝ) • (1 : Matrix n n (RatFunc ℝ)) - A.map (algebraMap ℝ (RatFunc ℝ))
  have hM_eq : M = M_poly.map φ := by
    ext a b
    by_cases hab : a = b <;> simp [M, M_poly, φ, hab]
  have hdet : M.det = φ A.charpoly := det_X_smul_one_sub_eq_charpoly A
  have hadj : M.adjugate = M_poly.adjugate.map φ := by
    rw [hM_eq]; exact (φ.map_adjugate M_poly).symm
  have hinv : M⁻¹ = (φ A.charpoly)⁻¹ • (M_poly.adjugate.map φ) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, hadj, hdet]
  rw [transferMatrix, Matrix.pencilTransfer_def]
  have hM_eq2 : (RatFunc.X : RatFunc ℝ) • (1 : Matrix n n (RatFunc ℝ)) -
      A.map (algebraMap ℝ (RatFunc ℝ)) = M := rfl
  rw [hM_eq2, hinv, Matrix.mul_smul, Matrix.smul_mul]
  have hB : B.map (algebraMap ℝ (RatFunc ℝ)) = (B.map Polynomial.C).map φ := by
    ext a b; simp [φ]
  have hC : C.map (algebraMap ℝ (RatFunc ℝ)) = (C.map Polynomial.C).map φ := by
    ext a b; simp [φ]
  rw [hB, hC, ← map_mul_hom_matrix φ, ← map_mul_hom_matrix φ]
  simp only [charPolyNumMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    div_eq_mul_inv]
  dsimp only [M_poly]
  rw [mul_comm]

theorem transferMatrix_denom_dvd_charpoly (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (i : p) (j : m) :
    (transferMatrix A B C i j).denom ∣ A.charpoly := by
  rw [transferMatrix_eq_charPolyNum_div_charpoly]
  exact (RatFunc.denom_dvd A.charpoly_monic.ne_zero).2 ⟨_, rfl⟩

/-- Evaluating `transferMatrix A B C` at any non-eigenvalue `s : ℂ` coincides with
`Matrix.pencilTransfer` over `ℂ`. -/
theorem evalTransfer_transferMatrix_eq_pencilTransfer (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) {s : ℂ} (hs : (A.charpoly.map Complex.ofRealHom).eval s ≠ 0) :
    evalTransfer (transferMatrix A B C) s =
      Matrix.pencilTransfer (1 : Matrix n n ℂ) (A.map Complex.ofReal)
        (B.map Complex.ofReal) (C.map Complex.ofReal) s := by
  ext i j
  rw [evalTransfer_apply, transferMatrix_eq_charPolyNum_div_charpoly,
    evalEntry_algebraMap_div hs]
  set M_c : Matrix n n ℂ := s • (1 : Matrix n n ℂ) - A.map Complex.ofReal
  set ψ : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom s
  have hψ_apply (q : ℝ[X]) : ψ q = (q.map Complex.ofRealHom).eval s := by
    simp [ψ, Polynomial.eval_map]
  have hMc_eq : M_c = (Matrix.charmatrix A).map ψ := by
    rw [← smul_one_sub_eq_charmatrix A]
    ext a b
    by_cases hab : a = b <;> simp [M_c, ψ, hab]
  have hdet_eq : M_c.det = (A.charpoly.map Complex.ofRealHom).eval s := by
    rw [← hψ_apply A.charpoly, hMc_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hMc_inv : M_c⁻¹ = M_c.det⁻¹ • M_c.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hadj_c : M_c.adjugate =
      ((Polynomial.X : Polynomial ℝ) • (1 : Matrix n n ℝ[X]) -
        A.map Polynomial.C).adjugate.map ψ := by
    rw [hMc_eq, ← smul_one_sub_eq_charmatrix A]; exact (ψ.map_adjugate _).symm
  have hC : C.map Complex.ofReal = (C.map Polynomial.C).map ψ := by
    ext a b; simp [ψ]
  have hB : B.map Complex.ofReal = (B.map Polynomial.C).map ψ := by
    ext a b; simp [ψ]
  rw [Matrix.pencilTransfer_apply]
  change _ = (C.map Complex.ofReal * M_c⁻¹ * B.map Complex.ofReal) i j
  rw [hMc_inv, Matrix.mul_smul, Matrix.smul_mul, hadj_c, hC, hB, ← map_mul_hom_matrix ψ,
    ← map_mul_hom_matrix ψ]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, div_eq_mul_inv,
    ← hψ_apply, hdet_eq, charPolyNumMatrix]
  rw [mul_comm]

theorem evalTransfer_transferMatrix_with_hurwitz (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (hA : A.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    evalTransfer (transferMatrix A B C) s =
      Matrix.pencilTransfer (1 : Matrix n n ℂ) (A.map Complex.ofReal)
        (B.map Complex.ofReal) (C.map Complex.ofReal) s := by
  refine evalTransfer_transferMatrix_eq_pencilTransfer A B C fun h0 ↦ ?_
  have haev : Polynomial.aeval s A.charpoly = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact h0
  linarith [Matrix.isHurwitzStable_iff.mp hA s haev]

end RationalTransfer

/-! ### 2. Properness, Strict Properness, and Stability Spaces -/

section ProperAndStability

variable {n m p q : Type*}

/-- A scalar rational function `f : RatFunc ℝ` is proper iff `f.intDegree ≤ 0`. -/
def IsProperEntry (f : RatFunc ℝ) : Prop :=
  f.intDegree ≤ 0

theorem isProperEntry_iff (f : RatFunc ℝ) : IsProperEntry f ↔ f.intDegree ≤ 0 :=
  Iff.rfl

/-- A scalar rational function `f : RatFunc ℝ` is strictly proper iff `f = 0 ∨ f.intDegree < 0`. -/
def IsStrictlyProperEntry (f : RatFunc ℝ) : Prop :=
  f = 0 ∨ f.intDegree < 0

theorem isStrictlyProperEntry_iff (f : RatFunc ℝ) :
    IsStrictlyProperEntry f ↔ f = 0 ∨ f.intDegree < 0 :=
  Iff.rfl

/-- A real-rational matrix `F` is proper if every entry is proper (`deg num ≤ deg denom`). -/
def IsProper (F : Matrix p m (RatFunc ℝ)) : Prop :=
  ∀ i j, IsProperEntry (F i j)

/-- A real-rational matrix `F` is strictly proper if every entry has `deg num < deg denom`. -/
def IsStrictlyProper (F : Matrix p m (RatFunc ℝ)) : Prop :=
  ∀ i j, IsStrictlyProperEntry (F i j)

/-- No entry of `F` has a pole in the closed right-half plane `{s : ℂ | 0 ≤ s.re}`. -/
def HasNoClosedRHPPole (F : Matrix p m (RatFunc ℝ)) : Prop :=
  ∀ i j, ∀ s : ℂ, 0 ≤ s.re → (denomPolyℂ (F i j)).eval s ≠ 0

/-- No entry of `F` has a pole on the imaginary axis `j ℝ`. -/
def HasNoImagPole (F : Matrix p m (RatFunc ℝ)) : Prop :=
  ∀ i j, ∀ ω : ℝ, (denomPolyℂ (F i j)).eval (Complex.I * ω) ≠ 0

/-- Membership in `RH_∞`: proper and pole-free in the closed right-half plane. -/
def MemRHInf (F : Matrix p m (RatFunc ℝ)) : Prop :=
  IsProper F ∧ HasNoClosedRHPPole F

/-- Membership in `RL_∞`: proper and pole-free on the imaginary axis. -/
def MemRLInf (F : Matrix p m (RatFunc ℝ)) : Prop :=
  IsProper F ∧ HasNoImagPole F

/-- Membership in `RH_2`: strictly proper and pole-free in the closed right-half plane. -/
def MemRH2 (F : Matrix p m (RatFunc ℝ)) : Prop :=
  IsStrictlyProper F ∧ HasNoClosedRHPPole F

/-- Membership in `RL_2`: strictly proper and pole-free on the imaginary axis. -/
def MemRL2 (F : Matrix p m (RatFunc ℝ)) : Prop :=
  IsStrictlyProper F ∧ HasNoImagPole F

theorem isProperEntry_iff_degree_le (f : RatFunc ℝ) :
    IsProperEntry f ↔ f.num.degree ≤ f.denom.degree := by
  rw [IsProperEntry, RatFunc.intDegree]
  by_cases hf : f = 0
  · simp [hf]
  · have hnum : f.num ≠ 0 := RatFunc.num_ne_zero hf
    have hden : f.denom ≠ 0 := f.denom_ne_zero
    rw [Polynomial.degree_eq_natDegree hnum, Polynomial.degree_eq_natDegree hden,
      sub_nonpos, Int.ofNat_le, Nat.cast_le]

theorem isStrictlyProperEntry_iff_degree_lt (f : RatFunc ℝ) :
    IsStrictlyProperEntry f ↔ f.num.degree < f.denom.degree := by
  rw [IsStrictlyProperEntry, RatFunc.intDegree]
  by_cases hf : f = 0
  · simp only [hf, true_or, RatFunc.num_zero, Polynomial.degree_zero, RatFunc.denom_zero,
      Polynomial.degree_one, true_iff]
    exact WithBot.bot_lt_coe 0
  · have hnum : f.num ≠ 0 := RatFunc.num_ne_zero hf
    have hden : f.denom ≠ 0 := f.denom_ne_zero
    rw [Polynomial.degree_eq_natDegree hnum, Polynomial.degree_eq_natDegree hden,
      sub_lt_zero, Int.ofNat_lt, Nat.cast_lt]
    simp [hf]

theorem IsStrictlyProperEntry.isProperEntry {f : RatFunc ℝ} (h : IsStrictlyProperEntry f) :
    IsProperEntry f := by
  rcases h with rfl | h
  · simp [IsProperEntry]
  · exact le_of_lt h

theorem IsStrictlyProper.isProper {F : Matrix p m (RatFunc ℝ)} (h : IsStrictlyProper F) :
    IsProper F := fun i j ↦ (h i j).isProperEntry

theorem HasNoClosedRHPPole.hasNoImagPole {F : Matrix p m (RatFunc ℝ)} (h : HasNoClosedRHPPole F) :
    HasNoImagPole F := fun i j ω ↦ h i j (Complex.I * ω) (by simp)

theorem MemRHInf.memRLInf {F : Matrix p m (RatFunc ℝ)} (h : MemRHInf F) : MemRLInf F :=
  ⟨h.1, h.2.hasNoImagPole⟩

theorem MemRH2.memRHInf {F : Matrix p m (RatFunc ℝ)} (h : MemRH2 F) : MemRHInf F :=
  ⟨h.1.isProper, h.2⟩

theorem MemRH2.memRL2 {F : Matrix p m (RatFunc ℝ)} (h : MemRH2 F) : MemRL2 F :=
  ⟨h.1, h.2.hasNoImagPole⟩

theorem MemRL2.memRLInf {F : Matrix p m (RatFunc ℝ)} (h : MemRL2 F) : MemRLInf F :=
  ⟨h.1.isProper, h.2⟩

@[simp]
theorem isProperEntry_zero : IsProperEntry (0 : RatFunc ℝ) := by simp [IsProperEntry]

@[simp]
theorem isStrictlyProperEntry_zero : IsStrictlyProperEntry (0 : RatFunc ℝ) := Or.inl rfl

@[simp]
theorem isProperEntry_one : IsProperEntry (1 : RatFunc ℝ) := by simp [IsProperEntry]

@[simp]
theorem isProperEntry_C (r : ℝ) : IsProperEntry (RatFunc.C r) := by simp [IsProperEntry]

theorem isProperEntry_neg {f : RatFunc ℝ} (hf : IsProperEntry f) : IsProperEntry (-f) := by
  simpa [IsProperEntry] using hf

theorem isStrictlyProperEntry_neg {f : RatFunc ℝ} (hf : IsStrictlyProperEntry f) :
    IsStrictlyProperEntry (-f) := by
  rcases hf with rfl | h
  · simp
  · right; simpa using h

theorem isProperEntry_add {f g : RatFunc ℝ} (hf : IsProperEntry f) (hg : IsProperEntry g) :
    IsProperEntry (f + g) := by
  by_cases hfg : f + g = 0
  · simp [hfg]
  · exact (RatFunc.intDegree_add_le hfg).trans (max_le (show f.intDegree ≤ 0 from hf) hg)

theorem isStrictlyProperEntry_add {f g : RatFunc ℝ}
    (hf : IsStrictlyProperEntry f) (hg : IsStrictlyProperEntry g) :
    IsStrictlyProperEntry (f + g) := by
  by_cases hfg : f + g = 0
  · exact Or.inl hfg
  · right
    rcases hf with rfl | hf <;> rcases hg with rfl | hg
    · simp at hfg
    · simpa using hg
    · simpa using hf
    · exact (RatFunc.intDegree_add_le hfg).trans_lt (max_lt hf hg)

theorem isProperEntry_mul {f g : RatFunc ℝ} (hf : IsProperEntry f) (hg : IsProperEntry g) :
    IsProperEntry (f * g) := by
  by_cases hfg : f * g = 0
  · simp [hfg]
  · have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg
    have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg
    rw [IsProperEntry, RatFunc.intDegree_mul hf0 hg0]
    linarith [show f.intDegree ≤ 0 from hf, show g.intDegree ≤ 0 from hg]

theorem isStrictlyProperEntry_mul_proper {f g : RatFunc ℝ}
    (hf : IsStrictlyProperEntry f) (hg : IsProperEntry g) :
    IsStrictlyProperEntry (f * g) := by
  by_cases hfg : f * g = 0
  · exact Or.inl hfg
  · right
    have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg
    have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg
    rcases hf with rfl | hf
    · simp at hf0
    · rw [RatFunc.intDegree_mul hf0 hg0]
      linarith [show g.intDegree ≤ 0 from hg]

theorem isProperEntry_mul_strictlyProper {f g : RatFunc ℝ}
    (hf : IsProperEntry f) (hg : IsStrictlyProperEntry g) :
    IsStrictlyProperEntry (f * g) := by
  rw [mul_comm]; exact isStrictlyProperEntry_mul_proper hg hf

theorem intDegree_one_add_strictlyProper {f : RatFunc ℝ} (hf : IsStrictlyProperEntry f) :
    1 + f ≠ 0 ∧ (1 + f).intDegree = 0 := by
  rcases hf with rfl | hlt
  · simp
  · have hne : 1 + f ≠ 0 := by
      intro h0
      have hf1 : f = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hf1, RatFunc.intDegree_neg, RatFunc.intDegree_one] at hlt
      omega
    have heq : (1 + f).intDegree = 0 := by
      rw [RatFunc.intDegree_add hne, RatFunc.num_one, RatFunc.denom_one, one_mul, one_mul]
      have hnat : f.num.natDegree < f.denom.natDegree := by
        rw [RatFunc.intDegree] at hlt
        omega
      have hdeg : (f.denom + f.num).natDegree = f.denom.natDegree :=
        Polynomial.natDegree_add_eq_left_of_natDegree_lt hnat
      rw [hdeg, sub_self]
    exact ⟨hne, heq⟩

theorem isProper_zero : IsProper (0 : Matrix p m (RatFunc ℝ)) := fun _ _ ↦ isProperEntry_zero

theorem isStrictlyProper_zero : IsStrictlyProper (0 : Matrix p m (RatFunc ℝ)) :=
  fun _ _ ↦ isStrictlyProperEntry_zero

theorem isProper_one [DecidableEq p] : IsProper (1 : Matrix p p (RatFunc ℝ)) := fun i j ↦ by
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem isProper_neg {F : Matrix p m (RatFunc ℝ)} (hF : IsProper F) : IsProper (-F) :=
  fun i j ↦ isProperEntry_neg (hF i j)

theorem isStrictlyProper_neg {F : Matrix p m (RatFunc ℝ)} (hF : IsStrictlyProper F) :
    IsStrictlyProper (-F) := fun i j ↦ isStrictlyProperEntry_neg (hF i j)

theorem isProper_add {F G : Matrix p m (RatFunc ℝ)} (hF : IsProper F) (hG : IsProper G) :
    IsProper (F + G) := fun i j ↦ isProperEntry_add (hF i j) (hG i j)

theorem isProper_sub {F G : Matrix p m (RatFunc ℝ)} (hF : IsProper F) (hG : IsProper G) :
    IsProper (F - G) := by
  rw [sub_eq_add_neg]; exact isProper_add hF (isProper_neg hG)

theorem isStrictlyProper_add {F G : Matrix p m (RatFunc ℝ)}
    (hF : IsStrictlyProper F) (hG : IsStrictlyProper G) :
    IsStrictlyProper (F + G) := fun i j ↦ isStrictlyProperEntry_add (hF i j) (hG i j)

theorem isStrictlyProper_sub {F G : Matrix p m (RatFunc ℝ)}
    (hF : IsStrictlyProper F) (hG : IsStrictlyProper G) :
    IsStrictlyProper (F - G) := by
  rw [sub_eq_add_neg]; exact isStrictlyProper_add hF (isStrictlyProper_neg hG)

theorem isProper_mul [Fintype q] {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : IsProper F) (hG : IsProper G) : IsProper (F * G) := by
  classical
  intro i j
  rw [Matrix.mul_apply]
  induction (Finset.univ : Finset q) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact isProperEntry_add (isProperEntry_mul (hF i k) (hG k j)) ih

theorem isStrictlyProper_mul_isProper [Fintype q]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : IsStrictlyProper F) (hG : IsProper G) : IsStrictlyProper (F * G) := by
  classical
  intro i j
  rw [Matrix.mul_apply]
  induction (Finset.univ : Finset q) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact isStrictlyProperEntry_add (isStrictlyProperEntry_mul_proper (hF i k) (hG k j)) ih

theorem isProper_mul_isStrictlyProper [Fintype q]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : IsProper F) (hG : IsStrictlyProper G) : IsStrictlyProper (F * G) := by
  classical
  intro i j
  rw [Matrix.mul_apply]
  induction (Finset.univ : Finset q) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact isStrictlyProperEntry_add (isProperEntry_mul_strictlyProper (hF i k) (hG k j)) ih

theorem isStrictlyProper_transferMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) [Fintype n] [DecidableEq n] :
    IsStrictlyProper (transferMatrix A B C) := by
  by_cases hn : IsEmpty n
  · intro i j
    have h0 : transferMatrix A B C i j = 0 := by
      rw [transferMatrix_def]; simp [Matrix.mul_apply]
    rw [h0]; exact isStrictlyProperEntry_zero
  · rw [not_isEmpty_iff] at hn
    intro i j
    rw [isStrictlyProperEntry_iff_degree_lt, transferMatrix_eq_charPolyNum_div_charpoly]
    set a := charPolyNumMatrix A B C i j
    set b := A.charpoly
    have hb_ne : b ≠ 0 := A.charpoly_monic.ne_zero
    have hdeg_b : b.degree = Fintype.card n := by
      rw [Polynomial.degree_eq_natDegree hb_ne, A.charpoly_natDegree_eq_dim]
    have hdeg_a_lt : a.degree < b.degree := by
      set M_poly : Matrix n n ℝ[X] :=
        (Polynomial.X : Polynomial ℝ) • (1 : Matrix n n ℝ[X]) - A.map Polynomial.C
      have hadj_deg : ∀ r c : n, (M_poly.adjugate r c).degree < b.degree := by
        intro r c
        rw [hdeg_b, Matrix.adjugate_apply, Matrix.det_apply]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (Fintype.card n))).2 fun σ _ ↦ ?_
        have hdeg_smul : (Equiv.Perm.sign σ • ∏ k : n,
            M_poly.updateRow c (Pi.single r 1) (σ k) k).degree ≤
            (∏ k : n, M_poly.updateRow c (Pi.single r 1) (σ k) k).degree := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
            simp [hs, Units.smul_def]
        refine hdeg_smul.trans_lt ?_
        let k₀ := σ.symm c
        have hk₀ : σ k₀ = c := σ.apply_symm_apply c
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        have hfirst : (M_poly.updateRow c (Pi.single r 1) (σ k₀) k₀).degree ≤ 0 := by
          rw [hk₀, Matrix.updateRow_self]
          by_cases hk0r : k₀ = r <;> simp [hk0r]
        have hrest : (∏ k ∈ Finset.univ.erase k₀,
            M_poly.updateRow c (Pi.single r 1) (σ k) k).degree ≤
            ((Fintype.card n - 1 : ℕ) : WithBot ℕ) := by
          refine (Polynomial.degree_prod_le _ _).trans ?_
          have hle1 : ∀ k ∈ Finset.univ.erase k₀,
              (M_poly.updateRow c (Pi.single r 1) (σ k) k).degree ≤ 1 := by
            intro k hk
            have hne : σ k ≠ c := fun h ↦ by
              rw [Finset.mem_erase] at hk
              exact hk.1 (σ.injective (h.trans hk₀.symm))
            rw [Matrix.updateRow_ne hne]
            by_cases hσkk : σ k = k
            · simp only [M_poly, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
                hσkk, smul_eq_mul, mul_one, Matrix.map_apply]
              exact (Polynomial.degree_sub_le _ _).trans
                (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans zero_le_one))
            · simp only [M_poly, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hσkk,
                smul_zero, zero_sub, Matrix.map_apply, Polynomial.degree_neg]
              exact Polynomial.degree_C_le.trans zero_le_one
          calc ∑ k ∈ Finset.univ.erase k₀, _ ≤ ∑ _k ∈ Finset.univ.erase k₀, (1 : WithBot ℕ) :=
                Finset.sum_le_sum hle1
            _ = ((Finset.univ.erase k₀).card : WithBot ℕ) := by simp
            _ = ((Fintype.card n - 1 : ℕ) : WithBot ℕ) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ]
        have hcard_pos : 0 < Fintype.card n := Fintype.card_pos
        calc _ ≤ (0 : WithBot ℕ) + ((Fintype.card n - 1 : ℕ) : WithBot ℕ) := add_le_add hfirst hrest
          _ = ((Fintype.card n - 1 : ℕ) : WithBot ℕ) := zero_add _
          _ < (Fintype.card n : WithBot ℕ) := by exact_mod_cast Nat.sub_lt hcard_pos zero_lt_one
      simp only [a, charPolyNumMatrix, Matrix.mul_apply, Matrix.map_apply]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (by rw [hdeg_b]; exact WithBot.bot_lt_coe _)).2 fun k _ ↦ ?_
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      have h1 : (∑ x : n, Polynomial.C (C i x) * M_poly.adjugate x k).degree < b.degree := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (by rw [hdeg_b]; exact WithBot.bot_lt_coe _)).2 fun x _ ↦ ?_
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        have hCdeg : (Polynomial.C (C i x)).degree ≤ 0 := Polynomial.degree_C_le
        calc (Polynomial.C (C i x)).degree + (M_poly.adjugate x k).degree
            ≤ 0 + (M_poly.adjugate x k).degree := add_le_add hCdeg le_rfl
          _ = (M_poly.adjugate x k).degree := zero_add _
          _ < b.degree := hadj_deg x k
      have hBdeg : (Polynomial.C (B k j)).degree ≤ 0 := Polynomial.degree_C_le
      calc _ ≤ (∑ x : n, Polynomial.C (C i x) * M_poly.adjugate x k).degree + 0 :=
            add_le_add le_rfl hBdeg
        _ = _ := add_zero _
        _ < b.degree := h1
    by_cases ha : a = 0
    · simp only [ha, map_zero, zero_div, RatFunc.num_zero, RatFunc.denom_zero,
        Polynomial.degree_zero, Polynomial.degree_one]
      exact WithBot.bot_lt_coe 0
    · set z : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) a / algebraMap ℝ[X] (RatFunc ℝ) b
      have hnd : z.num * b = a * z.denom :=
        (RatFunc.num_mul_eq_mul_denom_iff hb_ne).mpr rfl
      have hnum0 : z.num ≠ 0 := RatFunc.num_ne_zero (div_ne_zero (RatFunc.algebraMap_ne_zero ha)
        (RatFunc.algebraMap_ne_zero hb_ne))
      have hdeg_eq := congrArg Polynomial.degree hnd
      rw [Polynomial.degree_mul, Polynomial.degree_mul, Polynomial.degree_eq_natDegree hnum0,
        Polynomial.degree_eq_natDegree hb_ne, Polynomial.degree_eq_natDegree ha,
        Polynomial.degree_eq_natDegree z.denom_ne_zero] at hdeg_eq
      rw [Polynomial.degree_eq_natDegree ha, Polynomial.degree_eq_natDegree hb_ne] at hdeg_a_lt
      rw [Polynomial.degree_eq_natDegree hnum0, Polynomial.degree_eq_natDegree z.denom_ne_zero]
      norm_cast at hdeg_eq hdeg_a_lt ⊢
      omega

theorem memRH2_transferMatrix_of_isHurwitzStable (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) [Fintype n] [DecidableEq n] (hA : A.IsHurwitzStable) :
    MemRH2 (transferMatrix A B C) := by
  refine ⟨isStrictlyProper_transferMatrix A B C, fun i j s hs ↦ ?_⟩
  refine evalEntry_denom_dvd (transferMatrix_denom_dvd_charpoly A B C i j) fun h0 ↦ ?_
  have haev : Polynomial.aeval s A.charpoly = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact h0
  linarith [Matrix.isHurwitzStable_iff.mp hA s haev]

end ProperAndStability

end Papers.arxiv_2211_16291
