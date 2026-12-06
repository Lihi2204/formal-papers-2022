module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "On the Irreducibility of
   the Krawtchouck Polynomials", arXiv:2212.07539, https://arxiv.org/abs/2212.07539. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FaltingsMordell.HyperellipticCurve
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2212_07539.Parity

import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz
import TauCeti.FieldTheory.GaloisGroups.Discriminant.Basic
import TauCeti.GroupTheory.Perm.Recognition
import TauCeti.RingTheory.Polynomial.Resultant.RootCoordinates

/-!
# Cubic Underlying Krawtchouk Specializations: Elliptic and Hyperelliptic Curves

Arithmetic of the degree-`3` underlying binary Krawtchouk polynomials `K_3^{(δ, t)}(x)`
(`δ ∈ {0, 1}`): depressed cubics, birational equivalence with `E_0` and `E_1` yielding infinitely
many reducible rational specializations under standard Lean axioms, genus-`2` discriminant curves
yielding Faltings finiteness of `A_3`-specializations, and small-height point verifications.

## Main declarations
* `depressedCubic`, `cubicTraceShift`, `leadingCoeff_inv_smul_underlyingKrawtchouk_three_comp`,
  `irreducible_underlyingKrawtchouk_three_iff_depressedCubic`,
  `isSquare_discr_underlyingKrawtchouk_three_iff_depressedCubic`,
  `surjective_galActionHom_underlyingKrawtchouk_three_iff_depressedCubic`,
  `not_irreducible_underlyingKrawtchouk_three_iff_exists_root`.
* `weierstrassCurveE`, `weierstrassToCubicMap`, `cubicToWeierstrassMap`,
  `bijOn_weierstrassBirationalOpen`, `finite_compl_weierstrassBirationalOpen`,
  `finite_compl_cubicBirationalOpen`, `infinite_point_weierstrassCurveE`,
  `infinite_not_irreducible_underlyingKrawtchouk_three`.
* `discriminantSextic`, `discr_depressedCubic`, `discr_underlyingKrawtchouk_three`,
  `squarefree_discriminantSextic`, `genus_hyperellipticCurve_discriminantSextic`,
  `surjective_galActionHom_iff_not_isSquare_discr_of_cubic`,
  `range_galActionHom_eq_alternatingGroup_iff_isSquare_discr_of_cubic`,
  `finite_affineHyperellipticPoints_discriminantSextic`,
  `finite_irreducible_not_surjective_galActionHom_underlyingKrawtchouk_three`.
* `not_eval_discriminantSextic_zero_and_irreducible_six`, `_fourteen`,
  `not_eval_discriminantSextic_one_and_irreducible_twelve`, `repairedHyperellipticPoints_zero`,
  `repairedHyperellipticPoints_one`.

## Source correspondence
Example `4.0.4` of John Cullinan, *"On the Irreducibility of the Krawtchouck Polynomials"*
(`arXiv:2212.07539v1`, `main.tex`, lines 624–648).

## Formalization notes
In `main.tex` lines 644–645, the `δ = 0` and `δ = 1` labels on the two five-point lists are
transposed: `not_eval_discriminantSextic_zero_and_irreducible_six`,
`not_eval_discriminantSextic_zero_and_irreducible_fourteen`, and
`not_eval_discriminantSextic_one_and_irreducible_twelve` refute the printed labels, while
`repairedHyperellipticPoints_zero` and `repairedHyperellipticPoints_one` verify the swapped lists.
-/

public section

namespace Papers.arxiv_2212_07539
open Finset Polynomial
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-! ### 1. Depressed Cubics of `K_3^{(δ, t)}(x)` -/
/-- Monic depressed cubic obtained from `underlyingKrawtchouk 3 δ t` by shifting and scaling. -/
noncomputable def depressedCubic (δ : Fin 2) (t : ℚ) : ℚ[X] :=
  if δ = 0 then X ^ 3 + C (-15 / 8 * t ^ 2 + 95 / 8 * t - 131 / 6) * X +
      C (-5 / 8 * t ^ 3 + 55 / 8 * t ^ 2 - 325 / 12 * t + 965 / 27)
  else X ^ 3 + C (-21 / 8 * t ^ 2 + 175 / 8 * t - 637 / 12) * X +
      C (-7 / 8 * t ^ 3 + 105 / 8 * t ^ 2 - 833 / 12 * t + 3305 / 27)
/-- Definitional expansion of `depressedCubic`. -/
theorem depressedCubic_def (δ : Fin 2) (t : ℚ) : depressedCubic δ t = if δ = 0 then X ^ 3 +
    C (-15 / 8 * t ^ 2 + 95 / 8 * t - 131 / 6) * X +
      C (-5 / 8 * t ^ 3 + 55 / 8 * t ^ 2 - 325 / 12 * t + 965 / 27)
  else X ^ 3 + C (-21 / 8 * t ^ 2 + 175 / 8 * t - 637 / 12) * X +
      C (-7 / 8 * t ^ 3 + 105 / 8 * t ^ 2 - 833 / 12 * t + 3305 / 27) := by rfl
/-- Explicit depressed cubic for `δ = 0`. -/
@[simp] theorem depressedCubic_zero (t : ℚ) : depressedCubic 0 t = X ^ 3 +
    C (-15 / 8 * t ^ 2 + 95 / 8 * t - 131 / 6) * X +
      C (-5 / 8 * t ^ 3 + 55 / 8 * t ^ 2 - 325 / 12 * t + 965 / 27) := by simp [depressedCubic_def]
/-- Explicit depressed cubic for `δ = 1`. -/
@[simp] theorem depressedCubic_one (t : ℚ) : depressedCubic 1 t = X ^ 3 +
    C (-21 / 8 * t ^ 2 + 175 / 8 * t - 637 / 12) * X + C (-7 / 8 * t ^ 3 +
      105 / 8 * t ^ 2 - 833 / 12 * t + 3305 / 27) := by simp [depressedCubic_def]
private theorem fin2_cases (δ : Fin 2) : δ = 0 ∨ δ = 1 := by fin_cases δ <;> decide
/-- `depressedCubic δ t` is monic for every `δ` and `t`. -/
theorem monic_depressedCubic (δ : Fin 2) (t : ℚ) : (depressedCubic δ t).Monic := by
  rcases fin2_cases δ with rfl | rfl <;> [rw [depressedCubic_zero]; rw [depressedCubic_one]] <;>
    exact (by rw [add_assoc]; exact monic_X_pow_add (by compute_degree!))
/-- `depressedCubic δ t` has degree `3` for every `δ` and `t`. -/
@[simp] theorem natDegree_depressedCubic (δ : Fin 2) (t : ℚ) :
    (depressedCubic δ t).natDegree = 3 := by
  rcases fin2_cases δ with rfl | rfl <;> [rw [depressedCubic_zero]; rw [depressedCubic_one]] <;>
    compute_degree!
/-- The linear trace shift `b_2 / (3 b_3)` eliminating the quadratic term of `K_3^{(δ, t)}(x)`. -/
def cubicTraceShift (δ : Fin 2) (t : ℚ) : ℚ :=
  if δ = 0 then 10 / 3 - 5 / 4 * t else 35 / 6 - 7 / 4 * t
/-- Definitional expansion of `cubicTraceShift`. -/
theorem cubicTraceShift_def (δ : Fin 2) (t : ℚ) : cubicTraceShift δ t = if δ = 0 then
    10 / 3 - 5 / 4 * t else 35 / 6 - 7 / 4 * t := by rfl
section
attribute [local instance] TauCeti.moduleNNRat
private theorem rc_succ (a : ℚ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * (a - n) / (n + 1) := by
  have h := Ring.choose_smul_choose a (Nat.le_add_right n 1)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul] at h
  push_cast at h; rw [eq_div_iff (Nat.cast_add_one_ne_zero n)]; linear_combination h
private theorem comp_X_sq_inj {p q : ℚ[X]} (h : p.comp (X ^ 2) = q.comp (X ^ 2)) : p = q := by
  ext j; have hc (r : ℚ[X]) : (r.comp (X ^ 2)).coeff (2 * j) = r.coeff j := by
    rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff, Finset.sum_eq_single j] <;>
      [simp [← pow_mul]; (intro i _ hij; simp [← pow_mul, show 2 * j ≠ 2 * i by omega]);
       (intro hj; simp [notMem_support_iff.mp hj])]
  simpa [hc] using congrArg (fun r : ℚ[X] ↦ r.coeff (2 * j)) h
private theorem uk30_eq (t : ℚ) : underlyingKrawtchouk 3 0 t = C (4 / 45 : ℚ) * X ^ 3 +
    C (8 / 9 - t / 3) * X ^ 2 + C (t ^ 2 / 4 - 7 / 6 * t + 46 / 45) * X +
      C (-t ^ 3 / 48 + t ^ 2 / 8 - t / 6) := by
  apply comp_X_sq_inj; rw [underlyingKrawtchouk_zero_comp_sq]; refine Polynomial.funext fun _ ↦ ?_
  simp [eval_binaryKrawtchouk, krawtchoukEval_def, Finset.sum_range_succ]; norm_num
  simp only [rc_succ, Ring.choose_one_right]; ring
private theorem uk31_eq (t : ℚ) : underlyingKrawtchouk 3 1 t = C (-8 / 315 : ℚ) * X ^ 3 +
    C (2 / 15 * t - 4 / 9) * X ^ 2 + C (-t ^ 2 / 6 + t - 56 / 45) * X +
      C (t ^ 3 / 24 - t ^ 2 / 3 + 7 / 10 * t - 2 / 7) := by
  apply comp_X_sq_inj; apply mul_left_cancel₀ (X_ne_zero : (X : ℚ[X]) ≠ 0)
  rw [X_mul_underlyingKrawtchouk_one_comp_sq]; refine Polynomial.funext fun _ ↦ ?_
  simp [eval_binaryKrawtchouk, krawtchoukEval_def, Finset.sum_range_succ]; norm_num
  simp only [rc_succ, Ring.choose_one_right]; ring
end
/-- Shifting `underlyingKrawtchouk 3 δ t` and dividing by `leadingCoeff` gives `depressedCubic`. -/
theorem leadingCoeff_inv_smul_underlyingKrawtchouk_three_comp (δ : Fin 2) (t : ℚ) :
    (underlyingKrawtchouk 3 δ t).leadingCoeff⁻¹ •
        (underlyingKrawtchouk 3 δ t).comp (X - C (cubicTraceShift δ t)) = depressedCubic δ t := by
  rw [leadingCoeff_underlyingKrawtchouk]; rcases fin2_cases δ with rfl | rfl <;>
    refine Polynomial.funext fun _ ↦ ?_
  · rw [uk30_eq, cubicTraceShift_def, depressedCubic_zero]
    simp [show (2 * 3 : ℕ).factorial = 720 by rfl]; ring
  · rw [uk31_eq, cubicTraceShift_def, depressedCubic_one]
    simp [show (1 : Fin 2) ≠ 0 by decide, show (2 * 3 + 1 : ℕ).factorial = 5040 by rfl]; ring
private noncomputable def linComp (a b : ℚ) (ha : a ≠ 0) : ℚ[X] ≃+* ℚ[X] where
  toFun p := p.comp (C a * X + C b); invFun p := p.comp (C a⁻¹ * (X - C b))
  left_inv p := by dsimp only; rw [comp_assoc]; exact
    (congrArg p.comp <| Polynomial.funext fun _ ↦ by simp; field_simp; ring).trans comp_X
  right_inv p := by dsimp only; rw [comp_assoc]; exact
    (congrArg p.comp <| Polynomial.funext fun _ ↦ by simp; field_simp).trans comp_X
  map_mul' _ _ := mul_comp _ _ _; map_add' _ _ := add_comp
private theorem irred_lin {q : ℚ[X]} {c a b : ℚ} (hc : c ≠ 0) (ha : a ≠ 0) :
    Irreducible (C c * q.comp (C a * X + C b)) ↔ Irreducible q :=
  (Associated.irreducible_iff (associated_unit_mul_left _ _ (isUnit_C.mpr hc.isUnit))).trans
    (MulEquiv.irreducible_iff (linComp a b ha).toMulEquiv)
/-- `underlyingKrawtchouk 3 δ t` is irreducible over `ℚ` iff `depressedCubic δ t` is. -/
theorem irreducible_underlyingKrawtchouk_three_iff_depressedCubic (δ : Fin 2) (t : ℚ) :
    Irreducible (underlyingKrawtchouk 3 δ t) ↔ Irreducible (depressedCubic δ t) := by
  rw [← leadingCoeff_inv_smul_underlyingKrawtchouk_three_comp, ← C_mul',
    show X - C (cubicTraceShift δ t) = C 1 * X + C (-cubicTraceShift δ t) by simp [sub_eq_add_neg]]
  exact (irred_lin (inv_ne_zero (leadingCoeff_ne_zero.mpr (underlyingKrawtchouk_ne_zero 3 δ t)))
    one_ne_zero).symm
private theorem discr_uk3_eq_dep (δ : Fin 2) (t : ℚ) : (underlyingKrawtchouk 3 δ t).discr =
    ((underlyingKrawtchouk 3 δ t).leadingCoeff ^ 2) ^ 2 * (depressedCubic δ t).discr := by
  have hlc := leadingCoeff_ne_zero.mpr (underlyingKrawtchouk_ne_zero 3 δ t)
  have h := congrArg Polynomial.discr (leadingCoeff_inv_smul_underlyingKrawtchouk_three_comp δ t)
  rw [← C_mul', TauCeti.discr_C_mul _ (inv_ne_zero hlc),
    show X - C (cubicTraceShift δ t) = X + C (-cubicTraceShift δ t) by simp [sub_eq_add_neg],
    discr_comp_X_add_C, natDegree_comp, natDegree_underlyingKrawtchouk, natDegree_X_add_C] at h
  linear_combination (underlyingKrawtchouk 3 δ t).leadingCoeff ^ 4 * h -
    (underlyingKrawtchouk 3 δ t).discr * (by rw [← mul_pow, mul_inv_cancel₀ hlc, one_pow] :
      (underlyingKrawtchouk 3 δ t).leadingCoeff ^ 4 *
        (underlyingKrawtchouk 3 δ t).leadingCoeff⁻¹ ^ 4 = 1)
/-- `(underlyingKrawtchouk 3 δ t).discr` is a square in `ℚ` iff `(depressedCubic δ t).discr` is. -/
theorem isSquare_discr_underlyingKrawtchouk_three_iff_depressedCubic (δ : Fin 2) (t : ℚ) :
    IsSquare (underlyingKrawtchouk 3 δ t).discr ↔ IsSquare (depressedCubic δ t).discr := by
  rw [discr_uk3_eq_dep]; set u := (underlyingKrawtchouk 3 δ t).leadingCoeff ^ 2
  have hu : u ≠ 0 := pow_ne_zero 2 (leadingCoeff_ne_zero.mpr (underlyingKrawtchouk_ne_zero 3 δ t))
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨u⁻¹ * r, by rw [← mul_right_inj' (pow_ne_zero 2 hu), hr]; field_simp [hu]⟩,
    fun ⟨s, hs⟩ ↦ ⟨u * s, by rw [hs]; ring⟩⟩
private theorem surjective_galActionHom_C_mul_comp_sub {p : ℚ[X]} (hp : p ≠ 0) {c s : ℚ}
    (hc : c ≠ 0) : Function.Surjective (Gal.galActionHom (C c * p.comp (X - C s)) ℂ) ↔
      Function.Surjective (Gal.galActionHom p ℂ) := by
  classical set r := p.comp (X - C s); set q := C c * r
  have hinv : r.comp (X + C s) = p := by simp [r, comp_assoc]
  have hr_ne : r ≠ 0 := fun h0 ↦ hp (by simpa [h0] using hinv.symm)
  have hq_ne : q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hr_ne
  have hqr : q ∣ r :=
    ⟨C c⁻¹, by dsimp [q]; rw [mul_right_comm, ← C_mul, mul_inv_cancel₀ hc, map_one, one_mul]⟩
  have h1 := le_antisymm (Fintype.card_le_of_surjective _ (Gal.restrictDvd_surjective hqr hr_ne))
    (Fintype.card_le_of_surjective _ (Gal.restrictDvd_surjective (dvd_mul_left r (C c)) hq_ne))
  have h2 := le_antisymm
    (hinv ▸ Fintype.card_le_of_surjective _ (Gal.restrictComp_surjective r (X + C s) (by simp)))
    (Fintype.card_le_of_surjective _ (Gal.restrictComp_surjective p (X - C s) (by simp)))
  have hroot {z : ℂ} : z ∈ q.rootSet ℂ ↔ z - algebraMap ℚ ℂ s ∈ p.rootSet ℂ := by
    simp only [mem_rootSet_of_ne hq_ne, mem_rootSet_of_ne hp, q, r, aeval_mul, aeval_C, aeval_comp,
      map_sub, aeval_X, mul_eq_zero, map_eq_zero, hc, false_or]
  let eRoot : q.rootSet ℂ ≃ p.rootSet ℂ := ⟨fun z ↦ ⟨(z : ℂ) - algebraMap ℚ ℂ s, hroot.mp z.2⟩,
    fun w ↦ ⟨(w : ℂ) + algebraMap ℚ ℂ s, hroot.mpr (by simp)⟩,
    fun _ ↦ Subtype.ext (by ring), fun _ ↦ Subtype.ext (by ring)⟩
  have hbij (f : ℚ[X]) : Function.Surjective (Gal.galActionHom f ℂ) ↔ Fintype.card f.Gal =
      Fintype.card (Equiv.Perm (f.rootSet ℂ)) := ⟨fun hs ↦ Fintype.card_of_bijective
    ⟨Gal.galActionHom_injective f ℂ, hs⟩, fun hc ↦ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Gal.galActionHom_injective f ℂ, hc⟩).2⟩
  rw [hbij q, hbij p, h1.trans h2, Fintype.card_congr (Equiv.permCongr eRoot)]
/-- `Gal(K_3^{(δ, t)} / ℚ)` surjects onto `Perm` iff `Gal(depressedCubic δ t / ℚ)` does. -/
theorem surjective_galActionHom_underlyingKrawtchouk_three_iff_depressedCubic (δ : Fin 2) (t : ℚ) :
    Function.Surjective (Gal.galActionHom (underlyingKrawtchouk 3 δ t) ℂ) ↔
      Function.Surjective (Gal.galActionHom (depressedCubic δ t) ℂ) := by
  rw [← leadingCoeff_inv_smul_underlyingKrawtchouk_three_comp, ← C_mul']
  exact (surjective_galActionHom_C_mul_comp_sub (underlyingKrawtchouk_ne_zero 3 δ t)
    (inv_ne_zero (leadingCoeff_ne_zero.mpr (underlyingKrawtchouk_ne_zero 3 δ t)))).symm
/-! ### 2. Weierstrass Elliptic Curves `E_0` and `E_1` and Infinitely Many Reducible Values -/
private theorem not_irreducible_of_eval_eq_zero {p : ℚ[X]} (hdeg : p.natDegree = 3) {x : ℚ}
    (hx : p.eval x = 0) : ¬ Irreducible p := fun hirr ↦ by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hx; rcases hirr.isUnit_or_isUnit hq with hu | hu
  · exact absurd (natDegree_eq_zero_of_isUnit hu) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
  · have hd := congrArg natDegree hq
    rw [hdeg, natDegree_mul (X_sub_C_ne_zero x) hu.ne_zero, natDegree_X_sub_C,
      natDegree_eq_zero_of_isUnit hu] at hd; omega
/-- `underlyingKrawtchouk 3 δ t` is reducible over `ℚ` iff `depressedCubic δ t` has a root. -/
theorem not_irreducible_underlyingKrawtchouk_three_iff_exists_root (δ : Fin 2) (t : ℚ) :
    ¬ Irreducible (underlyingKrawtchouk 3 δ t) ↔ ∃ x : ℚ, (depressedCubic δ t).eval x = 0 := by
  rw [irreducible_underlyingKrawtchouk_three_iff_depressedCubic]
  exact ⟨fun h ↦ by_contra fun hn ↦ h (irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_depressedCubic]; decide) fun x hx ↦ hn ⟨x, hx⟩),
    fun ⟨x, hx⟩ ↦ not_irreducible_of_eval_eq_zero (natDegree_depressedCubic δ t) hx⟩
/-- The Weierstrass curve `E_0 : y^2 + xy + y = x^3 - x^2 - 62705x + 5793697` over `ℚ`. -/
def weierstrassCurveE0 : WeierstrassCurve ℚ := ⟨1, -1, 1, -62705, 5793697⟩
/-- Definitional expansion of `weierstrassCurveE0`. -/
theorem weierstrassCurveE0_def : weierstrassCurveE0 = ⟨1, -1, 1, -62705, 5793697⟩ := by rfl
/-- The Weierstrass curve `E_1 : y^2 + xy + y = x^3 - x^2 - 722882x + 185853889` over `ℚ`. -/
def weierstrassCurveE1 : WeierstrassCurve ℚ := ⟨1, -1, 1, -722882, 185853889⟩
/-- Definitional expansion of `weierstrassCurveE1`. -/
theorem weierstrassCurveE1_def : weierstrassCurveE1 = ⟨1, -1, 1, -722882, 185853889⟩ := by rfl
/-- Family `weierstrassCurveE δ` selecting `E_0` (`δ = 0`) and `E_1` (`δ = 1`). -/
def weierstrassCurveE (δ : Fin 2) : WeierstrassCurve ℚ :=
  if δ = 0 then weierstrassCurveE0 else weierstrassCurveE1
/-- Definitional expansion of `weierstrassCurveE`. -/
theorem weierstrassCurveE_def (δ : Fin 2) :
    weierstrassCurveE δ = if δ = 0 then weierstrassCurveE0 else weierstrassCurveE1 := by rfl
/-- `weierstrassCurveE 0` equals `weierstrassCurveE0`. -/
@[simp] theorem weierstrassCurveE_zero :
    weierstrassCurveE 0 = weierstrassCurveE0 := by simp [weierstrassCurveE_def]
/-- `weierstrassCurveE 1` equals `weierstrassCurveE1`. -/
@[simp] theorem weierstrassCurveE_one :
    weierstrassCurveE 1 = weierstrassCurveE1 := by simp [weierstrassCurveE_def]
/-- `weierstrassCurveE δ` is an elliptic curve over `ℚ` for each `δ : Fin 2`. -/
instance instIsEllipticWeierstrassCurveE (δ : Fin 2) : (weierstrassCurveE δ).IsElliptic :=
  (WeierstrassCurve.isElliptic_iff _).mpr <| IsUnit.mk0 _ <| by
    fin_cases δ <;> norm_num [weierstrassCurveE_def, weierstrassCurveE0_def,
      weierstrassCurveE1_def, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
/-- `weierstrassCurveE0` is an elliptic curve over `ℚ`. -/
instance instIsEllipticWeierstrassCurveE0 :
    weierstrassCurveE0.IsElliptic := weierstrassCurveE_zero ▸ instIsEllipticWeierstrassCurveE 0
/-- `weierstrassCurveE1` is an elliptic curve over `ℚ`. -/
instance instIsEllipticWeierstrassCurveE1 :
    weierstrassCurveE1.IsElliptic := weierstrassCurveE_one ▸ instIsEllipticWeierstrassCurveE 1
private structure BiratCoeff where
  (T X S : ℚ) (c3 c2 c1 hk b2 b1 b0 toU fromU : ℚ → ℚ) (toV fromXV : ℚ → ℚ → ℚ)
private def bC (δ : Fin 2) : BiratCoeff :=
  if δ = 0 then ⟨4, -2 / 3, 0, (fun k ↦ k ^ 3 - 15 / 8 * k - 5 / 8),
    (fun k ↦ -2 * k ^ 2 - 25 / 8 * k + 5 / 8), (-3 * ·), (5 / 8 - 73 / 8 * ·), (· ^ 2 - 16),
    (-73 / 4 * · - 25 / 2), (5 / 4 * · + 197 / 2), (-1 / 20 * · - 81 / 20), (-20 * · - 81),
    fun X Y ↦ -(2 * Y + X + 1) / 80, fun X V ↦ (-80 * V - X - 1) / 2⟩
  else ⟨2, 10 / 3, -7 / 9, (fun k ↦ k ^ 3 - 7 / 3 * k ^ 2 - 175 / 216 * k + 1015 / 1458),
    (fun k ↦ 10 * k ^ 2 - 301 / 72 * k - 595 / 162), (27 / 2 * ·), (595 / 162 - 1147 / 1224 * ·),
    (· ^ 2 - 46), (-1147 / 612 * · - 763 / 18), (595 / 81 * · + 613685 / 46818),
    (-81 / 9520 * · - 5263 / 9520), (fun U ↦ (-9520 * U - 5263) / 81),
    fun X Y ↦ -81 * (2 * Y + X + 1) / 38080, fun X V ↦ (-38080 / 81 * V - X - 1) / 2⟩
/-- Rational birational map `(X, Y) ↦ (t, x)` from `weierstrassCurveE δ` to `depressedCubic δ`. -/
def weierstrassToCubicMap (δ : Fin 2) (p : ℚ × ℚ) : ℚ × ℚ :=
  let C := bC δ; let U := C.toU p.1; let k := (-C.b1 U + C.toV p.1 p.2) / (2 * C.b2 U)
  let u := (-C.c2 k + (C.hk k + U * k ^ 2)) / (2 * C.c3 k); (C.T + u, C.X + (C.S + k) * u)
/-- Inverse rational birational map `(t, x) ↦ (X, Y)` to `weierstrassCurveE δ`. -/
def cubicToWeierstrassMap (δ : Fin 2) (q : ℚ × ℚ) : ℚ × ℚ :=
  let C := bC δ; let u := q.1 - C.T; let k := ((q.2 - C.X) - C.S * u) / u
  let U := ((2 * C.c3 k * u + C.c2 k) - C.hk k) / k ^ 2; let X := C.fromU U
  (X, C.fromXV X (2 * C.b2 U * k + C.b1 U))
/-- Zariski-open domain on `ℚ × ℚ` where `weierstrassToCubicMap δ` is regular and invertible. -/
def weierstrassBirationalOpen (δ : Fin 2) : Set (ℚ × ℚ) :=
  {p : ℚ × ℚ | let C := bC δ; let U := C.toU p.1
    let k := (-C.b1 U + C.toV p.1 p.2) / (2 * C.b2 U); C.b2 U ≠ 0 ∧ C.c3 k ≠ 0 ∧ k ≠ 0}
/-- Zariski-open domain on `ℚ × ℚ` where `cubicToWeierstrassMap δ` is regular and invertible. -/
def cubicBirationalOpen (δ : Fin 2) : Set (ℚ × ℚ) :=
  {q : ℚ × ℚ | let C := bC δ; let u := q.1 - C.T; let k := ((q.2 - C.X) - C.S * u) / u
    let U := ((2 * C.c3 k * u + C.c2 k) - C.hk k) / k ^ 2
    u ≠ 0 ∧ k ≠ 0 ∧ C.c3 k ≠ 0 ∧ C.b2 U ≠ 0}
private theorem b_eval_id (δ : Fin 2) (u k : ℚ) :
    (depressedCubic δ ((bC δ).T + u)).eval ((bC δ).X + ((bC δ).S + k) * u) =
      u * ((bC δ).c3 k * u ^ 2 + (bC δ).c2 k * u + (bC δ).c1 k) := by
  rcases fin2_cases δ with rfl | rfl <;> simp [bC] <;> ring
private theorem b_disc_id (δ : Fin 2) (U k : ℚ) :
    ((bC δ).hk k + U * k ^ 2) ^ 2 - ((bC δ).c2 k ^ 2 - 4 * (bC δ).c3 k * (bC δ).c1 k) =
      k ^ 2 * ((bC δ).b2 U * k ^ 2 + (bC δ).b1 U * k + (bC δ).b0 U) := by
  rcases fin2_cases δ with rfl | rfl <;> simp [bC] <;> ring
private theorem b_weier_iff (δ : Fin 2) (X Y : ℚ) : (weierstrassCurveE δ).toAffine.Equation X Y ↔
    (bC δ).toV X Y ^ 2 = (bC δ).b1 ((bC δ).toU X) ^ 2 - 4 * (bC δ).b2 ((bC δ).toU X) *
      (bC δ).b0 ((bC δ).toU X) := by
  rcases fin2_cases δ with rfl | rfl
  · rw [weierstrassCurveE_zero, weierstrassCurveE0_def, WeierstrassCurve.Affine.equation_iff]
    simp only [bC, ↓reduceIte]
    exact ⟨fun h ↦ by linear_combination (1 / 1600 : ℚ) * h, fun h ↦ by linear_combination 1600 * h⟩
  · rw [weierstrassCurveE_one, weierstrassCurveE1_def, WeierstrassCurve.Affine.equation_iff]
    simp only [bC, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact ⟨fun h ↦ by linear_combination (6561 / 362521600 : ℚ) * h,
      fun h ↦ by linear_combination (362521600 / 6561 : ℚ) * h⟩
private theorem b_uv_inv (δ : Fin 2) (X Y U V : ℚ) :
    ((bC δ).fromU ((bC δ).toU X) = X ∧ (bC δ).fromXV X ((bC δ).toV X Y) = Y) ∧
      ((bC δ).toU ((bC δ).fromU U) = U ∧
        (bC δ).toV ((bC δ).fromU U) ((bC δ).fromXV ((bC δ).fromU U) V) = V) := by
  rcases fin2_cases δ with rfl | rfl <;> simp only [bC, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    <;> exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
private theorem quad_of_lin_sq {a b c z w : ℚ} (ha : a ≠ 0) (hl : 2 * a * z + b = w)
    (hs : w ^ 2 = b ^ 2 - 4 * a * c) : a * z ^ 2 + b * z + c = 0 :=
  mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0) ha)
    (by linear_combination hs + (2 * a * z + b + w) * hl)
private theorem lin_div_id {a b w : ℚ} (ha : a ≠ 0) :
    2 * a * ((-b + w) / (2 * a)) + b = w ∧ (-b + (2 * a * w + b)) / (2 * a) = w :=
  ⟨by rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha)]; ring,
   by rw [show -b + (2 * a * w + b) = 2 * a * w by ring,
     mul_div_cancel_left₀ w (mul_ne_zero two_ne_zero ha)]⟩
/-- Forward birational map sends regular affine points of `E_δ` to roots of `depressedCubic δ`. -/
theorem weierstrassToCubicMap_spec (δ : Fin 2) {p : ℚ × ℚ}
    (heq : (weierstrassCurveE δ).toAffine.Equation p.1 p.2)
    (hopen : p ∈ weierstrassBirationalOpen δ) :
    (depressedCubic δ (weierstrassToCubicMap δ p).1).eval (weierstrassToCubicMap δ p).2 = 0 ∧
      weierstrassToCubicMap δ p ∈ cubicBirationalOpen δ ∧
      cubicToWeierstrassMap δ (weierstrassToCubicMap δ p) = p := by
  rcases p with ⟨X, Y⟩; rcases hopen with ⟨hB2, hc3, hk0⟩
  set C := bC δ; set U := C.toU X; set V := C.toV X Y; set k := (-C.b1 U + V) / (2 * C.b2 U)
  set y := C.hk k + U * k ^ 2; set u := (-C.c2 k + y) / (2 * C.c3 k)
  have hk_q := quad_of_lin_sq hB2 (lin_div_id hB2).1 ((b_weier_iff δ X Y).mp heq)
  have hu_q := quad_of_lin_sq hc3 (lin_div_id hc3).1 (show y ^ 2 = C.c2 k ^ 2 -
    4 * C.c3 k * C.c1 k by have hid := b_disc_id δ U k; rwa [hk_q, mul_zero, sub_eq_zero] at hid)
  have hu0 : u ≠ 0 := fun h0 ↦ hk0 ((by rcases fin2_cases δ with rfl | rfl <;> simp [C, bC] :
    C.c1 k = 0 ↔ k = 0).mp (by
    have hq := hu_q; rw [show (-C.c2 k + y) / (2 * C.c3 k) = u from rfl, h0] at hq; simpa using hq))
  have hw_r : ((C.S + k) * u - C.S * u) / u = k := by
    rw [show (C.S + k) * u - C.S * u = k * u by ring, mul_div_cancel_right₀ k hu0]
  have hU_r : (y - C.hk k) / k ^ 2 = U := by
    dsimp only [y]; rw [add_sub_cancel_left, mul_div_cancel_right₀ U (pow_ne_zero 2 hk0)]
  obtain ⟨⟨hX, hY⟩, _⟩ := b_uv_inv δ X Y 0 0
  refine ⟨by dsimp only [weierstrassToCubicMap]; rw [b_eval_id, hu_q, mul_zero], ?_, ?_⟩
  · dsimp only [cubicBirationalOpen, weierstrassToCubicMap, Set.mem_ofPred_eq]
    rw [add_sub_cancel_left, add_sub_cancel_left, hw_r, (lin_div_id hc3).1, hU_r]
    exact ⟨hu0, hk0, hc3, hB2⟩
  · dsimp only [cubicToWeierstrassMap, weierstrassToCubicMap]
    rw [add_sub_cancel_left, add_sub_cancel_left, hw_r, (lin_div_id hc3).1, hU_r,
      (lin_div_id hB2).1]; exact Prod.ext hX (by dsimp only; rw [hX]; exact hY)
/-- Inverse birational map sends open rational zeros of `depressedCubic δ` to `E_δ`. -/
theorem cubicToWeierstrassMap_spec (δ : Fin 2) {q : ℚ × ℚ}
    (heval : (depressedCubic δ q.1).eval q.2 = 0) (hopen : q ∈ cubicBirationalOpen δ) :
    (weierstrassCurveE δ).toAffine.Equation (cubicToWeierstrassMap δ q).1
        (cubicToWeierstrassMap δ q).2 ∧
      cubicToWeierstrassMap δ q ∈ weierstrassBirationalOpen δ ∧
      weierstrassToCubicMap δ (cubicToWeierstrassMap δ q) = q := by
  rcases q with ⟨t, x⟩; rcases hopen with ⟨hu0, hk0, hc3, hB2⟩; set C := bC δ; set u := t - C.T
  set w := (x - C.X) - C.S * u; set k := w / u; set y := 2 * C.c3 k * u + C.c2 k
  set U := (y - C.hk k) / k ^ 2; set V := 2 * C.b2 U * k + C.b1 U
  have ht : C.T + u = t := by dsimp only [u]; ring
  have hx : C.X + (C.S + k) * u = x := by
    rw [show (C.S + k) * u = C.S * u + k * u by ring, ← add_assoc, div_mul_cancel₀ w hu0]
    dsimp only [w]; ring
  have hu_q : C.c3 k * u ^ 2 + C.c2 k * u + C.c1 k = 0 :=
    (mul_eq_zero.mp ((b_eval_id δ u k).symm.trans (by rw [ht, hx, heval]))).resolve_left hu0
  have hy_r : C.hk k + U * k ^ 2 = y := by
    dsimp only [U]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hk0)]; ring
  have hk_q : C.b2 U * k ^ 2 + C.b1 U * k + C.b0 U = 0 := by
    have hid := b_disc_id δ U k; have hy_sq : y ^ 2 = C.c2 k ^ 2 - 4 * C.c3 k * C.c1 k := by
      dsimp only [y]; linear_combination 4 * C.c3 k * hu_q
    rw [hy_r, hy_sq, sub_self] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero 2 hk0)
  have hV_sq : V ^ 2 = C.b1 U ^ 2 - 4 * C.b2 U * C.b0 U := by
    dsimp only [V]; linear_combination 4 * C.b2 U * hk_q
  obtain ⟨_, hU, hV⟩ := b_uv_inv δ 0 0 U V
  refine ⟨by rw [b_weier_iff]; dsimp only [cubicToWeierstrassMap]; rwa [hU, hV], ?_, ?_⟩
  · dsimp only [weierstrassBirationalOpen, cubicToWeierstrassMap, Set.mem_ofPred_eq]
    rw [hU, hV, (lin_div_id hB2).2]; exact ⟨hB2, hc3, hk0⟩
  · dsimp only [weierstrassToCubicMap, cubicToWeierstrassMap]
    rw [hU, hV, (lin_div_id hB2).2, hy_r, (lin_div_id hc3).2, ht, hx]
/-- `weierstrassToCubicMap δ` and `cubicToWeierstrassMap δ` give a Zariski-open bijection. -/
theorem bijOn_weierstrassBirationalOpen (δ : Fin 2) : Set.BijOn (weierstrassToCubicMap δ)
    ({p : ℚ × ℚ | (weierstrassCurveE δ).toAffine.Equation p.1 p.2} ∩ weierstrassBirationalOpen δ)
    ({q : ℚ × ℚ | (depressedCubic δ q.1).eval q.2 = 0} ∩ cubicBirationalOpen δ) :=
  ⟨fun _ hp ↦ ⟨(weierstrassToCubicMap_spec δ hp.1 hp.2).1,
      (weierstrassToCubicMap_spec δ hp.1 hp.2).2.1⟩,
   fun _ hp₁ _ hp₂ h ↦ by rw [← (weierstrassToCubicMap_spec δ hp₁.1 hp₁.2).2.2,
     ← (weierstrassToCubicMap_spec δ hp₂.1 hp₂.2).2.2, h],
   fun q hq ↦ ⟨cubicToWeierstrassMap δ q, ⟨(cubicToWeierstrassMap_spec δ hq.1 hq.2).1,
     (cubicToWeierstrassMap_spec δ hq.1 hq.2).2.1⟩, (cubicToWeierstrassMap_spec δ hq.1 hq.2).2.2⟩⟩
private theorem finite_eval_zero {P : ℚ[X]} (hP : P ≠ 0) : {z : ℚ | P.eval z = 0}.Finite :=
  P.roots.toFinset.finite_toSet.subset fun _ hz ↦ Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hz)
private theorem finite_depressedCubic_of_finite_fst (δ : Fin 2) {T : Set ℚ} (hT : T.Finite) :
    {q : ℚ × ℚ | (depressedCubic δ q.1).eval q.2 = 0 ∧ q.1 ∈ T}.Finite :=
  (hT.biUnion fun t _ ↦ (finite_eval_zero (monic_depressedCubic δ t).ne_zero).image
    (t, ·)).subset fun ⟨_t, x⟩ ⟨hx, ht⟩ ↦ Set.mem_biUnion ht ⟨x, hx, rfl⟩
private theorem finite_poly3 {a b c d : ℚ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    {x : ℚ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0}.Finite := by
  let P : ℚ[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  have hP : P ≠ 0 := fun h0 ↦ by rcases h with h | h | h <;> first
    | exact h (by simpa [P] using congrArg (fun p : ℚ[X] ↦ p.coeff 3) h0)
    | exact h (by simpa [P] using congrArg (fun p : ℚ[X] ↦ p.coeff 2) h0)
    | exact h (by simpa [P] using congrArg (fun p : ℚ[X] ↦ p.coeff 1) h0)
  exact (finite_eval_zero hP).subset fun x (hx : _ = 0) ↦ by simpa [P] using hx
private theorem finite_bB2_bC3 (δ : Fin 2) :
    {U : ℚ | (bC δ).b2 U = 0}.Finite ∧ {k : ℚ | (bC δ).c3 k = 0}.Finite :=
  ⟨(finite_poly3 (a := 0) (b := 1) (c := 0) (d := if δ = 0 then -16 else -46)
    (Or.inr (Or.inl one_ne_zero))).subset fun U (hU : _ = 0) ↦ by
      rcases fin2_cases δ with rfl | rfl <;> simp [bC] at hU ⊢ <;> linarith,
   (finite_poly3 (a := 1) (b := if δ = 0 then 0 else -7 / 3)
    (c := if δ = 0 then -15 / 8 else -175 / 216) (d := if δ = 0 then -5 / 8 else 1015 / 1458)
    (Or.inl one_ne_zero)).subset fun k (hk : _ = 0) ↦ by
      rcases fin2_cases δ with rfl | rfl <;> simp [bC] at hk ⊢ <;> linarith⟩
/-- The complement of `weierstrassBirationalOpen δ` on `weierstrassCurveE δ` is finite. -/
theorem finite_compl_weierstrassBirationalOpen (δ : Fin 2) :
    ({p : ℚ × ℚ | (weierstrassCurveE δ).toAffine.Equation p.1 p.2} \
      weierstrassBirationalOpen δ).Finite := by
  have hS_Uk (k : ℚ) : {U : ℚ | (bC δ).b2 U * k ^ 2 + (bC δ).b1 U * k + (bC δ).b0 U = 0}.Finite :=
    (finite_poly3 (a := 0) (b := k ^ 2)
      (c := (if δ = 0 then -73 / 4 else -1147 / 612) * k + (if δ = 0 then 5 / 4 else 595 / 81))
      (d := (if δ = 0 then -16 else -46) * k ^ 2 + (if δ = 0 then -25 / 2 else -763 / 18) * k +
        (if δ = 0 then 197 / 2 else 613685 / 46818)) (by
      rcases eq_or_ne k 0 with rfl | hk; · right; right; fin_cases δ <;> norm_num
      · exact Or.inr (Or.inl (pow_ne_zero 2 hk)))).subset fun U (hU : _ = 0) ↦ by
      rcases fin2_cases δ with rfl | rfl <;> simp [bC] at hU ⊢ <;> linear_combination hU
  refine ((((finite_bB2_bC3 δ).1.union (((Set.finite_singleton 0).union
      (finite_bB2_bC3 δ).2).biUnion fun k _ ↦ hS_Uk k)).biUnion fun U _ ↦
      ((finite_poly3 (a := 0) (b := 1) (c := 0)
        (d := -((bC δ).b1 U ^ 2 - 4 * (bC δ).b2 U * (bC δ).b0 U))
        (Or.inr (Or.inl one_ne_zero))).subset fun V (hV : V ^ 2 = _) ↦ by
          simp only [Set.mem_ofPred_eq]; linarith :
          {V : ℚ | V ^ 2 = (bC δ).b1 U ^ 2 - 4 * (bC δ).b2 U * (bC δ).b0 U}.Finite).image
      fun V ↦ ((bC δ).fromU U, (bC δ).fromXV ((bC δ).fromU U) V))).subset fun ⟨X, Y⟩ ⟨heq, hn⟩ ↦ ?_
  set C := bC δ; set U := C.toU X; set V := C.toV X Y; have hV := (b_weier_iff δ X Y).mp heq
  obtain ⟨⟨hX, hY⟩, _⟩ := b_uv_inv δ X Y 0 0
  refine Set.mem_biUnion ?_ ⟨V, hV, Prod.ext hX (by dsimp only; rw [hX]; exact hY)⟩
  by_cases hB2 : C.b2 U = 0; · exact Or.inl hB2
  · have hn' : ¬ (C.c3 ((-C.b1 U + V) / (2 * C.b2 U)) ≠ 0 ∧ (-C.b1 U + V) / (2 * C.b2 U) ≠ 0) :=
      fun h ↦ hn ⟨hB2, h.1, h.2⟩
    rw [not_and_or, not_ne_iff, not_ne_iff] at hn'
    exact Or.inr (Set.mem_biUnion hn'.symm (quad_of_lin_sq hB2 (lin_div_id hB2).1 hV))
/-- The complement of `cubicBirationalOpen δ` on `{(t, x) | (depressedCubic δ t).eval x = 0}`
is finite. -/
theorem finite_compl_cubicBirationalOpen (δ : Fin 2) :
    ({q : ℚ × ℚ | (depressedCubic δ q.1).eval q.2 = 0} \ cubicBirationalOpen δ).Finite := by
  have hu0_fin : {u : ℚ | (bC δ).c3 0 * u ^ 2 + (bC δ).c2 0 * u + (bC δ).c1 0 = 0}.Finite :=
    (finite_poly3 (a := 0) (b := (bC δ).c3 0) (c := (bC δ).c2 0) (d := (bC δ).c1 0)
      (Or.inr (Or.inl (by fin_cases δ <;> norm_num [bC])))).subset
      fun u (hu : _ = 0) ↦ by simp; linarith
  let t4 (U : ℚ) : ℚ := let C := bC δ; let k := -C.b0 U / C.b1 U
    C.T + (C.hk k + U * k ^ 2 - C.c2 k) / (2 * C.c3 k)
  refine (finite_depressedCubic_of_finite_fst δ ((((Set.finite_singleton (bC δ).T).union
    (hu0_fin.image ((bC δ).T + ·))).union ((finite_bB2_bC3 δ).2.image fun k ↦
      (bC δ).T + -(bC δ).c1 k / (bC δ).c2 k)).union ((finite_bB2_bC3 δ).1.image t4))).subset
      fun ⟨t, x⟩ ⟨heval, hn⟩ ↦ ⟨heval, ?_⟩
  set C := bC δ; set u := t - C.T; set w := (x - C.X) - C.S * u; set k := w / u
  set y := 2 * C.c3 k * u + C.c2 k; set U := (y - C.hk k) / k ^ 2
  have ht : C.T + u = t := by dsimp only [u]; ring
  by_cases hu0 : u = 0; · exact Or.inl (Or.inl (Or.inl (Set.mem_singleton_iff.mpr (by linarith))))
  have hx : C.X + (C.S + k) * u = x := by
    rw [show (C.S + k) * u = C.S * u + k * u by ring, ← add_assoc, div_mul_cancel₀ w hu0]
    dsimp only [w]; ring
  have hu_q : C.c3 k * u ^ 2 + C.c2 k * u + C.c1 k = 0 :=
    (mul_eq_zero.mp ((b_eval_id δ u k).symm.trans (by rw [ht, hx, heval]))).resolve_left hu0
  by_cases hk0 : k = 0; · exact Or.inl (Or.inl (Or.inr ⟨u, hk0 ▸ hu_q, ht⟩))
  by_cases hc3 : C.c3 k = 0
  · have hc2 : C.c2 k ≠ 0 := fun hc2 ↦ hk0 ((by rcases fin2_cases δ with rfl | rfl <;>
      simp [C, bC] : C.c1 k = 0 ↔ k = 0).mp (by simpa [hc3, hc2] using hu_q))
    have htu : C.T + -C.c1 k / C.c2 k = t := by
      rw [← ht, add_right_inj, div_eq_iff hc2]; linear_combination -hu_q + hc3 * u ^ 2
    exact Or.inl (Or.inr ⟨k, hc3, htu⟩)
  have hB2 : C.b2 U = 0 := not_not.mp fun hB2 ↦ hn ⟨hu0, hk0, hc3, hB2⟩
  have hy_r : C.hk k + U * k ^ 2 = y := by
    dsimp only [U]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hk0)]; ring
  have hk_q : C.b2 U * k ^ 2 + C.b1 U * k + C.b0 U = 0 := by
    have hid := b_disc_id δ U k; have hy_sq : y ^ 2 = C.c2 k ^ 2 - 4 * C.c3 k * C.c1 k := by
      dsimp only [y]; linear_combination 4 * C.c3 k * hu_q
    rw [hy_r, hy_sq, sub_self] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero 2 hk0)
  have hB1 : C.b1 U ≠ 0 := fun hB1 ↦ by
    rcases fin2_cases δ with rfl | rfl <;>
      simp only [C, bC, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hB2 hB1
    · exact absurd (by linear_combination (73 / 4 : ℚ) ^ 2 * hB2 - (-73 / 4 * U + 25 / 2) * hB1 :
        (-20691 / 4 : ℚ) = 0) (by norm_num)
    · exact absurd (by linear_combination (1147 / 612 : ℚ) ^ 2 * hB2 -
        (-1147 / 612 * U + 763 / 18) * hB1 : (3780675 / 2312 : ℚ) = 0) (by norm_num)
  exact Or.inr ⟨U, hB2, by
    dsimp only [t4]; rw [show -C.b0 U / C.b1 U = k from
      (div_eq_iff hB1).mpr (by linear_combination -hk_q + hB2 * k ^ 2), show (C.hk k + U * k ^ 2 -
      C.c2 k) / (2 * C.c3 k) = u from by rw [hy_r]; dsimp only [y]; rw [add_sub_cancel_right,
      mul_div_cancel_left₀ u (mul_ne_zero two_ne_zero hc3)], ht]⟩
/-- `{x : ℚ | (depressedCubic δ t).eval x = 0}` has at most `3` elements. -/
theorem ncard_roots_depressedCubic_le_three (δ : Fin 2) (t : ℚ) :
    {x : ℚ | (depressedCubic δ t).eval x = 0}.ncard ≤ 3 :=
  (Set.ncard_le_ncard (fun _ hx ↦ Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
    ((mem_roots (monic_depressedCubic δ t).ne_zero).mpr hx))) (Finset.finite_toSet _)).trans
    ((Set.ncard_coe_finset _).trans_le ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans_eq (natDegree_depressedCubic δ t))))
private theorem infinite_via_short {W : WeierstrassCurve ℚ} (A B : ℤ) (px py : ℚ) (m rhs : ℤ)
    (hsmul : (⟨Units.mk0 (2⁻¹ : ℚ) (by norm_num), 4⁻¹, -2⁻¹, -5 / 8⟩ :
      WeierstrassCurve.VariableChange ℚ) • W = (WeierstrassCurve.shortCurve A B).baseChange ℚ)
    (hndvd : ¬ m ∣ rhs) (hnsP : W.toAffine.Nonsingular px py)
    (hns1 : ((WeierstrassCurve.shortCurve A B).baseChange ℚ).toAffine.Nonsingular
      (4 * px - 1) (8 * py + 4 * px + 4))
    (hqy : 8 * py + 4 * px + 4 ≠ ((WeierstrassCurve.shortCurve A B).baseChange ℚ).toAffine.negY
      (4 * px - 1) (8 * py + 4 * px + 4))
    (hadd : (m : ℚ) * ((WeierstrassCurve.shortCurve A B).baseChange ℚ).toAffine.addX
      (4 * px - 1) (4 * px - 1) (((WeierstrassCurve.shortCurve A B).baseChange ℚ).toAffine.slope
        (4 * px - 1) (4 * px - 1) (8 * py + 4 * px + 4) (8 * py + 4 * px + 4)) = rhs) :
    Infinite W.toAffine.Point := by
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  let e : ((WeierstrassCurve.shortCurve A B).baseChange ℚ).toAffine.Point ≃+ W.toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hsmul.symm).trans
      (WeierstrassCurve.Affine.Point.addEquivVariableChange W _)
  have heQ1 : e (.some (4 * px - 1) (8 * py + 4 * px + 4) hns1) = .some px py hnsP := by
    simp only [e, AddEquiv.trans_apply, AddEquiv.cast_apply, Units.val_mk0,
      WeierstrassCurve.Affine.Point.cast_some hsmul.symm, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some]; exact ⟨by ring, by ring⟩
  obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (heQ1.symm ▸ isOfFinAddOrder_of_finite (WeierstrassCurve.Affine.Point.some px py hnsP))
  have htor2 : IsOfFinAddOrder ((2 : ℕ) •
      WeierstrassCurve.Affine.Point.some (4 * px - 1) (8 * py + 4 * px + 4) hns1) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n, hn, e.injective (by rw [map_nsmul, hn0, map_zero])⟩).nsmul
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_some (fun h ↦ hqy h.2)] at htor2
  obtain ⟨x₀, _, hx₀, _, _⟩ := WeierstrassCurve.lutz_nagell A B _ htor2
  exact hndvd ⟨x₀, by exact_mod_cast (show (rhs : ℚ) = m * x₀ by rw [← hadd, hx₀])⟩
/-- `weierstrassCurveE0.toAffine.Point` is infinite (via Lutz–Nagell on `(-287, 440)`). -/
theorem infinite_point_weierstrassCurveE0 : Infinite weierstrassCurveE0.toAffine.Point :=
  infinite_via_short (-1003275) 369793350 (-287) 440 9 3506371
    (by ext <;> simp [weierstrassCurveE0_def, WeierstrassCurve.variableChange_def] <;> norm_num)
    (by decide)
    (by rw [weierstrassCurveE0_def, WeierstrassCurve.Affine.nonsingular_iff,
      WeierstrassCurve.Affine.equation_iff]; norm_num)
    (by rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
        norm_num)
    (by norm_num [WeierstrassCurve.Affine.negY])
    (by norm_num [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope])
/-- `weierstrassCurveE1.toAffine.Point` is infinite (via Lutz–Nagell on `(-953, 3401)`). -/
theorem infinite_point_weierstrassCurveE1 : Infinite weierstrassCurveE1.toAffine.Point :=
  infinite_via_short (-11566107) 11883082806 (-953) 3401 169 80552203
    (by ext <;> simp [weierstrassCurveE1_def, WeierstrassCurve.variableChange_def] <;> norm_num)
    (by decide)
    (by rw [weierstrassCurveE1_def, WeierstrassCurve.Affine.nonsingular_iff,
      WeierstrassCurve.Affine.equation_iff]; norm_num)
    (by rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
        norm_num)
    (by norm_num [WeierstrassCurve.Affine.negY])
    (by norm_num [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope])
/-- The Mordell–Weil group `(weierstrassCurveE δ).toAffine.Point` is infinite for each `δ`. -/
theorem infinite_point_weierstrassCurveE (δ : Fin 2) :
    Infinite (weierstrassCurveE δ).toAffine.Point := by
  rcases fin2_cases δ with rfl | rfl
  exacts [weierstrassCurveE_zero ▸ infinite_point_weierstrassCurveE0,
    weierstrassCurveE_one ▸ infinite_point_weierstrassCurveE1]
/-- Infinitely many `t : ℚ` yield a reducible polynomial `underlyingKrawtchouk 3 δ t`. -/
theorem infinite_not_irreducible_underlyingKrawtchouk_three (δ : Fin 2) :
    {t : ℚ | ¬ Irreducible (underlyingKrawtchouk 3 δ t)}.Infinite := by
  have := infinite_point_weierstrassCurveE δ
  let coords : (weierstrassCurveE δ).toAffine.Point → ℚ × ℚ
    | .zero => (0, 0) | .some x y _ => (x, y)
  have hinj : Set.InjOn coords (Set.univ \ {0}) := by
    rintro (_ | ⟨_, _, _⟩) hp₁ (_ | ⟨_, _, _⟩) hp₂ heq <;> first
      | exact absurd rfl hp₁.2 | exact absurd rfl hp₂.2
      | (rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩; rfl)
  have hSE : {p : ℚ × ℚ | (weierstrassCurveE δ).toAffine.Equation p.1 p.2}.Infinite :=
    ((Set.infinite_univ.sdiff (Set.finite_singleton 0)).image hinj).mono <| by
      rintro _ ⟨P, ⟨_, h0⟩, rfl⟩; cases P with
      | zero => exact absurd rfl h0 | some _ _ hns => exact hns.1
  have hSC : {q : ℚ × ℚ | (depressedCubic δ q.1).eval q.2 = 0}.Infinite :=
    ((hSE.sdiff (finite_compl_weierstrassBirationalOpen δ)).mono fun p hp ↦ by
      rw [Set.mem_sdiff] at hp; exact ⟨hp.1, not_not.mp fun hn ↦ hp.2 ⟨hp.1, hn⟩⟩).image
      (bijOn_weierstrassBirationalOpen δ).injOn |>.mono
      ((bijOn_weierstrassBirationalOpen δ).mapsTo.image_subset.trans Set.inter_subset_left)
  have hT : (Prod.fst '' {q : ℚ × ℚ | (depressedCubic δ q.1).eval q.2 = 0}).Infinite :=
    fun hf ↦ hSC ((finite_depressedCubic_of_finite_fst δ hf).subset
      fun q hq ↦ ⟨hq, Set.mem_image_of_mem _ hq⟩)
  exact hT.mono fun _ h ↦ by obtain ⟨⟨t, x⟩, hx, rfl⟩ := h; exact
    (not_irreducible_underlyingKrawtchouk_three_iff_exists_root δ t).mpr ⟨x, hx⟩
/-- Infinitely many `t : ℚ` yield a reducible polynomial `underlyingKrawtchouk 3 0 t`. -/
theorem infinite_not_irreducible_underlyingKrawtchouk_three_zero : {t : ℚ |
    ¬ Irreducible (underlyingKrawtchouk 3 0 t)}.Infinite :=
  infinite_not_irreducible_underlyingKrawtchouk_three 0
/-- Infinitely many `t : ℚ` yield a reducible polynomial `underlyingKrawtchouk 3 1 t`. -/
theorem infinite_not_irreducible_underlyingKrawtchouk_three_one : {t : ℚ |
    ¬ Irreducible (underlyingKrawtchouk 3 1 t)}.Infinite :=
  infinite_not_irreducible_underlyingKrawtchouk_three 1
/-! ### 3. Genus-2 Hyperelliptic Discriminant Curves and Faltings Finiteness -/
/-- Degree-`6` polynomial defining `s^2 = (discriminantSextic δ).eval t`. -/
noncomputable def discriminantSextic (δ : Fin 2) : ℚ[X] :=
  if δ = 0 then C (3 / 128 : ℚ) * (C 675 * X ^ 6 - C 11475 * X ^ 5 + C 81225 * X ^ 4 -
      C 303125 * X ^ 3 + C 622860 * X ^ 2 - C 668080 * X + C 304704)
  else C (3 / 128 : ℚ) * (C 2205 * X ^ 6 - C 50715 * X ^ 5 + C 492009 * X ^ 4 -
      C 2561825 * X ^ 3 + C 7539882 * X ^ 2 - C 11982460 * X + C 8267304)
/-- Definitional expansion of `discriminantSextic`. -/
theorem discriminantSextic_def (δ : Fin 2) : discriminantSextic δ = if δ = 0 then
    C (3 / 128 : ℚ) * (C 675 * X ^ 6 - C 11475 * X ^ 5 + C 81225 * X ^ 4 -
      C 303125 * X ^ 3 + C 622860 * X ^ 2 - C 668080 * X + C 304704)
  else C (3 / 128 : ℚ) * (C 2205 * X ^ 6 - C 50715 * X ^ 5 + C 492009 * X ^ 4 -
      C 2561825 * X ^ 3 + C 7539882 * X ^ 2 - C 11982460 * X + C 8267304) := by rfl
/-- Explicit sextic discriminant polynomial for `δ = 0`. -/
@[simp] theorem discriminantSextic_zero : discriminantSextic 0 = C (3 / 128 : ℚ) *
    (C 675 * X ^ 6 - C 11475 * X ^ 5 + C 81225 * X ^ 4 - C 303125 * X ^ 3 +
      C 622860 * X ^ 2 - C 668080 * X + C 304704) := by simp [discriminantSextic_def]
/-- Explicit sextic discriminant polynomial for `δ = 1`. -/
@[simp] theorem discriminantSextic_one : discriminantSextic 1 = C (3 / 128 : ℚ) *
    (C 2205 * X ^ 6 - C 50715 * X ^ 5 + C 492009 * X ^ 4 - C 2561825 * X ^ 3 +
      C 7539882 * X ^ 2 - C 11982460 * X + C 8267304) := by simp [discriminantSextic_def]
/-- `discriminantSextic δ` has degree `6`. -/
@[simp] theorem natDegree_discriminantSextic (δ : Fin 2) :
    (discriminantSextic δ).natDegree = 6 := by
  rcases fin2_cases δ with rfl | rfl <;> [rw [discriminantSextic_zero]; rw [discriminantSextic_one]]
    <;> compute_degree!
/-- The discriminant of `depressedCubic δ t` equals `(discriminantSextic δ).eval t`. -/
theorem discr_depressedCubic (δ : Fin 2) (t : ℚ) :
    (depressedCubic δ t).discr = (discriminantSextic δ).eval t := by
  let P : Cubic ℚ := if δ = 0 then ⟨1, 0, -15 / 8 * t ^ 2 + 95 / 8 * t - 131 / 6,
      -5 / 8 * t ^ 3 + 55 / 8 * t ^ 2 - 325 / 12 * t + 965 / 27⟩
    else ⟨1, 0, -21 / 8 * t ^ 2 + 175 / 8 * t - 637 / 12,
      -7 / 8 * t ^ 3 + 105 / 8 * t ^ 2 - 833 / 12 * t + 3305 / 27⟩
  have ha : P.a ≠ 0 := by fin_cases δ <;> simp [P]
  rw [show depressedCubic δ t = P.toPoly by fin_cases δ <;> simp [P, Cubic.toPoly],
    Cubic.toPoly_discr ha]; fin_cases δ <;> simp [P, Cubic.discr] <;> ring
/-- Exact discriminant relation between `underlyingKrawtchouk 3 δ t` and `discriminantSextic δ`. -/
theorem discr_underlyingKrawtchouk_three (δ : Fin 2) (t : ℚ) : (underlyingKrawtchouk 3 δ t).discr =
    ((underlyingKrawtchouk 3 δ t).leadingCoeff ^ 2) ^ 2 * (discriminantSextic δ).eval t := by
  rw [discr_uk3_eq_dep, discr_depressedCubic]
/-- `(underlyingKrawtchouk 3 δ t).discr` is a square iff `(discriminantSextic δ).eval t` is. -/
theorem isSquare_discr_underlyingKrawtchouk_three_iff_exists_sq (δ : Fin 2) (t : ℚ) :
    IsSquare (underlyingKrawtchouk 3 δ t).discr ↔
      ∃ s : ℚ, s ^ 2 = (discriminantSextic δ).eval t := by
  rw [isSquare_discr_underlyingKrawtchouk_three_iff_depressedCubic, discr_depressedCubic]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, by rw [sq, ← hs]⟩, fun ⟨s, hs⟩ ↦ ⟨s, by rw [← hs, sq]⟩⟩
/-- `discriminantSextic δ` is squarefree over `ℚ` for each `δ : Fin 2`. -/
theorem squarefree_discriminantSextic (δ : Fin 2) : Squarefree (discriminantSextic δ) := by
  rcases fin2_cases δ with rfl | rfl
  · refine Separable.squarefree ⟨C (128 / (3 * 48671452014051328) : ℚ) *
        (C 2202076315350 * X ^ 4 - C 21712543705125 * X ^ 3 + C 82104450925680 * X ^ 2 -
          C 135659378944845 * X + C 86773945754412), C (128 / (3 * 48671452014051328) : ℚ) *
        (C (-367012719225) * X ^ 5 + C 4658626655325 * X ^ 4 - C 23927025995055 * X ^ 3 +
          C 60412664783355 * X ^ 2 - C 74986861874592 * X + C 39503797322384),
      by rw [discriminantSextic_zero]; exact Polynomial.funext fun _ ↦ by simp; ring⟩
  · refine Separable.squarefree ⟨C (128 / (3 * 452947519762528731136000) : ℚ) *
        (C 310703648658208470 * X ^ 4 - C 3780134738200841895 * X ^ 3 +
          C 17773342337625965874 * X ^ 2 - C 36781237206627402699 * X + C 30478826610401799210),
      C (128 / (3 * 452947519762528731136000) : ℚ) * (C (-51783941443034745) * X ^ 5 +
        C 828527565231773505 * X ^ 4 - C 5424203041539391431 * X ^ 3 +
        C 17710341862120179531 * X ^ 2 - C 29439068121707510664 * X + C 20991080098053213404),
      by rw [discriminantSextic_one]; exact Polynomial.funext fun _ ↦ by simp; ring⟩
/-- `discriminantSextic 0` is squarefree over `ℚ`. -/
theorem squarefree_discriminantSextic_zero :
    Squarefree (discriminantSextic 0) := squarefree_discriminantSextic 0
/-- `discriminantSextic 1` is squarefree over `ℚ`. -/
theorem squarefree_discriminantSextic_one :
    Squarefree (discriminantSextic 1) := squarefree_discriminantSextic 1
/-- The hyperelliptic curve `s^2 = (discriminantSextic δ).eval t` has genus `2`. -/
theorem genus_hyperellipticCurve_discriminantSextic (δ : Fin 2) :
    (AlgebraicGeometry.hyperellipticCurve (squarefree_discriminantSextic δ)
      (by rw [natDegree_discriminantSextic]; decide)).genus ℚ = 2 := by
  rw [AlgebraicGeometry.genus_hyperellipticCurve two_ne_zero, natDegree_discriminantSextic]
private theorem cubic_gal_cards_and_sq_iff {p : ℚ[X]} (hdeg : p.natDegree = 3)
    (hirr : Irreducible p) :
    (3 ∣ Nat.card (Gal.galActionHom p ℂ).range ∧ Nat.card (Gal.galActionHom p ℂ).range ∣ 6) ∧
      Nat.card (Equiv.Perm (p.rootSet ℂ)) = 6 ∧ Nat.card (alternatingGroup (p.rootSet ℂ)) = 3 ∧
      (IsSquare p.discr ↔ (Gal.galActionHom p ℂ).range ≤ alternatingGroup (p.rootSet ℂ)) := by
  classical have hsep := hirr.separable
  have hcard : Fintype.card (p.rootSet ℂ) = 3 := by
    rw [card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _), hdeg]
  have : Nontrivial (p.rootSet ℂ) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : MulAction.IsPretransitive (Gal.galActionHom p ℂ).range (p.rootSet ℂ) :=
    TauCeti.isPretransitive_range_galActionHom (E := ℂ) hirr
  obtain ⟨hdvd3, hdvd6⟩ := TauCeti.card_dvd_natCard_and_natCard_dvd_factorial_of_isPretransitive
    (Gal.galActionHom p ℂ).range; rw [hcard] at hdvd3 hdvd6
  have hp6 : Nat.card (Equiv.Perm (p.rootSet ℂ)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, hcard]; rfl
  have ha3 : Nat.card (alternatingGroup (p.rootSet ℂ)) = 3 := by
    have h2 := two_mul_card_alternatingGroup (α := p.rootSet ℂ)
    simp only [← Nat.card_eq_fintype_card, hp6] at h2; omega
  exact ⟨⟨hdvd3, hdvd6⟩, hp6, ha3, (hsep.isSquare_discr_iff_sign_eq_one (by simp)).trans
    (Gal.sign_eq_one_iff_range_le_alternatingGroup p ℂ)⟩
/-- For an irreducible cubic `p : ℚ[X]`, `Gal(p / ℚ) ≃ S_3` iff `p.discr` is not a square in `ℚ`. -/
theorem surjective_galActionHom_iff_not_isSquare_discr_of_cubic {p : ℚ[X]}
    (hdeg : p.natDegree = 3) (hirr : Irreducible p) :
    Function.Surjective (Gal.galActionHom p ℂ) ↔ ¬ IsSquare p.discr := by
  classical obtain ⟨⟨hdvd3, hdvd6⟩, hp6, ha3, hsq⟩ := cubic_gal_cards_and_sq_iff hdeg hirr
  rw [← MonoidHom.range_eq_top, hsq]; refine ⟨fun htop hle ↦ ?_, fun hnle ↦ ?_⟩
  · have hc := Subgroup.card_le_of_le (htop ▸ hle); rw [Subgroup.card_top, hp6, ha3] at hc; omega
  · have := Nat.card_pos (α := (Gal.galActionHom p ℂ).range)
    have := Nat.le_of_dvd (by decide) hdvd6; rcases hdvd3 with ⟨k, hk⟩
    rcases (by omega : Nat.card (Gal.galActionHom p ℂ).range = 3 ∨
        Nat.card (Gal.galActionHom p ℂ).range = 6) with h3 | h6
    · refine (hnle fun σ hσ ↦ Equiv.Perm.mem_alternatingGroup.mpr ?_).elim
      have hpow : (⟨σ, hσ⟩ : (Gal.galActionHom p ℂ).range) ^ 3 = 1 := by
        rw [← h3, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      exact (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_right fun hm ↦ absurd
        (hm ▸ (by rw [← map_pow, show σ ^ 3 = 1 from congrArg Subtype.val hpow, map_one] :
          (Equiv.Perm.sign σ) ^ 3 = 1)) (by decide)
    · exact Subgroup.eq_top_of_card_eq _ (h6.trans hp6.symm)
/-- For an irreducible cubic `p : ℚ[X]`, `Gal(p / ℚ)` has image `A_3` iff `IsSquare p.discr`. -/
theorem range_galActionHom_eq_alternatingGroup_iff_isSquare_discr_of_cubic {p : ℚ[X]}
    (hdeg : p.natDegree = 3) (hirr : Irreducible p) :
    (Gal.galActionHom p ℂ).range = alternatingGroup (p.rootSet ℂ) ↔ IsSquare p.discr := by
  obtain ⟨⟨hdvd3, _⟩, _, halt_card, hsq_iff⟩ := cubic_gal_cards_and_sq_iff hdeg hirr; rw [hsq_iff]
  exact ⟨fun h ↦ h.le,
    fun hle ↦ Subgroup.eq_of_le_of_card_ge hle (halt_card ▸ Nat.le_of_dvd Nat.card_pos hdvd3)⟩
section
open AlgebraicGeometry
/-- Faltings finiteness of affine rational points on `s^2 = (discriminantSextic δ).eval t`. -/
theorem finite_affineHyperellipticPoints_discriminantSextic (hFM : HasFaltingsMordell ℚ)
    (δ : Fin 2) :
    (AlgebraicGeometry.affineHyperellipticPoints (discriminantSextic δ)).Finite :=
  have := hFM
  AlgebraicGeometry.finite_affineHyperellipticPoints
    two_ne_zero (squarefree_discriminantSextic δ) (by rw [natDegree_discriminantSextic]; decide)
/-- Pair-set Faltings finiteness for `{(t, s) : ℚ × ℚ | s^2 = (discriminantSextic δ).eval t}`. -/
theorem finite_ratPoints_discriminantSextic (hFM : HasFaltingsMordell ℚ) (δ : Fin 2) :
    {p : ℚ × ℚ | p.2 ^ 2 = (discriminantSextic δ).eval p.1}.Finite :=
  AlgebraicGeometry.affineHyperellipticPoints_def (discriminantSextic δ) ▸
    finite_affineHyperellipticPoints_discriminantSextic hFM δ
/-- Faltings finiteness of `t : ℚ` with `underlyingKrawtchouk 3 δ t` irreducible and non-`S_3`. -/
theorem finite_irreducible_not_surjective_galActionHom_underlyingKrawtchouk_three
    (hFM : HasFaltingsMordell ℚ) (δ : Fin 2) :
    {t : ℚ | Irreducible (underlyingKrawtchouk 3 δ t) ∧
      ¬ Function.Surjective (Gal.galActionHom (underlyingKrawtchouk 3 δ t) ℂ)}.Finite := by
  have := hFM
  refine (AlgebraicGeometry.finite_isSquare_eval two_ne_zero (squarefree_discriminantSextic δ)
    (by rw [natDegree_discriminantSextic]; decide)).subset fun t ⟨hirr, hnsurj⟩ ↦ ?_
  obtain ⟨s, hs⟩ := (isSquare_discr_underlyingKrawtchouk_three_iff_exists_sq δ t).mp
    (not_not.mp fun hnsq ↦ hnsurj ((surjective_galActionHom_iff_not_isSquare_discr_of_cubic
      (natDegree_underlyingKrawtchouk 3 δ t) hirr).mpr hnsq))
  exact ⟨s, by rw [← hs, sq]⟩
/-- Faltings finiteness of `t : ℚ` with `underlyingKrawtchouk 3 δ t` irreducible and group `A_3`. -/
theorem finite_irreducible_alternatingGroup_underlyingKrawtchouk_three
    (hFM : HasFaltingsMordell ℚ) (δ : Fin 2) :
    {t : ℚ | Irreducible (underlyingKrawtchouk 3 δ t) ∧
      (Gal.galActionHom (underlyingKrawtchouk 3 δ t) ℂ).range =
        alternatingGroup ((underlyingKrawtchouk 3 δ t).rootSet ℂ)}.Finite :=
  (finite_irreducible_not_surjective_galActionHom_underlyingKrawtchouk_three hFM δ).subset
    fun t ⟨hirr, hrange⟩ ↦ ⟨hirr, (surjective_galActionHom_iff_not_isSquare_discr_of_cubic
      (natDegree_underlyingKrawtchouk 3 δ t) hirr).not.mpr (not_not.mpr
        ((range_galActionHom_eq_alternatingGroup_iff_isSquare_discr_of_cubic
          (natDegree_underlyingKrawtchouk 3 δ t) hirr).mp hrange))⟩
end
/-! ### 4. Source Discrepancy Counterexamples and Repaired Point Lists -/
private theorem irred_scaled {δ : Fin 2} {t : ℚ} {a b : ℤ} (p : ℕ) [Fact p.Prime]
    (hscale : ∀ x : ℚ, 216 * (depressedCubic δ t).eval (6⁻¹ * x) = x ^ 3 + (a : ℚ) * x + (b : ℚ))
    (hnoroot : ∀ x : ZMod p, x ^ 3 + (a : ZMod p) * x + (b : ZMod p) ≠ 0) :
    Irreducible (underlyingKrawtchouk 3 δ t) := by
  rw [irreducible_underlyingKrawtchouk_three_iff_depressedCubic,
    ← irred_lin (c := 216) (a := 6⁻¹) (b := 0) (by norm_num) (by norm_num),
    show C (216 : ℚ) * (depressedCubic δ t).comp (C (6⁻¹ : ℚ) * X + C 0) =
      X ^ 3 + C (a : ℚ) * X + C (b : ℚ) from Polynomial.funext fun x ↦ by simp [hscale x]]
  let PZ : ℤ[X] := X ^ 3 + C a * X + C b
  have hmon : PZ.Monic := by
    dsimp only [PZ]; rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
  simpa [PZ] using (hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) PZ hmon
      (irreducible_of_degree_le_three_of_not_isRoot (by
        rw [hmon.natDegree_map, show PZ.natDegree = 3 by dsimp only [PZ]; compute_degree!]; decide)
        fun x hx ↦ hnoroot x (by simpa [PZ, IsRoot.def] using hx)))
/-- Counterexample to the literal `δ = 0` label on `(6, 120)`. -/
theorem not_eval_discriminantSextic_zero_and_irreducible_six : (120 : ℚ) ^ 2 ≠
    (discriminantSextic 0).eval 6 ∧ Irreducible (underlyingKrawtchouk 3 0 (6 : ℚ)) :=
  ⟨by norm_num [discriminantSextic_zero], @irred_scaled 0 6 (-651) (-3080) 13
    ⟨by decide⟩ (fun _ ↦ by simp [depressedCubic_zero]; ring) (by decide)⟩
/-- Counterexample to the literal `δ = 0` label on `(14, 7680)`. -/
theorem not_eval_discriminantSextic_zero_and_irreducible_fourteen : (7680 : ℚ) ^ 2 ≠
    (discriminantSextic 0).eval 14 ∧ Irreducible (underlyingKrawtchouk 3 0 (14 : ℚ)) :=
  ⟨by norm_num [discriminantSextic_zero], @irred_scaled 0 14 (-8031) (-153560) 17
    ⟨by decide⟩ (fun _ ↦ by simp [depressedCubic_zero]; ring) (by decide)⟩
/-- Counterexample to the literal `δ = 1` label on `(12, 3072)`. -/
theorem not_eval_discriminantSextic_one_and_irreducible_twelve : (3072 : ℚ) ^ 2 ≠
    (discriminantSextic 1).eval 12 ∧ Irreducible (underlyingKrawtchouk 3 1 (12 : ℚ)) :=
  ⟨by norm_num [discriminantSextic_one], @irred_scaled 1 12 (-6069) (-71840) 13
    ⟨by decide⟩ (fun _ ↦ by simp [depressedCubic_one]; ring) (by decide)⟩
private theorem rk_eval {δ : Fin 2} {t x : ℚ} (h : (underlyingKrawtchouk 3 δ t).eval x = 0) :
    ¬ Irreducible (underlyingKrawtchouk 3 δ t) :=
  not_irreducible_of_eval_eq_zero (natDegree_underlyingKrawtchouk 3 δ t) h
/-- Repaired verification for `δ = 0` on `(2, 63/4), (3, 21/2), (4, 12), (5, 48), (12, 3072)`. -/
theorem repairedHyperellipticPoints_zero : ∀ p ∈ ({((2 : ℚ), (63 / 4 : ℚ)), (3, 21 / 2), (4, 12),
    (5, 48), (12, 3072)} : Finset (ℚ × ℚ)),
      p.2 ^ 2 = (discriminantSextic 0).eval p.1 ∧ ¬ Irreducible (underlyingKrawtchouk 3 0 p.1) := by
  intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num [discriminantSextic_zero], ?_⟩
  exacts [rk_eval (x := 1) (by rw [uk30_eq]; norm_num),
    rk_eval (x := 1 / 4) (by rw [uk30_eq]; norm_num), rk_eval (x := 1) (by rw [uk30_eq]; norm_num),
    rk_eval (x := 1 / 4) (by rw [uk30_eq]; norm_num), rk_eval (x := 1) (by rw [uk30_eq]; norm_num)]
/-- Repaired verification for `δ = 1` on `(3, 117/2), (4, 165/4), (5, 48), (6, 120), (14, 7680)`. -/
theorem repairedHyperellipticPoints_one : ∀ p ∈ ({((3 : ℚ), (117 / 2 : ℚ)), (4, 165 / 4), (5, 48),
    (6, 120), (14, 7680)} : Finset (ℚ × ℚ)),
      p.2 ^ 2 = (discriminantSextic 1).eval p.1 ∧ ¬ Irreducible (underlyingKrawtchouk 3 1 p.1) := by
  intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num [discriminantSextic_one], ?_⟩
  exacts [rk_eval (x := 1 / 4) (by rw [uk31_eq]; norm_num),
    rk_eval (x := 1) (by rw [uk31_eq]; norm_num), rk_eval (x := 1 / 4) (by rw [uk31_eq]; norm_num),
    rk_eval (x := 1) (by rw [uk31_eq]; norm_num), rk_eval (x := 4) (by rw [uk31_eq]; norm_num)]
end Papers.arxiv_2212_07539
