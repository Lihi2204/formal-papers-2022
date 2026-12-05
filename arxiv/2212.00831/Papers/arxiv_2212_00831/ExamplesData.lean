module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, "Quantum computing with
   anyons: an $F$-matrix and braid calculator", arXiv:2212.00831,
   https://arxiv.org/abs/2212.00831. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.ModularTensorExtension.AffineSl2Modularity
public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2212_00831.AnyonSystem
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Anyon Systems and $SU(2)_4$ / Fibonacci Braid Calculations

This module bridges `CategoryTheory.ModularFusionRing` to `MultiplicityFreeFusionRing`, constructs
complete multiplicity-free `AnyonSystem` instances for semion (`ZMod 2`) and Fibonacci (`Bool`)
anyons, and formalizes the $SU(2)_4$ fusion rules, normalized four-strand braid generators,
Cui--Wang qutrit Hadamard gate, unitarity identities, and order-$648$ braid-group image from
Section 4 of `arXiv:2212.00831v1` (`source/numerical_ex.tex`, lines 1--111).
-/

public section

namespace Papers.arxiv_2212_00831

open scoped Matrix

universe u

/-! ### 1. Bridge from `CategoryTheory.ModularFusionRing` to `MultiplicityFreeFusionRing` -/

/-- Build a `MultiplicityFreeFusionRing` from a `CategoryTheory.ModularFusionRing` whose fusion
multiplicities are bounded by `1` and preserved under `M.dual`. -/
def MultiplicityFreeFusionRing.ofModularFusionRing {I : Type u} [Fintype I] [DecidableEq I]
    (M : CategoryTheory.ModularFusionRing I) (hfree : ∀ a b c : I, M.fusion a b c ≤ 1)
    (hdualN : ∀ a b c : I, M.fusion (M.dual a) (M.dual b) (M.dual c) = M.fusion a b c) :
    MultiplicityFreeFusionRing I where
  N := M.fusion
  one := M.unit
  dual := M.dual
  mul_free := hfree
  comm := M.fusion_comm
  assoc a b c e := (M.fusion_assoc a b c e).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  one_left := M.fusion_unit_left
  one_right a c := (M.fusion_comm a M.unit c).trans (M.fusion_unit_left a c)
  dual_involutive := M.dual_dual
  dual_N := hdualN
  one_mem_iff a b := by rw [M.fusion_dual]; split_ifs with h <;> simp [h]

/-- Fusion multiplicity of `ofModularFusionRing`. -/
@[simp]
theorem MultiplicityFreeFusionRing.ofModularFusionRing_N {I : Type u} [Fintype I] [DecidableEq I]
    (M : CategoryTheory.ModularFusionRing I) (hfree) (hdualN) (a b c : I) :
    (ofModularFusionRing M hfree hdualN).N a b c = M.fusion a b c := (rfl)

/-- Vacuum label of `ofModularFusionRing`. -/
@[simp]
theorem MultiplicityFreeFusionRing.ofModularFusionRing_one {I : Type u} [Fintype I] [DecidableEq I]
    (M : CategoryTheory.ModularFusionRing I) (hfree) (hdualN) :
    (ofModularFusionRing M hfree hdualN).one = M.unit := (rfl)

/-- Involution `dual` of `ofModularFusionRing`. -/
@[simp]
theorem MultiplicityFreeFusionRing.ofModularFusionRing_dual {I : Type u} [Fintype I] [DecidableEq I]
    (M : CategoryTheory.ModularFusionRing I) (hfree) (hdualN) (a : I) :
    (ofModularFusionRing M hfree hdualN).dual a = M.dual a := (rfl)

/-- Multiplicity-free fusion ring of the rank-$2$ semion modular fusion ring on `ZMod 2`. -/
def semionFusionRing : MultiplicityFreeFusionRing (ZMod 2) :=
  MultiplicityFreeFusionRing.ofModularFusionRing CategoryTheory.ModularFusionRing.semion
    (by decide) (by decide)

/-- Vacuum label of `semionFusionRing`. -/
@[simp] theorem semionFusionRing_one : semionFusionRing.one = 0 := (rfl)

/-- Self-duality of `semionFusionRing`. -/
@[simp] theorem semionFusionRing_dual (a : ZMod 2) : semionFusionRing.dual a = a := by
  revert a; decide

/-- Fusion rule `a × b = a + b` in `semionFusionRing`. -/
@[simp] theorem semionFusionRing_N (a b c : ZMod 2) :
    semionFusionRing.N a b c = if a + b = c then 1 else 0 := (rfl)

/-- Admissible triples in `semionFusionRing` are additive triples `a + b = c`. -/
@[simp] theorem semionFusionRing_admissibleTriple_iff {a b c : ZMod 2} :
    semionFusionRing.AdmissibleTriple a b c ↔ a + b = c := by
  simp [MultiplicityFreeFusionRing.admissibleTriple_iff]

/-- Multiplicity-free fusion ring of the rank-$2$ Fibonacci modular fusion ring on `Bool`. -/
noncomputable def fibonacciFusionRing : MultiplicityFreeFusionRing Bool :=
  MultiplicityFreeFusionRing.ofModularFusionRing CategoryTheory.ModularFusionRing.fibonacci
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> decide) (fun _ _ _ ↦ rfl)

/-- Vacuum label `false` of `fibonacciFusionRing`. -/
@[simp] theorem fibonacciFusionRing_one : fibonacciFusionRing.one = false := (rfl)

/-- Self-duality of `fibonacciFusionRing`. -/
@[simp] theorem fibonacciFusionRing_dual (a : Bool) : fibonacciFusionRing.dual a = a := (rfl)

/-- Multiplicity-free fusion ring for $SU(2)_4$ on `CategoryTheory.sl2Alcove 4` (`Fin 5`). -/
noncomputable def su2Level4FusionRing :
    MultiplicityFreeFusionRing (CategoryTheory.sl2Alcove 4) :=
  MultiplicityFreeFusionRing.ofModularFusionRing (CategoryTheory.sl2ModularFusionRing 4)
    (fun a b c ↦ by rw [CategoryTheory.sl2ModularFusionRing_fusion]; revert a b c; decide)
    (fun _ _ _ ↦ rfl)

/-- Vacuum label `0` of `su2Level4FusionRing`. -/
@[simp] theorem su2Level4FusionRing_one : su2Level4FusionRing.one = 0 := (rfl)

/-- Self-duality of `su2Level4FusionRing`. -/
@[simp] theorem su2Level4FusionRing_dual (a : CategoryTheory.sl2Alcove 4) :
    su2Level4FusionRing.dual a = a := (rfl)

/-- Fusion multiplicities of `su2Level4FusionRing` agree with `CategoryTheory.sl2Fusion 4`. -/
@[simp] theorem su2Level4FusionRing_N (a b c : CategoryTheory.sl2Alcove 4) :
    su2Level4FusionRing.N a b c = CategoryTheory.sl2Fusion 4 a b c := (rfl)

/-! ### 2. Semion `AnyonSystem` on `ZMod 2` -/

private lemma hexagon_neg_of_conj {I : Type*} [Fintype I] (F : I → I → I → I → I → I → ℂ)
    (R : I → I → I → ℂ) (hF : ∀ a b c d e f, starRingEnd ℂ (F a b c d e f) = F a b c d e f)
    (hR : ∀ a b c, starRingEnd ℂ (R a b c) = (R b a c)⁻¹)
    (hpos : ∀ a b c d e g, R a c e * F a c b d e g * R b c g =
      ∑ f, F c a b d e f * R f c d * F a b c d f g) (a b c d e g : I) :
    (R c a e)⁻¹ * F a c b d e g * (R c b g)⁻¹ =
      ∑ f, F c a b d e f * (R c f d)⁻¹ * F a b c d f g := by
  simpa only [map_mul, map_sum, hF, hR] using congrArg (starRingEnd ℂ) (hpos a b c d e g)

private def semionFInt (a b c d e f : ZMod 2) : ℤ :=
  if decide (a + b = e ∧ e + c = d ∧ b + c = f ∧ a + f = d) then
    if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1
  else 0

/-- $6j$-symbol `F^{abc}_{d; ef}` of the semion anyon system (`F 1 1 1 1 0 0 = -1`, all other
admissible sextuples `1`, and `0` otherwise). -/
noncomputable def semionF (a b c d e f : ZMod 2) : ℂ :=
  if AdmissibleSextuple semionFusionRing a b c d e f then
    if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1
  else 0

private lemma semionF_eq_int (a b c d e f : ZMod 2) :
    semionF a b c d e f = (semionFInt a b c d e f : ℂ) := by
  have hadm : AdmissibleSextuple semionFusionRing a b c d e f ↔
      decide (a + b = e ∧ e + c = d ∧ b + c = f ∧ a + f = d) = true := by
    simp [admissibleSextuple_iff]
  simp only [semionF, semionFInt, hadm]; split_ifs <;> simp

private lemma sum_zmod2 (g : ZMod 2 → ℂ) : ∑ x : ZMod 2, g x = g 0 + g 1 := Fin.sum_univ_two g

/-- Invertible $6j$-system for semion anyons on `semionFusionRing`. -/
noncomputable def semionSixJ : SixJSystem semionFusionRing where
  F := semionF
  fInv a b c d f e := semionF a b c d e f
  admissible_zero _ _ _ _ _ _ h := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim
  fInv_admissible_zero _ _ _ _ _ _ h := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim
  mul_fInv {a b c d e e'} h1 h2 h3 h4 := by
    rw [sum_zmod2]; simp only [semionF_eq_int]
    simp only [semionFusionRing_admissibleTriple_iff] at h1 h2 h3 h4
    have hc : ∀ a b c d e e' : ZMod 2, a + b = e → e + c = d → a + b = e' → e' + c = d →
        semionFInt a b c d e 0 * semionFInt a b c d e' 0 +
          semionFInt a b c d e 1 * semionFInt a b c d e' 1 = if e = e' then 1 else 0 := by decide
    exact_mod_cast hc a b c d e e' h1 h2 h3 h4
  fInv_mul {a b c d f f'} h1 h2 h3 h4 := by
    rw [sum_zmod2]; simp only [semionF_eq_int]
    simp only [semionFusionRing_admissibleTriple_iff] at h1 h2 h3 h4
    have hc : ∀ a b c d f f' : ZMod 2, b + c = f → a + f = d → b + c = f' → a + f' = d →
        semionFInt a b c d 0 f * semionFInt a b c d 0 f' +
          semionFInt a b c d 1 f * semionFInt a b c d 1 f' = if f = f' then 1 else 0 := by decide
    exact_mod_cast hc a b c d f f' h1 h2 h3 h4
  pentagon a b c d e f g k l := by
    have hc (a b : ZMod 2) : ∀ c d e f g k l : ZMod 2,
        semionFInt f c d e g l * semionFInt a b l e f k =
          semionFInt a b c g f 0 * semionFInt a 0 d e g k * semionFInt b c d k 0 l +
            semionFInt a b c g f 1 * semionFInt a 1 d e g k * semionFInt b c d k 1 l := by
      fin_cases a <;> fin_cases b <;> decide
    rw [sum_zmod2]; simp only [semionF_eq_int]; exact_mod_cast hc a b c d e f g k l
  triangle_left b c d e f := by
    rw [semionFusionRing_one, semionF_eq_int]
    have hc : ∀ b c d e f : ZMod 2, semionFInt 0 b c d e f =
        if e = b ∧ f = d ∧ b + c = d then 1 else 0 := by decide
    simpa [semionFusionRing_admissibleTriple_iff] using congrArg (Int.cast (R := ℂ)) (hc b c d e f)
  triangle_mid a c d e f := by
    rw [semionFusionRing_one, semionF_eq_int]
    have hc : ∀ a c d e f : ZMod 2, semionFInt a 0 c d e f =
        if e = a ∧ f = c ∧ a + c = d then 1 else 0 := by decide
    simpa [semionFusionRing_admissibleTriple_iff] using congrArg (Int.cast (R := ℂ)) (hc a c d e f)
  triangle_right a b d e f := by
    rw [semionFusionRing_one, semionF_eq_int]
    have hc : ∀ a b d e f : ZMod 2, semionFInt a b 0 d e f =
        if e = d ∧ f = b ∧ a + b = d then 1 else 0 := by decide
    simpa [semionFusionRing_admissibleTriple_iff] using congrArg (Int.cast (R := ℂ)) (hc a b d e f)
  rigidity a := by simp only [semionFusionRing_dual]

/-- Braiding $R$-symbol for semion anyons (`R^{1, 1}_0 = i`, and `1` on all other triples). -/
noncomputable def semionRSym (a b c : ZMod 2) : ℂ :=
  if a = 1 ∧ b = 1 ∧ c = 0 then Complex.I else 1

/-- Nontrivial spherical pivotal sign `t_0 = 1`, `t_1 = -1` for semion anyons. -/
noncomputable def semionPivotal (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private lemma semion_hexagon_pos (a b c d e g : ZMod 2) :
    semionRSym a c e * semionF a c b d e g * semionRSym b c g =
      ∑ f : ZMod 2, semionF c a b d e f * semionRSym f c d * semionF a b c d f g := by
  let gAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
  let gMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  let gEv (x : ℤ × ℤ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I
  let rC (x y z : ZMod 2) : ℤ × ℤ := if x = 1 ∧ y = 1 ∧ z = 0 then (0, 1) else (1, 0)
  have hAdd (x y : ℤ × ℤ) : gEv (gAdd x y) = gEv x + gEv y := by
    simp only [gEv, gAdd, Int.cast_add]; ring
  have hMul (x y : ℤ × ℤ) : gEv (gMul x y) = gEv x * gEv y := by
    simp only [gEv, gMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
    linear_combination -(x.2 : ℂ) * (y.2 : ℂ) * Complex.I_sq
  have hR (x y z : ZMod 2) : semionRSym x y z = gEv (rC x y z) := by
    simp only [semionRSym, rC, gEv]; split_ifs <;> simp
  have hF (u v w x y z : ZMod 2) : semionF u v w x y z = gEv (semionFInt u v w x y z, 0) := by
    simp [semionF_eq_int, gEv]
  rw [sum_zmod2]; simp only [hR, hF, ← hMul, ← hAdd]
  exact congrArg gEv (by revert a b c d e g; decide)

/-- Complete multiplicity-free `AnyonSystem (ZMod 2)` for semion anyons. -/
noncomputable def semionAnyonSystem : AnyonSystem (ZMod 2) where
  __ := semionFusionRing
  sixJ := semionSixJ
  rSym := semionRSym
  rSym_ne_zero {_ _ _} _ := by
    simp only [semionRSym]; split_ifs; exacts [Complex.I_ne_zero, one_ne_zero]
  hexagon_pos := semion_hexagon_pos
  hexagon_neg := hexagon_neg_of_conj semionF semionRSym
    (fun u v w x y z ↦ by simp [semionF_eq_int])
    (fun x y z ↦ by
      simp only [semionRSym]; by_cases h : x = 1 ∧ y = 1 ∧ z = 0
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · simp [h, show ¬ (y = 1 ∧ x = 1 ∧ z = 0) from fun ⟨hy, hx, hz⟩ ↦ h ⟨hx, hy, hz⟩])
    semion_hexagon_pos
  pivotal := semionPivotal
  pivotal_eq_one_or_neg_one a := by
    simp only [semionPivotal]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
  pivotal_one := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  pivotal_compat {a b c} hadm := by
    have hpiv (x : ZMod 2) : semionPivotal x = ((if x = 0 then (1 : ℤ) else -1 : ℤ) : ℂ) := by
      simp only [semionPivotal]; split_ifs <;> simp
    have hcheck : ∀ x y z : ZMod 2, x + y = z →
        (if x = 0 then (1 : ℤ) else -1) * (if y = 0 then 1 else -1) * (if z = 0 then 1 else -1) =
        semionFInt x y z 0 z x * semionFInt y z x 0 x y * semionFInt z x y 0 y z := by decide
    change semionPivotal a * semionPivotal b * semionPivotal c =
      semionF a b (semionFusionRing.dual c) semionFusionRing.one c (semionFusionRing.dual a) *
        semionF b (semionFusionRing.dual c) a semionFusionRing.one
          (semionFusionRing.dual a) (semionFusionRing.dual b) *
        semionF (semionFusionRing.dual c) a b semionFusionRing.one (semionFusionRing.dual b) c
    simp only [semionFusionRing_dual, semionFusionRing_one, semionF_eq_int, hpiv]
    exact_mod_cast hcheck a b c (semionFusionRing_admissibleTriple_iff.mp hadm)

/-- Nontrivial $6j$-symbol `F^{111}_{1; 00} = -1` of `semionAnyonSystem`. -/
@[simp] theorem semionAnyonSystem_F_semion : semionAnyonSystem.F 1 1 1 1 0 0 = -1 := by
  change semionF 1 1 1 1 0 0 = -1
  rw [semionF_eq_int, (by decide : semionFInt 1 1 1 1 0 0 = -1)]; norm_num

/-- Semion braiding scalar `R^{1, 1}_0 = i`. -/
@[simp] theorem semionAnyonSystem_rSym_semion : semionAnyonSystem.rSym 1 1 0 = Complex.I := by
  change semionRSym 1 1 0 = Complex.I; simp [semionRSym]

/-- Semion Frobenius--Schur / pivotal sign `t_1 = -1`. -/
@[simp] theorem semionAnyonSystem_pivotal_semion : semionAnyonSystem.pivotal 1 = -1 := by
  change semionPivotal 1 = -1; simp [semionPivotal, (by decide : (1 : ZMod 2) ≠ 0)]

/-! ### 3. Fibonacci `AnyonSystem` on `Bool` -/

/-- The golden ratio `φ = (1 + √5) / 2` on `ℝ`. -/
noncomputable abbrev phi : ℝ := Real.goldenRatio

/-- Complex golden ratio `φ ∈ ℂ`. -/
noncomputable def phiC : ℂ := (phi : ℂ)

/-- Complex square root `√(φ⁻¹) ∈ ℂ` appearing in the unitary Fibonacci $F$-matrix. -/
noncomputable def sqrtPhiInvC : ℂ := ((Real.sqrt phi⁻¹ : ℝ) : ℂ)

/-- Positivity `0 < φ`. -/
theorem phi_pos : 0 < phi := Real.goldenRatio_pos

/-- Golden-ratio quadratic identity `φ² = φ + 1`. -/
theorem phi_sq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq

/-- Reciprocal identity `φ⁻¹ = φ - 1`. -/
theorem phi_inv_eq : phi⁻¹ = phi - 1 := by
  have hne : phi ≠ 0 := Real.goldenRatio_ne_zero
  apply mul_left_cancel₀ hne; rw [mul_inv_cancel₀ hne]; linear_combination -phi_sq

/-- Complex quadratic identity `phiC ^ 2 = phiC + 1`. -/
theorem phiC_sq : phiC ^ 2 = phiC + 1 := by dsimp only [phiC]; exact_mod_cast phi_sq

/-- Complex reciprocal identity `phiC⁻¹ = phiC - 1`. -/
theorem phiC_inv_eq : phiC⁻¹ = phiC - 1 := by
  dsimp only [phiC]; rw [← Complex.ofReal_inv]; exact_mod_cast phi_inv_eq

/-- Square identity `sqrtPhiInvC ^ 2 = phiC⁻¹`. -/
@[simp] theorem sqrtPhiInvC_sq : sqrtPhiInvC ^ 2 = phiC⁻¹ := by
  dsimp only [sqrtPhiInvC, phiC]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (inv_nonneg.mpr phi_pos.le), Complex.ofReal_inv]

/-- Quartic relation `sqrtPhiInvC ^ 4 + sqrtPhiInvC ^ 2 = 1` (`φ⁻² + φ⁻¹ = 1`). -/
theorem sqrtPhiInvC_pow_four_add_sq : sqrtPhiInvC ^ 4 + sqrtPhiInvC ^ 2 = 1 := by
  rw [show sqrtPhiInvC ^ 4 = (sqrtPhiInvC ^ 2) ^ 2 by ring, sqrtPhiInvC_sq]
  have hne : phiC ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  calc phiC ^ 2 * (phiC⁻¹ ^ 2 + phiC⁻¹)
      = (phiC * phiC⁻¹) ^ 2 + phiC * (phiC * phiC⁻¹) := by ring
    _ = 1 + phiC := by rw [mul_inv_cancel₀ hne]; ring
    _ = phiC ^ 2 * 1 := by linear_combination -phiC_sq

/-- Unitary symmetric $6j$-symbol `F^{abc}_{d; ef}` for Fibonacci anyons (`false = 1`, `true = τ`),
with `F^{τττ}_τ = [[φ⁻¹, φ⁻¹/²], [φ⁻¹/², -φ⁻¹]]`. -/
noncomputable def fibonacciF (a b c d e f : Bool) : ℂ :=
  if AdmissibleSextuple fibonacciFusionRing a b c d e f then
    if a && b && c && d then
      match e, f with
      | false, false => phiC⁻¹ | false, true | true, false => sqrtPhiInvC | true, true => -phiC⁻¹
    else 1
  else 0

private def fibAdmBool (a b c : Bool) : Bool :=
  match a, b, c with
  | false, false, false | false, true, true | true, false, true
  | true, true, false | true, true, true => true
  | _, _, _ => false

private def fibSexBool (a b c d e f : Bool) : Bool :=
  fibAdmBool a b e && fibAdmBool e c d && fibAdmBool b c f && fibAdmBool a f d

@[simp] private lemma fibAdmBool_iff (a b c : Bool) :
    fibonacciFusionRing.AdmissibleTriple a b c ↔ fibAdmBool a b c = true := by
  have hN : CategoryTheory.ModularFusionRing.fibonacci.fusion a b c =
      if fibAdmBool a b c then 1 else 0 := by
    cases a <;> cases b <;> cases c <;> decide
  rw [MultiplicityFreeFusionRing.admissibleTriple_iff]
  change CategoryTheory.ModularFusionRing.fibonacci.fusion a b c ≠ 0 ↔ fibAdmBool a b c = true
  rw [hN]
  cases fibAdmBool a b c <;> simp

private def fibFCode (a b c d e f : Bool) : ℤ × ℤ × ℤ × ℤ :=
  if fibSexBool a b c d e f then
    if a && b && c && d then
      match e, f with
      | false, false => (0, 0, 1, 0) | false, true | true, false => (0, 1, 0, 0)
      | true, true => (0, 0, -1, 0)
    else (1, 0, 0, 0)
  else (0, 0, 0, 0)

private def fibAdd (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

private def fibMul (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let c4 := x.2.1 * y.2.2.2 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.1
  let c5 := x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1
  let c6 := x.2.2.2 * y.2.2.2
  (x.1 * y.1 + c4 - c6, x.1 * y.2.1 + x.2.1 * y.1 + c5,
   x.1 * y.2.2.1 + x.2.1 * y.2.1 + x.2.2.1 * y.1 - c4 + 2 * c6,
   x.1 * y.2.2.2 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2 * y.1 - c5)

private noncomputable def fibEval (q : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  (q.1 : ℂ) + (q.2.1 : ℂ) * sqrtPhiInvC + (q.2.2.1 : ℂ) * sqrtPhiInvC ^ 2 +
    (q.2.2.2 : ℂ) * sqrtPhiInvC ^ 3

private lemma fibEval_add (x y : ℤ × ℤ × ℤ × ℤ) :
    fibEval (fibAdd x y) = fibEval x + fibEval y := by
  simp only [fibEval, fibAdd, Int.cast_add]; ring

private lemma fibEval_mul (x y : ℤ × ℤ × ℤ × ℤ) :
    fibEval (fibMul x y) = fibEval x * fibEval y := by
  simp only [fibEval, fibMul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination -(((x.2.1 : ℂ) * y.2.2.2 + (x.2.2.1 : ℂ) * y.2.2.1 + (x.2.2.2 : ℂ) * y.2.1) +
    ((x.2.2.1 : ℂ) * y.2.2.2 + (x.2.2.2 : ℂ) * y.2.2.1) * sqrtPhiInvC +
    (x.2.2.2 : ℂ) * y.2.2.2 * (sqrtPhiInvC ^ 2 - 1)) * sqrtPhiInvC_pow_four_add_sq

private lemma fibonacciF_eq_fibEval (a b c d e f : Bool) :
    fibonacciF a b c d e f = fibEval (fibFCode a b c d e f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [fibonacciF, fibFCode, fibSexBool, fibAdmBool, fibEval]

/-- Invertible $6j$-system for Fibonacci anyons on `fibonacciFusionRing`. -/
noncomputable def fibonacciSixJ : SixJSystem fibonacciFusionRing where
  F := fibonacciF
  fInv a b c d f e := fibonacciF a b c d e f
  admissible_zero _ _ _ _ _ _ h := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim
  fInv_admissible_zero _ _ _ _ _ _ h := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim
  mul_fInv {a b c d e e'} h1 h2 h3 h4 := by
    have hc : ∀ a b c d e e' : Bool, fibAdmBool a b e = true → fibAdmBool e c d = true →
        fibAdmBool a b e' = true → fibAdmBool e' c d = true →
        fibAdd (fibMul (fibFCode a b c d e true) (fibFCode a b c d e' true))
          (fibMul (fibFCode a b c d e false) (fibFCode a b c d e' false)) =
          if e = e' then (1, 0, 0, 0) else (0, 0, 0, 0) := by decide
    rw [Fintype.sum_bool]; simp only [fibonacciF_eq_fibEval, ← fibEval_mul, ← fibEval_add]
    rw [hc a b c d e e' ((fibAdmBool_iff ..).mp h1) ((fibAdmBool_iff ..).mp h2)
      ((fibAdmBool_iff ..).mp h3) ((fibAdmBool_iff ..).mp h4)]
    split_ifs <;> simp [fibEval]
  fInv_mul {a b c d f f'} h1 h2 h3 h4 := by
    have hc : ∀ a b c d f f' : Bool, fibAdmBool b c f = true → fibAdmBool a f d = true →
        fibAdmBool b c f' = true → fibAdmBool a f' d = true →
        fibAdd (fibMul (fibFCode a b c d true f) (fibFCode a b c d true f'))
          (fibMul (fibFCode a b c d false f) (fibFCode a b c d false f')) =
          if f = f' then (1, 0, 0, 0) else (0, 0, 0, 0) := by decide
    rw [Fintype.sum_bool]; simp only [fibonacciF_eq_fibEval, ← fibEval_mul, ← fibEval_add]
    rw [hc a b c d f f' ((fibAdmBool_iff ..).mp h1) ((fibAdmBool_iff ..).mp h2)
      ((fibAdmBool_iff ..).mp h3) ((fibAdmBool_iff ..).mp h4)]
    split_ifs <;> simp [fibEval]
  pentagon a b c d e f g k l := by
    have hc (a b : Bool) : ∀ c d e f g k l : Bool,
        fibMul (fibFCode f c d e g l) (fibFCode a b l e f k) =
          fibAdd (fibMul (fibMul (fibFCode a b c g f true) (fibFCode a true d e g k))
              (fibFCode b c d k true l))
            (fibMul (fibMul (fibFCode a b c g f false) (fibFCode a false d e g k))
              (fibFCode b c d k false l)) := by cases a <;> cases b <;> decide
    rw [Fintype.sum_bool]; simp only [fibonacciF_eq_fibEval, ← fibEval_mul, ← fibEval_add]
    exact congrArg fibEval (hc a b c d e f g k l)
  triangle_left b c d e f := by
    rw [fibonacciFusionRing_one, fibonacciF_eq_fibEval]
    have hc : ∀ b c d e f : Bool, fibFCode false b c d e f =
        if e = b ∧ f = d ∧ fibAdmBool b c d = true then (1, 0, 0, 0) else (0, 0, 0, 0) := by decide
    rw [hc]; simp only [fibAdmBool_iff]; split_ifs <;> simp [fibEval]
  triangle_mid a c d e f := by
    rw [fibonacciFusionRing_one, fibonacciF_eq_fibEval]
    have hc : ∀ a c d e f : Bool, fibFCode a false c d e f =
        if e = a ∧ f = c ∧ fibAdmBool a c d = true then (1, 0, 0, 0) else (0, 0, 0, 0) := by decide
    rw [hc]; simp only [fibAdmBool_iff]; split_ifs <;> simp [fibEval]
  triangle_right a b d e f := by
    rw [fibonacciFusionRing_one, fibonacciF_eq_fibEval]
    have hc : ∀ a b d e f : Bool, fibFCode a b false d e f =
        if e = d ∧ f = b ∧ fibAdmBool a b d = true then (1, 0, 0, 0) else (0, 0, 0, 0) := by decide
    rw [hc]; simp only [fibAdmBool_iff]; split_ifs <;> simp [fibEval]
  rigidity _ := rfl

/-- Braiding $R$-symbol for Fibonacci anyons (`R^{ττ}_1 = e^{-4πi/5}`, `R^{ττ}_τ = e^{3πi/5}`). -/
noncomputable def fibonacciRSym (a b c : Bool) : ℂ :=
  if a && b then
    if c then Complex.exp ((3 : ℂ) * Real.pi * Complex.I / 5)
    else Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5)
  else 1

private noncomputable def zeta10 : ℂ := Complex.exp (Real.pi * Complex.I / 5)

private lemma zeta10_pow_five : zeta10 ^ 5 = -1 := by
  rw [zeta10, ← Complex.exp_nat_mul,
    show (5 : ℕ) * (Real.pi * Complex.I / 5) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

private lemma zeta10_cyclotomic : zeta10 ^ 4 - zeta10 ^ 3 + zeta10 ^ 2 - zeta10 + 1 = 0 := by
  have hprod : (zeta10 + 1) * (zeta10 ^ 4 - zeta10 ^ 3 + zeta10 ^ 2 - zeta10 + 1) = 0 := by
    linear_combination zeta10_pow_five
  refine (mul_eq_zero.mp hprod).resolve_left fun h0 ↦ ?_
  have hre := congrArg Complex.re h0
  rw [show zeta10 = Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) by
      dsimp only [zeta10]; congr 1; push_cast; ring,
    Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.zero_re,
    Real.cos_pi_div_five] at hre
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

private lemma phiC_inv_eq_zeta10 : phiC⁻¹ = zeta10 ^ 2 - zeta10 ^ 3 := by
  have hinv : zeta10⁻¹ = -(zeta10 ^ 4) :=
    inv_eq_of_mul_eq_one_right (by linear_combination -zeta10_pow_five)
  have hz : zeta10 = Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [zeta10]; congr 1; push_cast; ring
  have hsum : zeta10 + zeta10⁻¹ = phiC := by
    rw [hz, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_five,
        phiC, phi, Real.goldenRatio, Complex.ofReal_re]; ring
    · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, phiC,
        Complex.ofReal_im]; ring
  linear_combination phiC_inv_eq - hsum + hinv - zeta10_cyclotomic

private lemma fibonacci_hexagon_pos (a b c d e g : Bool) :
    fibonacciRSym a c e * fibonacciF a c b d e g * fibonacciRSym b c g =
      ∑ f : Bool, fibonacciF c a b d e f * fibonacciRSym f c d * fibonacciF a b c d f g := by
  have hRf : fibonacciRSym true true false = -zeta10 := by
    change Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5) = -zeta10
    rw [show -(4 : ℂ) * Real.pi * Complex.I / 5 =
        (Real.pi * Complex.I / 5) - Real.pi * Complex.I by ring,
      sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    dsimp only [zeta10]; norm_num
  have hRt : fibonacciRSym true true true = zeta10 ^ 3 := by
    change Complex.exp ((3 : ℂ) * Real.pi * Complex.I / 5) = zeta10 ^ 3
    rw [zeta10, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [Fintype.sum_bool]
  cases c with
  | false =>
    have hR (x y : Bool) : fibonacciRSym x false y = 1 := by cases x <;> rfl
    simp only [hR, one_mul, mul_one, fibonacciF_eq_fibEval, ← fibEval_mul, ← fibEval_add]
    exact congrArg fibEval (by revert a b d e g; decide)
  | true =>
    cases a with
    | false =>
      cases b <;> cases d <;> cases e <;> cases g <;> simp [fibonacciF, fibAdmBool, fibonacciRSym]
    | true =>
      cases b with
      | false =>
        cases d <;> cases e <;> cases g <;> simp [fibonacciF, fibAdmBool, fibonacciRSym]
      | true =>
        cases d with
        | false =>
          have h0f : fibonacciRSym false true false = 1 := rfl
          cases e <;> cases g <;> simp [fibonacciF, fibAdmBool, hRf, hRt, h0f]
          linear_combination zeta10 * zeta10_pow_five
        | true =>
          have h1 : fibonacciRSym false true true = 1 := rfl
          cases e <;> cases g <;>
            simp only [fibonacciF, admissibleSextuple_iff, fibAdmBool_iff, fibAdmBool,
              Bool.and_self, and_self, ↓reduceIte, h1, hRf, hRt, mul_one]
          · linear_combination -phiC⁻¹ * phiC_inv_eq_zeta10 - zeta10 ^ 3 * sqrtPhiInvC_sq
          · linear_combination -sqrtPhiInvC * (1 - zeta10 ^ 3) * phiC_inv_eq_zeta10 -
              sqrtPhiInvC * (zeta10 - 1) * zeta10_pow_five - sqrtPhiInvC * zeta10_cyclotomic
          · linear_combination -sqrtPhiInvC * (1 - zeta10 ^ 3) * phiC_inv_eq_zeta10 -
              sqrtPhiInvC * (zeta10 - 1) * zeta10_pow_five - sqrtPhiInvC * zeta10_cyclotomic
          · linear_combination -sqrtPhiInvC_sq - phiC⁻¹ * zeta10 ^ 3 * phiC_inv_eq_zeta10 -
              phiC⁻¹ * zeta10_pow_five

/-- Complete multiplicity-free `AnyonSystem Bool` for Fibonacci anyons (`false = 1`, `true = τ`). -/
noncomputable def fibonacciAnyonSystem : AnyonSystem Bool where
  __ := fibonacciFusionRing
  sixJ := fibonacciSixJ
  rSym := fibonacciRSym
  rSym_ne_zero {a b c} _ := by
    cases a <;> cases b <;> cases c <;> simp [fibonacciRSym, Complex.exp_ne_zero]
  hexagon_pos := fibonacci_hexagon_pos
  hexagon_neg := hexagon_neg_of_conj fibonacciF fibonacciRSym
    (fun u v w x y z ↦ by
      have h1 : (starRingEnd ℂ) phiC = phiC := Complex.conj_ofReal _
      have h2 : (starRingEnd ℂ) sqrtPhiInvC = sqrtPhiInvC := Complex.conj_ofReal _
      simp only [fibonacciF]; split_ifs <;> cases y <;> cases z <;> simp [h1, h2])
    (fun x y z ↦ by
      cases x <;> cases y <;> cases z
      · simp [fibonacciRSym]
      · simp [fibonacciRSym]
      · simp [fibonacciRSym]
      · simp [fibonacciRSym]
      · simp [fibonacciRSym]
      · simp [fibonacciRSym]
      · change (starRingEnd ℂ) (Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5)) =
          (Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5))⁻¹
        rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1
        simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
        rw [show (starRingEnd ℂ) (4 : ℂ) = 4 from map_ofNat _ 4,
          show (starRingEnd ℂ) (5 : ℂ) = 5 from map_ofNat _ 5]
        ring
      · change (starRingEnd ℂ) (Complex.exp ((3 : ℂ) * Real.pi * Complex.I / 5)) =
          (Complex.exp ((3 : ℂ) * Real.pi * Complex.I / 5))⁻¹
        rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1
        simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [show (starRingEnd ℂ) (3 : ℂ) = 3 from map_ofNat _ 3,
          show (starRingEnd ℂ) (5 : ℂ) = 5 from map_ofNat _ 5]
        ring)
    fibonacci_hexagon_pos
  pivotal _ := 1
  pivotal_eq_one_or_neg_one _ := Or.inl rfl
  pivotal_one := rfl
  pivotal_compat {a b c} hadm := by
    have h1 := (fibAdmBool_iff a b c).mp hadm
    change (1 : ℂ) * 1 * 1 =
      fibonacciF a b c false c a * fibonacciF b c a false a b * fibonacciF c a b false b c
    revert a b c h1; intro a b c h1
    cases a <;> cases b <;> cases c <;> simp_all [fibonacciF, fibAdmBool]

/-! ### 4. $SU(2)_4$ Fusion Rules, Cui--Wang Braid Matrices, and Qutrit Hadamard Gate -/

/-- Vacuum label `1` (`0`) in $SU(2)_4$ (`CategoryTheory.sl2Alcove 4`). -/
def su24One : CategoryTheory.sl2Alcove 4 := 0

/-- Metaplectic spin-$1/2$ anyon label `X_ϵ` (`1`) in $SU(2)_4$. -/
def su24Xe : CategoryTheory.sl2Alcove 4 := ⟨1, by omega⟩

/-- Spin-$1$ anyon label `Y` (`2`) in $SU(2)_4$. -/
def su24Y : CategoryTheory.sl2Alcove 4 := ⟨2, by omega⟩

/-- Spin-$3/2$ anyon label `X_ϵ'` (`3`) in $SU(2)_4$. -/
def su24Xep : CategoryTheory.sl2Alcove 4 := ⟨3, by omega⟩

/-- Spin-$2$ boson label `Z` (`4`) in $SU(2)_4$. -/
def su24Z : CategoryTheory.sl2Alcove 4 := ⟨4, by omega⟩

/-- Fusion identity `X_ϵ * X_ϵ = 1 + Y` (`X_e ** 2 == one + Y`) in the $SU(2)_4$ Verlinde ring. -/
theorem su24_Xe_mul_Xe :
    FusionRingElem.ofLabel su2Level4FusionRing su24Xe *
        FusionRingElem.ofLabel su2Level4FusionRing su24Xe =
      FusionRingElem.ofLabel su2Level4FusionRing su24One +
        FusionRingElem.ofLabel su2Level4FusionRing su24Y := by
  ext c
  simp only [FusionRingElem.mul_coeff, FusionRingElem.add_coeff, FusionRingElem.ofLabel_coeff,
    su2Level4FusionRing_N]
  rw [Finset.sum_eq_single su24Xe (fun a _ ha ↦ by simp [ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single su24Xe (fun b _ hb ↦ by simp [hb])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, one_mul]; revert c; decide

/-- Admissible intermediate-channel pairs `(d₁, d₂)` for `(X_ϵ × X_ϵ) × (X_ϵ × X_ϵ) → Y` in
$SU(2)_4$ are precisely `(Y, Y)`, `(1, Y)`, and `(Y, 1)`. -/
theorem su24_compBasis_iff (d₁ d₂ : CategoryTheory.sl2Alcove 4) :
    (su2Level4FusionRing.AdmissibleTriple su24Xe su24Xe d₁ ∧
      su2Level4FusionRing.AdmissibleTriple su24Xe su24Xe d₂ ∧
      su2Level4FusionRing.AdmissibleTriple d₁ d₂ su24Y) ↔
      (d₁ = su24Y ∧ d₂ = su24Y) ∨ (d₁ = su24One ∧ d₂ = su24Y) ∨
        (d₁ = su24Y ∧ d₂ = su24One) := by
  simp only [MultiplicityFreeFusionRing.admissibleTriple_iff, su2Level4FusionRing_N]
  revert d₁ d₂; decide

/-- Primitive $48$th root of unity `ζ₄₈ = e^{2πi / 48}`. -/
noncomputable def zeta48 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 48)

/-- Global phase `γ = e^{πi / 12} = ζ₄₈²` (`su24.root_of_unity(1/12)`). -/
noncomputable def su24Gamma : ℂ := Complex.exp (Real.pi * Complex.I / 12)

/-- Primitive cube root of unity `ω = e^{2πi / 3}` (`su24.root_of_unity(2/3)`). -/
noncomputable def su24Omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- `su24Gamma` equals `zeta48 ^ 2`. -/
theorem su24Gamma_eq_zeta48_sq : su24Gamma = zeta48 ^ 2 := by
  rw [zeta48, ← Complex.exp_nat_mul, su24Gamma]; congr 1; push_cast; ring

private lemma I_mul_sqrt3_sq : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma zeta48_pow_eight_cart :
    zeta48 ^ 8 = (1 / 2 : ℂ) + (1 / 2 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ)) := by
  rw [zeta48, ← Complex.exp_nat_mul,
    show (8 : ℕ) * (2 * Real.pi * Complex.I / 48) = (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]; simp
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]; simp; ring

private lemma su24Omega_cart :
    su24Omega = (-1 / 2 : ℂ) + (1 / 2 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ)) := by
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [show su24Omega = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by
    dsimp only [su24Omega]; congr 1; push_cast; ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, hcos]; simp
  · rw [Complex.exp_ofReal_mul_I_im, hsin]; simp; ring

private lemma su24Omega_sq_cart :
    su24Omega ^ 2 = (-1 / 2 : ℂ) + (-1 / 2 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ)) := by
  rw [su24Omega_cart]; linear_combination (1 / 4 : ℂ) * I_mul_sqrt3_sq

/-- Cyclotomic identity `ω = ζ₄₈⁸ - 1` (`omega == zeta48^8 - 1`). -/
theorem su24Omega_eq_zeta48 : su24Omega = zeta48 ^ 8 - 1 := by
  rw [su24Omega_cart, zeta48_pow_eight_cart]; ring

/-- Cyclotomic identity `ω² = -ζ₄₈⁸`. -/
theorem su24Omega_sq_eq_neg_zeta48 : su24Omega ^ 2 = -(zeta48 ^ 8) := by
  rw [su24Omega_sq_cart, zeta48_pow_eight_cart]; ring

/-- Normalized braid generator `σ₁ / γ` on `{|YY⟩, |1Y⟩, |Y1⟩}`. -/
noncomputable def su24Sig1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, su24Omega, 0; 0, 0, 1]

/-- Normalized braid generator `σ₂ / γ` on `{|YY⟩, |1Y⟩, |Y1⟩}`. -/
noncomputable def su24Sig2 : Matrix (Fin 3) (Fin 3) ℂ :=
  (-Complex.I / (Real.sqrt 3 : ℂ)) •
    !![su24Omega, su24Omega ^ 2, su24Omega ^ 2;
       su24Omega ^ 2, su24Omega, su24Omega ^ 2;
       su24Omega ^ 2, su24Omega ^ 2, su24Omega]

/-- Normalized braid generator `σ₃ / γ` on `{|YY⟩, |1Y⟩, |Y1⟩}`. -/
noncomputable def su24Sig3 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, su24Omega]

/-- Explicit cyclotomic matrix form `σ₁ / γ = diag(1, ζ₄₈⁸ - 1, 1)`
(`source/numerical_ex.tex`, lines 39--51). -/
theorem su24Sig1_eq_zeta48 :
    su24Sig1 = !![1, 0, 0; 0, zeta48 ^ 8 - 1, 0; 0, 0, 1] := by
  rw [su24Sig1, su24Omega_eq_zeta48]

/-- Explicit cyclotomic matrix form `σ₃ / γ = diag(1, 1, ζ₄₈⁸ - 1)`
(`source/numerical_ex.tex`, lines 39--51). -/
theorem su24Sig3_eq_zeta48 :
    su24Sig3 = !![1, 0, 0; 0, 1, 0; 0, 0, zeta48 ^ 8 - 1] := by
  rw [su24Sig3, su24Omega_eq_zeta48]

private abbrev Z3Mat := Fin 3 → Fin 3 → ℤ × ℤ
private def z3Add (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
private def z3Mul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private noncomputable def z3Eval (x : ℤ × ℤ) : ℂ :=
  (x.1 : ℂ) + (x.2 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ))

private lemma z3Eval_injective : Function.Injective z3Eval := by
  intro x y h
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [z3Eval, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_zero, add_zero, one_mul, Complex.add_im, Complex.mul_im, zero_add] at hre him
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact Prod.ext (Int.cast_injective (α := ℝ) hre)
    (Int.cast_injective (α := ℝ) (mul_right_cancel₀ hs3 him))

private def z3MatId (c : ℤ) : Z3Mat := fun i j ↦ if i = j then (c, 0) else (0, 0)
private def z3MatScale (c : ℤ) (A : Z3Mat) : Z3Mat := fun i j ↦ (c * (A i j).1, c * (A i j).2)
private def z3MatMul (A B : Z3Mat) : Z3Mat := fun i k ↦
  z3Add (z3Add (z3Mul (A i 0) (B 0 k)) (z3Mul (A i 1) (B 1 k))) (z3Mul (A i 2) (B 2 k))
private def z3MatConjT (A : Z3Mat) : Z3Mat := fun i j ↦ ((A j i).1, -(A j i).2)
private noncomputable def z3MatEval (A : Z3Mat) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ z3Eval (A i j)

private def z3MatEq (A B : Z3Mat) : Bool :=
  decide (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧
    A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧
    A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2)

private lemma z3Mat_eq_of_bool {A B : Z3Mat} (h : z3MatEq A B = true) : A = B := by
  simp only [z3MatEq, decide_eq_true_eq] at h
  funext i j; fin_cases i <;> fin_cases j <;> tauto

private lemma z3MatEval_injective : Function.Injective z3MatEval :=
  fun _ _ h ↦ funext fun i ↦ funext fun j ↦ z3Eval_injective (congr_fun (congr_fun h i) j)

private lemma z3Eval_mul (x y : ℤ × ℤ) : z3Eval (z3Mul x y) = z3Eval x * z3Eval y := by
  simp only [z3Eval, z3Mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination -(x.2 : ℂ) * (y.2 : ℂ) * I_mul_sqrt3_sq

private lemma z3MatEval_mul (A B : Z3Mat) :
    z3MatEval (z3MatMul A B) = z3MatEval A * z3MatEval B := by
  have hadd (x y : ℤ × ℤ) : z3Eval (z3Add x y) = z3Eval x + z3Eval y := by
    simp only [z3Eval, z3Add, Int.cast_add]; ring
  ext i k
  simp only [z3MatEval, z3MatMul, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
    hadd, z3Eval_mul]

private lemma z3MatEval_scale (c : ℤ) (A : Z3Mat) :
    z3MatEval (z3MatScale c A) = (c : ℂ) • z3MatEval A := by
  ext i j; simp only [z3MatEval, z3MatScale, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    z3Eval, Int.cast_mul]; ring

private lemma z3MatEval_id (c : ℤ) : z3MatEval (z3MatId c) = (c : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [z3MatEval, z3MatId, z3Eval]

private lemma z3MatEval_conjT (A : Z3Mat) : z3MatEval (z3MatConjT A) = (z3MatEval A)ᴴ := by
  ext i j; simp [z3MatEval, z3MatConjT, z3Eval, Matrix.conjTranspose_apply]

private def s1Z : Z3Mat := fun i j ↦
  if i = 0 ∧ j = 0 then (6, 0) else if i = 1 ∧ j = 1 then (-3, 3) else
  if i = 2 ∧ j = 2 then (6, 0) else (0, 0)
private def s2Z : Z3Mat := fun i j ↦ if i = j then (3, 1) else (-3, 1)
private def s3Z : Z3Mat := fun i j ↦
  if i = 0 ∧ j = 0 then (6, 0) else if i = 1 ∧ j = 1 then (6, 0) else
  if i = 2 ∧ j = 2 then (-3, 3) else (0, 0)

private lemma su24Sig1_scale : (6 : ℂ) • su24Sig1 = z3MatEval s1Z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su24Sig1, s1Z, z3MatEval, z3Eval, su24Omega_cart]; ring

private lemma su24Sig2_scale : (6 : ℂ) • su24Sig2 = z3MatEval s2Z := by
  have hc : -Complex.I / (Real.sqrt 3 : ℂ) = (-1 / 3 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ)) := by
    have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    apply mul_right_cancel₀ hs3; rw [div_mul_cancel₀ _ hs3]
    have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc -Complex.I = (-1 / 3 : ℂ) * Complex.I * 3 := by ring
      _ = (-1 / 3 : ℂ) * Complex.I * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) := by rw [hsq]
      _ = (-1 / 3 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ) := by ring
  have h1 : (-Complex.I / (Real.sqrt 3 : ℂ)) * su24Omega =
      (1 / 2 : ℂ) + (1 / 6 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ)) := by
    rw [hc, su24Omega_cart]; linear_combination (-1 / 6 : ℂ) * I_mul_sqrt3_sq
  have h2 : (-Complex.I / (Real.sqrt 3 : ℂ)) * su24Omega ^ 2 =
      (-1 / 2 : ℂ) + (1 / 6 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ)) := by
    rw [hc, su24Omega_sq_cart]; linear_combination (1 / 6 : ℂ) * I_mul_sqrt3_sq
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su24Sig2, s2Z, z3MatEval, z3Eval, h1, h2] <;> ring

private lemma su24Sig3_scale : (6 : ℂ) • su24Sig3 = z3MatEval s3Z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su24Sig3, s3Z, z3MatEval, z3Eval, su24Omega_cart]; ring

private lemma smul_mat_inj {c : ℂ} (hc : c ≠ 0) {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (h : c • A = c • B) : A = B := by simpa [hc] using congrArg (c⁻¹ • ·) h

/-- Adjacent braid relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` for the normalized $SU(2)_4$ matrices. -/
theorem su24Sig1_braid_su24Sig2 :
    su24Sig1 * su24Sig2 * su24Sig1 = su24Sig2 * su24Sig1 * su24Sig2 := by
  apply smul_mat_inj (by norm_num : (216 : ℂ) ≠ 0)
  have h216 (X Y Z : Matrix (Fin 3) (Fin 3) ℂ) :
      (216 : ℂ) • (X * Y * Z) = ((6 : ℂ) • X) * ((6 : ℂ) • Y) * ((6 : ℂ) • Z) := by
    simp [smul_smul]; norm_num
  rw [h216, h216, su24Sig1_scale, su24Sig2_scale, ← z3MatEval_mul, ← z3MatEval_mul,
    ← z3MatEval_mul, ← z3MatEval_mul]
  exact congrArg z3MatEval (z3Mat_eq_of_bool (by decide))

/-- Adjacent braid relation `σ₂ σ₃ σ₂ = σ₃ σ₂ σ₃` for the normalized $SU(2)_4$ matrices. -/
theorem su24Sig2_braid_su24Sig3 :
    su24Sig2 * su24Sig3 * su24Sig2 = su24Sig3 * su24Sig2 * su24Sig3 := by
  apply smul_mat_inj (by norm_num : (216 : ℂ) ≠ 0)
  have h216 (X Y Z : Matrix (Fin 3) (Fin 3) ℂ) :
      (216 : ℂ) • (X * Y * Z) = ((6 : ℂ) • X) * ((6 : ℂ) • Y) * ((6 : ℂ) • Z) := by
    simp [smul_smul]; norm_num
  rw [h216, h216, su24Sig2_scale, su24Sig3_scale, ← z3MatEval_mul, ← z3MatEval_mul,
    ← z3MatEval_mul, ← z3MatEval_mul]
  exact congrArg z3MatEval (z3Mat_eq_of_bool (by decide))

/-- Far-commutation relation `σ₁ σ₃ = σ₃ σ₁` for the normalized $SU(2)_4$ matrices. -/
theorem su24Sig1_comm_su24Sig3 : su24Sig1 * su24Sig3 = su24Sig3 * su24Sig1 := by
  apply smul_mat_inj (by norm_num : (36 : ℂ) ≠ 0)
  have h36 (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
      (36 : ℂ) • (X * Y) = ((6 : ℂ) • X) * ((6 : ℂ) • Y) := by simp [smul_smul]; norm_num
  rw [h36, h36, su24Sig1_scale, su24Sig3_scale, ← z3MatEval_mul, ← z3MatEval_mul]
  exact congrArg z3MatEval (z3Mat_eq_of_bool (by decide))

private lemma unitarity_of_scale {M : Matrix (Fin 3) (Fin 3) ℂ} {Z : Z3Mat}
    (hM : (6 : ℂ) • M = z3MatEval Z) (hZ : z3MatEq (z3MatMul Z (z3MatConjT Z)) (z3MatId 36)) :
    M * Mᴴ = 1 := by
  apply smul_mat_inj (by norm_num : (36 : ℂ) ≠ 0)
  have h1 : (36 : ℂ) • (M * Mᴴ) = ((6 : ℂ) • M) * ((6 : ℂ) • M)ᴴ := by
    rw [Matrix.conjTranspose_smul]; simp [smul_smul]; norm_num
  rw [h1, hM, ← z3MatEval_conjT, ← z3MatEval_mul, z3Mat_eq_of_bool hZ, z3MatEval_id]; norm_num

/-- Unitarity `su24Sig1 * su24Sig1ᴴ = 1`. -/
theorem su24Sig1_mul_conjTranspose : su24Sig1 * su24Sig1ᴴ = 1 :=
  unitarity_of_scale su24Sig1_scale (by decide)

/-- Left unitarity `su24Sig1ᴴ * su24Sig1 = 1`. -/
theorem conjTranspose_mul_su24Sig1 : su24Sig1ᴴ * su24Sig1 = 1 :=
  _root_.mul_eq_one_comm.mp su24Sig1_mul_conjTranspose

/-- Unitarity `su24Sig2 * su24Sig2ᴴ = 1`. -/
theorem su24Sig2_mul_conjTranspose : su24Sig2 * su24Sig2ᴴ = 1 :=
  unitarity_of_scale su24Sig2_scale (by decide)

/-- Left unitarity `su24Sig2ᴴ * su24Sig2 = 1`. -/
theorem conjTranspose_mul_su24Sig2 : su24Sig2ᴴ * su24Sig2 = 1 :=
  _root_.mul_eq_one_comm.mp su24Sig2_mul_conjTranspose

/-- Unitarity `su24Sig3 * su24Sig3ᴴ = 1`. -/
theorem su24Sig3_mul_conjTranspose : su24Sig3 * su24Sig3ᴴ = 1 :=
  unitarity_of_scale su24Sig3_scale (by decide)

/-- Left unitarity `su24Sig3ᴴ * su24Sig3 = 1`. -/
theorem conjTranspose_mul_su24Sig3 : su24Sig3ᴴ * su24Sig3 = 1 :=
  _root_.mul_eq_one_comm.mp su24Sig3_mul_conjTranspose

private noncomputable def su24GenGL : Fin 3 → Matrix.GeneralLinearGroup (Fin 3) ℂ
  | ⟨0, _⟩ => ⟨su24Sig1, su24Sig1ᴴ, su24Sig1_mul_conjTranspose, conjTranspose_mul_su24Sig1⟩
  | ⟨1, _⟩ => ⟨su24Sig2, su24Sig2ᴴ, su24Sig2_mul_conjTranspose, conjTranspose_mul_su24Sig2⟩
  | ⟨2, _⟩ => ⟨su24Sig3, su24Sig3ᴴ, su24Sig3_mul_conjTranspose, conjTranspose_mul_su24Sig3⟩

/-- Four-strand normalized $SU(2)_4$ braid-group representation
`TauCeti.BraidGroup 4 →* Matrix.GeneralLinearGroup (Fin 3) ℂ` via `TauCeti.BraidGroup.lift`. -/
noncomputable def su24BraidRep :
    TauCeti.BraidGroup 4 →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  TauCeti.BraidGroup.lift su24GenGL
    (fun {i j} h ↦ by
      apply Units.ext; fin_cases i <;> fin_cases j <;>
        first | (exfalso; revert h; decide) | exact su24Sig1_comm_su24Sig3 |
          exact su24Sig1_comm_su24Sig3.symm)
    (fun {i j} h ↦ by
      apply Units.ext; fin_cases i <;> fin_cases j <;>
        first | (exfalso; revert h; decide) | exact su24Sig1_braid_su24Sig2 |
          exact su24Sig1_braid_su24Sig2.symm | exact su24Sig2_braid_su24Sig3 |
          exact su24Sig2_braid_su24Sig3.symm)

/-- Image of the first Artin generator `σ₀` under `su24BraidRep`. -/
@[simp] theorem su24BraidRep_sigma_zero :
    (su24BraidRep (TauCeti.BraidGroup.sigma 0) : Matrix (Fin 3) (Fin 3) ℂ) = su24Sig1 := by
  rw [su24BraidRep, TauCeti.BraidGroup.lift_sigma]; rfl

/-- Image of the second Artin generator `σ₁` under `su24BraidRep`. -/
@[simp] theorem su24BraidRep_sigma_one :
    (su24BraidRep (TauCeti.BraidGroup.sigma 1) : Matrix (Fin 3) (Fin 3) ℂ) = su24Sig2 := by
  rw [su24BraidRep, TauCeti.BraidGroup.lift_sigma]; rfl

/-- Image of the third Artin generator `σ₂` under `su24BraidRep`. -/
@[simp] theorem su24BraidRep_sigma_two :
    (su24BraidRep (TauCeti.BraidGroup.sigma 2) : Matrix (Fin 3) (Fin 3) ℂ) = su24Sig3 := by
  rw [su24BraidRep, TauCeti.BraidGroup.lift_sigma]; rfl

/-- Cui--Wang braid word `p = (σ₁ / γ)(σ₂ / γ)(σ₁ / γ)`. -/
noncomputable def su24P : Matrix (Fin 3) (Fin 3) ℂ := su24Sig1 * su24Sig2 * su24Sig1

/-- Cui--Wang braid word `q = (σ₃ / γ)(σ₂ / γ)(σ₃ / γ)`. -/
noncomputable def su24Q : Matrix (Fin 3) (Fin 3) ℂ := su24Sig3 * su24Sig2 * su24Sig3

/-- Cui--Wang qutrit Hadamard braid word `H = q² p q²`. -/
noncomputable def su24Hadamard : Matrix (Fin 3) (Fin 3) ℂ := su24Q ^ 2 * su24P * su24Q ^ 2

private def hZ : Z3Mat := fun i j ↦
  if i = 0 ∨ j = 0 then (0, -2) else if i = j then (3, 1) else (-3, 1)

private lemma su24Hadamard_scale : (6 : ℂ) • su24Hadamard = z3MatEval hZ := by
  let pZ : Z3Mat := fun i j ↦ if i = 1 ∨ j = 1 then (0, -2) else if i = j then (3, 1) else (-3, 1)
  let qZ : Z3Mat := fun i j ↦ if i = 2 ∨ j = 2 then (0, -2) else if i = j then (3, 1) else (-3, 1)
  have hp : (6 : ℂ) • su24P = z3MatEval pZ := by
    apply smul_mat_inj (by norm_num : ((36 : ℤ) : ℂ) ≠ 0)
    have h1 : ((36 : ℤ) : ℂ) • ((6 : ℂ) • su24P) =
        ((6 : ℂ) • su24Sig1) * ((6 : ℂ) • su24Sig2) * ((6 : ℂ) • su24Sig1) := by
      simp [su24P, smul_smul]; norm_num
    rw [h1, su24Sig1_scale, su24Sig2_scale, ← z3MatEval_mul, ← z3MatEval_mul, ← z3MatEval_scale 36]
    exact congrArg z3MatEval (z3Mat_eq_of_bool (by decide))
  have hq : (6 : ℂ) • su24Q = z3MatEval qZ := by
    apply smul_mat_inj (by norm_num : ((36 : ℤ) : ℂ) ≠ 0)
    have h1 : ((36 : ℤ) : ℂ) • ((6 : ℂ) • su24Q) =
        ((6 : ℂ) • su24Sig3) * ((6 : ℂ) • su24Sig2) * ((6 : ℂ) • su24Sig3) := by
      simp [su24Q, smul_smul]; norm_num
    rw [h1, su24Sig3_scale, su24Sig2_scale, ← z3MatEval_mul, ← z3MatEval_mul, ← z3MatEval_scale 36]
    exact congrArg z3MatEval (z3Mat_eq_of_bool (by decide))
  apply smul_mat_inj (by norm_num : ((1296 : ℤ) : ℂ) ≠ 0)
  have h1 : ((1296 : ℤ) : ℂ) • ((6 : ℂ) • su24Hadamard) =
      (((6 : ℂ) • su24Q) * ((6 : ℂ) • su24Q)) * ((6 : ℂ) • su24P) *
        (((6 : ℂ) • su24Q) * ((6 : ℂ) • su24Q)) := by
    simp [su24Hadamard, sq, smul_smul, mul_assoc]; norm_num
  rw [h1, hp, hq, ← z3MatEval_mul, ← z3MatEval_mul, ← z3MatEval_mul, ← z3MatEval_scale 1296]
  exact congrArg z3MatEval (z3Mat_eq_of_bool (by decide))

/-- Exact Cui--Wang qutrit Hadamard gate identity (`source/numerical_ex.tex`, lines 54--66):
`(i √3) • H = [[1, 1, 1], [1, ζ₄₈⁸ - 1, -ζ₄₈⁸], [1, -ζ₄₈⁸, ζ₄₈⁸ - 1]]`. -/
theorem su24Hadamard_eq :
    (Complex.I * (Real.sqrt 3 : ℂ)) • su24Hadamard =
      !![1, 1, 1; 1, zeta48 ^ 8 - 1, -(zeta48 ^ 8); 1, -(zeta48 ^ 8), zeta48 ^ 8 - 1] := by
  apply smul_mat_inj (by norm_num : (6 : ℂ) ≠ 0)
  rw [smul_comm, su24Hadamard_scale]
  have hmul : (Complex.I * (Real.sqrt 3 : ℂ)) • z3MatEval hZ =
      z3MatEval (z3MatMul (fun i j ↦ if i = j then (0, 1) else (0, 0)) hZ) := by
    rw [z3MatEval_mul]; ext i k
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three,
      z3MatEval, Matrix.of_apply, z3Eval]; fin_cases i <;> simp
  have htab : z3MatMul (fun i j ↦ if i = j then (0, 1) else (0, 0)) hZ =
      fun i j ↦ if i = 0 ∨ j = 0 then (6, 0) else if i = j then (-3, 3) else (-3, -3) :=
    z3Mat_eq_of_bool (by decide)
  rw [hmul, htab]
  ext i j; fin_cases i <;> fin_cases j <;> simp [z3MatEval, z3Eval, zeta48_pow_eight_cart]
  all_goals ring

/-- Unitarity `su24Hadamard * su24Hadamardᴴ = 1` of the Cui--Wang Hadamard gate. -/
theorem su24Hadamard_mul_conjTranspose : su24Hadamard * su24Hadamardᴴ = 1 :=
  unitarity_of_scale su24Hadamard_scale (by decide)

/-- Left unitarity `su24Hadamardᴴ * su24Hadamard = 1` of the Cui--Wang Hadamard gate. -/
theorem conjTranspose_mul_su24Hadamard : su24Hadamardᴴ * su24Hadamard = 1 :=
  _root_.mul_eq_one_comm.mp su24Hadamard_mul_conjTranspose

/-! ### 5. Exact Order $648$ of the Normalized $SU(2)_4$ Braid Image -/

private abbrev Tri := Fin 3 × Fin 3 × Fin 3
private def omega2 : Fin 3 → ℤ × ℤ | 0 => (2, 0) | 1 => (-1, 1) | 2 => (-1, -1)
private def diag2 (d : Tri) : Z3Mat := fun i j ↦
  if i = 0 ∧ j = 0 then omega2 d.1 else if i = 1 ∧ j = 1 then omega2 d.2.1 else
  if i = 2 ∧ j = 2 then omega2 d.2.2 else (0, 0)
private def t01Z : Z3Mat := fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then (-1, 0) else (0, 0)
private def t12Z : Z3Mat := fun i j ↦
  if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (-1, 0) else (0, 0)
private def permZ : Fin 6 → Z3Mat
  | 0 => z3MatId 1 | 1 => t01Z | 2 => t12Z | 3 => z3MatMul t01Z t12Z
  | 4 => z3MatMul t12Z t01Z | 5 => z3MatMul (z3MatMul t01Z t12Z) t01Z
private def coset6 : Fin 4 → Z3Mat
  | 0 => z3MatId 6 | 1 => hZ | 2 => s2Z | 3 => fun i j ↦ if i = j then (3, -1) else (-3, -1)
private def param12 (x : Fin 4 × Fin 6 × Tri) : Z3Mat :=
  z3MatMul (z3MatMul (coset6 x.1) (permZ x.2.1)) (diag2 x.2.2)
private def permTri : Fin 6 → Tri → Tri
  | 0, (a, b, c) => (a, b, c) | 1, (a, b, c) => (b, a, c) | 2, (a, b, c) => (a, c, b)
  | 3, (a, b, c) => (b, c, a) | 4, (a, b, c) => (c, a, b) | 5, (a, b, c) => (c, b, a)
private def gen6 : Fin 3 → Z3Mat | 0 => s1Z | 1 => s2Z | 2 => s3Z
private def stepTab : Fin 3 → Fin 4 → Fin 4 × Fin 6 × Tri
  | 0, 0 => (0, 0, (0, 1, 0)) | 0, 1 => (3, 1, (2, 1, 2))
  | 0, 2 => (1, 4, (1, 2, 2)) | 0, 3 => (2, 5, (0, 2, 0))
  | 1, 0 => (2, 0, (0, 0, 0)) | 1, 1 => (1, 0, (1, 0, 0))
  | 1, 2 => (3, 0, (0, 0, 0)) | 1, 3 => (0, 0, (0, 0, 0))
  | 2, 0 => (0, 0, (0, 0, 1)) | 2, 1 => (3, 5, (2, 2, 1))
  | 2, 2 => (1, 3, (1, 2, 2)) | 2, 3 => (2, 1, (0, 0, 2))

private lemma gen6_left_closed (g : Fin 3) (x : Fin 4 × Fin 6 × Tri) :
    ∃ y, z3MatMul (gen6 g) (param12 x) = z3MatScale 6 (param12 y) := by
  have htab : ∀ (g : Fin 3) (k : Fin 4),
      z3MatEq (z3MatMul (gen6 g) (coset6 k)) (z3MatScale 3 (param12 (stepTab g k))) := by decide
  have hdp : ∀ (m : Fin 6) (d : Tri),
      z3MatEq (z3MatMul (diag2 d) (permZ m)) (z3MatMul (permZ m) (diag2 (permTri m d))) := by decide
  have hdm (d₁ d₂ : Tri) : z3MatMul (diag2 d₁) (diag2 d₂) = z3MatScale 2 (diag2 (d₁ + d₂)) := by
    have h1 : ∀ a b : Fin 3, z3Mul (omega2 a) (omega2 b) =
        (2 * (omega2 (a + b)).1, 2 * (omega2 (a + b)).2) := by decide
    have hz1 (u : ℤ × ℤ) : z3Mul (0, 0) u = (0, 0) := by simp [z3Mul]
    have hz2 (u : ℤ × ℤ) : z3Mul u (0, 0) = (0, 0) := by simp [z3Mul]
    funext i k; fin_cases i <;> fin_cases k <;>
      simp [z3MatMul, diag2, z3MatScale, z3Add, hz1, hz2, h1]
  have hpm : ∀ m₁ m₂ : Fin 6, ∃ m₃, z3MatEq (z3MatMul (permZ m₁) (permZ m₂)) (permZ m₃) := by
    decide
  let s := stepTab g x.1; obtain ⟨m₃, hm₃⟩ := hpm s.2.1 x.2.1
  refine ⟨(s.1, m₃, permTri x.2.1 s.2.2 + x.2.2), z3MatEval_injective ?_⟩
  have htE := congrArg z3MatEval (z3Mat_eq_of_bool (htab g x.1))
  have hdpE := congrArg z3MatEval (z3Mat_eq_of_bool (hdp x.2.1 s.2.2))
  have hdmE := congrArg z3MatEval (hdm (permTri x.2.1 s.2.2) x.2.2)
  have hmE := congrArg z3MatEval (z3Mat_eq_of_bool hm₃)
  simp only [param12, z3MatEval_mul, z3MatEval_scale] at htE hdpE hdmE hmE ⊢
  calc z3MatEval (gen6 g) * (z3MatEval (coset6 x.1) * z3MatEval (permZ x.2.1) *
          z3MatEval (diag2 x.2.2))
      = (z3MatEval (gen6 g) * z3MatEval (coset6 x.1)) * z3MatEval (permZ x.2.1) *
          z3MatEval (diag2 x.2.2) := by simp [mul_assoc]
    _ = ((3 : ℤ) : ℂ) • (z3MatEval (coset6 s.1) * z3MatEval (permZ s.2.1) *
          (z3MatEval (diag2 s.2.2) * z3MatEval (permZ x.2.1)) * z3MatEval (diag2 x.2.2)) := by
        rw [htE]; simp [s, mul_assoc]
    _ = ((3 : ℤ) : ℂ) • (z3MatEval (coset6 s.1) *
          (z3MatEval (permZ s.2.1) * z3MatEval (permZ x.2.1)) *
          (z3MatEval (diag2 (permTri x.2.1 s.2.2)) * z3MatEval (diag2 x.2.2))) := by
        rw [hdpE]; simp [mul_assoc]
    _ = ((6 : ℤ) : ℂ) • (z3MatEval (coset6 s.1) * z3MatEval (permZ m₃) *
          z3MatEval (diag2 (permTri x.2.1 s.2.2 + x.2.2))) := by
        rw [hmE, hdmE]; simp [smul_smul]; norm_num

private lemma param12_in_range (x : Fin 4 × Fin 6 × Tri) :
    ∃ u : su24BraidRep.range, (12 : ℂ) • (u.1 : Matrix (Fin 3) (Fin 3) ℂ) =
      z3MatEval (param12 x) := by
  let inS (s : ℤ) (C : Z3Mat) : Prop :=
    ∃ u : su24BraidRep.range, (s : ℂ) • (u.1 : Matrix (Fin 3) (Fin 3) ℂ) = z3MatEval C
  have hId (c : ℤ) : inS c (z3MatId c) := ⟨1, by simp [z3MatEval_id]⟩
  have hMul {a b : ℤ} {A B : Z3Mat} : inS a A → inS b B → inS (a * b) (z3MatMul A B) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u * v, by rw [z3MatEval_mul, ← hu, ← hv]; simp [Units.val_mul, smul_smul, mul_comm]⟩
  have hDown (k s : ℤ) (B : Z3Mat) {a : ℤ} {A : Z3Mat} (hA : inS a A)
      (hk : (k : ℂ) ≠ 0 := by norm_num) (hs : a = k * s := by decide)
      (hEq : z3MatEq A (z3MatScale k B) = true := by decide) : inS s B := by
    rcases hA with ⟨u, hu⟩; refine ⟨u, smul_mat_inj hk ?_⟩
    rw [smul_smul, ← Int.cast_mul, ← hs, hu, z3Mat_eq_of_bool hEq, z3MatEval_scale]
  have hs1 : inS 6 s1Z := ⟨⟨_, TauCeti.BraidGroup.sigma 0, rfl⟩, by simpa using su24Sig1_scale⟩
  have hs2 : inS 6 s2Z := ⟨⟨_, TauCeti.BraidGroup.sigma 1, rfl⟩, by simpa using su24Sig2_scale⟩
  have hs3 : inS 6 s3Z := ⟨⟨_, TauCeti.BraidGroup.sigma 2, rfl⟩, by simpa using su24Sig3_scale⟩
  have hh : inS 6 hZ := by
    let b1 := TauCeti.BraidGroup.sigma (n := 4) 0
    let b2 := TauCeti.BraidGroup.sigma (n := 4) 1
    let b3 := TauCeti.BraidGroup.sigma (n := 4) 2
    refine ⟨⟨_, (b3 * b2 * b3) ^ 2 * (b1 * b2 * b1) * (b3 * b2 * b3) ^ 2, rfl⟩, ?_⟩
    simpa [b1, b2, b3, su24Hadamard, su24P, su24Q, sq, mul_assoc] using su24Hadamard_scale
  have ht12 : inS 1 t12Z := hDown 36 1 t12Z (hMul hh hh)
  have hd0 : inS 2 (diag2 (1, 0, 0)) :=
    hDown 108 2 (diag2 (1, 0, 0)) (hMul (hMul ht12 (hMul hh hs2)) hh)
  have hd1 : inS 2 (diag2 (0, 1, 0)) := hDown 3 2 (diag2 (0, 1, 0)) hs1
  have hd2 : inS 2 (diag2 (0, 0, 1)) := hDown 3 2 (diag2 (0, 0, 1)) hs3
  have ht01 : inS 1 t01Z := hDown 3456 1 t01Z
    (hMul (hMul (hMul hs2 hs1) hh) (hMul hd0 (hMul (hMul hd1 hd1) hd2)))
  rcases x with ⟨k, m, a, b, c⟩
  have hcos : inS 6 (coset6 k) := by
    fin_cases k; exacts [hId 6, hh, hs2, hDown 6 6 (coset6 3) (hMul hs2 hs2)]
  have hprm : inS 1 (permZ m) := by
    fin_cases m
    · exact hId 1
    · exact ht01
    · exact ht12
    · change inS 1 (z3MatMul t01Z t12Z); simpa using hMul ht01 ht12
    · change inS 1 (z3MatMul t12Z t01Z); simpa using hMul ht12 ht01
    · change inS 1 (z3MatMul (z3MatMul t01Z t12Z) t01Z)
      simpa using hMul (hMul ht01 ht12) ht01
  have hva : inS 2 (diag2 (a, 0, 0)) := by
    fin_cases a; exacts [hDown 1 2 _ (hId 2), hd0, hDown 2 2 _ (hMul hd0 hd0)]
  have hvb : inS 2 (diag2 (0, b, 0)) := by
    fin_cases b; exacts [hDown 1 2 _ (hId 2), hd1, hDown 2 2 _ (hMul hd1 hd1)]
  have hvc : inS 2 (diag2 (0, 0, c)) := by
    fin_cases c; exacts [hDown 1 2 _ (hId 2), hd2, hDown 2 2 _ (hMul hd2 hd2)]
  have hcomb : ∀ a b c : Fin 3, z3MatEq
      (z3MatMul (z3MatMul (diag2 (a, 0, 0)) (diag2 (0, b, 0))) (diag2 (0, 0, c)))
      (z3MatScale 4 (diag2 (a, b, c))) := by decide
  have hdg : inS 2 (diag2 (a, b, c)) :=
    hDown 4 2 (diag2 (a, b, c)) (hMul (hMul hva hvb) hvc) (hEq := hcomb a b c)
  have hres : inS (6 * 1 * 2) (param12 (k, m, a, b, c)) := hMul (hMul hcos hprm) hdg
  simpa [inS] using hres

private lemma range_in_param12 (u : su24BraidRep.range) :
    ∃ x, (12 : ℂ) • (u.1 : Matrix (Fin 3) (Fin 3) ℂ) = z3MatEval (param12 x) := by
  rcases u with ⟨_, b, rfl⟩
  let S : Set (Matrix (Fin 3) (Fin 3) ℂ) := Set.range fun x ↦ (12 : ℂ)⁻¹ • z3MatEval (param12 x)
  have hgen (g : Fin 3) {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M ∈ S) :
      ((6 : ℂ)⁻¹ • z3MatEval (gen6 g)) * M ∈ S := by
    rcases hM with ⟨x, rfl⟩; obtain ⟨y, hy⟩ := gen6_left_closed g x
    exact ⟨y, by simp only [smul_mul_assoc, mul_smul_comm, ← z3MatEval_mul, hy,
      z3MatEval_scale, smul_smul]; norm_num⟩
  have hinv (g : Fin 3) : ((6 : ℂ)⁻¹ • z3MatEval (z3MatConjT (gen6 g))) =
      ((6 : ℂ)⁻¹ • z3MatEval (gen6 g)) * ((6 : ℂ)⁻¹ • z3MatEval (gen6 g)) := by
    have hc : z3MatEq (z3MatMul (gen6 g) (gen6 g)) (z3MatScale 6 (z3MatConjT (gen6 g))) := by
      revert g; decide
    simp [← z3MatEval_mul, z3Mat_eq_of_bool hc, z3MatEval_scale, smul_smul]
  have hall : ∀ M ∈ S, Units.val (su24BraidRep b) * M ∈ S ∧
      Units.val (su24BraidRep b⁻¹) * M ∈ S := by
    induction b using TauCeti.BraidGroup.sigma_induction_on with
    | sigma i =>
      intro M hM
      have hv1 : Units.val (su24BraidRep (TauCeti.BraidGroup.sigma i)) =
          (6 : ℂ)⁻¹ • z3MatEval (gen6 i) := by
        fin_cases i <;>
          simp [gen6, ← su24Sig1_scale, ← su24Sig2_scale, ← su24Sig3_scale, smul_smul]
      have hv2 : Units.val (su24BraidRep (TauCeti.BraidGroup.sigma i))⁻¹ =
          (6 : ℂ)⁻¹ • z3MatEval (z3MatConjT (gen6 i)) := by
        fin_cases i <;> dsimp
        · have h0 : Units.val (su24BraidRep (TauCeti.BraidGroup.sigma 0))⁻¹ = su24Sig1ᴴ := by
            rw [su24BraidRep, TauCeti.BraidGroup.lift_sigma]; rfl
          rw [h0, show gen6 0 = s1Z from rfl, z3MatEval_conjT, ← su24Sig1_scale,
            Matrix.conjTranspose_smul, smul_smul]; simp
        · have h0 : Units.val (su24BraidRep (TauCeti.BraidGroup.sigma 1))⁻¹ = su24Sig2ᴴ := by
            rw [su24BraidRep, TauCeti.BraidGroup.lift_sigma]; rfl
          rw [h0, show gen6 1 = s2Z from rfl, z3MatEval_conjT, ← su24Sig2_scale,
            Matrix.conjTranspose_smul, smul_smul]; simp
        · have h0 : Units.val (su24BraidRep (TauCeti.BraidGroup.sigma 2))⁻¹ = su24Sig3ᴴ := by
            rw [su24BraidRep, TauCeti.BraidGroup.lift_sigma]; rfl
          rw [h0, show gen6 2 = s3Z from rfl, z3MatEval_conjT, ← su24Sig3_scale,
            Matrix.conjTranspose_smul, smul_smul]; simp
      rw [map_inv, hv1, hv2, hinv i, mul_assoc]; exact ⟨hgen i hM, hgen i (hgen i hM)⟩
    | one => intro M hM; simp only [map_one, inv_one, Units.val_one, one_mul]; exact ⟨hM, hM⟩
    | mul b₁ b₂ ih₁ ih₂ =>
      intro M hM; rw [map_mul, mul_inv_rev, map_mul, Units.val_mul, Units.val_mul,
        mul_assoc, mul_assoc]
      exact ⟨(ih₁ _ (ih₂ M hM).1).1, (ih₂ _ (ih₁ M hM).2).2⟩
    | inv b₁ ih => intro M hM; rw [inv_inv]; exact ⟨(ih M hM).2, (ih M hM).1⟩
  have h1S : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ S := ⟨(0, 0, (0, 0, 0)), by
    dsimp only; rw [z3Mat_eq_of_bool (by decide : z3MatEq (param12 (0, 0, (0, 0, 0))) (z3MatId 12)),
      z3MatEval_id, smul_smul]; norm_num⟩
  obtain ⟨x, hx⟩ := (hall 1 h1S).1
  exact ⟨x, by rw [mul_one] at hx; rw [← hx, smul_smul]; norm_num⟩

private lemma param12_injective : Function.Injective param12 := by
  have hcosU : ∀ k : Fin 4,
      z3MatEq (z3MatMul (z3MatConjT (coset6 k)) (coset6 k)) (z3MatId 36) := by decide
  have hmulI (c : ℤ) (A : Z3Mat) : z3MatMul (z3MatId c) A = z3MatScale c A :=
    z3MatEval_injective (by simp [z3MatEval_mul, z3MatEval_id, z3MatEval_scale])
  have hnzO : ∀ a : Fin 3, omega2 a ≠ (0, 0) := by decide
  have h0Z : z3Eval (0, 0) = 0 := by simp [z3Eval]
  have hmul_nz {x y : ℤ × ℤ} (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) : z3Mul x y ≠ (0, 0) := by
    intro h0; rcases mul_eq_zero.mp ((z3Eval_mul x y).symm.trans ((congrArg z3Eval h0).trans h0Z))
      with hz | hz <;> [exact hx (z3Eval_injective (hz.trans h0Z.symm));
        exact hy (z3Eval_injective (hz.trans h0Z.symm))]
  have hmulD (B : Z3Mat) (d : Tri) (i j : Fin 3) :
      z3MatMul B (diag2 d) i j = z3Mul (B i j) (diag2 d j j) := by
    fin_cases i <;> fin_cases j <;> simp [z3MatMul, diag2, z3Add, z3Mul]
  have hdiag_nz (d : Tri) (j : Fin 3) : diag2 d j j ≠ (0, 0) := by
    fin_cases j <;> simp [diag2, hnzO]
  have h0P : ∀ m : Fin 6, permZ m 0 0 = (0, 0) ∨ permZ m 0 1 = (0, 0) := by decide
  have hAnz : ∀ (k₁ k₂ : Fin 4) (m : Fin 6) (j : Fin 3), k₁ ≠ k₂ →
      z3MatMul (z3MatMul (z3MatConjT (coset6 k₁)) (coset6 k₂)) (permZ m) 0 j ≠ (0, 0) := by decide
  have hPsep : ∀ m₁ m₂ : Fin 6, m₁ ≠ m₂ →
      ∃ i j : Fin 3, permZ m₁ i j ≠ (0, 0) ∧ permZ m₂ i j = (0, 0) := by decide
  have hpU : ∀ m : Fin 6, z3MatEq (z3MatMul (z3MatConjT (permZ m)) (permZ m)) (z3MatId 1) := by
    decide
  have hOinj : Function.Injective omega2 := by
    intro x y h; fin_cases x <;> fin_cases y <;> cases h <;> rfl
  have hDinj (d₁ d₂ : Tri) (h : diag2 d₁ = diag2 d₂) : d₁ = d₂ :=
    Prod.ext (hOinj (by simpa [diag2] using congr_fun (congr_fun h 0) 0))
      (Prod.ext (hOinj (by simpa [diag2] using congr_fun (congr_fun h 1) 1))
        (hOinj (by simpa [diag2] using congr_fun (congr_fun h 2) 2)))
  have hAssoc (A B C : Z3Mat) : z3MatMul (z3MatMul A B) C = z3MatMul A (z3MatMul B C) :=
    z3MatEval_injective (by simp [z3MatEval_mul, mul_assoc])
  intro ⟨k₁, m₁, d₁⟩ ⟨k₂, m₂, d₂⟩ hEq; simp only [param12] at hEq
  have hk : k₁ = k₂ := by
    by_contra hne
    have h1 := congrArg (z3MatMul (z3MatConjT (coset6 k₁))) hEq
    simp only [← hAssoc, z3Mat_eq_of_bool (hcosU k₁), hmulI] at h1
    rcases h0P m₁ with hz | hz
    · have he := congr_fun (congr_fun h1 0) 0
      simp only [z3MatScale, hmulD, hz, show z3Mul (0, 0) _ = (0, 0) by simp [z3Mul],
        mul_zero] at he
      exact hmul_nz (hAnz k₁ k₂ m₂ 0 hne) (hdiag_nz d₂ 0) he.symm
    · have he := congr_fun (congr_fun h1 0) 1
      simp only [z3MatScale, hmulD, hz, show z3Mul (0, 0) _ = (0, 0) by simp [z3Mul],
        mul_zero] at he
      exact hmul_nz (hAnz k₁ k₂ m₂ 1 hne) (hdiag_nz d₂ 1) he.symm
  subst hk
  have hM : z3MatMul (permZ m₁) (diag2 d₁) = z3MatMul (permZ m₂) (diag2 d₂) := by
    have h1 := congrArg (z3MatMul (z3MatConjT (coset6 k₁))) hEq
    simp only [← hAssoc, z3Mat_eq_of_bool (hcosU k₁), hmulI] at h1
    exact z3MatEval_injective (smul_mat_inj (by norm_num : ((36 : ℤ) : ℂ) ≠ 0)
      (by simpa [z3MatEval_mul, z3MatEval_scale, smul_mul_assoc] using congrArg z3MatEval h1))
  have hm : m₁ = m₂ := by
    by_contra hne; obtain ⟨i, j, hp1, hp2⟩ := hPsep m₁ m₂ hne
    have he := congr_fun (congr_fun hM i) j
    rw [hmulD, hmulD, hp2, show z3Mul (0, 0) _ = (0, 0) by simp [z3Mul]] at he
    exact hmul_nz hp1 (hdiag_nz d₁ j) he
  subst hm
  have hd := congrArg (z3MatMul (z3MatConjT (permZ m₁))) hM
  simp only [← hAssoc, z3Mat_eq_of_bool (hpU m₁), hmulI] at hd
  have hs1 (A : Z3Mat) : z3MatScale 1 A = A := by funext i j; simp [z3MatScale]
  rw [hs1, hs1] at hd; rw [hDinj d₁ d₂ hd]

private lemma su24BraidRep_val_unitary (b : TauCeti.BraidGroup 4) :
    (su24BraidRep b : Matrix (Fin 3) (Fin 3) ℂ) *
      (su24BraidRep b : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = 1 := by
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i =>
    fin_cases i <;> simp [su24Sig1_mul_conjTranspose, su24Sig2_mul_conjTranspose,
      su24Sig3_mul_conjTranspose]
  | one => simp
  | mul b₁ b₂ ih₁ ih₂ =>
    simp only [map_mul, Units.val_mul, Matrix.conjTranspose_mul]
    rw [mul_assoc, ← mul_assoc (su24BraidRep b₂ : Matrix (Fin 3) (Fin 3) ℂ), ih₂, one_mul, ih₁]
  | inv b₁ ih =>
    let U : Matrix (Fin 3) (Fin 3) ℂ := su24BraidRep b₁
    let V : Matrix (Fin 3) (Fin 3) ℂ := su24BraidRep b₁⁻¹
    have hVU : V * U = 1 := by
      simp [U, V, map_inv]
    have hV : V = Uᴴ := by
      calc V = V * (U * Uᴴ) := by rw [ih, mul_one]
        _ = (V * U) * Uᴴ := (mul_assoc V U Uᴴ).symm
        _ = Uᴴ := by rw [hVU, one_mul]
    change V * Vᴴ = 1
    rw [hV, Matrix.conjTranspose_conjTranspose]
    exact _root_.mul_eq_one_comm.mp ih

/-- Explicit bijection between `Fin 4 × Fin 6 × (Fin 3 × Fin 3 × Fin 3)` (`4 × 6 × 27 = 648`) and
the image subgroup `su24BraidRep.range`. -/
noncomputable def su24BraidImageEquiv :
    (Fin 4 × Fin 6 × Fin 3 × Fin 3 × Fin 3) ≃ su24BraidRep.range :=
  Equiv.ofBijective
    (fun x ↦
      let M := (12 : ℂ)⁻¹ • z3MatEval (param12 x)
      have hU : M * Mᴴ = 1 := by
        obtain ⟨⟨_, b, rfl⟩, hu⟩ := param12_in_range x
        have hM : M = (su24BraidRep b : Matrix (Fin 3) (Fin 3) ℂ) := by
          simp only [M, ← hu, smul_smul]; norm_num
        rw [hM]; exact su24BraidRep_val_unitary b
      ⟨⟨M, Mᴴ, hU, _root_.mul_eq_one_comm.mp hU⟩, by
        obtain ⟨u, hu⟩ := param12_in_range x
        have hM : M = (u.1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          simp only [M, ← hu, smul_smul]; norm_num
        exact (Units.ext hM : (⟨M, Mᴴ, _, _⟩ : Matrix.GeneralLinearGroup (Fin 3) ℂ) = u.1) ▸ u.2⟩)
    ⟨fun x y h ↦ by
      have h1 := congrArg (fun g : su24BraidRep.range ↦
        (12 : ℂ) • (g.1 : Matrix (Fin 3) (Fin 3) ℂ)) h
      simp only [smul_smul] at h1; norm_num at h1
      exact param12_injective (z3MatEval_injective h1),
     fun u ↦ by
       obtain ⟨x, hx⟩ := range_in_param12 u
       exact ⟨x, Subtype.ext (Units.ext (by simp only [← hx, smul_smul]; norm_num))⟩⟩

/-- Canonical `Fintype` instance on the image of `su24BraidRep`. -/
noncomputable instance instFintypeSu24BraidImage : Fintype su24BraidRep.range :=
  Fintype.ofEquiv _ su24BraidImageEquiv

/-- The group generated by the normalized $SU(2)_4$ four-strand braid matrices has exact order
`648` (`G.cardinality() == 648`, `source/numerical_ex.tex`, line 75). -/
theorem su24BraidImage_card : Fintype.card su24BraidRep.range = 648 := by
  rw [Fintype.card_congr su24BraidImageEquiv.symm]; simp [Fintype.card_prod]

end Papers.arxiv_2212_00831
