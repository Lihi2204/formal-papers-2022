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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2212_00831.AnyonSystem

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Gauge Transformations, Equivalence of $6j$-Systems, and Concrete Finite-Group Counterexamples

This module formalizes gauge transformations on multiplicity-free fusion rings, gauge equivalence
of $6j$-systems via the rectangle axiom, gauge transport of $6j$-systems, $R$-symbols, and full
multiplicity-free anyon systems, equivalence of $6j$-systems up to fusion-ring automorphism, and
pointed finite-group anyon systems $\mathrm{Vec}(G)$, together with algebraic counterexample
proofs for the typographical discrepancies in the source definitions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00831.GaugeTransform`: scalar gauge transformations on admissible fusion
  triples normalized on vacuum fusion vertices, forming an abelian group under pointwise
  multiplication (`refl`, `symm`, `trans`, `instCommGroup`).
* `Papers.arxiv_2212_00831.IsGaugeEquiv` and `Papers.arxiv_2212_00831.equivalence_isGaugeEquiv`:
  gauge equivalence of $6j$-systems defined by the rectangle axiom and proved to be an equivalence
  relation.
* `Papers.arxiv_2212_00831.GaugeTransform.applySixJ`,
  `Papers.arxiv_2212_00831.GaugeTransform.applyRSym`, and
  `Papers.arxiv_2212_00831.GaugeTransform.applyAnyonSystem`: explicit gauge transport of
  $6j$-systems (automatically preserving rigidity), $R$-symbols, and anyon systems.
* `Papers.arxiv_2212_00831.FusionRingIso.pushSixJ`,
  `Papers.arxiv_2212_00831.IsEquivSixJ`, and
  `Papers.arxiv_2212_00831.equivalence_isEquivSixJ`: pushforward of $6j$-systems along
  fusion-ring isomorphisms and equivalence of $6j$-systems up to fusion-ring automorphism.
* `Papers.arxiv_2212_00831.pointedFusionRing`, `Papers.arxiv_2212_00831.pointedTrivialSixJ`,
  and `Papers.arxiv_2212_00831.pointedTrivialAnyonSystem`: pointed fusion rings and trivial
  $6j$- and anyon systems attached to finite abelian groups.
* `Papers.arxiv_2212_00831.pentagon_source_typo_refuted`,
  `Papers.arxiv_2212_00831.hexagon_neg_unswapped_refuted`,
  `Papers.arxiv_2212_00831.pivotal_source_subscripts_refuted`, and
  `Papers.arxiv_2212_00831.admissible_three_cond_ne_four_cond`: concrete algebraic refutations
  verifying the source discrepancies.

## Source correspondence

* `source/anyon_systems.tex` (`\label[defn]{anyon gauge transform}` and `\eqref{rect axiom}`,
  lines 495–520): `GaugeTransform`, `IsGaugeEquiv`, `GaugeTransform.applySixJ`,
  `GaugeTransform.applyRSym`, `GaugeTransform.applyAnyonSystem`, `FusionRingIso.pushSixJ`, and
  `IsEquivSixJ`.

## Source discrepancies

* `pentagon_source_typo_refuted`: refutes the subscript `[F^{ab\ell}_d]_{fk}` in
  `source/anyon_systems.tex` (`\eqref{pent eqn}`, line 31) on `pointedTrivialSixJ (ZMod 2)`.
* `hexagon_neg_unswapped_refuted` and `hexagon_neg_unswapped_anyonSystem_refuted`: refute the
  unswapped `-1` exponent hexagon equation in `source/anyon_systems.tex` (`\eqref{hex eqn}`,
  line 46) after gauge-transporting trivial pointed systems on `ZMod 3` and `ZMod 4`.
* `pivotal_source_subscripts_refuted`: refutes the printed channel subscripts `(a*, c)`, `(a*, a)`,
  `(b*, b)` in `source/anyon_systems.tex` (lines 54–56) on `pointedTrivialAnyonSystem (ZMod 2)`.
* `admissible_three_cond_ne_four_cond`: separates the three-condition admissibility predicate in
  `source/anyon_systems.tex` (line 14) from `AdmissibleSextuple` on `fibCounterexampleFusionRing`.
-/

public section

namespace Papers.arxiv_2212_00831

universe u v

/-! ### Gauge transformations on multiplicity-free fusion rings -/

section Gauge

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- A scalar gauge transformation on a multiplicity-free fusion ring `R`: a family of scalars
`val a b c ∈ ℂ` supported precisely on admissible triples `(a, b, c)` and normalized to `1` when
either input label is `R.one`. -/
@[ext]
structure GaugeTransform (R : MultiplicityFreeFusionRing I) where
  /-- Scalar change-of-basis factor `f^{ab}_c` on the one-dimensional fusion space `V^{ab}_c`. -/
  val : I → I → I → ℂ
  /-- Nonvanishing of `f^{ab}_c` characterizes admissible triples `(a, b, c)`. -/
  ne_zero_iff : ∀ a b c : I, val a b c ≠ 0 ↔ R.AdmissibleTriple a b c
  /-- Left vacuum normalization `f^{1 a}_a = 1`. -/
  one_left : ∀ a : I, val R.one a a = 1
  /-- Right vacuum normalization `f^{a 1}_a = 1`. -/
  one_right : ∀ a : I, val a R.one a = 1

namespace GaugeTransform

variable {R : MultiplicityFreeFusionRing I}

theorem ne_zero_of_admissible (g : GaugeTransform R) {a b c : I}
    (h : R.AdmissibleTriple a b c) : g.val a b c ≠ 0 :=
  (g.ne_zero_iff a b c).mpr h

theorem eq_zero_of_not_admissible (g : GaugeTransform R) {a b c : I}
    (h : ¬ R.AdmissibleTriple a b c) : g.val a b c = 0 :=
  not_ne_iff.mp fun hne ↦ h ((g.ne_zero_iff a b c).mp hne)

@[simp]
theorem eq_zero_iff (g : GaugeTransform R) {a b c : I} :
    g.val a b c = 0 ↔ ¬ R.AdmissibleTriple a b c := by
  rw [← g.ne_zero_iff a b c, not_not]

@[simp]
theorem val_one_left (g : GaugeTransform R) (a : I) : g.val R.one a a = 1 :=
  g.one_left a

@[simp]
theorem val_one_right (g : GaugeTransform R) (a : I) : g.val a R.one a = 1 :=
  g.one_right a

/-- Identity gauge transformation, equal to `1` on admissible triples and `0` otherwise. -/
def refl (R : MultiplicityFreeFusionRing I) : GaugeTransform R where
  val a b c := if R.AdmissibleTriple a b c then 1 else 0
  ne_zero_iff a b c := by split_ifs with h <;> simp [h]
  one_left a := by simp
  one_right a := by simp

@[simp]
theorem refl_val (R : MultiplicityFreeFusionRing I) (a b c : I) :
    (refl R).val a b c = if R.AdmissibleTriple a b c then 1 else 0 :=
  (rfl)

/-- Pointwise inverse gauge transformation, equal to `(g.val a b c)⁻¹` on admissible triples and
`0` off admissible triples. -/
noncomputable def symm (g : GaugeTransform R) : GaugeTransform R where
  val a b c := (g.val a b c)⁻¹
  ne_zero_iff a b c := by rw [ne_eq, inv_eq_zero, ← ne_eq, g.ne_zero_iff]
  one_left a := by simp
  one_right a := by simp

@[simp]
theorem symm_val (g : GaugeTransform R) (a b c : I) :
    g.symm.val a b c = (g.val a b c)⁻¹ :=
  (rfl)

/-- Pointwise product of two gauge transformations. -/
def trans (g₁ g₂ : GaugeTransform R) : GaugeTransform R where
  val a b c := g₁.val a b c * g₂.val a b c
  ne_zero_iff a b c := by rw [mul_ne_zero_iff, g₁.ne_zero_iff, g₂.ne_zero_iff, and_self]
  one_left a := by simp
  one_right a := by simp

@[simp]
theorem trans_val (g₁ g₂ : GaugeTransform R) (a b c : I) :
    (g₁.trans g₂).val a b c = g₁.val a b c * g₂.val a b c :=
  (rfl)

instance instOne : One (GaugeTransform R) := ⟨refl R⟩
instance instMul : Mul (GaugeTransform R) := ⟨trans⟩
noncomputable instance instInv : Inv (GaugeTransform R) := ⟨symm⟩

noncomputable instance instCommGroup : CommGroup (GaugeTransform R) where
  mul := trans
  one := refl R
  inv := symm
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul g := by
    ext a b c
    change (if R.AdmissibleTriple a b c then 1 else 0) * g.val a b c = g.val a b c
    by_cases h : R.AdmissibleTriple a b c
    · simp [h]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, g.eq_zero_of_not_admissible h, mul_zero]
  mul_one g := by
    ext a b c
    change g.val a b c * (if R.AdmissibleTriple a b c then 1 else 0) = g.val a b c
    by_cases h : R.AdmissibleTriple a b c
    · simp [h]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, g.eq_zero_of_not_admissible h, mul_zero]
  inv_mul_cancel g := by
    ext a b c
    change (g.val a b c)⁻¹ * g.val a b c = if R.AdmissibleTriple a b c then 1 else 0
    by_cases h : R.AdmissibleTriple a b c
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      exact inv_mul_cancel₀ (g.ne_zero_of_admissible h)
    · simp [h]
  mul_comm _ _ := by ext; exact mul_comm _ _

/-- Gauge-transported $6j$-system obtained from `S` by applying `g` to the fusion spaces. -/
noncomputable def applySixJ (g : GaugeTransform R) (S : SixJSystem R) : SixJSystem R where
  F a b c d x y :=
    g.val b c y * g.val a y d * S.F a b c d x y * (g.val a b x * g.val x c d)⁻¹
  fInv a b c d y x :=
    g.val a b x * g.val x c d * S.fInv a b c d y x * (g.val b c y * g.val a y d)⁻¹
  admissible_zero a b c d x y hnot := by rw [S.admissible_zero a b c d x y hnot]; ring
  fInv_admissible_zero a b c d y x hnot := by rw [S.fInv_admissible_zero a b c d y x hnot]; ring
  mul_fInv {a b c d e e'} habe hecd habe' he'cd := by
    have hsum :
        (∑ f : I,
          (g.val b c f * g.val a f d * S.F a b c d e f * (g.val a b e * g.val e c d)⁻¹) *
            (g.val a b e' * g.val e' c d * S.fInv a b c d f e' *
              (g.val b c f * g.val a f d)⁻¹)) =
        (g.val a b e' * g.val e' c d * (g.val a b e * g.val e c d)⁻¹) *
          ∑ f : I, S.F a b c d e f * S.fInv a b c d f e' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : R.AdmissibleTriple b c f ∧ R.AdmissibleTriple a f d
      · have hne : g.val b c f * g.val a f d ≠ 0 :=
          mul_ne_zero (g.ne_zero_of_admissible hf.1) (g.ne_zero_of_admissible hf.2)
        calc (g.val b c f * g.val a f d * S.F a b c d e f * (g.val a b e * g.val e c d)⁻¹) *
              (g.val a b e' * g.val e' c d * S.fInv a b c d f e' *
                (g.val b c f * g.val a f d)⁻¹)
            = ((g.val b c f * g.val a f d) * (g.val b c f * g.val a f d)⁻¹) *
                ((g.val a b e' * g.val e' c d * (g.val a b e * g.val e c d)⁻¹) *
                  (S.F a b c d e f * S.fInv a b c d f e')) := by ring
          _ = (g.val a b e' * g.val e' c d * (g.val a b e * g.val e c d)⁻¹) *
                (S.F a b c d e f * S.fInv a b c d f e') := by rw [mul_inv_cancel₀ hne, one_mul]
      · have hF0 : S.F a b c d e f = 0 := S.admissible_zero a b c d e f fun hs ↦ by
          rw [admissibleSextuple_iff] at hs
          exact hf ⟨hs.2.2.1, hs.2.2.2⟩
        rw [hF0]; ring
    rw [hsum, S.mul_fInv habe hecd habe' he'cd]
    split_ifs with hee
    · subst hee
      rw [mul_one, mul_inv_cancel₀
        (mul_ne_zero (g.ne_zero_of_admissible habe) (g.ne_zero_of_admissible hecd))]
    · exact mul_zero _
  fInv_mul {a b c d f f'} hbcf hafd hbcf' hafd' := by
    have hsum :
        (∑ e : I,
          (g.val a b e * g.val e c d * S.fInv a b c d f e * (g.val b c f * g.val a f d)⁻¹) *
            (g.val b c f' * g.val a f' d * S.F a b c d e f' *
              (g.val a b e * g.val e c d)⁻¹)) =
        (g.val b c f' * g.val a f' d * (g.val b c f * g.val a f d)⁻¹) *
          ∑ e : I, S.fInv a b c d f e * S.F a b c d e f' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : R.AdmissibleTriple a b e ∧ R.AdmissibleTriple e c d
      · have hne : g.val a b e * g.val e c d ≠ 0 :=
          mul_ne_zero (g.ne_zero_of_admissible he.1) (g.ne_zero_of_admissible he.2)
        calc (g.val a b e * g.val e c d * S.fInv a b c d f e * (g.val b c f * g.val a f d)⁻¹) *
              (g.val b c f' * g.val a f' d * S.F a b c d e f' *
                (g.val a b e * g.val e c d)⁻¹)
            = ((g.val a b e * g.val e c d) * (g.val a b e * g.val e c d)⁻¹) *
                ((g.val b c f' * g.val a f' d * (g.val b c f * g.val a f d)⁻¹) *
                  (S.fInv a b c d f e * S.F a b c d e f')) := by ring
          _ = (g.val b c f' * g.val a f' d * (g.val b c f * g.val a f d)⁻¹) *
                (S.fInv a b c d f e * S.F a b c d e f') := by rw [mul_inv_cancel₀ hne, one_mul]
      · have hF0 : S.F a b c d e f' = 0 := S.admissible_zero a b c d e f' fun hs ↦ by
          rw [admissibleSextuple_iff] at hs
          exact he ⟨hs.1, hs.2.1⟩
        rw [hF0]; ring
    rw [hsum, S.fInv_mul hbcf hafd hbcf' hafd']
    split_ifs with hff
    · subst hff
      rw [mul_one, mul_inv_cancel₀
        (mul_ne_zero (g.ne_zero_of_admissible hbcf) (g.ne_zero_of_admissible hafd))]
    · exact mul_zero _
  pentagon a b c d e f g_lbl k l := by
    let P : ℂ :=
      g.val c d l * g.val b l k * g.val a k e *
        (g.val f c g_lbl)⁻¹ * (g.val g_lbl d e)⁻¹ * (g.val a b f)⁻¹
    have hlhs :
        (g.val c d l * g.val f l e * S.F f c d e g_lbl l *
            (g.val f c g_lbl * g.val g_lbl d e)⁻¹) *
          (g.val b l k * g.val a k e * S.F a b l e f k *
            (g.val a b f * g.val f l e)⁻¹) =
        P * (S.F f c d e g_lbl l * S.F a b l e f k) := by
      by_cases hfle : R.AdmissibleTriple f l e
      · have hne : g.val f l e ≠ 0 := g.ne_zero_of_admissible hfle
        simp only [P, mul_inv_rev]
        calc (g.val c d l * g.val f l e * S.F f c d e g_lbl l *
              ((g.val g_lbl d e)⁻¹ * (g.val f c g_lbl)⁻¹)) *
              (g.val b l k * g.val a k e * S.F a b l e f k *
                ((g.val f l e)⁻¹ * (g.val a b f)⁻¹))
            = (g.val f l e * (g.val f l e)⁻¹) *
                (g.val c d l * g.val b l k * g.val a k e *
                  (g.val f c g_lbl)⁻¹ * (g.val g_lbl d e)⁻¹ * (g.val a b f)⁻¹ *
                  (S.F f c d e g_lbl l * S.F a b l e f k)) := by ring
          _ = g.val c d l * g.val b l k * g.val a k e *
                (g.val f c g_lbl)⁻¹ * (g.val g_lbl d e)⁻¹ * (g.val a b f)⁻¹ *
                (S.F f c d e g_lbl l * S.F a b l e f k) := by rw [mul_inv_cancel₀ hne, one_mul]
      · have hF0 : S.F f c d e g_lbl l = 0 := S.admissible_zero f c d e g_lbl l fun hs ↦ by
          rw [admissibleSextuple_iff] at hs
          exact hfle hs.2.2.2
        rw [hF0]; ring
    have hrhs :
        (∑ h : I,
          (g.val b c h * g.val a h g_lbl * S.F a b c g_lbl f h *
              (g.val a b f * g.val f c g_lbl)⁻¹) *
            (g.val h d k * g.val a k e * S.F a h d e g_lbl k *
              (g.val a h g_lbl * g.val g_lbl d e)⁻¹) *
            (g.val c d l * g.val b l k * S.F b c d k h l *
              (g.val b c h * g.val h d k)⁻¹)) =
        P * ∑ h : I, S.F a b c g_lbl f h * S.F a h d e g_lbl k * S.F b c d k h l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hh :
          R.AdmissibleTriple b c h ∧ R.AdmissibleTriple a h g_lbl ∧ R.AdmissibleTriple h d k
      · rcases hh with ⟨hbch, hahg, hhdk⟩
        have h1 : g.val b c h ≠ 0 := g.ne_zero_of_admissible hbch
        have h2 : g.val a h g_lbl ≠ 0 := g.ne_zero_of_admissible hahg
        have h3 : g.val h d k ≠ 0 := g.ne_zero_of_admissible hhdk
        simp only [P, mul_inv_rev]
        calc (g.val b c h * g.val a h g_lbl * S.F a b c g_lbl f h *
              ((g.val f c g_lbl)⁻¹ * (g.val a b f)⁻¹)) *
              (g.val h d k * g.val a k e * S.F a h d e g_lbl k *
                ((g.val g_lbl d e)⁻¹ * (g.val a h g_lbl)⁻¹)) *
              (g.val c d l * g.val b l k * S.F b c d k h l *
                ((g.val h d k)⁻¹ * (g.val b c h)⁻¹))
            = (g.val b c h * (g.val b c h)⁻¹) *
                (g.val a h g_lbl * (g.val a h g_lbl)⁻¹) *
                (g.val h d k * (g.val h d k)⁻¹) *
                (g.val c d l * g.val b l k * g.val a k e *
                  (g.val f c g_lbl)⁻¹ * (g.val g_lbl d e)⁻¹ * (g.val a b f)⁻¹ *
                  (S.F a b c g_lbl f h * S.F a h d e g_lbl k * S.F b c d k h l)) := by ring
          _ = g.val c d l * g.val b l k * g.val a k e *
                (g.val f c g_lbl)⁻¹ * (g.val g_lbl d e)⁻¹ * (g.val a b f)⁻¹ *
                (S.F a b c g_lbl f h * S.F a h d e g_lbl k * S.F b c d k h l) := by
              rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_inv_cancel₀ h3]; ring
      · by_cases hfg : R.AdmissibleTriple b c h ∧ R.AdmissibleTriple a h g_lbl
        · have hhdk : ¬ R.AdmissibleTriple h d k := fun hk ↦ hh ⟨hfg.1, hfg.2, hk⟩
          have hF0 : S.F a h d e g_lbl k = 0 := S.admissible_zero a h d e g_lbl k fun hs ↦ by
            rw [admissibleSextuple_iff] at hs
            exact hhdk hs.2.2.1
          rw [hF0]; ring
        · have hF0 : S.F a b c g_lbl f h = 0 := S.admissible_zero a b c g_lbl f h fun hs ↦ by
            rw [admissibleSextuple_iff] at hs
            exact hfg ⟨hs.2.2.1, hs.2.2.2⟩
          rw [hF0]; ring
    rw [hlhs, hrhs, S.pentagon]
  triangle_left b c d e f := by
    rw [S.triangle_left]
    split_ifs with h
    · rcases h with ⟨rfl, rfl, hbcd⟩
      simp [g.ne_zero_of_admissible hbcd]
    · ring
  triangle_mid a c d e f := by
    rw [S.triangle_mid]
    split_ifs with h
    · rcases h with ⟨rfl, rfl, hacd⟩
      simp [g.ne_zero_of_admissible hacd]
    · ring
  triangle_right a b d e f := by
    rw [S.triangle_right]
    split_ifs with h
    · rcases h with ⟨rfl, rfl, habd⟩
      simp [g.ne_zero_of_admissible habd]
    · ring
  rigidity a := by simp [S.rigidity a]

@[simp]
theorem applySixJ_F (g : GaugeTransform R) (S : SixJSystem R) (a b c d x y : I) :
    (g.applySixJ S).F a b c d x y =
      g.val b c y * g.val a y d * S.F a b c d x y * (g.val a b x * g.val x c d)⁻¹ :=
  (rfl)

@[simp]
theorem applySixJ_fInv (g : GaugeTransform R) (S : SixJSystem R) (a b c d y x : I) :
    (g.applySixJ S).fInv a b c d y x =
      g.val a b x * g.val x c d * S.fInv a b c d y x * (g.val b c y * g.val a y d)⁻¹ :=
  (rfl)

@[simp]
theorem refl_applySixJ (S : SixJSystem R) : (refl R).applySixJ S = S := by
  ext a b c d x y
  by_cases hsex : AdmissibleSextuple R a b c d x y
  · rw [admissibleSextuple_iff] at hsex
    rcases hsex with ⟨habx, hxcd, hbcy, hayd⟩
    simp [habx, hxcd, hbcy, hayd]
  · simp [S.admissible_zero a b c d x y hsex]

theorem trans_applySixJ (g₁ g₂ : GaugeTransform R) (S : SixJSystem R) :
    (g₁.trans g₂).applySixJ S = g₂.applySixJ (g₁.applySixJ S) := by
  ext a b c d x y
  simp only [applySixJ_F, trans_val, mul_inv_rev]
  ring

/-- Gauge-transported $R$-symbols `R'^{ab}_c = g(a, b, c) R^{ab}_c g(b, a, c)⁻¹`. -/
noncomputable def applyRSym (g : GaugeTransform R) (rSym : I → I → I → ℂ) (a b c : I) : ℂ :=
  g.val a b c * rSym a b c * (g.val b a c)⁻¹

@[simp]
theorem applyRSym_apply (g : GaugeTransform R) (rSym : I → I → I → ℂ) (a b c : I) :
    g.applyRSym rSym a b c = g.val a b c * rSym a b c * (g.val b a c)⁻¹ :=
  (rfl)

theorem applyRSym_ne_zero (g : GaugeTransform R) {rSym : I → I → I → ℂ}
    (hr : ∀ {a b c : I}, R.AdmissibleTriple a b c → rSym a b c ≠ 0)
    {a b c : I} (h : R.AdmissibleTriple a b c) :
    g.applyRSym rSym a b c ≠ 0 := by
  have hba : R.AdmissibleTriple b a c := R.admissibleTriple_comm.mp h
  exact mul_ne_zero
    (mul_ne_zero (g.ne_zero_of_admissible h) (hr h))
    (inv_ne_zero (g.ne_zero_of_admissible hba))

/-- Positive hexagon equation is preserved under arbitrary gauge transformations `g`. -/
theorem applyRSym_hexagon_pos (g : GaugeTransform R) {S : SixJSystem R}
    {rSym : I → I → I → ℂ}
    (hhex : ∀ a b c d e w : I,
      rSym a c e * S.F a c b d e w * rSym b c w =
        ∑ f : I, S.F c a b d e f * rSym f c d * S.F a b c d f w)
    (a b c d e w : I) :
    g.applyRSym rSym a c e * (g.applySixJ S).F a c b d e w * g.applyRSym rSym b c w =
      ∑ f : I, (g.applySixJ S).F c a b d e f * g.applyRSym rSym f c d *
        (g.applySixJ S).F a b c d f w := by
  let Q : ℂ := g.val a w d * g.val b c w * (g.val c a e)⁻¹ * (g.val e b d)⁻¹
  have hlhs :
      g.applyRSym rSym a c e * (g.applySixJ S).F a c b d e w * g.applyRSym rSym b c w =
        Q * (rSym a c e * S.F a c b d e w * rSym b c w) := by
    by_cases hsex : AdmissibleSextuple R a c b d e w
    · have hsex' := admissibleSextuple_iff.mp hsex
      rcases hsex' with ⟨hace, _, hcbw, _⟩
      have h1 : g.val a c e ≠ 0 := g.ne_zero_of_admissible hace
      have h2 : g.val c b w ≠ 0 := g.ne_zero_of_admissible hcbw
      simp only [applyRSym_apply, applySixJ_F, Q, mul_inv_rev]
      calc (g.val a c e * rSym a c e * (g.val c a e)⁻¹) *
            (g.val c b w * g.val a w d * S.F a c b d e w *
              ((g.val e b d)⁻¹ * (g.val a c e)⁻¹)) *
            (g.val b c w * rSym b c w * (g.val c b w)⁻¹)
          = (g.val a c e * (g.val a c e)⁻¹) * (g.val c b w * (g.val c b w)⁻¹) *
              (g.val a w d * g.val b c w * (g.val c a e)⁻¹ * (g.val e b d)⁻¹ *
                (rSym a c e * S.F a c b d e w * rSym b c w)) := by ring
        _ = g.val a w d * g.val b c w * (g.val c a e)⁻¹ * (g.val e b d)⁻¹ *
              (rSym a c e * S.F a c b d e w * rSym b c w) := by
            rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]; ring
    · simp only [applySixJ_F]
      rw [S.admissible_zero a c b d e w hsex]; ring
  have hrhs :
      (∑ f : I, (g.applySixJ S).F c a b d e f * g.applyRSym rSym f c d *
          (g.applySixJ S).F a b c d f w) =
        Q * ∑ f : I, S.F c a b d e f * rSym f c d * S.F a b c d f w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : R.AdmissibleTriple a b f ∧ R.AdmissibleTriple f c d
    · rcases hf with ⟨habf, hfcd⟩
      have hcfd : R.AdmissibleTriple c f d := R.admissibleTriple_comm.mp hfcd
      have h1 : g.val a b f ≠ 0 := g.ne_zero_of_admissible habf
      have h2 : g.val f c d ≠ 0 := g.ne_zero_of_admissible hfcd
      have h3 : g.val c f d ≠ 0 := g.ne_zero_of_admissible hcfd
      simp only [applyRSym_apply, applySixJ_F, Q, mul_inv_rev]
      calc (g.val a b f * g.val c f d * S.F c a b d e f *
            ((g.val e b d)⁻¹ * (g.val c a e)⁻¹)) *
            (g.val f c d * rSym f c d * (g.val c f d)⁻¹) *
            (g.val b c w * g.val a w d * S.F a b c d f w *
              ((g.val f c d)⁻¹ * (g.val a b f)⁻¹))
          = (g.val a b f * (g.val a b f)⁻¹) *
              (g.val f c d * (g.val f c d)⁻¹) *
              (g.val c f d * (g.val c f d)⁻¹) *
              (g.val a w d * g.val b c w * (g.val c a e)⁻¹ * (g.val e b d)⁻¹ *
                (S.F c a b d e f * rSym f c d * S.F a b c d f w)) := by ring
        _ = g.val a w d * g.val b c w * (g.val c a e)⁻¹ * (g.val e b d)⁻¹ *
              (S.F c a b d e f * rSym f c d * S.F a b c d f w) := by
            rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_inv_cancel₀ h3]; ring
    · have hF0 : S.F a b c d f w = 0 := S.admissible_zero a b c d f w fun hs ↦ by
        rw [admissibleSextuple_iff] at hs
        exact hf ⟨hs.1, hs.2.1⟩
      simp only [applySixJ_F]
      rw [hF0]; ring
  rw [hlhs, hrhs, hhex]

/-- Gauge-covariant negative hexagon equation is preserved under arbitrary gauge
transformations `g`. -/
theorem applyRSym_hexagon_neg (g : GaugeTransform R) {S : SixJSystem R}
    {rSym : I → I → I → ℂ}
    (hhex : ∀ a b c d e w : I,
      (rSym c a e)⁻¹ * S.F a c b d e w * (rSym c b w)⁻¹ =
        ∑ f : I, S.F c a b d e f * (rSym c f d)⁻¹ * S.F a b c d f w)
    (a b c d e w : I) :
    (g.applyRSym rSym c a e)⁻¹ * (g.applySixJ S).F a c b d e w *
        (g.applyRSym rSym c b w)⁻¹ =
      ∑ f : I, (g.applySixJ S).F c a b d e f * (g.applyRSym rSym c f d)⁻¹ *
        (g.applySixJ S).F a b c d f w := by
  have hinv : ∀ x y z : I,
      (g.applyRSym rSym y x z)⁻¹ = g.applyRSym (fun u v t ↦ (rSym v u t)⁻¹) x y z := by
    intro x y z
    simp only [applyRSym_apply, mul_inv_rev, inv_inv]
    ring
  rw [hinv a c e, hinv b c w]
  simp_rw [hinv _ c d]
  exact g.applyRSym_hexagon_pos hhex a b c d e w

/-- Gauge transport of a full `AnyonSystem` by a gauge transformation `g` satisfying the
symmetric-cap condition `g(a, a*, 1) = g(a*, a, 1)`, which preserves the `±1`-valued pivotal
structure unchanged. -/
noncomputable def applyAnyonSystem (A : AnyonSystem I)
    (g : GaugeTransform A.toMultiplicityFreeFusionRing)
    (hcap : ∀ a : I, g.val a (A.dual a) A.one = g.val (A.dual a) a A.one) :
    AnyonSystem I where
  toMultiplicityFreeFusionRing := A.toMultiplicityFreeFusionRing
  sixJ := g.applySixJ A.sixJ
  rSym := g.applyRSym A.rSym
  rSym_ne_zero := g.applyRSym_ne_zero A.rSym_ne_zero
  hexagon_pos := g.applyRSym_hexagon_pos A.hexagon_pos
  hexagon_neg := g.applyRSym_hexagon_neg A.hexagon_neg
  pivotal := A.pivotal
  pivotal_eq_one_or_neg_one := A.pivotal_eq_one_or_neg_one
  pivotal_one := A.pivotal_one
  pivotal_compat {a b c} hadm := by
    have hadm_bc : A.AdmissibleTriple b (A.dual c) (A.dual a) :=
      A.admissibleTriple_dual_rot.mp hadm
    have hadm_ca : A.AdmissibleTriple (A.dual c) a (A.dual b) := by
      have h := A.admissibleTriple_dual_rot.mp hadm_bc
      rwa [A.dual_dual] at h
    have h1 : g.val a b c ≠ 0 := g.ne_zero_of_admissible hadm
    have h2 : g.val b (A.dual c) (A.dual a) ≠ 0 := g.ne_zero_of_admissible hadm_bc
    have h3 : g.val (A.dual c) a (A.dual b) ≠ 0 := g.ne_zero_of_admissible hadm_ca
    have ha : g.val (A.dual a) a A.one ≠ 0 := g.ne_zero_of_admissible (by simp)
    have hb : g.val (A.dual b) b A.one ≠ 0 := g.ne_zero_of_admissible (by simp)
    have hc : g.val (A.dual c) c A.one ≠ 0 := g.ne_zero_of_admissible (by simp)
    simp only [applySixJ_F, mul_inv_rev, hcap a, hcap b, hcap c]
    calc A.pivotal a * A.pivotal b * A.pivotal c
        = A.sixJ.F a b (A.dual c) A.one c (A.dual a) *
            A.sixJ.F b (A.dual c) a A.one (A.dual a) (A.dual b) *
            A.sixJ.F (A.dual c) a b A.one (A.dual b) c := A.pivotal_compat hadm
      _ = (g.val a b c * (g.val a b c)⁻¹) *
            (g.val b (A.dual c) (A.dual a) * (g.val b (A.dual c) (A.dual a))⁻¹) *
            (g.val (A.dual c) a (A.dual b) * (g.val (A.dual c) a (A.dual b))⁻¹) *
            (g.val (A.dual a) a A.one * (g.val (A.dual a) a A.one)⁻¹) *
            (g.val (A.dual b) b A.one * (g.val (A.dual b) b A.one)⁻¹) *
            (g.val (A.dual c) c A.one * (g.val (A.dual c) c A.one)⁻¹) *
            (A.sixJ.F a b (A.dual c) A.one c (A.dual a) *
              A.sixJ.F b (A.dual c) a A.one (A.dual a) (A.dual b) *
              A.sixJ.F (A.dual c) a b A.one (A.dual b) c) := by
          rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_inv_cancel₀ h3,
            mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc]; ring
      _ = (g.val b (A.dual c) (A.dual a) * g.val (A.dual a) a A.one *
              A.sixJ.F a b (A.dual c) A.one c (A.dual a) *
              ((g.val (A.dual c) c A.one)⁻¹ * (g.val a b c)⁻¹)) *
            (g.val (A.dual c) a (A.dual b) * g.val (A.dual b) b A.one *
              A.sixJ.F b (A.dual c) a A.one (A.dual a) (A.dual b) *
              ((g.val (A.dual a) a A.one)⁻¹ * (g.val b (A.dual c) (A.dual a))⁻¹)) *
            (g.val a b c * g.val (A.dual c) c A.one *
              A.sixJ.F (A.dual c) a b A.one (A.dual b) c *
              ((g.val (A.dual b) b A.one)⁻¹ * (g.val (A.dual c) a (A.dual b))⁻¹)) := by ring

@[simp]
theorem applyAnyonSystem_F (A : AnyonSystem I)
    (g : GaugeTransform A.toMultiplicityFreeFusionRing)
    (hcap : ∀ a : I, g.val a (A.dual a) A.one = g.val (A.dual a) a A.one)
    (a b c d x y : I) :
    (applyAnyonSystem A g hcap).F a b c d x y = (g.applySixJ A.sixJ).F a b c d x y :=
  (rfl)

@[simp]
theorem applyAnyonSystem_rSym (A : AnyonSystem I)
    (g : GaugeTransform A.toMultiplicityFreeFusionRing)
    (hcap : ∀ a : I, g.val a (A.dual a) A.one = g.val (A.dual a) a A.one) :
    (applyAnyonSystem A g hcap).rSym = g.applyRSym A.rSym :=
  (rfl)

@[simp]
theorem applyAnyonSystem_pivotal (A : AnyonSystem I)
    (g : GaugeTransform A.toMultiplicityFreeFusionRing)
    (hcap : ∀ a : I, g.val a (A.dual a) A.one = g.val (A.dual a) a A.one) :
    (applyAnyonSystem A g hcap).pivotal = A.pivotal :=
  (rfl)

end GaugeTransform

/-! ### Gauge equivalence and equivalence up to fusion-ring automorphism -/

/-- Two $6j$-systems `S₁` and `S₂` on `R` are gauge equivalent if there exists a gauge
transformation `g` satisfying the rectangle axiom
`g(b, c, y) g(a, y, d) S₁.F(a, b, c, d, x, y) = S₂.F(a, b, c, d, x, y) g(a, b, x) g(x, c, d)`. -/
def IsGaugeEquiv {R : MultiplicityFreeFusionRing I} (S₁ S₂ : SixJSystem R) : Prop :=
  ∃ g : GaugeTransform R, ∀ a b c d x y : I,
    g.val b c y * g.val a y d * S₁.F a b c d x y =
      S₂.F a b c d x y * g.val a b x * g.val x c d

theorem isGaugeEquiv_def {R : MultiplicityFreeFusionRing I} (S₁ S₂ : SixJSystem R) :
    IsGaugeEquiv S₁ S₂ =
      ∃ g : GaugeTransform R, ∀ a b c d x y : I,
        g.val b c y * g.val a y d * S₁.F a b c d x y =
          S₂.F a b c d x y * g.val a b x * g.val x c d :=
  (rfl)

theorem isGaugeEquiv_iff {R : MultiplicityFreeFusionRing I} {S₁ S₂ : SixJSystem R} :
    IsGaugeEquiv S₁ S₂ ↔
      ∃ g : GaugeTransform R, ∀ a b c d x y : I,
        g.val b c y * g.val a y d * S₁.F a b c d x y =
          S₂.F a b c d x y * g.val a b x * g.val x c d :=
  (Iff.rfl)

/-- Given `g : GaugeTransform R`, `g.applySixJ S₁` is the unique $6j$-system satisfying the
rectangle axiom with `S₁` and `g`. -/
theorem applySixJ_eq_iff {R : MultiplicityFreeFusionRing I}
    (g : GaugeTransform R) (S₁ S₂ : SixJSystem R) :
    g.applySixJ S₁ = S₂ ↔
      ∀ a b c d x y : I,
        g.val b c y * g.val a y d * S₁.F a b c d x y =
          S₂.F a b c d x y * g.val a b x * g.val x c d := by
  constructor
  · rintro rfl a b c d x y
    by_cases hsex : AdmissibleSextuple R a b c d x y
    · rcases admissibleSextuple_iff.mp hsex with ⟨habx, hxcd, _, _⟩
      have hne : g.val a b x * g.val x c d ≠ 0 :=
        mul_ne_zero (g.ne_zero_of_admissible habx) (g.ne_zero_of_admissible hxcd)
      simp only [GaugeTransform.applySixJ_F]
      calc g.val b c y * g.val a y d * S₁.F a b c d x y
          = (g.val b c y * g.val a y d * S₁.F a b c d x y) *
              ((g.val a b x * g.val x c d)⁻¹ * (g.val a b x * g.val x c d)) := by
            rw [inv_mul_cancel₀ hne, mul_one]
        _ = g.val b c y * g.val a y d * S₁.F a b c d x y *
              (g.val a b x * g.val x c d)⁻¹ * g.val a b x * g.val x c d := by ring
    · simp [S₁.admissible_zero a b c d x y hsex]
  · intro hrect
    ext a b c d x y
    by_cases hsex : AdmissibleSextuple R a b c d x y
    · rcases admissibleSextuple_iff.mp hsex with ⟨habx, hxcd, _, _⟩
      have hne : g.val a b x * g.val x c d ≠ 0 :=
        mul_ne_zero (g.ne_zero_of_admissible habx) (g.ne_zero_of_admissible hxcd)
      simp only [GaugeTransform.applySixJ_F, hrect a b c d x y]
      calc S₂.F a b c d x y * g.val a b x * g.val x c d * (g.val a b x * g.val x c d)⁻¹
          = S₂.F a b c d x y * ((g.val a b x * g.val x c d) * (g.val a b x * g.val x c d)⁻¹) := by
            ring
        _ = S₂.F a b c d x y := by rw [mul_inv_cancel₀ hne, mul_one]
    · simp [S₁.admissible_zero a b c d x y hsex, S₂.admissible_zero a b c d x y hsex]

/-- Every `S : SixJSystem R` is gauge equivalent to `g.applySixJ S` via `g`. -/
theorem isGaugeEquiv_applySixJ {R : MultiplicityFreeFusionRing I}
    (g : GaugeTransform R) (S : SixJSystem R) :
    IsGaugeEquiv S (g.applySixJ S) :=
  ⟨g, (applySixJ_eq_iff g S (g.applySixJ S)).mp rfl⟩

theorem isGaugeEquiv_iff_exists_applySixJ {R : MultiplicityFreeFusionRing I}
    (S₁ S₂ : SixJSystem R) :
    IsGaugeEquiv S₁ S₂ ↔ ∃ g : GaugeTransform R, g.applySixJ S₁ = S₂ :=
  exists_congr fun g ↦ (applySixJ_eq_iff g S₁ S₂).symm

theorem isGaugeEquiv_refl {R : MultiplicityFreeFusionRing I} (S : SixJSystem R) :
    IsGaugeEquiv S S :=
  ⟨GaugeTransform.refl R, (applySixJ_eq_iff (GaugeTransform.refl R) S S).mp
    (GaugeTransform.refl_applySixJ S)⟩

theorem isGaugeEquiv_symm {R : MultiplicityFreeFusionRing I} {S₁ S₂ : SixJSystem R}
    (h : IsGaugeEquiv S₁ S₂) : IsGaugeEquiv S₂ S₁ := by
  rcases (isGaugeEquiv_iff_exists_applySixJ S₁ S₂).mp h with ⟨g, rfl⟩
  refine (isGaugeEquiv_iff_exists_applySixJ (g.applySixJ S₁) S₁).mpr ⟨g.symm, ?_⟩
  rw [← GaugeTransform.trans_applySixJ]
  have hinv : g.trans g.symm = GaugeTransform.refl R := mul_inv_cancel g
  rw [hinv, GaugeTransform.refl_applySixJ]

theorem isGaugeEquiv_trans {R : MultiplicityFreeFusionRing I} {S₁ S₂ S₃ : SixJSystem R}
    (h₁₂ : IsGaugeEquiv S₁ S₂) (h₂₃ : IsGaugeEquiv S₂ S₃) : IsGaugeEquiv S₁ S₃ := by
  rcases (isGaugeEquiv_iff_exists_applySixJ S₁ S₂).mp h₁₂ with ⟨g₁, rfl⟩
  rcases (isGaugeEquiv_iff_exists_applySixJ _ S₃).mp h₂₃ with ⟨g₂, rfl⟩
  exact (isGaugeEquiv_iff_exists_applySixJ S₁ _).mpr
    ⟨g₁.trans g₂, GaugeTransform.trans_applySixJ g₁ g₂ S₁⟩

theorem equivalence_isGaugeEquiv {R : MultiplicityFreeFusionRing I} :
    Equivalence (IsGaugeEquiv (R := R)) :=
  ⟨isGaugeEquiv_refl, isGaugeEquiv_symm, isGaugeEquiv_trans⟩

end Gauge

namespace FusionRingIso

variable {I : Type u} {J : Type v} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {R₁ : MultiplicityFreeFusionRing I} {R₂ : MultiplicityFreeFusionRing J}

@[simp]
theorem map_admissibleTriple (φ : FusionRingIso R₁ R₂) {a b c : I} :
    R₂.AdmissibleTriple (φ.toEquiv a) (φ.toEquiv b) (φ.toEquiv c) ↔
      R₁.AdmissibleTriple a b c := by
  simp [MultiplicityFreeFusionRing.admissibleTriple_iff, φ.map_N]

@[simp]
theorem symm_map_admissibleTriple (φ : FusionRingIso R₁ R₂) {a b c : J} :
    R₁.AdmissibleTriple (φ.toEquiv.symm a) (φ.toEquiv.symm b) (φ.toEquiv.symm c) ↔
      R₂.AdmissibleTriple a b c := by
  rw [← φ.map_admissibleTriple]
  simp

@[simp]
theorem symm_map_one (φ : FusionRingIso R₁ R₂) : φ.toEquiv.symm R₂.one = R₁.one := by
  rw [← φ.map_one, Equiv.symm_apply_apply]

@[simp]
theorem symm_map_dual (φ : FusionRingIso R₁ R₂) (a : J) :
    φ.toEquiv.symm (R₂.dual a) = R₁.dual (φ.toEquiv.symm a) := by
  apply φ.toEquiv.injective
  simp

/-- Pushforward of a $6j$-system along a fusion-ring isomorphism `φ : FusionRingIso R₁ R₂`. -/
def pushSixJ (φ : FusionRingIso R₁ R₂) (S : SixJSystem R₁) : SixJSystem R₂ where
  F a b c d e f :=
    S.F (φ.toEquiv.symm a) (φ.toEquiv.symm b) (φ.toEquiv.symm c)
      (φ.toEquiv.symm d) (φ.toEquiv.symm e) (φ.toEquiv.symm f)
  fInv a b c d f e :=
    S.fInv (φ.toEquiv.symm a) (φ.toEquiv.symm b) (φ.toEquiv.symm c)
      (φ.toEquiv.symm d) (φ.toEquiv.symm f) (φ.toEquiv.symm e)
  admissible_zero a b c d e f hnot :=
    S.admissible_zero _ _ _ _ _ _ (by simpa using hnot)
  fInv_admissible_zero a b c d f e hnot :=
    S.fInv_admissible_zero _ _ _ _ _ _ (by simpa using hnot)
  mul_fInv {a b c d e e'} habe hecd habe' he'cd := by
    rw [← φ.toEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [S.mul_fInv (φ.symm_map_admissibleTriple.mpr habe)
      (φ.symm_map_admissibleTriple.mpr hecd)
      (φ.symm_map_admissibleTriple.mpr habe')
      (φ.symm_map_admissibleTriple.mpr he'cd)]
    simp
  fInv_mul {a b c d f f'} hbcf hafd hbcf' hafd' := by
    rw [← φ.toEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [S.fInv_mul (φ.symm_map_admissibleTriple.mpr hbcf)
      (φ.symm_map_admissibleTriple.mpr hafd)
      (φ.symm_map_admissibleTriple.mpr hbcf')
      (φ.symm_map_admissibleTriple.mpr hafd')]
    simp
  pentagon a b c d e f g k l := by
    rw [← φ.toEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    exact S.pentagon _ _ _ _ _ _ _ _ _
  triangle_left b c d e f := by rw [φ.symm_map_one, S.triangle_left]; simp
  triangle_mid a c d e f := by rw [φ.symm_map_one, S.triangle_mid]; simp
  triangle_right a b d e f := by rw [φ.symm_map_one, S.triangle_right]; simp
  rigidity a := by
    rw [φ.symm_map_one, φ.symm_map_dual]
    exact S.rigidity (φ.toEquiv.symm a)

@[simp]
theorem pushSixJ_F (φ : FusionRingIso R₁ R₂) (S : SixJSystem R₁) (a b c d e f : J) :
    (φ.pushSixJ S).F a b c d e f =
      S.F (φ.toEquiv.symm a) (φ.toEquiv.symm b) (φ.toEquiv.symm c)
        (φ.toEquiv.symm d) (φ.toEquiv.symm e) (φ.toEquiv.symm f) :=
  (rfl)

/-- Pushforward of a gauge transformation along a fusion-ring isomorphism. -/
def pushGauge (φ : FusionRingIso R₁ R₂) (g : GaugeTransform R₁) : GaugeTransform R₂ where
  val a b c := g.val (φ.toEquiv.symm a) (φ.toEquiv.symm b) (φ.toEquiv.symm c)
  ne_zero_iff a b c := (g.ne_zero_iff _ _ _).trans φ.symm_map_admissibleTriple
  one_left a := by rw [φ.symm_map_one, g.one_left]
  one_right a := by rw [φ.symm_map_one, g.one_right]

@[simp]
theorem pushGauge_val (φ : FusionRingIso R₁ R₂) (g : GaugeTransform R₁) (a b c : J) :
    (φ.pushGauge g).val a b c =
      g.val (φ.toEquiv.symm a) (φ.toEquiv.symm b) (φ.toEquiv.symm c) :=
  (rfl)

theorem pushSixJ_isGaugeEquiv (φ : FusionRingIso R₁ R₂) {S₁ S₂ : SixJSystem R₁}
    (h : IsGaugeEquiv S₁ S₂) : IsGaugeEquiv (φ.pushSixJ S₁) (φ.pushSixJ S₂) := by
  rcases h with ⟨g, hg⟩
  exact ⟨φ.pushGauge g, fun _ _ _ _ _ _ ↦ hg _ _ _ _ _ _⟩

end FusionRingIso

section EquivSixJ

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Two $6j$-systems on `R` are equivalent if they are gauge equivalent up to a fusion-ring
automorphism of `R`. -/
def IsEquivSixJ {R : MultiplicityFreeFusionRing I} (S₁ S₂ : SixJSystem R) : Prop :=
  ∃ φ : FusionRingIso R R, IsGaugeEquiv (φ.pushSixJ S₁) S₂

theorem isEquivSixJ_refl {R : MultiplicityFreeFusionRing I} (S : SixJSystem R) :
    IsEquivSixJ S S := by
  let φ : FusionRingIso R R := ⟨Equiv.refl I, fun _ _ _ ↦ rfl⟩
  have hpush : φ.pushSixJ S = S := by ext; rfl
  exact ⟨φ, hpush ▸ isGaugeEquiv_refl S⟩

theorem isEquivSixJ_symm {R : MultiplicityFreeFusionRing I} {S₁ S₂ : SixJSystem R}
    (h : IsEquivSixJ S₁ S₂) : IsEquivSixJ S₂ S₁ := by
  rcases h with ⟨φ, hg⟩
  let φ' : FusionRingIso R R :=
    ⟨φ.toEquiv.symm, fun a b c ↦ by
      simpa using (φ.map_N (φ.toEquiv.symm a) (φ.toEquiv.symm b) (φ.toEquiv.symm c)).symm⟩
  have hpush : φ'.pushSixJ (φ.pushSixJ S₁) = S₁ := by ext; simp [φ']
  refine ⟨φ', ?_⟩
  have hge := φ'.pushSixJ_isGaugeEquiv (isGaugeEquiv_symm hg)
  rwa [hpush] at hge

theorem isEquivSixJ_trans {R : MultiplicityFreeFusionRing I} {S₁ S₂ S₃ : SixJSystem R}
    (h₁₂ : IsEquivSixJ S₁ S₂) (h₂₃ : IsEquivSixJ S₂ S₃) : IsEquivSixJ S₁ S₃ := by
  rcases h₁₂ with ⟨φ₁, hg₁⟩
  rcases h₂₃ with ⟨φ₂, hg₂⟩
  let φ₁₂ : FusionRingIso R R :=
    ⟨φ₁.toEquiv.trans φ₂.toEquiv, fun a b c ↦ by simp [φ₂.map_N, φ₁.map_N]⟩
  have hpush : φ₁₂.pushSixJ S₁ = φ₂.pushSixJ (φ₁.pushSixJ S₁) := by ext; rfl
  refine ⟨φ₁₂, ?_⟩
  rw [hpush]
  exact isGaugeEquiv_trans (φ₂.pushSixJ_isGaugeEquiv hg₁) hg₂

theorem equivalence_isEquivSixJ {R : MultiplicityFreeFusionRing I} :
    Equivalence (IsEquivSixJ (R := R)) :=
  ⟨isEquivSixJ_refl, isEquivSixJ_symm, isEquivSixJ_trans⟩

end EquivSixJ

/-! ### Pointed finite-group anyon systems $\mathrm{Vec}(G)$ and discrepancy counterexamples -/

section Pointed

/-- Pointed multiplicity-free fusion ring attached to a finite additive commutative group `G`,
modeling the group-graded fusion rules of $\mathrm{Vec}(G)$. -/
def pointedFusionRing (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    MultiplicityFreeFusionRing G where
  N a b c := if a + b = c then 1 else 0
  one := 0
  dual a := -a
  mul_free a b c := by split_ifs <;> omega
  comm a b c := by simp [add_comm]
  assoc a b c e := by
    have hlhs :
        (∑ d : G, (if a + b = d then 1 else 0) * (if d + c = e then 1 else 0)) =
          if a + b + c = e then 1 else 0 := by
      rw [Finset.sum_eq_single (a + b)]
      · simp
      · intro d _ hd; simp [hd.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs :
        (∑ d : G, (if b + c = d then 1 else 0) * (if a + d = e then 1 else 0)) =
          if a + (b + c) = e then 1 else 0 := by
      rw [Finset.sum_eq_single (b + c)]
      · simp
      · intro d _ hd; simp [hd.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs, add_assoc]
  one_left a c := by simp
  one_right a c := by simp
  dual_involutive := neg_involutive
  dual_N a b c := by
    have h : (-a + -b = -c) ↔ (a + b = c) := by rw [← neg_add_rev, add_comm b a, neg_inj]
    simp [h]
  one_mem_iff a b := by
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    exact ⟨eq_neg_of_add_eq_zero_right, fun h ↦ by subst h; exact add_neg_cancel a⟩

@[simp]
theorem pointedFusionRing_one (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (pointedFusionRing G).one = 0 :=
  (rfl)

@[simp]
theorem pointedFusionRing_dual (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G) : (pointedFusionRing G).dual a = -a :=
  (rfl)

@[simp]
theorem pointedFusionRing_N (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c : G) : (pointedFusionRing G).N a b c = if a + b = c then 1 else 0 :=
  (rfl)

@[simp]
theorem pointedFusionRing_admissibleTriple_iff {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {a b c : G} :
    (pointedFusionRing G).AdmissibleTriple a b c ↔ a + b = c := by
  simp [MultiplicityFreeFusionRing.admissibleTriple_iff]

private theorem pointedAdmissibleSextuple_iff {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {a b c d e f : G} :
    AdmissibleSextuple (pointedFusionRing G) a b c d e f ↔
      e = a + b ∧ f = b + c ∧ d = a + b + c := by
  rw [admissibleSextuple_iff]
  simp only [pointedFusionRing_admissibleTriple_iff]
  constructor
  · rintro ⟨rfl, rfl, rfl, _⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, by abel⟩

/-- Trivial $6j$-system on `pointedFusionRing G`, equal to `1` on admissible sextuples and `0`
otherwise. -/
def pointedTrivialSixJ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    SixJSystem (pointedFusionRing G) where
  F a b c d e f := if AdmissibleSextuple (pointedFusionRing G) a b c d e f then 1 else 0
  fInv a b c d f e := if AdmissibleSextuple (pointedFusionRing G) a b c d e f then 1 else 0
  admissible_zero a b c d e f hnot := ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot
  fInv_admissible_zero a b c d f e hnot := ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot
  mul_fInv {a b c d e e'} habe hecd habe' he'cd := by
    rw [pointedFusionRing_admissibleTriple_iff] at habe hecd habe' he'cd
    have hee : e = e' := habe.symm.trans habe'
    subst hee
    rw [Finset.sum_eq_single (b + c)]
    · have hs : AdmissibleSextuple (pointedFusionRing G) a b c d e (b + c) :=
        pointedAdmissibleSextuple_iff.mpr ⟨habe.symm, rfl, by rw [habe, hecd]⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn]; simp
    · intro f _ hne
      have hnot : ¬ AdmissibleSextuple (pointedFusionRing G) a b c d e f := fun hs ↦
        hne (pointedAdmissibleSextuple_iff.mp hs).2.1
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  fInv_mul {a b c d f f'} hbcf hafd hbcf' hafd' := by
    rw [pointedFusionRing_admissibleTriple_iff] at hbcf hafd hbcf' hafd'
    have hff : f = f' := hbcf.symm.trans hbcf'
    subst hff
    rw [Finset.sum_eq_single (a + b)]
    · have hs : AdmissibleSextuple (pointedFusionRing G) a b c d (a + b) f :=
        pointedAdmissibleSextuple_iff.mpr ⟨rfl, hbcf.symm, by rw [add_assoc, hbcf, hafd]⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn]; simp
    · intro e _ hne
      have hnot : ¬ AdmissibleSextuple (pointedFusionRing G) a b c d e f := fun hs ↦
        hne (pointedAdmissibleSextuple_iff.mp hs).1
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  pentagon a b c d e f g k l := by
    have hmul : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
      intro P Q _ _; split_ifs <;> simp_all
    rw [Finset.sum_eq_single (b + c)]
    · rw [hmul, hmul, hmul]
      have heq :
          (AdmissibleSextuple (pointedFusionRing G) f c d e g l ∧
              AdmissibleSextuple (pointedFusionRing G) a b l e f k) ↔
            ((AdmissibleSextuple (pointedFusionRing G) a b c g f (b + c) ∧
                AdmissibleSextuple (pointedFusionRing G) a (b + c) d e g k) ∧
              AdmissibleSextuple (pointedFusionRing G) b c d k (b + c) l) := by
        rw [pointedAdmissibleSextuple_iff, pointedAdmissibleSextuple_iff,
          pointedAdmissibleSextuple_iff, pointedAdmissibleSextuple_iff,
          pointedAdmissibleSextuple_iff]
        constructor
        · rintro ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, _⟩⟩
          exact ⟨⟨⟨rfl, rfl, rfl⟩, ⟨by abel, by abel, by abel⟩⟩, ⟨rfl, rfl, by abel⟩⟩
        · rintro ⟨⟨⟨rfl, _, rfl⟩, ⟨_, rfl, rfl⟩⟩, ⟨_, rfl, _⟩⟩
          exact ⟨⟨rfl, rfl, by abel⟩, ⟨rfl, by abel, by abel⟩⟩
      by_cases hL :
          AdmissibleSextuple (pointedFusionRing G) f c d e g l ∧
            AdmissibleSextuple (pointedFusionRing G) a b l e f k
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hL hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd (heq.mp hL) hn]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hL,
          ite_eq_right_iff.mpr fun hr ↦ absurd (heq.mpr hr) hL]
    · intro h _ hne
      have hnot : ¬ AdmissibleSextuple (pointedFusionRing G) a b c g f h := fun hs ↦
        hne (pointedAdmissibleSextuple_iff.mp hs).2.1
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  triangle_left b c d e f := by
    have heq :
        AdmissibleSextuple (pointedFusionRing G) (pointedFusionRing G).one b c d e f ↔
          e = b ∧ f = d ∧ (pointedFusionRing G).AdmissibleTriple b c d := by
      rw [pointedFusionRing_one, pointedAdmissibleSextuple_iff,
        pointedFusionRing_admissibleTriple_iff, zero_add]
      exact ⟨by rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩,
        by rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩⟩
    by_cases h : AdmissibleSextuple (pointedFusionRing G) (pointedFusionRing G).one b c d e f
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (heq.mp h) hn]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
        ite_eq_right_iff.mpr fun hr ↦ absurd (heq.mpr hr) h]
  triangle_mid a c d e f := by
    have heq :
        AdmissibleSextuple (pointedFusionRing G) a (pointedFusionRing G).one c d e f ↔
          e = a ∧ f = c ∧ (pointedFusionRing G).AdmissibleTriple a c d := by
      rw [pointedFusionRing_one, pointedAdmissibleSextuple_iff,
        pointedFusionRing_admissibleTriple_iff, add_zero, zero_add]
      exact ⟨by rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩,
        by rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩⟩
    by_cases h : AdmissibleSextuple (pointedFusionRing G) a (pointedFusionRing G).one c d e f
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (heq.mp h) hn]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
        ite_eq_right_iff.mpr fun hr ↦ absurd (heq.mpr hr) h]
  triangle_right a b d e f := by
    have heq :
        AdmissibleSextuple (pointedFusionRing G) a b (pointedFusionRing G).one d e f ↔
          e = d ∧ f = b ∧ (pointedFusionRing G).AdmissibleTriple a b d := by
      rw [pointedFusionRing_one, pointedAdmissibleSextuple_iff,
        pointedFusionRing_admissibleTriple_iff]
      simp only [add_zero]
      exact ⟨by rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩,
        by rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩⟩
    by_cases h : AdmissibleSextuple (pointedFusionRing G) a b (pointedFusionRing G).one d e f
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (heq.mp h) hn]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
        ite_eq_right_iff.mpr fun hr ↦ absurd (heq.mpr hr) h]
  rigidity a := by simp

@[simp]
theorem pointedTrivialSixJ_F (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c d e f : G) :
    (pointedTrivialSixJ G).F a b c d e f =
      if AdmissibleSextuple (pointedFusionRing G) a b c d e f then 1 else 0 :=
  (rfl)

private theorem pointedTrivialSixJ_F_of_adm {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {a b c d e f : G}
    (hs : AdmissibleSextuple (pointedFusionRing G) a b c d e f) :
    (pointedTrivialSixJ G).F a b c d e f = 1 := by
  rw [pointedTrivialSixJ_F]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hs hn

private theorem pointedTrivialSixJ_hex {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c d e w : G) :
    (pointedTrivialSixJ G).F a c b d e w =
      ∑ f : G, (pointedTrivialSixJ G).F c a b d e f * (pointedTrivialSixJ G).F a b c d f w := by
  simp only [pointedTrivialSixJ_F]
  rw [Finset.sum_eq_single (a + b)]
  · have hmul : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
      intro P Q _ _; split_ifs <;> simp_all
    rw [hmul]
    have heq :
        AdmissibleSextuple (pointedFusionRing G) a c b d e w ↔
          AdmissibleSextuple (pointedFusionRing G) c a b d e (a + b) ∧
            AdmissibleSextuple (pointedFusionRing G) a b c d (a + b) w := by
      rw [pointedAdmissibleSextuple_iff, pointedAdmissibleSextuple_iff,
        pointedAdmissibleSextuple_iff]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨⟨by abel, rfl, by abel⟩, ⟨rfl, by abel, by abel⟩⟩
      · rintro ⟨⟨rfl, _, rfl⟩, ⟨_, rfl, _⟩⟩
        exact ⟨by abel, by abel, by abel⟩
    by_cases hL : AdmissibleSextuple (pointedFusionRing G) a c b d e w
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hL hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (heq.mp hL) hn]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hL,
        ite_eq_right_iff.mpr fun hr ↦ absurd (heq.mpr hr) hL]
  · intro f _ hne
    have hnot : ¬ AdmissibleSextuple (pointedFusionRing G) a b c d f w := fun hs ↦
      hne (pointedAdmissibleSextuple_iff.mp hs).1
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trivial symmetric anyon system on `pointedFusionRing G` with `rSym = 1` and `pivotal = 1`. -/
def pointedTrivialAnyonSystem (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    AnyonSystem G where
  toMultiplicityFreeFusionRing := pointedFusionRing G
  sixJ := pointedTrivialSixJ G
  rSym _ _ _ := 1
  rSym_ne_zero _ := one_ne_zero
  hexagon_pos a b c d e w := by simpa using pointedTrivialSixJ_hex a b c d e w
  hexagon_neg a b c d e w := by simpa using pointedTrivialSixJ_hex a b c d e w
  pivotal _ := 1
  pivotal_eq_one_or_neg_one _ := Or.inl rfl
  pivotal_one := rfl
  pivotal_compat {a b c} hadm := by
    have habc : a + b = c := pointedFusionRing_admissibleTriple_iff.mp hadm
    subst habc
    have h1 : AdmissibleSextuple (pointedFusionRing G) a b (-(a + b)) 0 (a + b) (-a) :=
      pointedAdmissibleSextuple_iff.mpr ⟨rfl, by abel, by abel⟩
    have h2 : AdmissibleSextuple (pointedFusionRing G) b (-(a + b)) a 0 (-a) (-b) :=
      pointedAdmissibleSextuple_iff.mpr ⟨by abel, by abel, by abel⟩
    have h3 : AdmissibleSextuple (pointedFusionRing G) (-(a + b)) a b 0 (-b) (a + b) :=
      pointedAdmissibleSextuple_iff.mpr ⟨by abel, rfl, by abel⟩
    change (1 : ℂ) * 1 * 1 =
      (pointedTrivialSixJ G).F a b (-(a + b)) 0 (a + b) (-a) *
        (pointedTrivialSixJ G).F b (-(a + b)) a 0 (-a) (-b) *
        (pointedTrivialSixJ G).F (-(a + b)) a b 0 (-b) (a + b)
    rw [pointedTrivialSixJ_F_of_adm h1, pointedTrivialSixJ_F_of_adm h2,
      pointedTrivialSixJ_F_of_adm h3]

@[simp]
theorem pointedTrivialAnyonSystem_toFusionRing (G : Type u) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    (pointedTrivialAnyonSystem G).toMultiplicityFreeFusionRing = pointedFusionRing G :=
  (rfl)

@[simp]
theorem pointedTrivialAnyonSystem_F (G : Type u) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (a b c d e f : G) :
    (pointedTrivialAnyonSystem G).F a b c d e f = (pointedTrivialSixJ G).F a b c d e f :=
  (rfl)

@[simp]
theorem pointedTrivialAnyonSystem_rSym (G : Type u) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (a b c : G) :
    (pointedTrivialAnyonSystem G).rSym a b c = 1 :=
  (rfl)

@[simp]
theorem pointedTrivialAnyonSystem_pivotal (G : Type u) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (a : G) :
    (pointedTrivialAnyonSystem G).pivotal a = 1 :=
  (rfl)

/-! #### Counterexample 1: Subscript misprint `[F^{ab\ell}_d]_{fk}` vs `[F^{ab\ell}_e]_{fk}` -/

/-- On the valid trivial $6j$-system `pointedTrivialSixJ (ZMod 2)`, replacing the subscript `e`
by `d` in the second factor `F a b l e f k` of the pentagon equation fails: at
`(a, b, c, d, e, f, g, k, l) = (1, 0, 0, 0, 1, 1, 1, 0, 0)`, the unadjusted left-hand side
evaluates to `0` whereas the pentagon right-hand side evaluates to `1`. -/
theorem pentagon_source_typo_refuted :
    let S := pointedTrivialSixJ (ZMod 2)
    S.F 1 0 0 1 1 0 * S.F 1 0 0 0 1 0 = 0 ∧
      (∑ h : ZMod 2, S.F 1 0 0 1 1 h * S.F 1 h 0 1 1 0 * S.F 0 0 0 0 h 0) = 1 ∧
      ¬ ∀ a b c d e f g k l : ZMod 2,
        S.F f c d e g l * S.F a b l d f k =
          ∑ h : ZMod 2, S.F a b c g f h * S.F a h d e g k * S.F b c d k h l := by
  intro S
  have hlhs : S.F 1 0 0 1 1 0 * S.F 1 0 0 0 1 0 = 0 := by
    have h0 : ¬ AdmissibleSextuple (pointedFusionRing (ZMod 2)) 1 0 0 0 1 0 := by decide
    rw [S.admissible_zero 1 0 0 0 1 0 h0, mul_zero]
  have hrhs : (∑ h : ZMod 2, S.F 1 0 0 1 1 h * S.F 1 h 0 1 1 0 * S.F 0 0 0 0 h 0) = 1 := by
    rw [← S.pentagon 1 0 0 0 1 1 1 0 0]
    have h1 : AdmissibleSextuple (pointedFusionRing (ZMod 2)) 1 0 0 1 1 0 := by decide
    rw [pointedTrivialSixJ_F_of_adm h1, one_mul]
  refine ⟨hlhs, hrhs, fun hall ↦ ?_⟩
  have hbad := hall 1 0 0 0 1 1 1 0 0
  rw [hlhs, hrhs] at hbad
  exact zero_ne_one hbad

/-! #### Counterexample 2: Unswapped vs gauge-covariant negative hexagon equation -/

/-- Gauge transformation on `pointedFusionRing (ZMod 3)` taking value `2` on `(1, 2, 0)` and `1`
on all other admissible triples. -/
def zmod3AsymGauge : GaugeTransform (pointedFusionRing (ZMod 3)) where
  val a b c :=
    if a + b = c then
      if a = 1 ∧ b = 2 ∧ c = 0 then 2 else 1
    else 0
  ne_zero_iff a b c := by
    rw [pointedFusionRing_admissibleTriple_iff]
    split_ifs with hab h120 <;> simp [hab]
  one_left a := by
    have h0 : (0 : ZMod 3) ≠ 1 := by decide
    simp [h0]
  one_right a := by
    have h0 : (0 : ZMod 3) ≠ 2 := by decide
    simp [h0]

@[simp]
theorem zmod3AsymGauge_val (a b c : ZMod 3) :
    zmod3AsymGauge.val a b c =
      if a + b = c then if a = 1 ∧ b = 2 ∧ c = 0 then 2 else 1 else 0 :=
  (rfl)

/-- Transporting the trivial system on `pointedFusionRing (ZMod 3)` by the gauge with
`g(1, 2, 0) = 2` preserves both `hexagon_pos` and the gauge-covariant `hexagon_neg`, whereas the
unswapped `-1` exponent hexagon formula fails at `(a, b, c, d, e, g) = (1, 1, 2, 1, 0, 0)`. -/
theorem hexagon_neg_unswapped_refuted :
    let A₀ := pointedTrivialAnyonSystem (ZMod 3)
    let g := zmod3AsymGauge
    let S' := g.applySixJ (pointedTrivialSixJ (ZMod 3))
    let R' := g.applyRSym A₀.rSym
    (∀ a b c d e w : ZMod 3,
      R' a c e * S'.F a c b d e w * R' b c w =
        ∑ f : ZMod 3, S'.F c a b d e f * R' f c d * S'.F a b c d f w) ∧
    (∀ a b c d e w : ZMod 3,
      (R' c a e)⁻¹ * S'.F a c b d e w * (R' c b w)⁻¹ =
        ∑ f : ZMod 3, S'.F c a b d e f * (R' c f d)⁻¹ * S'.F a b c d f w) ∧
    ¬ ∀ a b c d e w : ZMod 3,
      (R' a c e)⁻¹ * S'.F a c b d e w * (R' b c w)⁻¹ =
        ∑ f : ZMod 3, S'.F c a b d e f * (R' f c d)⁻¹ * S'.F a b c d f w := by
  intro A₀ g S' R'
  refine ⟨g.applyRSym_hexagon_pos A₀.hexagon_pos, g.applyRSym_hexagon_neg A₀.hexagon_neg,
    fun hall ↦ ?_⟩
  have hbad := hall 1 1 2 1 0 0
  have hg120 : g.val 1 2 0 = 2 := by
    rw [zmod3AsymGauge_val,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
  have hg_other : ∀ a b c : ZMod 3, a + b = c → (a, b, c) ≠ (1, 2, 0) → g.val a b c = 1 := by
    intro a b c hab hne
    rw [zmod3AsymGauge_val, ite_eq_left_iff.mpr fun hn ↦ absurd hab hn, ite_eq_right_iff.mpr]
    rintro ⟨rfl, rfl, rfl⟩
    exact absurd rfl hne
  have hR120 : R' 1 2 0 = 2 := by
    change g.val 1 2 0 * A₀.rSym 1 2 0 * (g.val 2 1 0)⁻¹ = 2
    rw [hg120, pointedTrivialAnyonSystem_rSym, hg_other 2 1 0 (by decide) (by decide)]
    ring
  have hF121 : S'.F 1 2 1 1 0 0 = (2 : ℂ)⁻¹ := by
    have hs : AdmissibleSextuple (pointedFusionRing (ZMod 3)) 1 2 1 1 0 0 := by decide
    change g.val 2 1 0 * g.val 1 0 1 * (pointedTrivialSixJ (ZMod 3)).F 1 2 1 1 0 0 *
      (g.val 1 2 0 * g.val 0 1 1)⁻¹ = (2 : ℂ)⁻¹
    rw [pointedTrivialSixJ_F_of_adm hs, hg120, hg_other 2 1 0 (by decide) (by decide),
      hg_other 1 0 1 (by decide) (by decide), hg_other 0 1 1 (by decide) (by decide)]
    ring
  have hrhs : (∑ f : ZMod 3, S'.F 2 1 1 1 0 f * (R' f 2 1)⁻¹ * S'.F 1 1 2 1 f 0) = 2 := by
    rw [Finset.sum_eq_single (2 : ZMod 3)]
    · have hs1 : AdmissibleSextuple (pointedFusionRing (ZMod 3)) 2 1 1 1 0 2 := by decide
      have hs2 : AdmissibleSextuple (pointedFusionRing (ZMod 3)) 1 1 2 1 2 0 := by decide
      change (g.val 1 1 2 * g.val 2 2 1 * (pointedTrivialSixJ (ZMod 3)).F 2 1 1 1 0 2 *
          (g.val 2 1 0 * g.val 0 1 1)⁻¹) *
        (g.val 2 2 1 * A₀.rSym 2 2 1 * (g.val 2 2 1)⁻¹)⁻¹ *
        (g.val 1 2 0 * g.val 1 0 1 * (pointedTrivialSixJ (ZMod 3)).F 1 1 2 1 2 0 *
          (g.val 1 1 2 * g.val 2 2 1)⁻¹) = 2
      rw [pointedTrivialSixJ_F_of_adm hs1, pointedTrivialSixJ_F_of_adm hs2,
        pointedTrivialAnyonSystem_rSym, hg120,
        hg_other 1 1 2 (by decide) (by decide), hg_other 2 2 1 (by decide) (by decide),
        hg_other 2 1 0 (by decide) (by decide), hg_other 0 1 1 (by decide) (by decide),
        hg_other 1 0 1 (by decide) (by decide)]
      ring
    · intro f _ hf
      have hnot : ¬ AdmissibleSextuple (pointedFusionRing (ZMod 3)) 1 1 2 1 f 0 := fun hs ↦
        hf (pointedAdmissibleSextuple_iff.mp hs).1
      rw [S'.admissible_zero 1 1 2 1 f 0 hnot, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR120, hF121, hrhs] at hbad
  have h8 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 8 = 1 := by ring
  have h16 : (2 : ℂ) * 8 = 16 := by ring
  have hcongr := congrArg (· * (8 : ℂ)) hbad
  rw [h8, h16] at hcongr
  exact absurd hcongr (by norm_num)

/-- Full `AnyonSystem (ZMod 4)` counterexample (including `±1`-valued pivotal compatibility) on
which the unswapped `-1` exponent hexagon equation fails. -/
theorem hexagon_neg_unswapped_anyonSystem_refuted :
    ∃ A : AnyonSystem (ZMod 4),
      ¬ ∀ a b c d e w : ZMod 4,
        (A.rSym a c e)⁻¹ * A.F a c b d e w * (A.rSym b c w)⁻¹ =
          ∑ f : ZMod 4, A.F c a b d e f * (A.rSym f c d)⁻¹ * A.F a b c d f w := by
  let A₀ := pointedTrivialAnyonSystem (ZMod 4)
  let g : GaugeTransform A₀.toMultiplicityFreeFusionRing :=
    { val := fun a b c ↦
        if a + b = c then
          if a = 1 ∧ b = 2 ∧ c = 3 then 2 else 1
        else 0
      ne_zero_iff := fun a b c ↦ by
        rw [pointedTrivialAnyonSystem_toFusionRing, pointedFusionRing_admissibleTriple_iff]
        split_ifs with hab h123 <;> simp [hab]
      one_left := fun a ↦ by
        change (if (0 : ZMod 4) + a = a then
          if (0 : ZMod 4) = 1 ∧ a = 2 ∧ a = 3 then (2 : ℂ) else 1 else 0) = 1
        have h0 : (0 : ZMod 4) ≠ 1 := by decide
        simp [h0]
      one_right := fun a ↦ by
        change (if a + (0 : ZMod 4) = a then
          if a = 1 ∧ (0 : ZMod 4) = 2 ∧ a = 3 then (2 : ℂ) else 1 else 0) = 1
        have h0 : (0 : ZMod 4) ≠ 2 := by decide
        simp [h0] }
  have hcap : ∀ a : ZMod 4, g.val a (A₀.dual a) A₀.one = g.val (A₀.dual a) a A₀.one := by
    intro a
    change (if a + -a = 0 then if a = 1 ∧ -a = 2 ∧ (0 : ZMod 4) = 3 then (2 : ℂ) else 1 else 0) =
      if -a + a = 0 then if -a = 1 ∧ a = 2 ∧ (0 : ZMod 4) = 3 then 2 else 1 else 0
    have h0 : (0 : ZMod 4) ≠ 3 := by decide
    simp [h0]
  let A := GaugeTransform.applyAnyonSystem A₀ g hcap
  refine ⟨A, fun hall ↦ ?_⟩
  have hbad := hall 1 1 2 0 3 3
  have hg123 : g.val 1 2 3 = 2 := by
    change (if (1 : ZMod 4) + 2 = 3 then if (1 : ZMod 4) = 1 ∧ (2 : ZMod 4) = 2 ∧
      (3 : ZMod 4) = 3 then (2 : ℂ) else 1 else 0) = 2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
  have hg_other : ∀ a b c : ZMod 4, a + b = c → (a, b, c) ≠ (1, 2, 3) → g.val a b c = 1 := by
    intro a b c hab hne
    change (if a + b = c then if a = 1 ∧ b = 2 ∧ c = 3 then (2 : ℂ) else 1 else 0) = 1
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hab hn, ite_eq_right_iff.mpr]
    rintro ⟨rfl, rfl, rfl⟩
    exact absurd rfl hne
  have hR123 : A.rSym 1 2 3 = 2 := by
    change g.val 1 2 3 * A₀.rSym 1 2 3 * (g.val 2 1 3)⁻¹ = 2
    rw [hg123, pointedTrivialAnyonSystem_rSym, hg_other 2 1 3 (by decide) (by decide)]
    ring
  have hF121 : A.F 1 2 1 0 3 3 = (2 : ℂ)⁻¹ := by
    have hs : AdmissibleSextuple (pointedFusionRing (ZMod 4)) 1 2 1 0 3 3 := by decide
    change g.val 2 1 3 * g.val 1 3 0 * (pointedTrivialSixJ (ZMod 4)).F 1 2 1 0 3 3 *
      (g.val 1 2 3 * g.val 3 1 0)⁻¹ = (2 : ℂ)⁻¹
    rw [pointedTrivialSixJ_F_of_adm hs, hg123, hg_other 2 1 3 (by decide) (by decide),
      hg_other 1 3 0 (by decide) (by decide), hg_other 3 1 0 (by decide) (by decide)]
    ring
  have hrhs : (∑ f : ZMod 4, A.F 2 1 1 0 3 f * (A.rSym f 2 0)⁻¹ * A.F 1 1 2 0 f 3) = 2 := by
    rw [Finset.sum_eq_single (2 : ZMod 4)]
    · have hs1 : AdmissibleSextuple (pointedFusionRing (ZMod 4)) 2 1 1 0 3 2 := by decide
      have hs2 : AdmissibleSextuple (pointedFusionRing (ZMod 4)) 1 1 2 0 2 3 := by decide
      change (g.val 1 1 2 * g.val 2 2 0 * (pointedTrivialSixJ (ZMod 4)).F 2 1 1 0 3 2 *
          (g.val 2 1 3 * g.val 3 1 0)⁻¹) *
        (g.val 2 2 0 * A₀.rSym 2 2 0 * (g.val 2 2 0)⁻¹)⁻¹ *
        (g.val 1 2 3 * g.val 1 3 0 * (pointedTrivialSixJ (ZMod 4)).F 1 1 2 0 2 3 *
          (g.val 1 1 2 * g.val 2 2 0)⁻¹) = 2
      rw [pointedTrivialSixJ_F_of_adm hs1, pointedTrivialSixJ_F_of_adm hs2,
        pointedTrivialAnyonSystem_rSym, hg123,
        hg_other 1 1 2 (by decide) (by decide), hg_other 2 2 0 (by decide) (by decide),
        hg_other 2 1 3 (by decide) (by decide), hg_other 3 1 0 (by decide) (by decide),
        hg_other 1 3 0 (by decide) (by decide)]
      ring
    · intro f _ hf
      have hnot : ¬ AdmissibleSextuple (pointedFusionRing (ZMod 4)) 1 1 2 0 f 3 := fun hs ↦
        hf (pointedAdmissibleSextuple_iff.mp hs).1
      have hF0 : A.F 1 1 2 0 f 3 = 0 :=
        (g.applySixJ (pointedTrivialSixJ (ZMod 4))).admissible_zero 1 1 2 0 f 3 hnot
      rw [hF0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR123, hF121, hrhs] at hbad
  have hcongr := congrArg (· * (8 : ℂ)) hbad
  have h8 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 8 = 1 := by ring
  have h16 : (2 : ℂ) * 8 = 16 := by ring
  rw [h8, h16] at hcongr
  exact absurd hcongr (by norm_num)

/-! #### Counterexample 3: Printed pivotal channel subscripts vs admissible channel subscripts -/

/-- On `pointedTrivialAnyonSystem (ZMod 2)` at the admissible triple `(a, b, c) = (1, 1, 0)`,
the printed channel subscripts `(a*, c)`, `(a*, a)`, `(b*, b)` evaluate to `0` whereas
`t_1 * t_1 * t_0 = 1`. -/
theorem pivotal_source_subscripts_refuted :
    let A := pointedTrivialAnyonSystem (ZMod 2)
    A.AdmissibleTriple 1 1 0 ∧
      A.pivotal 1 * A.pivotal 1 * A.pivotal 0 = 1 ∧
      A.F 1 1 (A.dual 0) A.one (A.dual 1) 0 *
        A.F 1 (A.dual 0) 1 A.one (A.dual 1) 1 *
        A.F (A.dual 0) 1 1 A.one (A.dual 1) 1 = 0 ∧
      ¬ ∀ a b c : ZMod 2, A.AdmissibleTriple a b c →
        A.pivotal a * A.pivotal b * A.pivotal c =
          A.F a b (A.dual c) A.one (A.dual a) c *
            A.F b (A.dual c) a A.one (A.dual a) a *
            A.F (A.dual c) a b A.one (A.dual b) b := by
  intro A
  have hadm : A.AdmissibleTriple 1 1 0 := by
    change (pointedFusionRing (ZMod 2)).AdmissibleTriple 1 1 0
    decide
  have hpiv : A.pivotal 1 * A.pivotal 1 * A.pivotal 0 = 1 := by simp [A]
  have hprod :
      A.F 1 1 (A.dual 0) A.one (A.dual 1) 0 *
        A.F 1 (A.dual 0) 1 A.one (A.dual 1) 1 *
        A.F (A.dual 0) 1 1 A.one (A.dual 1) 1 = 0 := by
    have hnot : ¬ AdmissibleSextuple (pointedFusionRing (ZMod 2)) 1 1 0 0 1 0 := by decide
    have h0 : A.F 1 1 (A.dual 0) A.one (A.dual 1) 0 = 0 := by
      change (pointedTrivialSixJ (ZMod 2)).F 1 1 (-0) 0 (-1) 0 = 0
      rw [neg_zero, show (-1 : ZMod 2) = 1 by decide]
      exact (pointedTrivialSixJ (ZMod 2)).admissible_zero 1 1 0 0 1 0 hnot
    rw [h0, zero_mul, zero_mul]
  refine ⟨hadm, hpiv, hprod, fun hall ↦ ?_⟩
  have hbad := hall 1 1 0 hadm
  rw [hpiv, hprod] at hbad
  exact one_ne_zero hbad

/-! #### Counterexample 4: Three-condition vs four-condition sextuple admissibility -/

/-- Fusion multiplicities of the Fibonacci fusion ring on `Bool` (`false` = vacuum `1`,
`true` = non-abelian Fibonacci label `τ` with `τ × τ = 1 + τ`). -/
def fibCounterexampleN : Bool → Bool → Bool → ℕ
  | false, b, c => if b = c then 1 else 0
  | true, false, c => if c = true then 1 else 0
  | true, true, _ => 1

/-- Fibonacci multiplicity-free fusion ring on `Bool` for admissibility separation. -/
def fibCounterexampleFusionRing : MultiplicityFreeFusionRing Bool where
  N := fibCounterexampleN
  one := false
  dual := id
  mul_free := by decide
  comm := by decide
  assoc := by decide
  one_left := by decide
  one_right := by decide
  dual_involutive _ := rfl
  dual_N := by decide
  one_mem_iff := by decide

/-- On `fibCounterexampleFusionRing`, the sextuple `(true, true, true, false, true, false)`
satisfies the three-vertex condition (`e ∈ a × b`, `d ∈ e × c`, `f ∈ b × c`) while violating
`d ∈ a × f`, strictly separating three-condition admissibility from `AdmissibleSextuple`. -/
theorem admissible_three_cond_ne_four_cond :
    let R := fibCounterexampleFusionRing
    (R.AdmissibleTriple true true true ∧
      R.AdmissibleTriple true true false ∧
      R.AdmissibleTriple true true false) ∧
    ¬ AdmissibleSextuple R true true true false true false ∧
    (fun a b c d e f : Bool ↦
      R.AdmissibleTriple a b e ∧ R.AdmissibleTriple e c d ∧ R.AdmissibleTriple b c f) ≠
      AdmissibleSextuple R := by
  intro R
  have h3 :
      R.AdmissibleTriple true true true ∧
        R.AdmissibleTriple true true false ∧
        R.AdmissibleTriple true true false := by
    decide
  have hnot4 : ¬ AdmissibleSextuple R true true true false true false := by
    decide
  refine ⟨h3, hnot4, fun heq ↦ hnot4 ?_⟩
  have happ := congr_fun (congr_fun (congr_fun (congr_fun (congr_fun (congr_fun heq
    true) true) true) false) true) false
  exact Eq.mp happ h3

end Pointed

end Papers.arxiv_2212_00831
