module
/-
Source paper attribution (adapted work):
Authors: Abha Tripathi and S. P. Tiwari.
Title: "On categories of spaces with L-fuzzy partitions, L-fuzzy closure system spaces and
coalgebras (dialgebras)", arXiv:2212.08520 (v1), https://arxiv.org/abs/2212.08520.
Copyright (c) 2022 Abha Tripathi and S. P. Tiwari. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties of any kind
(CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
from the source preprint; nothing herein implies endorsement by the original authors or licensors.
-/

public import Papers.arxiv_2212_08520.Defs
public import Mathlib.Topology.UnitInterval

/-!
# Complete Residuated Lattices, Zadeh Extensions, and $L$-Fuzzy Closure Spaces

This module formalizes Section 2.2 and Proposition 5.10 of Abha Tripathi and S. P. Tiwari,
*On categories of spaces with $L$-fuzzy partitions, $L$-fuzzy closure system spaces and coalgebras
(dialgebras)* (`arXiv:2212.08520v1`), under standard Lean axioms:
1. Integral commutative quantales and bottom-divisor-free residuated lattices
   (`Definition 2.6`, `Proposition 2.1` (i)–(ix), including `top_eq_one` and `le_one`) via
   `MultiplicativeLattice.IsIntegral`, `MultiplicativeLattice.IsDomain`, and `IsQuantale`.
2. Concrete residuated lattice instances on `unitInterval` (with standard multiplication, including
   the counterexample to the literal equation in `Proposition 2.1`(iv)) and
   `MultiplicativeLattice.OfFrame unitInterval` (with Gödel meet multiplication).
3. Basic $L$-fuzzy set operations on `FuzzySet.LFuzzySet L X`, Zadeh's forward and backward
   extension operators (`zadehPush` and `zadehPull`), their Galois connection and injectivity /
   surjectivity equivalences (`Proposition 5.10`), the upper approximation operator `upperApprox`
   (`Definition 2.9`), and $L$-fuzzy closure operators (`Definition 2.10`).
-/

namespace Papers.arxiv_2212_08520

public section

open CategoryTheory
open scoped Quantale

/-! ### 1. Integral Commutative Quantales and Residuation Calculus (Proposition 2.1) -/

section IntegralAndBotDivisors

/-- In a `MultiplicativeLattice.IsIntegral` structure, the top element `⊤` equals `1`. -/
theorem top_eq_one {L : Type*} [Top L] [One L] [MultiplicativeLattice.IsIntegral L] :
    (⊤ : L) = 1 :=
  MultiplicativeLattice.one_eq_top.symm

/-- Every element is bounded above by `1` in an order with top satisfying
`MultiplicativeLattice.IsIntegral`. -/
theorem le_one {L : Type*} [LE L] [OrderTop L] [One L] [MultiplicativeLattice.IsIntegral L]
    (a : L) : a ≤ 1 :=
  MultiplicativeLattice.one_eq_top (M := L) ▸ le_top

/-- In a partial order with top satisfying `MultiplicativeLattice.IsIntegral`, `1 ≤ a` holds if
and only if `a = 1`. -/
theorem one_le_iff_eq_one {L : Type*} [PartialOrder L] [OrderTop L] [One L]
    [MultiplicativeLattice.IsIntegral L] {a : L} : 1 ≤ a ↔ a = 1 :=
  ⟨fun h ↦ le_antisymm (le_one a) h, fun h ↦ h ▸ le_rfl⟩

/-- Left-monotonicity and `1 = ⊤` yield `a * b ≤ a`. -/
theorem mul_le_left {L : Type*} [Preorder L] [OrderTop L] [Monoid L] [MulLeftMono L]
    [MultiplicativeLattice.IsIntegral L] (a b : L) : a * b ≤ a :=
  (mul_le_mul_right (le_one b) a).trans_eq (mul_one a)

/-- Right-monotonicity and `1 = ⊤` yield `a * b ≤ b`. -/
theorem mul_le_right {L : Type*} [Preorder L] [OrderTop L] [Monoid L] [MulRightMono L]
    [MultiplicativeLattice.IsIntegral L] (a b : L) : a * b ≤ b :=
  (mul_le_mul_left (le_one a) b).trans_eq (one_mul b)

/-- In a meet-semilattice monoid with `MultiplicativeLattice.IsIntegral` and monotone
multiplication, the product is bounded above by the binary meet `a ⊓ b`. -/
theorem mul_le_inf {L : Type*} [SemilatticeInf L] [OrderTop L] [Monoid L] [MulLeftMono L]
    [MulRightMono L] [MultiplicativeLattice.IsIntegral L] (a b : L) : a * b ≤ a ⊓ b :=
  le_inf (mul_le_left a b) (mul_le_right a b)

/-- In a nontrivial bounded partial order with `MultiplicativeLattice.IsIntegral`, `⊥ < 1`. -/
theorem bot_lt_one {L : Type*} [PartialOrder L] [BoundedOrder L] [One L]
    [MultiplicativeLattice.IsIntegral L] [Nontrivial L] : (⊥ : L) < 1 := by
  rw [MultiplicativeLattice.one_eq_top]
  exact bot_lt_top

/-- In a nontrivial bounded partial order with `MultiplicativeLattice.IsIntegral`, `1 ≠ ⊥`. -/
theorem one_ne_bot {L : Type*} [PartialOrder L] [BoundedOrder L] [One L]
    [MultiplicativeLattice.IsIntegral L] [Nontrivial L] : (1 : L) ≠ ⊥ :=
  (bot_lt_one (L := L)).ne'

/-- In a complete lattice commutative monoid without bottom divisors
(`MultiplicativeLattice.IsDomain`), strictly positive elements above `⊥` multiply to an element
strictly above `⊥`. -/
theorem bot_lt_mul {L : Type*} [CompleteLattice L] [CommMonoid L]
    (hdom : MultiplicativeLattice.IsDomain L) {a b : L} (ha : ⊥ < a) (hb : ⊥ < b) : ⊥ < a * b :=
  bot_lt_iff_ne_bot.mpr fun hab ↦
    (MultiplicativeLattice.isDomain_iff.mp hdom a b hab).elim ha.ne' hb.ne'

/-- Typeclass-driven variant of `bot_lt_mul` using `Fact (MultiplicativeLattice.IsDomain L)`. -/
theorem bot_lt_mul' {L : Type*} [CompleteLattice L] [CommMonoid L]
    [Fact (MultiplicativeLattice.IsDomain L)] {a b : L} (ha : ⊥ < a) (hb : ⊥ < b) : ⊥ < a * b :=
  bot_lt_mul Fact.out ha hb

/-- Any complete lattice commutative monoid with `1 = ⊤` and an adjoint implication `imp`
(`a * b ≤ c ↔ a ≤ imp b c`, `Definition 2.6`) is an integral commutative quantale whose
right multiplication residuation `(· ⇨ᵣ ·)` coincides with `imp`. -/
theorem isQuantale_of_residuation {L : Type*} [CompleteLattice L] [CommMonoid L]
    (h1 : (1 : L) = ⊤) (imp : L → L → L) (hadj : ∀ a b c : L, a * b ≤ c ↔ a ≤ imp b c) :
    MultiplicativeLattice.IsIntegral L ∧ IsQuantale L ∧ imp = (· ⇨ᵣ ·) := by
  have hsSup : ∀ (s : Set L) (y : L), sSup s * y = ⨆ x ∈ s, x * y := fun s y ↦
    le_antisymm
      ((hadj _ _ _).mpr (sSup_le fun x hx ↦
        (hadj _ _ _).mp (le_iSup₂ (f := fun x (_ : x ∈ s) ↦ x * y) x hx)))
      (iSup₂_le fun x hx ↦ (hadj _ _ _).mpr ((le_sSup hx).trans ((hadj _ _ _).mp le_rfl)))
  have hq : IsQuantale L :=
    { mul_sSup_distrib := fun x s ↦ by
        rw [mul_comm, hsSup]
        exact iSup_congr fun y ↦ iSup_congr fun _ ↦ mul_comm y x
      sSup_mul_distrib := hsSup }
  let _ : IsQuantale L := hq
  refine ⟨⟨h1⟩, hq, ?_⟩
  funext b c
  refine le_antisymm ?_ ?_
  · exact Quantale.rightMulResiduation_le_iff_mul_le.mpr
      (by rw [mul_comm]; exact (hadj _ _ _).mpr le_rfl)
  · exact (hadj _ _ _).mp
      (by rw [mul_comm]; exact Quantale.rightMulResiduation_le_iff_mul_le.mp le_rfl)

end IntegralAndBotDivisors

section CommQuantale

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]

/-- Adjointness law for a commutative quantale (`Definition 2.6`): `a * b ≤ c` iff `a ≤ b ⇨ᵣ c`. -/
private lemma mul_le_iff_le_rightMulResiduation {a b c : L} : a * b ≤ c ↔ a ≤ b ⇨ᵣ c := by
  rw [mul_comm a b, ← Quantale.rightMulResiduation_le_iff_mul_le]

/-- Symmetric commutative quantale residuation adjointness: `a ≤ b ⇨ᵣ c ↔ a * b ≤ c`. -/
theorem le_rightMulResiduation_iff {a b c : L} : a ≤ b ⇨ᵣ c ↔ a * b ≤ c :=
  mul_le_iff_le_rightMulResiduation.symm

/-- Counit inequality (modus ponens) on the right: `a * (a ⇨ᵣ b) ≤ b`. -/
private lemma mul_rightMulResiduation_le (a b : L) : a * (a ⇨ᵣ b) ≤ b :=
  Quantale.rightMulResiduation_le_iff_mul_le.mp le_rfl

/-- Counit inequality (modus ponens) on the left: `(a ⇨ᵣ b) * a ≤ b`. -/
theorem rightMulResiduation_mul_le (a b : L) : (a ⇨ᵣ b) * a ≤ b :=
  le_rightMulResiduation_iff.mp le_rfl

/-- Unit inequality of residuation: `b ≤ a ⇨ᵣ (a * b)`. -/
private lemma le_rightMulResiduation_mul (a b : L) : b ≤ a ⇨ᵣ (a * b) :=
  Quantale.rightMulResiduation_le_iff_mul_le.mpr le_rfl

/-- Annihilation by `⊥` and neutrality of `1` (`Proposition 2.1`(i)). -/
theorem mul_bot_and_mul_one (a : L) : a * ⊥ = ⊥ ∧ a * 1 = a := ⟨Quantale.mul_bot, mul_one a⟩

/-- Residuating over `1` on the left is the identity (`Proposition 2.1`(ii)): `1 ⇨ᵣ a = a`. -/
@[simp] theorem one_rightMulResiduation_eq (a : L) : (1 : L) ⇨ᵣ a = a :=
  le_antisymm ((one_mul ((1 : L) ⇨ᵣ a)).symm.trans_le (mul_rightMulResiduation_le 1 a))
    (Quantale.rightMulResiduation_le_iff_mul_le.mpr (one_mul a).le)

/-- In a commutative quantale, `1 ≤ a ⇨ᵣ b` holds if and only if `a ≤ b`. -/
private lemma one_le_rightMulResiduation_iff {a b : L} : 1 ≤ a ⇨ᵣ b ↔ a ≤ b := by
  rw [Quantale.rightMulResiduation_le_iff_mul_le, mul_one]

/-- Residuation is monotone in its right (consequent) argument (`Proposition 2.1`(iii)). -/
theorem rightMulResiduation_mono_right {a b : L} (c : L) (h : a ≤ b) : c ⇨ᵣ a ≤ c ⇨ᵣ b :=
  Quantale.rightMulResiduation_le_iff_mul_le.mpr ((mul_rightMulResiduation_le c a).trans h)

/-- Residuation is antitone in its left (antecedent) argument (`Proposition 2.1`(iii)). -/
theorem rightMulResiduation_anti_left {a b : L} (c : L) (h : a ≤ b) : b ⇨ᵣ c ≤ a ⇨ᵣ c :=
  Quantale.rightMulResiduation_le_iff_mul_le.mpr
    ((mul_le_mul_left h (b ⇨ᵣ c)).trans (mul_rightMulResiduation_le b c))

/-- Currying (import-export) law in a commutative quantale: `(a * b) ⇨ᵣ c = a ⇨ᵣ (b ⇨ᵣ c)`. -/
theorem mul_rightMulResiduation (a b c : L) : (a * b) ⇨ᵣ c = a ⇨ᵣ (b ⇨ᵣ c) := by
  refine le_antisymm ?_ ?_
  · rw [Quantale.rightMulResiduation_le_iff_mul_le, Quantale.rightMulResiduation_le_iff_mul_le,
      ← mul_assoc, mul_comm b a]
    exact mul_rightMulResiduation_le (a * b) c
  · rw [Quantale.rightMulResiduation_le_iff_mul_le, mul_comm a b, mul_assoc]
    exact (mul_le_mul_right (mul_rightMulResiduation_le a (b ⇨ᵣ c)) b).trans
      (mul_rightMulResiduation_le b c)

/-- Symmetry of iterated antecedents: `a ⇨ᵣ (b ⇨ᵣ c) = b ⇨ᵣ (a ⇨ᵣ c)`. -/
private lemma rightMulResiduation_comm (a b c : L) : a ⇨ᵣ (b ⇨ᵣ c) = b ⇨ᵣ (a ⇨ᵣ c) := by
  rw [← mul_rightMulResiduation, mul_comm a b, mul_rightMulResiduation]

/-- Mixed product-residuation inequality (`Proposition 2.1`(iv), second part). -/
theorem mul_rightMulResiduation_le_rightMulResiduation (a b c : L) :
    a * (b ⇨ᵣ c) ≤ (a ⇨ᵣ b) ⇨ᵣ c := by
  rw [Quantale.rightMulResiduation_le_iff_mul_le, ← mul_assoc]
  exact (mul_le_mul_left (rightMulResiduation_mul_le a b) (b ⇨ᵣ c)).trans
    (mul_rightMulResiduation_le b c)

/-- Right-multiplication subdistributivity over residuation (`Proposition 2.1`(v), first part). -/
theorem rightMulResiduation_mul_right_le (a b c : L) : (a ⇨ᵣ b) * c ≤ a ⇨ᵣ (b * c) := by
  rw [Quantale.rightMulResiduation_le_iff_mul_le, ← mul_assoc]
  exact mul_le_mul_left (mul_rightMulResiduation_le a b) c

/-- Monotonicity of residuation under common left multiplication (`Proposition 2.1`(v), 2nd). -/
theorem rightMulResiduation_le_mul_rightMulResiduation_mul (a b c : L) :
    b ⇨ᵣ c ≤ (a * b) ⇨ᵣ (a * c) := by
  rw [Quantale.rightMulResiduation_le_iff_mul_le, mul_assoc]
  exact mul_le_mul_right (mul_rightMulResiduation_le b c) a

/-- Internal transitivity of residuation on the left (`Proposition 2.1`(vi), first part). -/
theorem rightMulResiduation_le_rightMulResiduation_left (a b c : L) :
    c ⇨ᵣ a ≤ (a ⇨ᵣ b) ⇨ᵣ (c ⇨ᵣ b) := by
  rw [Quantale.rightMulResiduation_le_iff_mul_le, Quantale.rightMulResiduation_le_iff_mul_le,
    mul_left_comm c (a ⇨ᵣ b) (c ⇨ᵣ a)]
  exact (mul_le_mul_right (mul_rightMulResiduation_le c a) (a ⇨ᵣ b)).trans
    (rightMulResiduation_mul_le a b)

/-- Internal transitivity of residuation on the right (`Proposition 2.1`(vi), second part). -/
theorem rightMulResiduation_le_rightMulResiduation_right (a b c : L) :
    b ⇨ᵣ c ≤ (a ⇨ᵣ b) ⇨ᵣ (a ⇨ᵣ c) := by
  rw [Quantale.rightMulResiduation_le_iff_mul_le, Quantale.rightMulResiduation_le_iff_mul_le,
    ← mul_assoc]
  exact (mul_le_mul_left (mul_rightMulResiduation_le a b) (b ⇨ᵣ c)).trans
    (mul_rightMulResiduation_le b c)

/-- Arbitrary indexed suprema distribute over right multiplication (`Proposition 2.1`(vii)). -/
theorem iSup_mul_eq {ι : Sort*} (a : ι → L) (b : L) : (⨆ j, a j) * b = ⨆ j, (a j * b) := by
  rw [iSup, sSup_mul_distrib, iSup_range]

/-- Arbitrary indexed suprema distribute over left multiplication. -/
private lemma mul_iSup_eq {ι : Sort*} (a : L) (b : ι → L) : a * (⨆ j, b j) = ⨆ j, (a * b j) := by
  rw [iSup, mul_sSup_distrib, iSup_range]

/-- Subdistributivity of right multiplication over indexed infima (`Proposition 2.1`(vii)). -/
theorem iInf_mul_le {ι : Sort*} (a : ι → L) (b : L) : (⨅ j, a j) * b ≤ ⨅ j, (a j * b) :=
  le_iInf fun j ↦ mul_le_mul_left (iInf_le a j) b

/-- Subdistributivity of left multiplication over indexed infima. -/
theorem mul_iInf_le {ι : Sort*} (a : L) (b : ι → L) : a * (⨅ j, b j) ≤ ⨅ j, (a * b j) :=
  le_iInf fun j ↦ mul_le_mul_right (iInf_le b j) a

/-- Residuation preserves indexed infima in its right argument (`Proposition 2.1`(viii)). -/
theorem rightMulResiduation_iInf {ι : Sort*} (a : L) (b : ι → L) :
    a ⇨ᵣ (⨅ j, b j) = ⨅ j, (a ⇨ᵣ b j) :=
  le_antisymm (le_iInf fun j ↦ rightMulResiduation_mono_right a (iInf_le b j))
    (Quantale.rightMulResiduation_le_iff_mul_le.mpr
      (le_iInf fun j ↦
        Quantale.rightMulResiduation_le_iff_mul_le.mp (iInf_le (fun j ↦ a ⇨ᵣ b j) j)))

/-- Residuation converts indexed suprema in its left argument into infima (`Prop. 2.1`(viii)). -/
theorem iSup_rightMulResiduation {ι : Sort*} (a : ι → L) (b : L) :
    (⨆ j, a j) ⇨ᵣ b = ⨅ j, (a j ⇨ᵣ b) :=
  le_antisymm (le_iInf fun j ↦ rightMulResiduation_anti_left b (le_iSup a j))
    (Quantale.rightMulResiduation_le_iff_mul_le.mpr (by
      rw [iSup_mul_eq]
      exact iSup_le fun j ↦
        Quantale.rightMulResiduation_le_iff_mul_le.mp (iInf_le (fun j ↦ a j ⇨ᵣ b) j)))

/-- Indexed suprema of residuations are bounded by the residuation into the supremum. -/
theorem iSup_rightMulResiduation_le {ι : Sort*} (a : L) (b : ι → L) :
    (⨆ j, (a ⇨ᵣ b j)) ≤ a ⇨ᵣ (⨆ j, b j) :=
  iSup_le fun j ↦ rightMulResiduation_mono_right a (le_iSup b j)

end CommQuantale

section IntegralCommQuantale

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L]

/-- In an integral commutative quantale, `a ⇨ᵣ 1 = 1` (`Proposition 2.1`(ii), first part). -/
theorem rightMulResiduation_one (a : L) : a ⇨ᵣ 1 = 1 :=
  le_antisymm (le_one _)
    (Quantale.rightMulResiduation_le_iff_mul_le.mpr ((mul_one a).le.trans (le_one a)))

/-- In an integral commutative quantale, `a ⇨ᵣ a = 1` (`Proposition 2.1`(ii), third part). -/
@[simp] theorem rightMulResiduation_self (a : L) : a ⇨ᵣ a = 1 :=
  le_antisymm (le_one _) (one_le_rightMulResiduation_iff.mpr le_rfl)

/-- In an integral commutative quantale, `⊥ ⇨ᵣ a = 1` for every `a : L`. -/
@[simp] theorem bot_rightMulResiduation (a : L) : (⊥ : L) ⇨ᵣ a = 1 :=
  le_antisymm (le_one _)
    (Quantale.rightMulResiduation_le_iff_mul_le.mpr (by rw [Quantale.bot_mul]; exact bot_le))

/-- In an integral commutative quantale, `a ⇨ᵣ b = 1` holds if and only if `a ≤ b`. -/
theorem rightMulResiduation_eq_one_iff {a b : L} : a ⇨ᵣ b = 1 ↔ a ≤ b :=
  one_le_iff_eq_one.symm.trans one_le_rightMulResiduation_iff

end IntegralCommQuantale

/-! ### 2. Concrete Residuated Lattice Instances and Counterexample to Prop. 2.1(iv) -/

section ConcreteLattices

/-- The real unit interval `[0, 1]` with standard multiplication is integral (`1 = ⊤`). -/
scoped instance instIsIntegralUnitInterval : MultiplicativeLattice.IsIntegral unitInterval where
  one_eq_top := rfl

/-- The real unit interval `[0, 1]` with standard multiplication has no bottom divisors. -/
theorem isDomain_unitInterval : MultiplicativeLattice.IsDomain unitInterval := by
  rw [MultiplicativeLattice.isDomain_iff]
  intro a b hab
  have h0 : (a : ℝ) * (b : ℝ) = 0 := congr_arg Subtype.val hab
  exact (mul_eq_zero.mp h0).imp Subtype.ext Subtype.ext

/-- Scoped `Fact` witness that `unitInterval` has no bottom divisors. -/
scoped instance instFactIsDomainUnitInterval :
    Fact (MultiplicativeLattice.IsDomain unitInterval) :=
  ⟨isDomain_unitInterval⟩

private lemma unitInterval_mul_sSup_distrib (x : unitInterval) (s : Set unitInterval) :
    x * sSup s = ⨆ y ∈ s, x * y := by
  refine le_antisymm ?_ (iSup₂_le fun y hy ↦ mul_le_mul_right (le_sSup hy) x)
  let u : unitInterval := ⨆ y ∈ s, x * y
  change x * sSup s ≤ u
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hxpos
  · have hx : x = 0 := Subtype.ext hx0.symm
    rw [hx, zero_mul]
    exact bot_le
  · by_cases hux : (x : ℝ) ≤ (u : ℝ)
    · rw [← Subtype.coe_le_coe, Set.Icc.coe_mul]
      exact (mul_le_of_le_one_right hxpos.le (unitInterval.le_one (sSup s))).trans hux
    · push Not at hux
      let z : unitInterval :=
        ⟨(u : ℝ) / (x : ℝ), div_nonneg (unitInterval.nonneg u) hxpos.le,
          div_le_one_of_le₀ hux.le hxpos.le⟩
      have hsz : sSup s ≤ z := sSup_le fun y hy ↦ by
        have hxy : x * y ≤ u := le_iSup₂ (f := fun y (_ : y ∈ s) ↦ x * y) y hy
        rw [← Subtype.coe_le_coe] at hxy ⊢
        rw [Set.Icc.coe_mul] at hxy
        exact (le_div_iff₀' hxpos).mpr hxy
      have hxz : x * sSup s ≤ x * z := mul_le_mul_right hsz x
      have hxzu : x * z ≤ u := by
        rw [← Subtype.coe_le_coe, Set.Icc.coe_mul]
        exact (mul_div_cancel₀ (u : ℝ) hxpos.ne').le
      exact hxz.trans hxzu

/-- The real unit interval `[0, 1]` with standard multiplication is a commutative quantale. -/
scoped instance instIsQuantaleUnitInterval : IsQuantale unitInterval where
  mul_sSup_distrib := unitInterval_mul_sSup_distrib
  sSup_mul_distrib s y := by
    rw [mul_comm, unitInterval_mul_sSup_distrib]
    exact iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x

/-- Counterexample on `unitInterval` to the literal first identity of `Proposition 2.1`(iv):
at `a = 0, b = 1, c = 1`, `a * (b ⇨ᵣ c) = 0 ≠ 1 = a ⇨ᵣ (b ⇨ᵣ c)`. -/
theorem not_forall_mul_rightMulResiduation_eq_unitInterval :
    ¬ ∀ a b c : unitInterval, a * (b ⇨ᵣ c) = a ⇨ᵣ (b ⇨ᵣ c) := by
  intro h
  have h01 := h 0 1 1
  have hbot : (0 : unitInterval) = ⊥ := rfl
  rw [zero_mul, rightMulResiduation_one, hbot, bot_rightMulResiduation] at h01
  exact zero_ne_one h01

/-- Any frame wrapped in `MultiplicativeLattice.OfFrame` has idempotent multiplication. -/
scoped instance instIsIdempotentMulOfFrame (L : Type*) [Order.Frame L] :
    IsIdempotentMul (MultiplicativeLattice.OfFrame L) where
  mul_idem a := by rw [MultiplicativeLattice.OfFrame.mul_eq_inf, inf_idem]

/-- `MultiplicativeLattice.OfFrame unitInterval` (the unit interval with Gödel meet
multiplication) has no bottom divisors (`min(a, b) > 0` for `a, b > 0`). -/
theorem isDomain_ofFrame_unitInterval :
    MultiplicativeLattice.IsDomain (MultiplicativeLattice.OfFrame unitInterval) := by
  rw [MultiplicativeLattice.isDomain_iff]
  intro x y hxy
  have hinf : x.of ⊓ y.of = 0 := by
    rw [← MultiplicativeLattice.OfFrame.of_mul, hxy, MultiplicativeLattice.OfFrame.of_bot]
    rfl
  rcases min_eq_iff.mp hinf with ⟨hx, _⟩ | ⟨hy, _⟩
  · exact Or.inl (MultiplicativeLattice.OfFrame.ext hx)
  · exact Or.inr (MultiplicativeLattice.OfFrame.ext hy)

/-- Scoped `Fact` witness that `MultiplicativeLattice.OfFrame unitInterval` has no bottom
divisors. -/
scoped instance instFactIsDomainOfFrameUnitInterval :
    Fact (MultiplicativeLattice.IsDomain (MultiplicativeLattice.OfFrame unitInterval)) :=
  ⟨isDomain_ofFrame_unitInterval⟩

end ConcreteLattices

/-! ### 3. $L$-Fuzzy Sets, Zadeh Extensions (Prop. 5.10), Upper Approximation, and Closure Spaces -/

section FuzzySetOps

/-- In an integral bounded order, the crisp core of `A` coincides with its weak `1`-cut. -/
theorem fuzzyCore_eq_weakCut_one {X L : Type*} [PartialOrder L] [OrderTop L] [One L]
    [MultiplicativeLattice.IsIntegral L] (A : FuzzySet.LFuzzySet L X) :
    fuzzyCore A = A.weakCut 1 := by
  ext x
  simp only [mem_fuzzyCore_iff, FuzzySet.LFuzzySet.mem_weakCut_iff]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (le_one _) h⟩

/-- On elements of `s`, `crispIndicator s` evaluates to `1`. -/
lemma crispIndicator_of_mem {X L : Type*} [Bot L] [One L] {s : Set X} {x : X} (hx : x ∈ s) :
    crispIndicator (L := L) s x = 1 :=
  ite_eq_left hx

/-- Outside `s`, `crispIndicator s` evaluates to `⊥`. -/
lemma crispIndicator_of_notMem {X L : Type*} [Bot L] [One L] {s : Set X} {x : X} (hx : x ∉ s) :
    crispIndicator (L := L) s x = ⊥ :=
  ite_eq_right hx

@[simp] lemma crispIndicator_univ {X L : Type*} [Bot L] [One L] :
    crispIndicator (L := L) (Set.univ : Set X) = 1 :=
  FuzzySet.LFuzzySet.ext (funext fun x ↦ crispIndicator_of_mem (Set.mem_univ x))

@[simp] lemma crispIndicator_empty {X L : Type*} [CompleteLattice L] [One L] :
    crispIndicator (L := L) (∅ : Set X) = ⊥ :=
  FuzzySet.LFuzzySet.ext (funext fun x ↦ crispIndicator_of_notMem (Set.notMem_empty x))

@[simp] lemma crispIndicator_singleton_self {X L : Type*} [Bot L] [One L] (x : X) :
    crispIndicator (L := L) ({x} : Set X) x = 1 :=
  crispIndicator_of_mem (Set.mem_singleton x)

/-- At `y ≠ x`, the crisp indicator of `{x}` evaluates to `⊥`. -/
lemma crispIndicator_singleton_of_ne {X L : Type*} [Bot L] [One L] {x y : X} (h : y ≠ x) :
    crispIndicator (L := L) ({x} : Set X) y = ⊥ :=
  crispIndicator_of_notMem (by rwa [Set.mem_singleton_iff])

@[grind =] lemma zadehPush_apply {X Y L : Type*} [CompleteLattice L] (φ : X → Y)
    (A : FuzzySet.LFuzzySet L X) (y : Y) :
    zadehPush φ A y = ⨆ (x : X) (_ : φ x = y), A x := by
  rw [FuzzySet.LFuzzySet.map_apply, sSup_image]
  rfl

lemma zadehPush_id {X L : Type*} [CompleteLattice L] (A : FuzzySet.LFuzzySet L X) :
    zadehPush id A = A := FuzzySet.LFuzzySet.map_id A

/-- Covariant functoriality of Zadeh's forward extension. -/
theorem zadehPush_comp {X Y Z L : Type*} [CompleteLattice L] (ψ : Y → Z) (φ : X → Y)
    (A : FuzzySet.LFuzzySet L X) : zadehPush (ψ ∘ φ) A = zadehPush ψ (zadehPush φ A) :=
  (FuzzySet.LFuzzySet.map_comp φ ψ A).symm

/-- Zadeh's forward extension operator `zadehPush φ` is monotone. -/
theorem zadehPush_mono {X Y L : Type*} [CompleteLattice L] (φ : X → Y) :
    Monotone (zadehPush (L := L) φ) := fun _ _ h y ↦ by
  simp only [zadehPush_apply]; exact iSup₂_mono fun x _ ↦ h x

/-- For every `x : X`, `A x ≤ zadehPush φ A (φ x)`. -/
lemma le_zadehPush_apply {X Y L : Type*} [CompleteLattice L] (φ : X → Y)
    (A : FuzzySet.LFuzzySet L X) (x : X) : A x ≤ zadehPush φ A (φ x) := by
  rw [zadehPush_apply]; exact le_iSup₂_of_le x rfl le_rfl

/-- Zadeh's forward extension sends `crispIndicator {x}` to `crispIndicator {φ x}`. -/
@[simp] theorem zadehPush_crispIndicator_singleton {X Y L : Type*} [CompleteLattice L] [One L]
    (φ : X → Y) (x : X) :
    zadehPush (L := L) φ (crispIndicator {x}) = crispIndicator {φ x} := by
  ext y
  rcases eq_or_ne y (φ x) with rfl | hy
  · rw [crispIndicator_singleton_self, zadehPush_apply]
    refine le_antisymm (iSup₂_le fun x' _ ↦ ?_)
      (le_iSup₂_of_le x rfl (crispIndicator_singleton_self (L := L) x).symm.le)
    rcases eq_or_ne x' x with rfl | hx'
    · rw [crispIndicator_singleton_self]
    · rw [crispIndicator_singleton_of_ne hx']; exact bot_le
  · rw [crispIndicator_singleton_of_ne hy, zadehPush_apply]
    refine le_antisymm (iSup₂_le fun x' hx' ↦ ?_) bot_le
    rw [crispIndicator_singleton_of_ne fun hEq ↦ hy (by rw [← hx', hEq])]

@[simp] lemma zadehPull_id {X L : Type*} (B : FuzzySet.LFuzzySet L X) : zadehPull id B = B := rfl

/-- Contravariant functoriality of Zadeh's backward extension. -/
lemma zadehPull_comp {X Y Z L : Type*} (ψ : Y → Z) (φ : X → Y) (C : FuzzySet.LFuzzySet L Z) :
    zadehPull (ψ ∘ φ) C = zadehPull φ (zadehPull ψ C) := rfl

/-- Zadeh's backward extension operator `zadehPull φ` is monotone. -/
theorem zadehPull_mono {X Y L : Type*} [CompleteLattice L] (φ : X → Y) :
    Monotone (zadehPull (L := L) φ) := fun _ _ h x ↦ h (φ x)

@[simp] lemma zadehPull_one {X Y L : Type*} [One L] (φ : X → Y) :
    zadehPull φ (1 : FuzzySet.LFuzzySet L Y) = 1 := rfl

@[simp] lemma zadehPull_bot {X Y L : Type*} [CompleteLattice L] (φ : X → Y) :
    zadehPull φ (⊥ : FuzzySet.LFuzzySet L Y) = ⊥ := rfl

@[simp] lemma zadehPull_inf {X Y L : Type*} [CompleteLattice L] (φ : X → Y)
    (B₁ B₂ : FuzzySet.LFuzzySet L Y) :
    zadehPull φ (B₁ ⊓ B₂) = zadehPull φ B₁ ⊓ zadehPull φ B₂ := rfl

@[simp] lemma zadehPull_sup {X Y L : Type*} [CompleteLattice L] (φ : X → Y)
    (B₁ B₂ : FuzzySet.LFuzzySet L Y) :
    zadehPull φ (B₁ ⊔ B₂) = zadehPull φ B₁ ⊔ zadehPull φ B₂ := rfl

@[simp] lemma zadehPull_iInf {ι : Sort*} {X Y L : Type*} [CompleteLattice L] (φ : X → Y)
    (B : ι → FuzzySet.LFuzzySet L Y) :
    zadehPull φ (⨅ i, B i) = ⨅ i, zadehPull φ (B i) := by ext x; simp

@[simp] lemma zadehPull_iSup {ι : Sort*} {X Y L : Type*} [CompleteLattice L] (φ : X → Y)
    (B : ι → FuzzySet.LFuzzySet L Y) :
    zadehPull φ (⨆ i, B i) = ⨆ i, zadehPull φ (B i) := by ext x; simp

@[simp] lemma zadehPull_mul {X Y L : Type*} [Mul L] (φ : X → Y)
    (B₁ B₂ : FuzzySet.LFuzzySet L Y) :
    zadehPull φ (B₁ * B₂) = zadehPull φ B₁ * zadehPull φ B₂ := rfl

/-- Zadeh's forward and backward extension operators form a Galois connection. -/
theorem galoisConnection_zadehPush_zadehPull {X Y L : Type*} [CompleteLattice L] (φ : X → Y) :
    GaloisConnection (zadehPush (L := L) φ) (zadehPull φ) :=
  fun A _ ↦ ⟨fun h x ↦ (le_zadehPush_apply φ A x).trans (h (φ x)),
    fun h y ↦ by rw [zadehPush_apply]; exact iSup₂_le fun x hx ↦ hx ▸ h x⟩

/-- Unit inequality `A ≤ zadehPull φ (zadehPush φ A)` of the Zadeh Galois connection. -/
theorem le_zadehPull_zadehPush {X Y L : Type*} [CompleteLattice L] (φ : X → Y)
    (A : FuzzySet.LFuzzySet L X) : A ≤ zadehPull φ (zadehPush φ A) :=
  (galoisConnection_zadehPush_zadehPull φ).le_u_l A

/-- Counit inequality `zadehPush φ (zadehPull φ B) ≤ B` of the Zadeh Galois connection. -/
theorem zadehPush_zadehPull_le {X Y L : Type*} [CompleteLattice L] (φ : X → Y)
    (B : FuzzySet.LFuzzySet L Y) : zadehPush φ (zadehPull φ B) ≤ B :=
  (galoisConnection_zadehPush_zadehPull φ).l_u_le B

/-- `Proposition 5.10`(i): if `zadehPush φ` is injective, `zadehPull φ ∘ zadehPush φ = id`. -/
theorem zadehPull_zadehPush_of_injective_zadehPush {X Y L : Type*} [CompleteLattice L]
    {φ : X → Y} (h : Function.Injective (zadehPush (L := L) φ))
    (f : FuzzySet.LFuzzySet L X) : zadehPull φ (zadehPush φ f) = f :=
  h ((galoisConnection_zadehPush_zadehPull φ).l_u_l_eq_l f)

/-- If `φ : X → Y` is injective, then `zadehPull φ (zadehPush φ f) = f`. -/
theorem zadehPull_zadehPush_of_injective {X Y L : Type*} [CompleteLattice L]
    {φ : X → Y} (hφ : Function.Injective φ) (f : FuzzySet.LFuzzySet L X) :
    zadehPull φ (zadehPush φ f) = f := by
  ext x
  rw [zadehPull_apply, zadehPush_apply]
  exact le_antisymm (iSup₂_le fun x' hx' ↦ by rw [hφ hx']) (le_iSup₂_of_le x rfl le_rfl)

/-- Over a nontrivial complete lattice `L`, `zadehPush φ` is injective iff `φ` is injective. -/
theorem injective_zadehPush_iff {X Y L : Type*} [CompleteLattice L] [Nontrivial L] {φ : X → Y} :
    Function.Injective (zadehPush (L := L) φ) ↔ Function.Injective φ := by
  refine ⟨fun h x₁ x₂ hx ↦ ?_, fun hφ f₁ f₂ hf ↦ ?_⟩
  · let g : FuzzySet.LFuzzySet L X := ⟨fun z ↦ @ite _ (z = x₁) (Classical.propDecidable _) ⊤ ⊥⟩
    have hg := zadehPull_zadehPush_of_injective_zadehPush h g
    have h1 : g x₁ = g x₂ := by
      calc g x₁ = zadehPush φ g (φ x₁) := (congr_arg (fun F ↦ F x₁) hg).symm
        _ = zadehPush φ g (φ x₂) := by rw [hx]
        _ = g x₂ := congr_arg (fun F ↦ F x₂) hg
    by_contra hne
    have hg₁ : g x₁ = ⊤ := ite_eq_left rfl
    have hg₂ : g x₂ = ⊥ := ite_eq_right (Ne.symm hne)
    rw [hg₁, hg₂] at h1
    exact top_ne_bot h1
  · rw [← zadehPull_zadehPush_of_injective hφ f₁, ← zadehPull_zadehPush_of_injective hφ f₂, hf]

/-- `Proposition 5.10`(ii): if `zadehPush φ` is surjective, `zadehPush φ ∘ zadehPull φ = id`. -/
theorem zadehPush_zadehPull_of_surjective_zadehPush {X Y L : Type*} [CompleteLattice L]
    {φ : X → Y} (h : Function.Surjective (zadehPush (L := L) φ))
    (g : FuzzySet.LFuzzySet L Y) : zadehPush φ (zadehPull φ g) = g := by
  obtain ⟨f, rfl⟩ := h g
  exact (galoisConnection_zadehPush_zadehPull φ).l_u_l_eq_l f

/-- If `φ : X → Y` is surjective, then `zadehPush φ (zadehPull φ g) = g`. -/
theorem zadehPush_zadehPull_of_surjective {X Y L : Type*} [CompleteLattice L]
    {φ : X → Y} (hφ : Function.Surjective φ) (g : FuzzySet.LFuzzySet L Y) :
    zadehPush φ (zadehPull φ g) = g := by
  ext y
  obtain ⟨x, rfl⟩ := hφ y
  exact le_antisymm (zadehPush_zadehPull_le φ g (φ x)) (le_zadehPush_apply φ (zadehPull φ g) x)

/-- Over a nontrivial complete lattice `L`, `zadehPush φ` is surjective iff `φ` is surjective. -/
theorem surjective_zadehPush_iff {X Y L : Type*} [CompleteLattice L] [Nontrivial L] {φ : X → Y} :
    Function.Surjective (zadehPush (L := L) φ) ↔ Function.Surjective φ := by
  refine ⟨fun h y ↦ ?_, fun hφ g ↦ ⟨zadehPull φ g, zadehPush_zadehPull_of_surjective hφ g⟩⟩
  have htop := congr_arg (fun F ↦ F y)
    (zadehPush_zadehPull_of_surjective_zadehPush h ⟨fun _ ↦ (⊤ : L)⟩)
  rw [zadehPush_apply] at htop
  change (⨆ (x : X) (_ : φ x = y), (⊤ : L)) = (⊤ : L) at htop
  by_contra! hne
  have hbot : (⨆ (x : X) (_ : φ x = y), (⊤ : L)) = ⊥ := by simp [hne]
  rw [hbot] at htop
  exact bot_ne_top htop

/-- Monotonicity of the $L$-fuzzy upper approximation operator (`Definition 2.9`). -/
theorem upperApprox_mono {L : Type*} [CompleteLattice L] [Mul L] [MulLeftMono L] {X : Type*}
    (R : X → X → L) : Monotone (upperApprox R) :=
  fun _ _ hfg x ↦ iSup_mono fun y ↦ mul_le_mul_right (hfg y) (R x y)

/-- In a quantale, `upperApprox R` preserves arbitrary indexed suprema. -/
theorem upperApprox_iSup {ι : Sort*} {L : Type*} [CompleteLattice L] [Semigroup L] [IsQuantale L]
    {X : Type*} (R : X → X → L) (f : ι → FuzzySet.LFuzzySet L X) :
    upperApprox R (⨆ i, f i) = ⨆ i, upperApprox R (f i) := by
  ext x
  simp only [upperApprox_apply, FuzzySet.LFuzzySet.iSup_apply]
  calc (⨆ y, R x y * ⨆ i, f i y)
      = ⨆ y, ⨆ i, R x y * f i y :=
        iSup_congr fun y ↦ by rw [iSup, mul_sSup_distrib, iSup_range]
    _ = ⨆ i, ⨆ y, R x y * f i y := iSup_comm

/-- In a quantale, `upperApprox R` distributes over binary joins `⊔`. -/
theorem upperApprox_sup {L : Type*} [CompleteLattice L] [Semigroup L] [IsQuantale L] {X : Type*}
    (R : X → X → L) (f g : FuzzySet.LFuzzySet L X) :
    upperApprox R (f ⊔ g) = upperApprox R f ⊔ upperApprox R g := by
  ext x
  simp only [upperApprox_apply, FuzzySet.LFuzzySet.sup_apply, Quantale.mul_sup_distrib,
    iSup_sup_eq]

/-- Subdistributivity of `upperApprox R` over arbitrary indexed infima. -/
theorem upperApprox_iInf_le {ι : Sort*} {L : Type*} [CompleteLattice L] [Mul L] [MulLeftMono L]
    {X : Type*} (R : X → X → L) (f : ι → FuzzySet.LFuzzySet L X) :
    upperApprox R (⨅ i, f i) ≤ ⨅ i, upperApprox R (f i) :=
  le_iInf fun i ↦ upperApprox_mono R (iInf_le f i)

/-- In a commutative quantale, `upperApprox R` commutes with scalar multiplication. -/
theorem upperApprox_constFuzzy_mul {L : Type*} [CompleteLattice L] [CommSemigroup L]
    [IsQuantale L] {X : Type*} (R : X → X → L) (a : L) (f : FuzzySet.LFuzzySet L X) :
    upperApprox R (constFuzzy X a * f) = constFuzzy X a * upperApprox R f := by
  ext x
  simp only [upperApprox_apply, lFuzzySet_mul_apply, constFuzzy_apply, Quantale.mul_iSup_distrib]
  exact iSup_congr fun y ↦ mul_left_comm (R x y) a (f y)

/-- Evaluating `upperApprox R` on `crispIndicator {y}` recovers the column `⟨fun x ↦ R x y⟩`. -/
@[simp] theorem upperApprox_crispIndicator_singleton {L : Type*} [CompleteLattice L] [Monoid L]
    [IsQuantale L] {X : Type*} (R : X → X → L) (y : X) :
    upperApprox R (crispIndicator (L := L) {y}) = ⟨fun x ↦ R x y⟩ := by
  ext x
  rw [upperApprox_apply, FuzzySet.LFuzzySet.mk_apply]
  refine le_antisymm (iSup_le fun z ↦ ?_)
    (le_iSup_of_le y (by rw [crispIndicator_singleton_self, mul_one]))
  rcases eq_or_ne z y with rfl | hzy
  · rw [crispIndicator_singleton_self, mul_one]
  · rw [crispIndicator_singleton_of_ne hzy, Quantale.mul_bot]; exact bot_le

end FuzzySetOps

section ClosureOps

variable {L : Type*} [CompleteLattice L] [One L] {X : Type*}
  {c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X}

/-- Predicate characterizing an $L$-fuzzy closure operator (`Definition 2.10`). -/
def IsLFuzzyClosureOp (c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X) : Prop :=
  c 1 = 1 ∧ (∀ f, f ≤ c f) ∧ (∀ f g, c (f ⊔ g) = c f ⊔ c g) ∧ (∀ f, c (c f) = c f)

@[simp, grind =] lemma isLFuzzyClosureOp_iff :
    IsLFuzzyClosureOp c ↔
      c 1 = 1 ∧ (∀ f, f ≤ c f) ∧ (∀ f g, c (f ⊔ g) = c f ⊔ c g) ∧ (∀ f, c (c f) = c f) :=
  Iff.rfl

/-- An $L$-fuzzy closure operator fixes `1`. -/
lemma IsLFuzzyClosureOp.map_one (hc : IsLFuzzyClosureOp c) : c 1 = 1 := hc.1

/-- Extensivity (`f ≤ c f`) of an $L$-fuzzy closure operator. -/
lemma IsLFuzzyClosureOp.le_apply (hc : IsLFuzzyClosureOp c) (f : FuzzySet.LFuzzySet L X) :
    f ≤ c f := hc.2.1 f

/-- Binary join preservation (`c (f ⊔ g) = c f ⊔ c g`) of an $L$-fuzzy closure operator. -/
lemma IsLFuzzyClosureOp.map_sup (hc : IsLFuzzyClosureOp c) (f g : FuzzySet.LFuzzySet L X) :
    c (f ⊔ g) = c f ⊔ c g := hc.2.2.1 f g

/-- Idempotence (`c (c f) = c f`) of an $L$-fuzzy closure operator. -/
lemma IsLFuzzyClosureOp.idem (hc : IsLFuzzyClosureOp c) (f : FuzzySet.LFuzzySet L X) :
    c (c f) = c f := hc.2.2.2 f

/-- Every $L$-fuzzy closure operator is monotone. -/
theorem IsLFuzzyClosureOp.monotone (hc : IsLFuzzyClosureOp c) : Monotone c :=
  fun _ _ hfg ↦ sup_eq_right.mp (by rw [← hc.map_sup, sup_eq_right.mpr hfg])

/-- Construct an `LFuzzyClosureSpace L` (backed by Mathlib's `ClosureOperator`) from any
operator satisfying `IsLFuzzyClosureOp`. -/
def IsLFuzzyClosureOp.toLFuzzyClosureSpace (hc : IsLFuzzyClosureOp c) :
    LFuzzyClosureSpace L where
  carrier := X
  cl := ClosureOperator.mk' c hc.monotone hc.le_apply fun f ↦ (hc.idem f).le
  map_one := hc.map_one
  map_sup := hc.map_sup

/-- The underlying `ClosureOperator` of an `LFuzzyClosureSpace` satisfies `IsLFuzzyClosureOp`. -/
theorem LFuzzyClosureSpace.isLFuzzyClosureOp (S : LFuzzyClosureSpace L) :
    IsLFuzzyClosureOp S.cl :=
  ⟨S.map_one, S.cl.le_closure, S.map_sup, S.cl.idempotent⟩

end ClosureOps

end

end Papers.arxiv_2212_08520
