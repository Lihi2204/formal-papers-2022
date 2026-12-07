module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, "Diophantine equations of the
   form $Y^n=f(X)$ over function fields", arXiv:2207.03080v2, https://arxiv.org/abs/2207.03080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2207_03080.Valuation
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber

import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Extension
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Constancy of Solutions to $Y^n = f(X)$ in Global Function Fields

Formalization of Section 2 (global function fields) of Anwesh Ray, *Diophantine equations of the
form $Y^n=f(X)$ over function fields* (`arXiv:2207.03080v2`): pole-order valuations on
holomorphy rings, $q$-torsion stabilization in $\mathrm{Cl}^0(F)$, constancy of integral
solutions to $Y^{q^k} = f(X)$, and counterexamples and sharp repairs for Remark 2.5.

## Source correspondence

- Lemma 2.3(1)–(3): `poleOrder`, `poleOrderSubring`,
  `isPoleOrderVal_poleOrderSubring`, `lemma_2_2_part1_of_isIntegrallyClosedIn`,
  `lemma_2_2_part1`, `lemma_2_2_part2`, `lemma_2_2_part3`.
- Class-group torsion $h_F[N]$: `classGroupTorsionCount`,
  `classGroupTorsionCount_eq_one_iff_not_dvd`, `exists_torsionStabilization`,
  `exists_least_torsionStabilization`.
- Theorem 2.4 (equations (2.2)–(2.3)):
  `support_zeros_disjoint`, `theorem_2_3_div_support_counterexample`, `theorem_2_3`,
  `theorem_2_3_of_minimal`.
- Remark 2.5: `remark_2_5_part1`, `remark_2_5_part2_of_splits`, `remark_2_5_part2`,
  `remark_2_5_part3_counterexample`, `remark_2_5_part3_counterexample_pow_char`,
  `remark_2_5_part3_field_counterexample`, `remark_2_5_part3_prime`,
  `remark_2_5_part3_repaired`.

## Formalization notes

- Lemma 2.3(1) needs exactness of $k'$ in $F' = F \cdot k'$
  (true for separable $k'/k$, e.g. finite $k$); Lemma 2.3(2) and Lemma 2.3(3) require
  $f \neq 0$ (and $g \neq 0$ in part (2)) since Lean's `ord` has `ord 0 = 0`.
- Theorem 2.4 requires $a_0 \neq 0$, and in its divisor equation (2.3)
  $\mathrm{div}(X - a_i)$ share $P_\infty$ for non-constant $X \in \mathcal{O}_F$
  (`theorem_2_3_div_support_counterexample`), though `Divisor.zeros` are disjoint
  (`support_zeros_disjoint`) and $\deg P_\infty = 1$ gives
  $q^k \mid \mathrm{ord}_{P_\infty}(X - a_i)$.
- Remark 2.5 bullet 3 (`main.tex:321`) claims that $q \nmid h_F$ rules out non-constant solutions
  in $F$ (failing for $F = \mathbb{F}_5(T)$, $q = 2$, $f(X) = X(X-1)$ with solution
  $(1/(1-T^2), T/(1-T^2)) \in F^2$; `remark_2_5_part3_field_counterexample`), and claims
  finiteness for all $n \in \mathbb{N}$ (failing over $\mathbb{F}_3(T)$ at $n = 2 \cdot 3^r, 3^r$
  in $\mathcal{O}_F$; `remark_2_5_part3_counterexample`,
  `remark_2_5_part3_counterexample_pow_char`). Repaired on $\mathcal{O}_F$ in
  `remark_2_5_part3_prime` and `remark_2_5_part3_repaired`.
-/

public section

namespace Papers.arxiv_2207_03080

open TauCeti AlgebraicGeometry

section PoleOrder

/-- The pole order `d_w(g) = -w.ord g` of `g : F` at a place `w : Place k F`. -/
noncomputable def poleOrder {k F : Type*} [Field k] [Field F] [Algebra k F]
    (w : Place k F) (g : F) : ℤ := -w.ord g

/-- Definitional characterization of `poleOrder`. -/
theorem poleOrder_def {k F : Type*} [Field k] [Field F] [Algebra k F] :
    (poleOrder : Place k F → F → ℤ) = fun w g ↦ -w.ord g := by rfl

/-- Evaluation formula for `poleOrder`. -/
@[simp, grind =]
theorem poleOrder_apply {k F : Type*} [Field k] [Field F] [Algebra k F]
    (w : Place k F) (g : F) : poleOrder w g = -w.ord g := by rfl

/-- The pole order at `P` restricted to functions regular away from `P`. -/
noncomputable def poleOrderSubring {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (g : holomorphyRing ({P}ᶜ : Set (Place k F))) : ℤ := poleOrder P (g : F)

/-- Definitional characterization of `poleOrderSubring`. -/
theorem poleOrderSubring_def {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F) :
    (poleOrderSubring P : ↥(holomorphyRing ({P}ᶜ : Set (Place k F))) → ℤ) =
      fun g : ↥(holomorphyRing ({P}ᶜ : Set (Place k F))) ↦ poleOrder P (g : F) := by rfl

/-- Evaluation formula for `poleOrderSubring`. -/
@[simp, grind =]
theorem poleOrderSubring_apply {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (g : holomorphyRing ({P}ᶜ : Set (Place k F))) :
    poleOrderSubring P g = -P.ord (g : F) := by rfl

private lemma poleOrderSubring_nonneg {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F)
    (g : holomorphyRing ({P}ᶜ : Set (Place k F))) : 0 ≤ -P.ord (g : F) := by
  by_cases hg0 : (g : F) = 0
  · simp [hg0]
  · by_contra hneg; simp only [not_le, neg_lt_zero] at hneg
    let z : Fˣ := Units.mk0 (g : F) hg0
    have hD_nn : 0 ≤ Divisor.principal hF z := by
      rw [WeilDivisor.nonneg_iff]; intro Q; rw [Divisor.coeff_principal]
      by_cases hQP : Q = P
      · exact hQP ▸ hneg.le
      · exact ord_nonneg_of_mem_holomorphyRing (by simp [hQP]) g
    have hP0 := congrArg (fun D : Divisor k F ↦ D.coeff P)
      ((Divisor.degree_eq_zero_iff hF hD_nn).mp (Divisor.degree_principal hF z))
    simp only [Divisor.coeff_principal, WeilDivisor.coeff_zero, z, Units.val_mk0] at hP0; omega

/-- For any place `P` of a function field `F / k`, `poleOrderSubring P` satisfies the pole-order
valuation axioms on the holomorphy ring of functions regular away from `P`. -/
theorem isPoleOrderVal_poleOrderSubring {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) :
    IsPoleOrderVal (poleOrderSubring P) where
  nonneg g := poleOrderSubring_nonneg hF P g
  map_one := by simp [poleOrderSubring_apply]
  map_mul {f g} hf hg := by
    have hf0 : (f : F) ≠ 0 := fun h ↦ hf (Subtype.ext h)
    have hg0 : (g : F) ≠ 0 := fun h ↦ hg (Subtype.ext h)
    simp only [poleOrderSubring_apply, Subalgebra.coe_mul, P.ord_mul hf0 hg0]; ring
  map_add_le f g := by
    by_cases hfg : (f : F) + (g : F) = 0
    · have := poleOrderSubring_nonneg hF P f; have := poleOrderSubring_nonneg hF P g
      simp [poleOrderSubring_apply, show f + g = 0 from Subtype.ext hfg]; omega
    · have := P.min_ord_le_ord_add hfg
      simp only [poleOrderSubring_apply, Subalgebra.coe_add]; omega
  map_add_of_gt {f g} hgt := by
    simp only [poleOrderSubring_apply, Subalgebra.coe_add] at hgt ⊢
    by_cases hf0 : (f : F) = 0
    · have := poleOrderSubring_nonneg hF P g; rw [hf0, P.ord_zero, neg_zero] at hgt; omega
    · by_cases hg0 : (g : F) = 0
      · simp [hg0]
      · rw [P.ord_add_eq_min_of_ord_ne hf0 hg0 (by omega)]; omega

/-- A function in a function field `F' / k'` with exact constant field `k'` that has no poles
on `S'ᶜ` and non-positive pole order on `S'` lies in `k'`. -/
theorem lemma_2_2_part1_of_isIntegrallyClosedIn {k' F' : Type*} [Field k'] [Field F']
    [Algebra k' F'] (hF' : IsFunctionField k' F') (hex' : IsIntegrallyClosedIn k' F')
    (S' : Set (Place k' F')) {g : F'} (hgA : g ∈ holomorphyRing S'ᶜ)
    (hgS : ∀ w ∈ S', poleOrder w g ≤ 0) : g ∈ Set.range (algebraMap k' F') := by
  have huniv : g ∈ holomorphyRing (Set.univ : Set (Place k' F')) := by
    rw [mem_holomorphyRing_iff_forall_ord_nonneg]; intro w _
    by_cases hw : w ∈ S'
    · have := hgS w hw; simp only [poleOrder_apply] at this; omega
    · exact (mem_holomorphyRing_iff_forall_ord_nonneg.mp hgA) w hw
  rw [holomorphyRing_univ hF', IntermediateField.mem_toSubalgebra] at huniv
  exact (hF'.isAlgebraic_iff_mem_range_algebraMap hF' hex').mp (mem_algebraicClosure_iff.mp huniv)

/-- In a separable constant extension `F' = F · k'` where `k` is exact in `F`, an `S̄`-integer
with non-positive pole order at every place of `S̄` is a constant in `k'`. -/
theorem lemma_2_2_part1 {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [Algebra.IsSeparable k k']
    [Algebra.IsIntegral F F'] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤) (S : Set (Place k F)) {g : F'}
    (hgA : g ∈ holomorphyRing ({w : Place k' F' | w.restrict k F ∈ S}ᶜ))
    (hgS : ∀ w ∈ ({w : Place k' F' | w.restrict k F ∈ S} : Set (Place k' F')),
      poleOrder w g ≤ 0) : g ∈ Set.range (algebraMap k' F') :=
  lemma_2_2_part1_of_isIntegrallyClosedIn (hF.of_constantCompositum_eq_top (k := k) hcomp)
    (IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := k) (F := F) hex hcomp) _ hgA hgS

/-- Pole order of a product of nonzero functions is additive. -/
theorem lemma_2_2_part2 {k' F' : Type*} [Field k'] [Field F'] [Algebra k' F']
    (w : Place k' F') {f g : F'} (hf : f ≠ 0) (hg : g ≠ 0) :
    poleOrder w (f * g) = poleOrder w f + poleOrder w g := by
  simp only [poleOrder_apply, w.ord_mul hf hg]; ring

/-- Strict-maximum ultrametric equality for `poleOrder`: if `f ≠ 0` and `d_w(g) < d_w(f)`,
then `d_w(f + g) = d_w(f)`. -/
theorem lemma_2_2_part3 {k' F' : Type*} [Field k'] [Field F'] [Algebra k' F']
    (w : Place k' F') {f g : F'} (hf : f ≠ 0) (hgt : poleOrder w g < poleOrder w f) :
    poleOrder w (f + g) = poleOrder w f := by
  by_cases hg : g = 0
  · simp [hg]
  · simp only [poleOrder_apply] at hgt ⊢
    rw [w.ord_add_eq_min_of_ord_ne hf hg (by omega)]; omega

end PoleOrder

section ClassGroupTorsion

/-- The number `h_F[N]` of `N`-torsion elements in the degree-zero divisor class group
`Cl⁰(F) = (Divisor.degreeClass hF).ker`. -/
noncomputable def classGroupTorsionCount {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (N : ℕ) : ℕ :=
  Nat.card {c : ↥(Divisor.degreeClass hF).ker | N • c = 0}

/-- Definitional characterization of `classGroupTorsionCount`. -/
theorem classGroupTorsionCount_def {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (N : ℕ) :
    classGroupTorsionCount hF N =
      Nat.card {c : ↥(Divisor.degreeClass hF).ker | N • c = 0} := by rfl

/-- There is a unique `1`-torsion class in `Cl⁰(F)`, so `h_F[1] = 1`. -/
@[simp]
theorem classGroupTorsionCount_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) : classGroupTorsionCount hF 1 = 1 := by
  rw [classGroupTorsionCount_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩, ⟨⟨0, by simp⟩⟩⟩
  have ha : 1 • a.1 = 0 := a.2; have hb : 1 • b.1 = 0 := b.2
  rw [one_nsmul] at ha hb; exact ha.trans hb.symm

/-- When the constant field is finite, `h_F[N]` is strictly positive for every `N`. -/
theorem classGroupTorsionCount_pos {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (N : ℕ) : 0 < classGroupTorsionCount hF N := by
  have := Divisor.finite_ker_degreeClass hF
  have : Nonempty {c : ↥(Divisor.degreeClass hF).ker | N • c = 0} := ⟨⟨0, by simp⟩⟩
  exact Nat.card_pos

/-- For a prime `q`, `h_F[q] = 1` if and only if `q` does not divide the class number `h_F`. -/
theorem classGroupTorsionCount_eq_one_iff_not_dvd {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {q : ℕ} (hq : q.Prime) :
    classGroupTorsionCount hF q = 1 ↔ ¬ q ∣ Divisor.classNumber hF := by
  have := Divisor.finite_ker_degreeClass hF
  let _ : Fintype ↥(Divisor.degreeClass hF).ker := Fintype.ofFinite _
  have hcard : Fintype.card ↥(Divisor.degreeClass hF).ker = Divisor.classNumber hF := by
    rw [Divisor.classNumber_def, Nat.card_eq_fintype_card]
  constructor
  · intro h1 hdvd
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨c, hc⟩ := exists_prime_addOrderOf_dvd_card q (hcard.symm ▸ hdvd)
    have hqc : q • c = 0 := hc ▸ addOrderOf_nsmul_eq_zero c
    have hc0 : c ≠ 0 := fun h0 ↦ hq.ne_one (by simpa [h0] using hc.symm)
    rw [classGroupTorsionCount_def, Nat.card_eq_one_iff_unique] at h1
    have _ := h1.1
    exact hc0 (congrArg Subtype.val (Subsingleton.elim
      (⟨c, hqc⟩ : {c : ↥(Divisor.degreeClass hF).ker | q • c = 0}) ⟨0, by simp⟩))
  · intro hndvd
    have h0 : ∀ x : ↥(Divisor.degreeClass hF).ker, q • x = 0 → x = 0 := fun x hx ↦ by
      rcases hq.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx) with h1 | hqeq
      · simpa [h1] using addOrderOf_nsmul_eq_zero x
      · exact absurd (hqeq ▸ (hcard ▸ addOrderOf_dvd_card)) hndvd
    rw [classGroupTorsionCount_def, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b ↦ Subtype.ext ((h0 a.1 a.2).trans (h0 b.1 b.2).symm)⟩, ⟨⟨0, by simp⟩⟩⟩

private lemma classGroupTorsionCount_mono_succ {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (q m : ℕ) :
    classGroupTorsionCount hF (q ^ m) ≤ classGroupTorsionCount hF (q ^ (m + 1)) := by
  have := Divisor.finite_ker_degreeClass hF
  refine Nat.card_mono (Set.toFinite _) fun c hc ↦ ?_
  change q ^ m • c = 0 at hc; change q ^ (m + 1) • c = 0
  rw [pow_succ, mul_nsmul, hc, smul_zero]

/-- For any finite constant field `k` and any `q : ℕ`, the `q ^ k`-torsion counts in `Cl⁰(F)`
eventually stabilize. -/
theorem exists_torsionStabilization {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (q : ℕ) :
    ∃ kExp : ℕ, 0 < kExp ∧
      classGroupTorsionCount hF (q ^ kExp) = classGroupTorsionCount hF (q ^ (kExp - 1)) := by
  by_contra hno; push Not at hno
  have hlt : ∀ m, classGroupTorsionCount hF (q ^ m) <
      classGroupTorsionCount hF (q ^ (m + 1)) := fun m ↦
    lt_of_le_of_ne (classGroupTorsionCount_mono_succ hF q m)
      (Ne.symm (hno (m + 1) (Nat.succ_pos m)))
  have hge : ∀ m, m + 1 ≤ classGroupTorsionCount hF (q ^ m) := fun m ↦ by
    induction m with | zero => simp | succ m ih => exact Nat.lt_of_le_of_lt ih (hlt m)
  have := Divisor.finite_ker_degreeClass hF
  have hle : classGroupTorsionCount hF (q ^ Nat.card ↥(Divisor.degreeClass hF).ker) ≤
      Nat.card ↥(Divisor.degreeClass hF).ker := by
    rw [classGroupTorsionCount_def]; exact Finite.card_subtype_le _
  have := hge (Nat.card ↥(Divisor.degreeClass hF).ker); omega

/-- There exists a least positive exponent `kExp` where `h_F[q ^ kExp] = h_F[q ^ (kExp - 1)]`. -/
theorem exists_least_torsionStabilization {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (q : ℕ) :
    ∃ kExp : ℕ, IsLeast {n : ℕ | 0 < n ∧
      classGroupTorsionCount hF (q ^ n) = classGroupTorsionCount hF (q ^ (n - 1))} kExp := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_torsionStabilization hF q
  exact ⟨Nat.find ⟨k₀, hk₀⟩, Nat.find_spec ⟨k₀, hk₀⟩, fun m hm ↦ Nat.find_min' ⟨k₀, hk₀⟩ hm⟩

private lemma nsmul_sub_one_eq_zero_of_torsionCount_eq {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {q kExp : ℕ} (hkpos : 0 < kExp)
    (hstab : classGroupTorsionCount hF (q ^ kExp) = classGroupTorsionCount hF (q ^ (kExp - 1)))
    {c : ↥(Divisor.degreeClass hF).ker} (hc : q ^ kExp • c = 0) :
    q ^ (kExp - 1) • c = 0 := by
  have := Divisor.finite_ker_degreeClass hF
  let S₁ : Set ↥(Divisor.degreeClass hF).ker := {x | q ^ (kExp - 1) • x = 0}
  let S₂ : Set ↥(Divisor.degreeClass hF).ker := {x | q ^ kExp • x = 0}
  have hsub : S₁ ⊆ S₂ := fun x hx ↦ by
    change q ^ kExp • x = 0; rw [← Nat.sub_add_cancel hkpos, pow_succ, mul_nsmul, hx, smul_zero]
  have heq : S₁ = S₂ := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_def, Set.ncard_def]; exact hstab.le) (Set.toFinite S₂)
  have hc₂ : c ∈ S₂ := hc; rw [← heq] at hc₂; exact hc₂

end ClassGroupTorsion

section FunctionFieldConstancy

/-- For distinct constants `a ≠ b`, the zero divisors of `x - a` and `x - b` have disjoint
supports. -/
theorem support_zeros_disjoint {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {x : F} {a b : k} (hab : a ≠ b) {u₁ u₂ : Fˣ}
    (hu₁ : (u₁ : F) = x - algebraMap k F a) (hu₂ : (u₂ : F) = x - algebraMap k F b) :
    Disjoint (Divisor.zeros hF u₁).support (Divisor.zeros hF u₂).support := by
  rw [Finset.disjoint_left]; intro Q hQ₁ hQ₂
  rw [Divisor.mem_support_zeros_iff] at hQ₁ hQ₂
  have hdiff : (u₁ : F) + -(u₂ : F) = algebraMap k F (b - a) := by rw [hu₁, hu₂, map_sub]; ring
  have hne0 : (u₁ : F) + -(u₂ : F) ≠ 0 := by
    rw [hdiff, ne_eq, map_eq_zero_iff (algebraMap k F) (RingHom.injective _), sub_eq_zero]
    exact hab.symm
  have hmin := Q.min_ord_le_ord_add hne0
  rw [Q.ord_neg, hdiff, Q.ord_algebraMap] at hmin; omega

/-- Counterexample showing that principal divisors `div(X - a₁)` and `div(X - a₂)` need not have
disjoint supports when `X` has a pole at `Pinf`: in `RatFunc (ZMod 3)`, both `div(T - 0)` and
`div(T - 1)` contain `Place.infty (ZMod 3)` in their supports. -/
theorem theorem_2_3_div_support_counterexample :
    let hF := IsFunctionField.ratFunc (ZMod 3)
    let Pinf := Place.infty (ZMod 3)
    let X : RatFunc (ZMod 3) := RatFunc.X
    let hX0 : X - algebraMap (ZMod 3) (RatFunc (ZMod 3)) 0 ≠ 0 := by
      rw [map_zero, sub_zero]; exact RatFunc.X_ne_zero
    let hX1 : X - algebraMap (ZMod 3) (RatFunc (ZMod 3)) 1 ≠ 0 := by
      intro h; have h1 : Pinf.ord (X - algebraMap (ZMod 3) (RatFunc (ZMod 3)) 1) = -1 := by
        simpa [Pinf, X] using Place.ord_infty_algebraMap_mul_X_zpow_mul_X_sub_one_zpow
          (k := ZMod 3) one_ne_zero 0 1
      rw [h, Pinf.ord_zero] at h1; exact absurd h1 (by decide)
    let u₁ := Units.mk0 (X - algebraMap (ZMod 3) (RatFunc (ZMod 3)) 0) hX0
    let u₂ := Units.mk0 (X - algebraMap (ZMod 3) (RatFunc (ZMod 3)) 1) hX1
    Pinf ∈ (Divisor.principal hF u₁).support ∧ Pinf ∈ (Divisor.principal hF u₂).support ∧
      ¬ Disjoint (Divisor.principal hF u₁).support (Divisor.principal hF u₂).support := by
  intro hF Pinf X hX0 hX1 u₁ u₂
  have hm₁ : Pinf ∈ (Divisor.principal hF u₁).support := by
    rw [Divisor.mem_support_principal_iff]; simp [u₁, Pinf, X]
  have hm₂ : Pinf ∈ (Divisor.principal hF u₂).support := by
    rw [Divisor.mem_support_principal_iff]
    have h1 : Pinf.ord (u₂ : RatFunc (ZMod 3)) = -1 := by
      simpa [u₂, Pinf, X] using Place.ord_infty_algebraMap_mul_X_zpow_mul_X_sub_one_zpow
        (k := ZMod 3) one_ne_zero 0 1
    omega
  exact ⟨hm₁, hm₂, fun hd ↦ Finset.disjoint_left.mp hd hm₁ hm₂⟩

private lemma exists_divisor_pow_smul_eq_principal {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {q kExp : ℕ} (hq : q.Prime) {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0) {a : Fin t → k}
    (ha : Function.Injective a) {n : Fin t → ℕ} {i₀ : Fin t} (hi₀ : ¬ q ∣ n i₀)
    {X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F))}
    (hX₀ : (X₀ : F) ∉ Set.range (algebraMap k F))
    (heq : Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i)) :
    ∃ D : Divisor k F, (q ^ kExp) • D = Divisor.principal hF (Units.mk0
      ((X₀ : F) - algebraMap k F (a i₀)) (fun h ↦ hX₀ ⟨a i₀, (sub_eq_zero.mp h).symm⟩)) := by
  classical
  have hne : ∀ i : Fin t, (X₀ : F) - algebraMap k F (a i) ≠ 0 := fun i h ↦
    hX₀ ⟨a i, (sub_eq_zero.mp h).symm⟩
  let u : Fin t → Fˣ := fun i ↦ Units.mk0 ((X₀ : F) - algebraMap k F (a i)) (hne i)
  have hord_eq : ∀ Q : Place k F,
      ((q ^ kExp : ℕ) : ℤ) * Q.ord (Y₀ : F) = ∑ i : Fin t, (n i : ℤ) * Q.ord (u i : F) := by
    intro Q
    have hval : (Y₀ : F) ^ (q ^ kExp) = algebraMap k F a₀ * ∏ i : Fin t, ((u i : F) ^ n i) := by
      have hc := congrArg Subtype.val heq
      change (Y₀ : F) ^ (q ^ kExp) = (holomorphyRing ({Pinf}ᶜ : Set (Place k F))).val
        (Polynomial.aeval X₀ _) at hc
      rw [← Polynomial.aeval_algHom_apply] at hc
      simpa [u, map_mul, Polynomial.aeval_C, map_prod, map_pow, Polynomial.aeval_sub,
        Polynomial.aeval_X] using hc
    have hord := congrArg Q.ord hval
    have hpow_ne : ∀ i : Fin t, (u i : F) ^ n i ≠ 0 := fun i ↦ pow_ne_zero (n i) (hne i)
    rw [Q.ord_pow,
      Q.ord_mul (by simpa using ha₀) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpow_ne i),
      Q.ord_algebraMap, zero_add, Q.ord_prod Finset.univ fun i _ ↦ hpow_ne i] at hord
    simpa [Q.ord_pow] using hord
  have hnn : ∀ (i : Fin t) (Q : Place k F), Q ≠ Pinf → 0 ≤ Q.ord (u i : F) := fun i Q hQP ↦
    ord_nonneg_of_mem_holomorphyRing (by simp [hQP])
      ⟨_, sub_mem X₀.2 (Subalgebra.algebraMap_mem _ (a i))⟩
  have hcop : IsCoprime ((q ^ kExp : ℕ) : ℤ) (n i₀ : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hq.coprime_iff_not_dvd.mpr hi₀).pow_left kExp)
  have hdvd_ne : ∀ Q : Place k F, Q ≠ Pinf → ((q ^ kExp : ℕ) : ℤ) ∣ Q.ord (u i₀ : F) := by
    intro Q hQP; by_cases h0 : Q.ord (u i₀ : F) = 0
    · simp [h0]
    · have hQmem : Q ∈ (Divisor.zeros hF (u i₀)).support :=
        (Divisor.mem_support_zeros_iff hF).mpr (lt_of_le_of_ne (hnn i₀ Q hQP) (Ne.symm h0))
      have hother : ∀ j : Fin t, j ≠ i₀ → Q.ord (u j : F) = 0 := fun j hji ↦ by
        have hnot := Finset.disjoint_right.mp
          (support_zeros_disjoint hF (ha.ne hji) (rfl : (u j : F) = _) rfl) hQmem
        rw [Divisor.mem_support_zeros_iff] at hnot; have := hnn j Q hQP; omega
      have hsum : ∑ i : Fin t, (n i : ℤ) * Q.ord (u i : F) = (n i₀ : ℤ) * Q.ord (u i₀ : F) :=
        Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [hother j hji]) (by simp)
      exact hcop.dvd_of_dvd_mul_left (hsum ▸ hord_eq Q ▸ dvd_mul_right _ _)
  have hdvd_all : ∀ Q : Place k F, ((q ^ kExp : ℕ) : ℤ) ∣ Q.ord (u i₀ : F) := fun Q ↦ by
    by_cases hQP : Q = Pinf
    · subst hQP; by_cases hmem : Q ∈ (Divisor.principal hF (u i₀)).support
      · have hdeg0 := Divisor.degree_principal hF (u i₀)
        rw [Divisor.degree_eq_sum_support, ← Finset.add_sum_erase _ _ hmem] at hdeg0
        change (Divisor.principal hF (u i₀)).coeff Q * (Q.degree : ℤ) + ∑ R ∈
          (Divisor.principal hF (u i₀)).support.erase Q,
          (Divisor.principal hF (u i₀)) R * (R.degree : ℤ) = 0 at hdeg0
        rw [Divisor.coeff_principal, hPinf, Nat.cast_one, mul_one] at hdeg0
        have hdvd_sum : ((q ^ kExp : ℕ) : ℤ) ∣ ∑ R ∈
            (Divisor.principal hF (u i₀)).support.erase Q,
            (Divisor.principal hF (u i₀)) R * (R.degree : ℤ) := Finset.dvd_sum fun R hR ↦ by
          change ((q ^ kExp : ℕ) : ℤ) ∣ (Divisor.principal hF (u i₀)).coeff R * (R.degree : ℤ)
          rw [Divisor.coeff_principal]
          exact dvd_mul_of_dvd_left (hdvd_ne R (Finset.mem_erase.mp hR).1) _
        have hneg : -Q.ord (u i₀ : F) = ∑ R ∈ (Divisor.principal hF (u i₀)).support.erase Q,
            (Divisor.principal hF (u i₀)) R * (R.degree : ℤ) := by omega
        exact Int.dvd_neg.mp (hneg ▸ hdvd_sum)
      · rw [Divisor.mem_support_principal_iff, not_ne_iff] at hmem; simp [hmem]
    · exact hdvd_ne Q hQP
  refine ⟨(Divisor.principal hF (u i₀)).mapRange
    (· / ((q ^ kExp : ℕ) : ℤ)) (Int.zero_ediv _), ?_⟩
  ext Q; change ((q ^ kExp : ℕ) : ℤ) *
    ((Divisor.principal hF (u i₀)).coeff Q / ((q ^ kExp : ℕ) : ℤ)) =
      (Divisor.principal hF (u i₀)).coeff Q
  rw [Divisor.coeff_principal]; exact Int.mul_ediv_cancel' (hdvd_all Q)

private lemma exists_const_mul_pow_of_stabilization {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1) {q kExp : ℕ} (hq : q.Prime) (hkpos : 0 < kExp)
    (hstab : classGroupTorsionCount hF (q ^ kExp) = classGroupTorsionCount hF (q ^ (kExp - 1)))
    {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0) {a : Fin t → k} (ha : Function.Injective a)
    {n : Fin t → ℕ} (i₀ : Fin t) (hi₀ : ¬ q ∣ n i₀)
    {X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F))}
    (hX₀ : (X₀ : F) ∉ Set.range (algebraMap k F))
    (heq : Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i)) :
    ∃ (v : kˣ) (f : holomorphyRing ({Pinf}ᶜ : Set (Place k F))),
      (X₀ : F) - algebraMap k F (a i₀) = algebraMap k F (v : k) * (f : F) ^ q := by
  have hne : (X₀ : F) - algebraMap k F (a i₀) ≠ 0 := fun h ↦ hX₀ ⟨a i₀, (sub_eq_zero.mp h).symm⟩
  let u : Fˣ := Units.mk0 ((X₀ : F) - algebraMap k F (a i₀)) hne
  obtain ⟨D, hD⟩ := exists_divisor_pow_smul_eq_principal hF hPinf hq ha₀ ha hi₀ hX₀ heq
  have hdegD : Divisor.degree D = 0 := by
    have h1 : ((q ^ kExp : ℕ) : ℤ) * Divisor.degree D = 0 := by
      rw [← Divisor.degree_zsmul, natCast_zsmul, hD, Divisor.degree_principal]
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast (pow_pos hq.pos kExp).ne')
  let c : ↥(Divisor.degreeClass hF).ker := ⟨(Place.orderSystem hF).divisorClass D, by
    change Divisor.degreeClass hF ((Place.orderSystem hF).divisorClass D) = 0
    rw [Divisor.degreeClass_divisorClass, hdegD]⟩
  have hqc : q ^ kExp • c = 0 := Subtype.ext <| by
    change (q ^ kExp) • (Place.orderSystem hF).divisorClass D = 0
    rw [← map_nsmul, hD, Divisor.divisorClass_eq_zero_iff]; exact ⟨u, rfl⟩
  obtain ⟨fU, hfU⟩ : ∃ fU : Fˣ, Divisor.principal hF fU = q ^ (kExp - 1) • D := by
    rw [← Divisor.divisorClass_eq_zero_iff]
    simpa [c, map_nsmul] using congrArg Subtype.val
      (nsmul_sub_one_eq_zero_of_torsionCount_eq hF hkpos hstab hqc)
  have hfU_mem : (fU : F) ∈ holomorphyRing ({Pinf}ᶜ : Set (Place k F)) := by
    rw [mem_holomorphyRing_iff_forall_ord_nonneg]; intro Q hQP
    have hQ := ord_nonneg_of_mem_holomorphyRing hQP
      ⟨(u : F), sub_mem X₀.2 (Subalgebra.algebraMap_mem _ (a i₀))⟩
    have hDq : ((q ^ kExp : ℕ) : ℤ) * D.coeff Q = Q.ord (u : F) := by
      simpa [u, Divisor.coeff_principal, WeilDivisor.coeff_nsmul] using
        congrArg (fun E : Divisor k F ↦ E.coeff Q) hD
    have hD_nn : 0 ≤ D.coeff Q := by
      have : (0 : ℤ) < ((q ^ kExp : ℕ) : ℤ) := by exact_mod_cast pow_pos hq.pos kExp
      nlinarith
    have hord_f : Q.ord (fU : F) = ((q ^ (kExp - 1) : ℕ) : ℤ) * D.coeff Q := by
      simpa [Divisor.coeff_principal, WeilDivisor.coeff_nsmul] using
        congrArg (fun E : Divisor k F ↦ E.coeff Q) hfU
    exact hord_f ▸ mul_nonneg (Int.natCast_nonneg _) hD_nn
  have hpow_prin : Divisor.principal hF u = Divisor.principal hF (fU ^ q) := by
    rw [← hD, ← zpow_natCast, Divisor.principal_zpow, hfU, natCast_zsmul, ← mul_nsmul]
    congr 1; conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ]
  obtain ⟨v, hv⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq hF hex hpow_prin
  exact ⟨v, ⟨(fU : F), hfU_mem⟩, by simpa [u] using hv⟩

private lemma exists_root_X_pow_sub_C_of_splits {K : Type*} [Field K] {q : ℕ} (hq : 0 < q)
    {c : K} (hsp : (Polynomial.X ^ q - Polynomial.C c).Splits) : ∃ r : K, r ^ q = c := by
  have hdeg : (Polynomial.X ^ q - Polynomial.C c).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hq c]; exact_mod_cast hq.ne'
  obtain ⟨r, hr⟩ := hsp.exists_eval_eq_zero hdeg
  exact ⟨r, sub_eq_zero.mp (by simpa using hr)⟩

/-- Constancy of integral solutions to `Y ^ (q ^ kExp) = f(X)` over a global function field
when the `q ^ kExp`-torsion of `Cl⁰(F)` has stabilized. -/
theorem theorem_2_3 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    {kExp : ℕ} (hkpos : 0 < kExp)
    (hstab : classGroupTorsionCount hF (q ^ kExp) = classGroupTorsionCount hF (q ^ (kExp - 1)))
    {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0) {a : Fin t → k} (ha : Function.Injective a)
    {n : Fin t → ℕ} (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ n i₀ ∧ ¬ q ∣ n j₀)
    {X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F))}
    (heq : Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i)) :
    (X₀ : F) ∈ Set.range (algebraMap k F) ∧ (Y₀ : F) ∈ Set.range (algebraMap k F) := by
  have hX₀ : (X₀ : F) ∈ Set.range (algebraMap k F) := by
    by_contra hX_not
    obtain ⟨i₀, j₀, hij, hi₀, hj₀⟩ := hndiv
    obtain ⟨v₁, f₁, hf₁⟩ := exists_const_mul_pow_of_stabilization hF hex hPinf hq hkpos hstab ha₀
      ha i₀ hi₀ hX_not heq
    obtain ⟨v₂, f₂, hf₂⟩ := exists_const_mul_pow_of_stabilization hF hex hPinf hq hkpos hstab ha₀
      ha j₀ hj₀ hX_not heq
    let P : Polynomial k :=
      (Polynomial.X ^ q - Polynomial.C (v₁ : k)) * (Polynomial.X ^ q - Polynomial.C (v₂ : k))
    obtain ⟨F', k', _, _, hP_splits, _, hcomp⟩ :=
      exists_finiteDimensional_normal_splits_constantCompositum_eq_top (k := k) F P
    have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top (k := k) hcomp
    have hP_map : P.map (algebraMap k k') =
        (Polynomial.X ^ q - Polynomial.C (algebraMap k k' (v₁ : k))) *
        (Polynomial.X ^ q - Polynomial.C (algebraMap k k' (v₂ : k))) := by simp [P]
    have hP_ne0 : P.map (algebraMap k k') ≠ 0 := hP_map ▸ mul_ne_zero
      (Polynomial.monic_X_pow_sub_C _ hq.ne_zero).ne_zero
      (Polynomial.monic_X_pow_sub_C _ hq.ne_zero).ne_zero
    have hsp₁ : (Polynomial.X ^ q - Polynomial.C (algebraMap k k' (v₁ : k))).Splits :=
      hP_splits.of_dvd hP_ne0 ⟨_, hP_map⟩
    have hsp₂ : (Polynomial.X ^ q - Polynomial.C (algebraMap k k' (v₂ : k))).Splits :=
      hP_splits.of_dvd hP_ne0 ⟨_, hP_map.trans (mul_comm _ _)⟩
    obtain ⟨r₁, hr₁⟩ := exists_root_X_pow_sub_C_of_splits hq.pos hsp₁
    obtain ⟨r₂, hr₂⟩ := exists_root_X_pow_sub_C_of_splits hq.pos hsp₂
    obtain ⟨Pinf', hPinf'_res, hPinf'_uniq⟩ :=
      Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF hcomp hPinf
    let φ := holomorphyRingMap (S := ({Pinf}ᶜ : Set (Place k F)))
      (S' := ({Pinf'}ᶜ : Set (Place k' F'))) fun w hw hweq ↦ hw (hPinf'_uniq w hweq)
    let g₁ : holomorphyRing ({Pinf'}ᶜ : Set (Place k' F')) := algebraMap k' _ r₁ * φ f₁
    let g₂ : holomorphyRing ({Pinf'}ᶜ : Set (Place k' F')) := algebraMap k' _ r₂ * φ f₂
    let c : holomorphyRing ({Pinf'}ᶜ : Set (Place k' F')) :=
      algebraMap k' _ (algebraMap k k' (a j₀ - a i₀))
    have hc_val : (c : F') = algebraMap k F' (a j₀ - a i₀) := by dsimp [c]
    have hg_pow : ∀ (r : k') (f : holomorphyRing ({Pinf}ᶜ : Set (Place k F)))
        (v : kˣ) (ak : k), r ^ q = algebraMap k k' v →
        (X₀ : F) - algebraMap k F ak = algebraMap k F v * (f : F) ^ q →
        ((algebraMap k' ↥(holomorphyRing ({Pinf'}ᶜ : Set (Place k' F'))) r * φ f :
          holomorphyRing ({Pinf'}ᶜ : Set (Place k' F'))) : F') ^ q =
          algebraMap F F' (X₀ : F) - algebraMap k F' ak := fun r f v ak hr hfv ↦ by
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, coe_holomorphyRingMap_apply, mul_pow,
        ← map_pow, ← map_pow, hr, ← IsScalarTower.algebraMap_apply k k' F',
        IsScalarTower.algebraMap_apply k F F', ← map_mul, ← hfv, map_sub,
        IsScalarTower.algebraMap_apply k F F']
    have h1 := hg_pow r₁ f₁ v₁ (a i₀) hr₁ hf₁
    have h2 := hg_pow r₂ f₂ v₂ (a j₀) hr₂ hf₂
    have hg_eq : g₁ ^ q - g₂ ^ q = c := Subtype.ext <| by
      change (g₁ : F') ^ q - (g₂ : F') ^ q = (c : F'); rw [h1, h2, hc_val, map_sub]; ring
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have hcF : algebraMap k F' (a j₀ - a i₀) = 0 := hc_val ▸ congrArg Subtype.val hc0
      rw [map_eq_zero_iff _ (RingHom.injective _), sub_eq_zero] at hcF
      exact hij (ha hcF.symm)
    have : CharP F' ℓ := charP_of_injective_ringHom (RingHom.injective (algebraMap k F')) ℓ
    have : CharP ↥(holomorphyRing ({Pinf'}ᶜ : Set (Place k' F'))) ℓ :=
      ⟨fun n ↦ by simpa [← Subtype.coe_inj] using CharP.cast_eq_zero_iff F' ℓ n⟩
    have hc_ord : poleOrderSubring Pinf' c = 0 := by
      dsimp [c]
      rw [poleOrderSubring_apply, Subalgebra.coe_algebraMap, Pinf'.ord_algebraMap, neg_zero]
    have hval0 := lemma_2_1_eq_zero_of_const hq hqℓ (isPoleOrderVal_poleOrderSubring hF' Pinf')
      hc_ne hg_eq hc_ord
    obtain ⟨c₁, hc₁⟩ := lemma_2_2_part1 hF hex hcomp {Pinf}
      (mem_holomorphyRing_iff.mpr fun w hw ↦
        (mem_holomorphyRing_iff.mp g₁.2) w fun h ↦ hw (h ▸ hPinf'_res))
      fun w hw ↦ by
        rw [hPinf'_uniq w hw]
        exact le_of_eq (by rw [poleOrder_apply, ← poleOrderSubring_apply]; exact hval0.1)
    have hX₀_F' : algebraMap F F' (X₀ : F) ∈ Set.range (algebraMap k' F') :=
      ⟨c₁ ^ q + algebraMap k k' (a i₀), by
        rw [map_add, map_pow, hc₁, h1, ← IsScalarTower.algebraMap_apply k k' F']; ring⟩
    exact hX_not ((hF.algebraMap_mem_range_algebraMap_iff hF' hex).mp hX₀_F')
  obtain ⟨x₀, hx₀⟩ := hX₀
  have hYq : (Y₀ : F) ^ (q ^ kExp) = algebraMap k F (a₀ * ∏ i : Fin t, (x₀ - a i) ^ n i) := by
    have hc := congrArg Subtype.val heq
    change (Y₀ : F) ^ (q ^ kExp) =
      (holomorphyRing ({Pinf}ᶜ : Set (Place k F))).val (Polynomial.aeval X₀ _) at hc
    rw [← Polynomial.aeval_algHom_apply] at hc
    simpa [← hx₀, map_mul, Polynomial.aeval_C, map_prod, map_pow, Polynomial.aeval_sub,
      Polynomial.aeval_X] using hc
  exact ⟨⟨x₀, hx₀⟩, IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (pow_pos hq.pos kExp) (hYq ▸ isIntegral_algebraMap)⟩

/-- Minimal-exponent form of constancy for solutions to `Y ^ (q ^ kExp) = f(X)` over a global
function field, taking the least `kExp > 0` where `h_F[q ^ kExp] = h_F[q ^ (kExp - 1)]`. -/
theorem theorem_2_3_of_minimal {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    {kExp : ℕ} (hmin : IsLeast {m : ℕ | 0 < m ∧
      classGroupTorsionCount hF (q ^ m) = classGroupTorsionCount hF (q ^ (m - 1))} kExp)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0) {a : Fin t → k} (ha : Function.Injective a)
    {n : Fin t → ℕ} (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ n i₀ ∧ ¬ q ∣ n j₀)
    {X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F))}
    (heq : Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i)) :
    (X₀ : F) ∈ Set.range (algebraMap k F) ∧ (Y₀ : F) ∈ Set.range (algebraMap k F) :=
  theorem_2_3 hF hex hq hqℓ hmin.1.1 hmin.1.2 hPinf ha₀ ha hndiv heq

end FunctionFieldConstancy

section Remarks

/-- When `q` does not divide the class number `h_F`, the stabilization exponent is `1`, so any
solution `(X₀, Y₀)` in `𝒪_F` to `Y₀ ^ q = f(X₀)` is constant. -/
theorem remark_2_5_part1 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    (hqh : ¬ q ∣ Divisor.classNumber hF) {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0) {a : Fin t → k} (ha : Function.Injective a)
    {n : Fin t → ℕ} (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ n i₀ ∧ ¬ q ∣ n j₀)
    {X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F))}
    (heq : Y₀ ^ q = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i)) :
    (X₀ : F) ∈ Set.range (algebraMap k F) ∧ (Y₀ : F) ∈ Set.range (algebraMap k F) := by
  have hstab : classGroupTorsionCount hF (q ^ 1) = classGroupTorsionCount hF (q ^ (1 - 1)) := by
    simp [(classGroupTorsionCount_eq_one_iff_not_dvd hF hq).mpr hqh]
  exact theorem_2_3 hF hex hq hqℓ Nat.one_pos hstab hPinf ha₀ ha hndiv
    (by simpa only [pow_one] using heq)

private lemma aeval_holomorphyRingMap {k k' F F' : Type*} [Field k] [Field k'] [Field F]
    [Field F'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
    {S : Set (Place k F)} {S' : Set (Place k' F')}
    (hS : ∀ P' ∈ S', P'.restrict k F ∈ S) (x : holomorphyRing S) (f : Polynomial k) :
    holomorphyRingMap hS (Polynomial.aeval x f) =
      Polynomial.aeval (holomorphyRingMap hS x) (f.map (algebraMap k k')) := by
  apply Subtype.ext; rw [coe_holomorphyRingMap_apply]
  have hlhs : ((Polynomial.aeval x f : holomorphyRing S) : F) = Polynomial.aeval (x : F) f :=
    (Polynomial.aeval_algHom_apply (holomorphyRing S).val x f).symm
  have hrhs : ((Polynomial.aeval (holomorphyRingMap hS x) (f.map (algebraMap k k')) :
      holomorphyRing S') : F') = Polynomial.aeval ((holomorphyRingMap hS x :
        holomorphyRing S') : F') (f.map (algebraMap k k')) :=
    (Polynomial.aeval_algHom_apply (holomorphyRing S').val _ _).symm
  rw [hlhs, hrhs, coe_holomorphyRingMap_apply, Polynomial.aeval_map_algebraMap]
  exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k F F') (x : F) f).symm

/-- If `f ∈ k[X]` splits over a finite constant extension `k' / k` with two distinct roots of
multiplicity not divisible by `q`, and `kExp` stabilizes the `q`-torsion of `Cl⁰(F · k')`,
then every solution `(X₀, Y₀) ∈ 𝒪_F²` to `Y₀ ^ (q ^ kExp) = f(X₀)` is constant. -/
theorem remark_2_5_part2_of_splits {k k' F F' : Type*} [Field k] [Finite k] [Field k'] [Field F]
    [Field F'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [Finite k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1) {f : Polynomial k} (hf0 : f ≠ 0)
    (hcomp : constantCompositum F k' F' = ⊤) (hsplits : (f.map (algebraMap k k')).Splits)
    (hroots : ∃ α β : k', α ≠ β ∧ (f.map (algebraMap k k')).IsRoot α ∧
      (f.map (algebraMap k k')).IsRoot β ∧ ¬ q ∣ (f.map (algebraMap k k')).rootMultiplicity α ∧
      ¬ q ∣ (f.map (algebraMap k k')).rootMultiplicity β)
    {kExp : ℕ} (hkpos : 0 < kExp)
    (hstab : classGroupTorsionCount (hF.of_constantCompositum_eq_top (k := k) hcomp) (q ^ kExp) =
      classGroupTorsionCount (hF.of_constantCompositum_eq_top (k := k) hcomp) (q ^ (kExp - 1)))
    {X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F))}
    (heq : Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀ f) :
    (X₀ : F) ∈ Set.range (algebraMap k F) ∧ (Y₀ : F) ∈ Set.range (algebraMap k F) := by
  classical
  have hF' := hF.of_constantCompositum_eq_top (k := k) hcomp
  have hex' := IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := k) (F := F) hex hcomp
  have : CharP k' ℓ := charP_of_injective_ringHom (RingHom.injective (algebraMap k k')) ℓ
  have : Algebra.IsAlgebraic F F' := isAlgebraic_of_constantCompositum_eq_top (k := k) hcomp
  obtain ⟨Pinf', hPinf'_res, hPinf'_uniq⟩ :=
    Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF hcomp hPinf
  have hPinf'_deg : Pinf'.degree = 1 := by
    have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top
      (k := k) (k' := k') (F := F) (F' := F') hF hex hcomp Pinf
    have hset : {P' : Place k' F' | P'.restrict k F = Pinf} = {Pinf'} :=
      Set.ext fun P' ↦ ⟨fun h ↦ hPinf'_uniq P' h, fun h ↦ h ▸ hPinf'_res⟩
    rw [hset, hPinf] at hsum; simpa [finsum_mem_singleton] using hsum
  let φ := holomorphyRingMap (S := ({Pinf}ᶜ : Set (Place k F)))
    (S' := ({Pinf'}ᶜ : Set (Place k' F'))) fun w hw hweq ↦ hw (hPinf'_uniq w hweq)
  let g := f.map (algebraMap k k'); have hg0 : g ≠ 0 := Polynomial.map_ne_zero hf0
  let s := g.roots.toFinset; let e := s.equivFin
  let a : Fin s.card → k' := fun i ↦ (e.symm i : k')
  let n : Fin s.card → ℕ := fun i ↦ g.rootMultiplicity (a i)
  have hg_fac : g = Polynomial.C g.leadingCoeff *
      ∏ i : Fin s.card, (Polynomial.X - Polynomial.C (a i)) ^ n i := by
    have hsp := hsplits.eq_prod_roots; rw [Polynomial.prod_multiset_root_eq_finset_root] at hsp
    have hprod : ∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ g.rootMultiplicity r =
        ∏ i : Fin s.card, (Polynomial.X - Polynomial.C (a i)) ^ n i := by
      rw [← Finset.prod_coe_sort s]; exact Fintype.prod_equiv e _ _ fun x ↦ by simp [a, n]
    exact hprod ▸ hsp
  obtain ⟨α, β, hαβ, hαr, hβr, hαm, hβm⟩ := hroots
  let i₀ := e ⟨α, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg0).mpr hαr)⟩
  let j₀ := e ⟨β, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg0).mpr hβr)⟩
  have hndiv : ∃ i₀ j₀ : Fin s.card, i₀ ≠ j₀ ∧ ¬ q ∣ n i₀ ∧ ¬ q ∣ n j₀ :=
    ⟨i₀, j₀, fun h ↦ hαβ (congrArg Subtype.val (e.injective h)),
      by simpa [n, a, i₀] using hαm, by simpa [n, a, j₀] using hβm⟩
  have hmap_eq : (φ Y₀) ^ (q ^ kExp) = Polynomial.aeval (φ X₀) (Polynomial.C g.leadingCoeff *
      ∏ i : Fin s.card, (Polynomial.X - Polynomial.C (a i)) ^ n i) := by
    have h1 := congrArg φ heq; rw [map_pow, aeval_holomorphyRingMap] at h1
    change (φ Y₀) ^ (q ^ kExp) = Polynomial.aeval (φ X₀) g at h1; rwa [← hg_fac]
  have hconst' := theorem_2_3 hF' hex' hq hqℓ hkpos hstab hPinf'_deg
    (Polynomial.leadingCoeff_ne_zero.mpr hg0) (Subtype.val_injective.comp e.symm.injective)
    hndiv hmap_eq
  rw [coe_holomorphyRingMap_apply, coe_holomorphyRingMap_apply] at hconst'
  exact ⟨(hF.algebraMap_mem_range_algebraMap_iff hF' hex).mp hconst'.1,
    (hF.algebraMap_mem_range_algebraMap_iff hF' hex).mp hconst'.2⟩

/-- Splitting-field form of base change for general `f ∈ k[X]`: if `f` has two distinct roots in
`AlgebraicClosure k` of multiplicity not divisible by `q`, there exists a finite normal constant
extension `(F', k')` splitting `f` and a stabilization exponent `kExp > 0` for `F'` such that
all `𝒪_F`-solutions to `Y ^ (q ^ kExp) = f(X)` are constant. -/
theorem remark_2_5_part2 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1) {f : Polynomial k} (hf0 : f ≠ 0)
    (hroots : ∃ α β : AlgebraicClosure k, α ≠ β ∧
      (f.map (algebraMap k (AlgebraicClosure k))).IsRoot α ∧
      (f.map (algebraMap k (AlgebraicClosure k))).IsRoot β ∧
      ¬ q ∣ (f.map (algebraMap k (AlgebraicClosure k))).rootMultiplicity α ∧
      ¬ q ∣ (f.map (algebraMap k (AlgebraicClosure k))).rootMultiplicity β) :
    ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField k F')
      (kExp : ℕ), FiniteDimensional k k' ∧ Normal k k' ∧ (f.map (algebraMap k k')).Splits ∧
        constantCompositum F k' F' = ⊤ ∧ 0 < kExp ∧
        (∀ X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F)),
          Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀ f →
            (X₀ : F) ∈ Set.range (algebraMap k F) ∧ (Y₀ : F) ∈ Set.range (algebraMap k F)) := by
  classical
  obtain ⟨F', k', hfin, hnorm, hsplits, _, hcomp⟩ :=
    exists_finiteDimensional_normal_splits_constantCompositum_eq_top (k := k) F f
  let _ : FiniteDimensional k k' := hfin
  let _ : Finite k' := Module.finite_of_finite (R := k) (M := k')
  obtain ⟨kExp, hkpos, hstab⟩ :=
    exists_torsionStabilization (hF.of_constantCompositum_eq_top (k := k) hcomp) q
  let ψ : k' →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have hψ_inj : Function.Injective ψ := RingHom.injective ψ.toRingHom
  have hψ_map : (f.map (algebraMap k k')).map ψ.toRingHom =
      f.map (algebraMap k (AlgebraicClosure k)) := by
    rw [Polynomial.map_map]; exact congrArg (f.map ·) (AlgHom.comp_algebraMap ψ)
  have hroots_eq : (f.map (algebraMap k (AlgebraicClosure k))).roots =
      (f.map (algebraMap k k')).roots.map ψ.toRingHom := by
    rw [← hψ_map, hsplits.roots_map_of_injective hψ_inj]
  obtain ⟨α, β, hαβ, hαr, hβr, hαm, hβm⟩ := hroots
  have hf_bar0 : f.map (algebraMap k (AlgebraicClosure k)) ≠ 0 := Polynomial.map_ne_zero hf0
  obtain ⟨α', hα', rfl⟩ :=
    Multiset.mem_map.mp (hroots_eq ▸ (Polynomial.mem_roots hf_bar0).mpr hαr)
  obtain ⟨β', hβ', rfl⟩ :=
    Multiset.mem_map.mp (hroots_eq ▸ (Polynomial.mem_roots hf_bar0).mpr hβr)
  have hα'_mult := (hψ_map ▸ Polynomial.eq_rootMultiplicity_map hψ_inj α' :
    (f.map (algebraMap k k')).rootMultiplicity α' = _)
  have hβ'_mult := (hψ_map ▸ Polynomial.eq_rootMultiplicity_map hψ_inj β' :
    (f.map (algebraMap k k')).rootMultiplicity β' = _)
  refine ⟨F', k', kExp, hfin, hnorm, hsplits, hcomp, hkpos, fun X₀ Y₀ heq ↦ ?_⟩
  exact remark_2_5_part2_of_splits hF hex hq hqℓ hPinf hf0 hcomp hsplits
    ⟨α', β', fun h ↦ hαβ (congrArg ψ h), Polynomial.isRoot_of_mem_roots hα',
      Polynomial.isRoot_of_mem_roots hβ', hα'_mult ▸ hαm, hβ'_mult ▸ hβm⟩ hkpos hstab heq

private lemma X_mem_holomorphyRing_compl_infty (k : Type*) [Field k] :
    (RatFunc.X : RatFunc k) ∈ holomorphyRing ({Place.infty k}ᶜ : Set (Place k (RatFunc k))) := by
  rw [mem_holomorphyRing_iff]
  intro Q hQ; by_contra hnot; exact hQ (Place.X_notMem_integers_iff_eq_infty.mp hnot)

private lemma not_mem_range_of_ord_infty_ne_zero {k : Type*} [Field k] {z : RatFunc k}
    (hz : (Place.infty k).ord z ≠ 0) : z ∉ Set.range (algebraMap k (RatFunc k)) := by
  rintro ⟨c, rfl⟩; exact hz ((Place.infty k).ord_algebraMap c)

private lemma ratFunc3_pow_char_sols (r : ℕ) :
    let Pinf := Place.infty (ZMod 3)
    let T : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 3) (RatFunc (ZMod 3)))) :=
      ⟨RatFunc.X, X_mem_holomorphyRing_compl_infty (ZMod 3)⟩
    let Y₀ := T * (T - 1)
    Y₀ ^ (3 ^ r) = T ^ (3 ^ r) * (T ^ (3 ^ r) - 1) ∧
      ((T ^ (3 ^ r) : ↥(holomorphyRing _)) : RatFunc (ZMod 3)) ∉
        Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3))) ∧
      (Y₀ : RatFunc (ZMod 3)) ∉ Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3))) ∧
      ((Y₀ ^ 2 : ↥(holomorphyRing _)) : RatFunc (ZMod 3)) ∉
        Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3))) := by
  intro Pinf T Y₀
  have : CharP ↥(holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 3) (RatFunc (ZMod 3))))) 3 :=
    ⟨fun n ↦ by simpa [← Subtype.coe_inj] using CharP.cast_eq_zero_iff (RatFunc (ZMod 3)) 3 n⟩
  have hY₀_ord : Pinf.ord (Y₀ : RatFunc (ZMod 3)) = -2 := by
    simpa [Y₀, T, Pinf] using Place.ord_infty_algebraMap_mul_X_zpow_mul_X_sub_one_zpow
      (k := ZMod 3) one_ne_zero 1 1
  have hT_ord : Pinf.ord (RatFunc.X : RatFunc (ZMod 3)) = -1 := by simp [Pinf]
  refine ⟨?_, not_mem_range_of_ord_infty_ne_zero ?_, not_mem_range_of_ord_infty_ne_zero ?_,
    not_mem_range_of_ord_infty_ne_zero ?_⟩
  · dsimp [Y₀]; rw [mul_pow, sub_pow_char_pow T 1 r, one_pow]
  · rw [Subalgebra.coe_pow, Pinf.ord_pow]; change ((3 ^ r : ℕ) : ℤ) * Pinf.ord RatFunc.X ≠ 0
    rw [hT_ord]; exact mul_ne_zero (by positivity) (by decide)
  · rw [hY₀_ord]; decide
  · rw [Subalgebra.coe_pow, Pinf.ord_pow, hY₀_ord]; decide

/-- Counterexample refuting the unqualified claim that `Y ^ n = f(X)` has only constant solutions
for all but finitely many `n : ℕ`: over `ZMod 3`, `RatFunc (ZMod 3)`, and
`Pinf = Place.infty (ZMod 3)`, `f(X) = X^2 (X - 1)^2` satisfies the constancy hypotheses for every
prime `q ∉ {2, 3}`, yet every `n = 2 * 3 ^ r` and `n = 3 ^ r` admits non-constant solutions in
`𝒪_F`. -/
theorem remark_2_5_part3_counterexample :
    let hF := IsFunctionField.ratFunc (ZMod 3)
    let Pinf := Place.infty (ZMod 3)
    let a : Fin 2 → ZMod 3 := ![0, 1]
    let nExp : Fin 2 → ℕ := ![2, 2]
    let f : Polynomial (ZMod 3) :=
      Polynomial.C 1 * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (a i)) ^ nExp i
    Function.Injective a ∧ (1 : ZMod 3) ≠ 0 ∧ Pinf.degree = 1 ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q ∣ Divisor.classNumber hF ∧
        ∃ i₀ j₀ : Fin 2, i₀ ≠ j₀ ∧ ¬ q ∣ nExp i₀ ∧ ¬ q ∣ nExp j₀) ∧
      (∀ r : ℕ, ∃ X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 3) (RatFunc (ZMod 3)))),
        Y₀ ^ (2 * 3 ^ r) = Polynomial.aeval X₀ f ∧
        (X₀ : RatFunc (ZMod 3)) ∉ Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3))) ∧
        (Y₀ : RatFunc (ZMod 3)) ∉ Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3)))) ∧
      (∀ r : ℕ, ∃ X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 3) (RatFunc (ZMod 3)))),
        Y₀ ^ (3 ^ r) = Polynomial.aeval X₀ f ∧
        (X₀ : RatFunc (ZMod 3)) ∉ Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3))) ∧
        (Y₀ : RatFunc (ZMod 3)) ∉ Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3)))) := by
  intro hF Pinf a nExp f
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hprime_cond : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q ∣ Divisor.classNumber hF ∧
      ∃ i₀ j₀ : Fin 2, i₀ ≠ j₀ ∧ ¬ q ∣ nExp i₀ ∧ ¬ q ∣ nExp j₀ := fun q hq hq2 _ ↦ by
    refine ⟨?_, 0, 1, by decide, ?_, ?_⟩
    · rw [Divisor.classNumber_ratFunc]; exact hq.not_dvd_one
    all_goals exact fun hd ↦ hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  let T : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 3) (RatFunc (ZMod 3)))) :=
    ⟨RatFunc.X, X_mem_holomorphyRing_compl_infty (ZMod 3)⟩
  let Y₀ := T * (T - 1)
  have haeval : ∀ X₀ : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 3) (RatFunc (ZMod 3)))),
      Polynomial.aeval X₀ f = X₀ ^ 2 * (X₀ - 1) ^ 2 := fun X₀ ↦ by
    simp [f, Fin.prod_univ_two, a, nExp]
  refine ⟨ha_inj, one_ne_zero, Place.degree_infty (ZMod 3), hprime_cond, fun r ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨hpow, hT_nc, hY₀_nc, _⟩ := ratFunc3_pow_char_sols r
    exact ⟨T ^ (3 ^ r), Y₀, by rw [haeval, mul_comm 2 (3 ^ r), pow_mul, hpow, mul_pow],
      hT_nc, hY₀_nc⟩
  · obtain ⟨hpow, hT_nc, _, hY₀2_nc⟩ := ratFunc3_pow_char_sols r
    exact ⟨T ^ (3 ^ r), Y₀ ^ 2,
      by rw [haeval, ← pow_mul, mul_comm 2 (3 ^ r), pow_mul, hpow, mul_pow], hT_nc, hY₀2_nc⟩

/-- For `ZMod 3`, `RatFunc (ZMod 3)`, `f(X) = X(X - 1)` satisfies the constancy hypotheses
for every prime `q ≠ 3` (including `q = 2`), yet for every `r : ℕ`, `n = 3 ^ r` admits a
non-constant solution in `𝒪_F`. -/
theorem remark_2_5_part3_counterexample_pow_char :
    let Pinf := Place.infty (ZMod 3)
    let a : Fin 2 → ZMod 3 := ![0, 1]
    let nExp : Fin 2 → ℕ := ![1, 1]
    let f : Polynomial (ZMod 3) :=
      Polynomial.C 1 * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (a i)) ^ nExp i
    Function.Injective a ∧ (1 : ZMod 3) ≠ 0 ∧ Pinf.degree = 1 ∧
      (∀ q : ℕ, q.Prime → q ≠ 3 →
        ∃ i₀ j₀ : Fin 2, i₀ ≠ j₀ ∧ ¬ q ∣ nExp i₀ ∧ ¬ q ∣ nExp j₀) ∧
      (∀ r : ℕ, ∃ X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 3) (RatFunc (ZMod 3)))),
        Y₀ ^ (3 ^ r) = Polynomial.aeval X₀ f ∧
        (X₀ : RatFunc (ZMod 3)) ∉ Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3))) ∧
        (Y₀ : RatFunc (ZMod 3)) ∉ Set.range (algebraMap (ZMod 3) (RatFunc (ZMod 3)))) := by
  intro Pinf a nExp f
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  let T : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 3) (RatFunc (ZMod 3)))) :=
    ⟨RatFunc.X, X_mem_holomorphyRing_compl_infty (ZMod 3)⟩
  refine ⟨ha_inj, one_ne_zero, Place.degree_infty (ZMod 3),
    fun q hq _ ↦ ⟨0, 1, by decide, hq.not_dvd_one, hq.not_dvd_one⟩, fun r ↦ ?_⟩
  obtain ⟨hpow, hT_nc, hY₀_nc, _⟩ := ratFunc3_pow_char_sols r
  exact ⟨T ^ (3 ^ r), T * (T - 1),
    by dsimp only [T] at *; rw [hpow]; simp [f, Fin.prod_univ_two, a, nExp], hT_nc, hY₀_nc⟩

/-- Repaired prime finiteness statement (restricting the domain from `F` to `𝒪_F`): there are
only finitely many primes `q` for which `Y ^ q = f(X)` admits a non-constant solution in `𝒪_F`
(whereas over `F` itself, `q ∤ h_F` does not prevent non-constant solutions; see
`remark_2_5_part3_field_counterexample`). -/
theorem remark_2_5_part3_prime {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0) {a : Fin t → k} (ha : Function.Injective a)
    {n : Fin t → ℕ} (hndiv0 : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ n i₀ ≠ 0 ∧ n j₀ ≠ 0) :
    {q : ℕ | q.Prime ∧
      ∃ X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F)),
        Y₀ ^ q = Polynomial.aeval X₀
          (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i) ∧
        ((X₀ : F) ∉ Set.range (algebraMap k F) ∨
          (Y₀ : F) ∉ Set.range (algebraMap k F))}.Finite := by
  obtain ⟨i₀, j₀, hij, hi₀, hj₀⟩ := hndiv0
  let M : ℕ := ℓ * Divisor.classNumber hF * n i₀ * n j₀
  have hM : 0 < M := mul_pos (mul_pos (mul_pos (Fact.out : ℓ.Prime).pos
    (Divisor.classNumber_pos hF)) (Nat.pos_of_ne_zero hi₀)) (Nat.pos_of_ne_zero hj₀)
  refine (Set.finite_le_nat M).subset fun q ⟨hq, X₀, Y₀, heq, hnc⟩ ↦ ?_
  by_contra hgt; have hlt : M < q := Nat.lt_of_not_ge hgt
  have hndvd : ∀ d : ℕ, d ∣ M → ¬ q ∣ d := fun d hdM hdq ↦
    absurd (Nat.le_of_dvd hM (hdq.trans hdM)) (by omega)
  have hqℓ : q ≠ ℓ :=
    fun h ↦ hndvd ℓ ⟨Divisor.classNumber hF * n i₀ * n j₀, by dsimp [M]; ring⟩ (h ▸ dvd_refl q)
  have hqh : ¬ q ∣ Divisor.classNumber hF := hndvd _ ⟨ℓ * n i₀ * n j₀, by dsimp [M]; ring⟩
  have hqi₀ : ¬ q ∣ n i₀ := hndvd _ ⟨ℓ * Divisor.classNumber hF * n j₀, by dsimp [M]; ring⟩
  have hqj₀ : ¬ q ∣ n j₀ := hndvd _ ⟨ℓ * Divisor.classNumber hF * n i₀, by dsimp [M]; ring⟩
  have hconst := remark_2_5_part1 hF hex hq hqℓ hqh hPinf ha₀ ha ⟨i₀, j₀, hij, hqi₀, hqj₀⟩ heq
  exact hnc.elim (fun hX ↦ hX hconst.1) (fun hY ↦ hY hconst.2)

/-- Repaired power statement: if `m > 0` is divisible by any prime `q ≠ ℓ` such that
`q ∤ h_F` and `q` fails to divide at least two exponents `n i₀, n j₀`, then every solution
`(X₀, Y₀)` in `𝒪_F` to `Y₀ ^ m = f(X₀)` is constant. -/
theorem remark_2_5_part3_repaired {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hqℓ : q ≠ ℓ)
    (hqm : q ∣ m) (hqh : ¬ q ∣ Divisor.classNumber hF)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1) {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0)
    {a : Fin t → k} (ha : Function.Injective a) {n : Fin t → ℕ}
    (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ n i₀ ∧ ¬ q ∣ n j₀)
    {X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place k F))}
    (heq : Y₀ ^ m = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ n i)) :
    (X₀ : F) ∈ Set.range (algebraMap k F) ∧ (Y₀ : F) ∈ Set.range (algebraMap k F) := by
  obtain ⟨r, rfl⟩ := hqm; rw [mul_comm, pow_mul] at heq
  have hconst := remark_2_5_part1 hF hex hq hqℓ hqh hPinf ha₀ ha hndiv heq
  refine ⟨hconst.1, ?_⟩
  obtain ⟨c, hc⟩ := hconst.2
  have hYr : (Y₀ : F) ^ r = algebraMap k F c := by simpa [Subalgebra.coe_pow] using hc.symm
  exact IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow (Nat.pos_of_mul_pos_left hm)
    (hYr ▸ isIntegral_algebraMap)

/-- Counterexample refuting the deduction in Remark 2.5 (`main.tex:321`) that `q ∤ h_F`
prevents non-constant solutions in the full function field `F`: over `k = ZMod 5`,
`F = RatFunc (ZMod 5)`, `q = 2`, and `f(X) = X(X - 1)`, all hypotheses of Theorem 2.4 hold
with `2 ∤ h_F = 1` (forcing all `𝒪_F`-solutions to be constant), yet
`(1 / (1 - T^2), T / (1 - T^2))` is a non-constant solution in `F^2`. -/
theorem remark_2_5_part3_field_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hF := IsFunctionField.ratFunc (ZMod 5)
    let Pinf := Place.infty (ZMod 5)
    let a : Fin 2 → ZMod 5 := fun i ↦ (i : ZMod 5)
    let nExp : Fin 2 → ℕ := fun _ ↦ 1
    let f : Polynomial (ZMod 5) :=
      Polynomial.C 1 * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (a i)) ^ nExp i
    Nat.Prime 2 ∧ Nat.Prime 5 ∧ (2 : ℕ) ≠ 5 ∧ ¬ 2 ∣ Divisor.classNumber hF ∧
      Pinf.degree = 1 ∧ (1 : ZMod 5) ≠ 0 ∧ Function.Injective a ∧
      (∃ i₀ j₀ : Fin 2, i₀ ≠ j₀ ∧ ¬ 2 ∣ nExp i₀ ∧ ¬ 2 ∣ nExp j₀) ∧
      (∀ X₀ Y₀ : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 5) (RatFunc (ZMod 5)))),
        Y₀ ^ 2 = Polynomial.aeval X₀ f →
        (X₀ : RatFunc (ZMod 5)) ∈ Set.range (algebraMap (ZMod 5) (RatFunc (ZMod 5))) ∧
        (Y₀ : RatFunc (ZMod 5)) ∈ Set.range (algebraMap (ZMod 5) (RatFunc (ZMod 5)))) ∧
      (∃ X₀ Y₀ : RatFunc (ZMod 5),
        Y₀ ^ 2 = Polynomial.aeval X₀ f ∧
        X₀ ∉ Set.range (algebraMap (ZMod 5) (RatFunc (ZMod 5))) ∧
        Y₀ ∉ Set.range (algebraMap (ZMod 5) (RatFunc (ZMod 5)))) := by
  intro _ hF Pinf a nExp f
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hndvd2 : ¬ 2 ∣ Divisor.classNumber hF := by
    rw [Divisor.classNumber_ratFunc]; decide
  have hndiv : ∃ i₀ j₀ : Fin 2, i₀ ≠ j₀ ∧ ¬ 2 ∣ nExp i₀ ∧ ¬ 2 ∣ nExp j₀ :=
    ⟨0, 1, by decide, by decide, by decide⟩
  let T : RatFunc (ZMod 5) := RatFunc.X
  have hT_ne : T ≠ 0 := RatFunc.X_ne_zero
  have hT2_ne : -(T ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hT_ne)
  have hT_ord : Pinf.ord T = -1 := by simp [Pinf, T]
  have hT2_ord : Pinf.ord (-(T ^ 2)) = -2 := by
    rw [Pinf.ord_neg, Pinf.ord_pow, hT_ord]; decide
  have h1T2_ne : 1 - T ^ 2 ≠ 0 := by
    intro h
    have hord := congrArg Pinf.ord (sub_eq_zero.mp h)
    rw [Pinf.ord_one, Pinf.ord_pow, hT_ord] at hord
    exact absurd hord (by decide)
  have h1T2_ord : Pinf.ord (1 - T ^ 2) = -2 := by
    rw [sub_eq_add_neg,
      Pinf.ord_add_eq_min_of_ord_ne one_ne_zero hT2_ne (by rw [Pinf.ord_one, hT2_ord]; decide),
      Pinf.ord_one, hT2_ord]
    decide
  let X₀ : RatFunc (ZMod 5) := 1 / (1 - T ^ 2)
  let Y₀ : RatFunc (ZMod 5) := T / (1 - T ^ 2)
  have hX₀_ord : Pinf.ord X₀ = 2 := by
    rw [show X₀ = 1 / (1 - T ^ 2) from rfl, Pinf.ord_div one_ne_zero h1T2_ne, Pinf.ord_one,
      h1T2_ord]
    decide
  have hY₀_ord : Pinf.ord Y₀ = 1 := by
    rw [show Y₀ = T / (1 - T ^ 2) from rfl, Pinf.ord_div hT_ne h1T2_ne, hT_ord, h1T2_ord]
    decide
  refine ⟨by decide, by decide, by decide, hndvd2, Place.degree_infty (ZMod 5), one_ne_zero,
    ha_inj, hndiv, fun Xb Yb heq ↦ ?_, X₀, Y₀, ?_, ?_, ?_⟩
  · exact remark_2_5_part1 hF isIntegrallyClosedIn_ratFunc Nat.prime_two (by decide) hndvd2
      (Place.degree_infty (ZMod 5)) one_ne_zero ha_inj hndiv heq
  · have haeval : Polynomial.aeval X₀ f = X₀ * (X₀ - 1) := by
      simp [f, Fin.prod_univ_two, a, nExp]
    rw [haeval]
    dsimp [X₀, Y₀]
    field_simp [h1T2_ne]
    ring
  · exact not_mem_range_of_ord_infty_ne_zero (by rw [hX₀_ord]; decide)
  · exact not_mem_range_of_ord_infty_ne_zero (by rw [hY₀_ord]; decide)

end Remarks

end Papers.arxiv_2207_03080
