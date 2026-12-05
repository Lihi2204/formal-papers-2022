module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal Power Series, Bijective Operators, and Subgroup Structure over GF(2)

This file formalizes the algebraic power-series foundations from Sections 6, 7, 8, 9, and 10 of
Jānis Buls (*The Lamplighter Group*, arXiv:2202.04107v1): the sequence bijection
`R[[X]] ≃ (ℕ → R)`, coefficient addition and Cauchy-product formulas, invertible series and the
inverse-coefficient recurrence, left-translation and left-multiplication permutations in the
postfix group `(Equiv.Perm (PowerSeries R))ᵐᵒᵖ`, the shift operator and geometric-series
identities, equality of the generated subgroups `K` and `L`, `GF(2)`-linear independence of
integer powers of `(1 - X)⁻¹`, the normal subgroup `N ≅ ⨁_ℤ GF(2)`, non-normality of
`⟨μ[(1 - X)⁻¹]⟩` in `L`, and conjugation formulas by `μ[(1 - X)⁻¹]^κ`.

## Main declarations

* **Formal power series `R[[X]]` and invertibility**:
  - `PowerSeries.powerSeriesEquivSeq`, `PowerSeries.powerSeriesEquivSeq_def`,
    `PowerSeries.powerSeriesEquivSeq_apply`, `PowerSeries.powerSeriesEquivSeq_symm_apply`:
    equivalence between `PowerSeries R` and sequences `ℕ → R`.
  - `PowerSeries.coeff_add_eq`, `PowerSeries.coeff_mul_eq_sum_range`: coefficient formulas for
    addition and Cauchy product.
  - `PowerSeries.powerSeriesEquivSeq_one`: identification of `1 : PowerSeries R` with `10^ω`.
  - `PowerSeries.isUnit_iff_coeff_zero`, `PowerSeries.coeff_zero_of_mul_eq_one`,
    `PowerSeries.coeff_of_mul_eq_one_of_one_le`: invertibility criterion at constant term and the
    recursive inverse-coefficient equations.
  - `PowerSeries.not_isUnit_X_series`: non-invertibility of `X` over nontrivial commutative rings.
* **Left actions, postfix permutations, shift, and geometric series**:
  - `Group.bijective_mulLeft`, `Ring.bijective_mulLeft_of_isUnit`: left multiplication bijections
    in groups and rings.
  - `PowerSeries.alphaSeries`, `PowerSeries.alphaSeries_def`, `PowerSeries.alphaSeries_apply`,
    `PowerSeries.muSeries`, `PowerSeries.muSeries_def`, `PowerSeries.muSeries_apply`,
    `PowerSeries.bijective_alphaSeries`, `PowerSeries.bijective_muSeries_of_isUnit`,
    `PowerSeries.invFun_muSeries_of_isUnit`: additive translation and multiplicative scaling maps
    on `PowerSeries R` together with bijectivity and inverse formulas.
  - `PowerSeries.alphaPerm`, `PowerSeries.alphaPerm_def`, `PowerSeries.unop_alphaPerm_apply`,
    `PowerSeries.alphaPerm_zero`, `PowerSeries.alphaPerm_add`, `PowerSeries.alphaPerm_neg`,
    `PowerSeries.alphaPerm_injective`: postfix translation permutations.
  - `PowerSeries.muPerm`, `PowerSeries.muPerm_def`, `PowerSeries.unop_muPerm_apply`,
    `PowerSeries.muPerm_one`, `PowerSeries.muPerm_mul`, `PowerSeries.muPerm_inv`,
    `PowerSeries.muPerm_zpow`, `PowerSeries.muPerm_injective`: postfix multiplication permutations
    for units of `PowerSeries R`.
  - `PowerSeries.muPerm_inv_mul_alphaPerm_mul_muPerm`,
    `PowerSeries.muPerm_inv_mul_alphaPerm_mul_muPerm_of_isUnit`, `PowerSeries.muSeries_mul`:
    conjugation of `α[h]` by `μ[f]` and composition law for `μ`.
  - `PowerSeries.shiftSeries`, `PowerSeries.shiftSeries_def`, `PowerSeries.coeff_shiftSeries`,
    `PowerSeries.eq_C_coeff_zero_add_shiftSeries_mul_X`: shift operator and `f = a₀ + σ(f) X`.
  - `PowerSeries.geomSeriesOf`, `PowerSeries.geomSeriesOf_def`, `PowerSeries.coeff_geomSeriesOf`,
    `PowerSeries.one_sub_C_mul_X_mul_geomSeriesOf`, `PowerSeries.geomUnitOf`,
    `PowerSeries.geomUnitOf_val`, `PowerSeries.geomUnitOf_inv`,
    `PowerSeries.isUnit_one_sub_C_mul_X`, `PowerSeries.shiftSeries_geomSeriesOf`,
    `PowerSeries.geomSeries`, `PowerSeries.geomUnit`, `PowerSeries.geomSeries_mul_C_add`:
    geometric series `(1 - aX)⁻¹`, its unit structure, its shift identity, and the recursion step
    for `f = (1 - X)⁻¹`.
* **Subgroups `K`, `L`, `N`, `GF(2)` linear independence, non-normality, and conjugation**:
  - `PowerSeries.alphaMuPerm`, `PowerSeries.alphaMuPerm_def`,
    `PowerSeries.unop_alphaMuPerm_apply`, `PowerSeries.alphaMuPerm_injective`,
    `PowerSeries.geomGroupK`, `PowerSeries.geomGroupK_def`, `PowerSeries.geomGroupL`,
    `PowerSeries.geomGroupL_def`, `PowerSeries.geomGroupK_eq_geomGroupL`: generating subgroups
    `K` and `L` and their equality.
  - `PowerSeries.linearIndependent_geomUnit_zpow`,
    `PowerSeries.zpow_muPerm_geomUnit_injective`, `PowerSeries.zpowersMuPermGeomUnitMulEquiv`,
    `PowerSeries.zpowersMuPermGeomUnitMulEquiv_apply_zpow`,
    `PowerSeries.zpowersMuPermGeomUnitMulEquiv_apply_muPerm_zpow`,
    `PowerSeries.zpowersMuPermGeomUnitMulEquiv_symm_apply`: `GF(2)`-linear independence of
    `{(1 - X)⁻ᵐ | m ∈ ℤ}` and isomorphism `⟨μ[(1 - X)⁻¹]⟩ ≃* Multiplicative ℤ`.
  - `PowerSeries.alphaGeomProd`, `PowerSeries.alphaGeomProd_def`, `PowerSeries.alphaGeomProd_nil`,
    `PowerSeries.alphaGeomProd_cons`, `PowerSeries.alphaGeomProd_append`,
    `PowerSeries.alphaGeomProd_eq_alphaPerm_sum`, `PowerSeries.alphaGeomProd_ne_of_pairwise_lt`,
    `PowerSeries.alphaGeomProd_counterexample_swap`,
    `PowerSeries.alphaGeomProd_counterexample_dup`: products `α[f^{m₁}]⋯α[f^{m_j}]`, sharp
    distinctness for strictly increasing exponent lists, and unordered/duplicate counterexamples.
  - `PowerSeries.geomNormalSubgroup`, `PowerSeries.geomNormalSubgroup_def`,
    `PowerSeries.alphaPerm_zpow_mem_geomNormalSubgroup`,
    `PowerSeries.alphaGeomProd_mem_geomNormalSubgroup`, `PowerSeries.finsuppToAlphaPerm`,
    `PowerSeries.finsuppToAlphaPerm_def`, `PowerSeries.finsuppToAlphaPerm_apply`,
    `PowerSeries.finsuppToAlphaPerm_injective`, `PowerSeries.finsuppToAlphaPerm_range`,
    `PowerSeries.geomNormalSubgroupMulEquiv`, `PowerSeries.coe_geomNormalSubgroupMulEquiv_symm`,
    `PowerSeries.geomNormalSubgroupMulEquiv_symm_single_one`,
    `PowerSeries.geomNormalSubgroupMulEquiv_alphaPerm_zpow`,
    `PowerSeries.geomNormalSubgroupMulEquiv_alphaGeomProd`,
    `PowerSeries.geomNormalSubgroupMulEquiv_alphaGeomProd_of_pairwise_lt`,
    `PowerSeries.geomNormalSubgroup_eq_closure_conj`,
    `PowerSeries.geomNormalSubgroup_le_geomGroupL`, `PowerSeries.instNormalGeomNormalSubgroupOf`:
    subgroup `N ≃* Multiplicative (ℤ →₀ ZMod 2)`, its conjugate presentation, and `N ⊴ L`.
  - `PowerSeries.zpowers_muPerm_le_geomGroupL`,
    `PowerSeries.not_normal_zpowers_muPerm_subgroupOf`: non-normality of `⟨μ[(1 - X)⁻¹]⟩` in `L`.
  - `PowerSeries.muPerm_zpow_mul_alphaPerm_mul_neg`,
    `PowerSeries.muPerm_zpow_mul_alphaGeomProd_mul_neg`: conjugation by `μ[(1 - X)⁻¹]^κ`.

## Source correspondence

Formalizes `Lakturi_21.tex` (`arXiv:2202.04107v1`):
* Section 6 (`Lakturi_21.tex`, lines 566–683):
  - Sequence identification `R[[X]] ≃ R^ω`: `PowerSeries.powerSeriesEquivSeq`.
  - Definition 6.1: `PowerSeries.coeff_add_eq`, `PowerSeries.coeff_mul_eq_sum_range`.
  - Proposition 6.2: `PowerSeries.powerSeriesEquivSeq_one`.
  - Proposition 6.3: `PowerSeries.isUnit_iff_coeff_zero`, `PowerSeries.coeff_zero_of_mul_eq_one`,
    `PowerSeries.coeff_of_mul_eq_one_of_one_le`.
  - Example 6.4: `PowerSeries.not_isUnit_X_series`.
* Section 7 algebraic items (`Lakturi_21.tex`, lines 684–790 and 840–846):
  - Definitions of `α[f]` and `μ[f]`: `PowerSeries.alphaSeries`, `PowerSeries.muSeries`,
    `PowerSeries.alphaPerm`, `PowerSeries.muPerm`.
  - Proposition 7.2 & Corollary 7.3: `Group.bijective_mulLeft`,
    `PowerSeries.bijective_alphaSeries`.
  - Proposition 7.4 & Corollary 7.5: `Ring.bijective_mulLeft_of_isUnit`,
    `PowerSeries.bijective_muSeries_of_isUnit`.
  - Proposition 7.6 (`\label{prop7.6}`): `PowerSeries.muPerm_inv`,
    `PowerSeries.invFun_muSeries_of_isUnit`.
  - Proposition 7.7 (`\label{prop7.7}`): `PowerSeries.muPerm_inv_mul_alphaPerm_mul_muPerm`,
    `PowerSeries.muPerm_inv_mul_alphaPerm_mul_muPerm_of_isUnit`.
  - Definition 7.8 & Corollary 7.9: `PowerSeries.shiftSeries`,
    `PowerSeries.eq_C_coeff_zero_add_shiftSeries_mul_X`.
  - Lemmas 7.10–7.11: `PowerSeries.geomSeriesOf`, `PowerSeries.geomUnitOf`,
    `PowerSeries.one_sub_C_mul_X_mul_geomSeriesOf`, `PowerSeries.isUnit_one_sub_C_mul_X`,
    `PowerSeries.shiftSeries_geomSeriesOf`, `PowerSeries.geomSeries`, `PowerSeries.geomUnit`.
  - Key algebraic step of Theorem 7.14: `PowerSeries.geomSeries_mul_C_add`.
* Section 8 (`Lakturi_21.tex`, lines 898–1099, excluding Corollary 8.2):
  - Lemma 8.1 (`\label{lem8.1}`): `PowerSeries.alphaMuPerm`, `PowerSeries.geomGroupK`,
    `PowerSeries.geomGroupL`, `PowerSeries.geomGroupK_eq_geomGroupL`.
  - Lemma 8.3 & Lemma 8.4 (`\label{l8.4}`): `PowerSeries.muSeries_mul`, `PowerSeries.muPerm_zpow`.
  - Proposition 8.6: `PowerSeries.linearIndependent_geomUnit_zpow`.
  - Corollary 8.7 (`\label{cor8.6a}`): `PowerSeries.zpowersMuPermGeomUnitMulEquiv`.
  - Corollary 8.8 (`\label{cor8.6}`, repaired): `PowerSeries.alphaGeomProd`,
    `PowerSeries.alphaGeomProd_ne_of_pairwise_lt`.
  - Proposition 8.9 (`\label{prop8.9}`): `PowerSeries.geomNormalSubgroup`,
    `PowerSeries.finsuppToAlphaPerm`, `PowerSeries.geomNormalSubgroupMulEquiv`.
  - Lemma 8.10: `PowerSeries.geomNormalSubgroup_eq_closure_conj`.
  - Proposition 8.11: `PowerSeries.geomNormalSubgroup_le_geomGroupL`,
    `PowerSeries.instNormalGeomNormalSubgroupOf`.
* Section 9 (`Lakturi_21.tex`, lines 1220–1233):
  - Proposition 9.6: `PowerSeries.zpowers_muPerm_le_geomGroupL`,
    `PowerSeries.not_normal_zpowers_muPerm_subgroupOf`.
* Section 10 (`Lakturi_21.tex`, lines 1673–1701):
  - Lemma 10.20: `PowerSeries.muPerm_zpow_mul_alphaPerm_mul_neg`.
  - Lemma 10.21: `PowerSeries.muPerm_zpow_mul_alphaGeomProd_mul_neg`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2202_04107

/-! ### 1. Group and ring left-multiplication bijections -/

namespace Group

/-- Left multiplication by any element in a group is bijective. -/
theorem bijective_mulLeft {G : Type*} [Group G] (a : G) : Function.Bijective (fun x ↦ a * x) :=
  Group.mulLeft_bijective a

end Group

namespace Ring

/-- Left multiplication by any unit in a ring is bijective. -/
theorem bijective_mulLeft_of_isUnit {G : Type*} [Ring G] {a : G} (ha : IsUnit a) :
    Function.Bijective (fun x ↦ a * x) := by
  obtain ⟨u, rfl⟩ := ha
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨↑u⁻¹ * y, by simp [← mul_assoc]⟩⟩
  have h' := congrArg ((↑u⁻¹ : G) * ·) h
  simpa [← mul_assoc] using h'

end Ring

namespace PowerSeries

open _root_.PowerSeries

/-! ### 2. Formal power series as sequences and invertibility -/

/-- Equivalence identifying a formal power series over `R` with its coefficient sequence `ℕ → R`.
-/
def powerSeriesEquivSeq (R : Type*) [Semiring R] : PowerSeries R ≃ (ℕ → R) where
  toFun f n := coeff n f
  invFun := mk
  left_inv f := ext fun n ↦ coeff_mk n (fun m ↦ coeff m f)
  right_inv s := funext fun n ↦ coeff_mk n s

/-- Definitional formula for `PowerSeries.powerSeriesEquivSeq`. -/
theorem powerSeriesEquivSeq_def (R : Type*) [Semiring R] :
    ⇑(powerSeriesEquivSeq R) = fun f n ↦ coeff n f := rfl

@[simp, grind =]
theorem powerSeriesEquivSeq_apply {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) :
    powerSeriesEquivSeq R f n = coeff n f := rfl

@[simp, grind =]
theorem powerSeriesEquivSeq_symm_apply {R : Type*} [Semiring R] (a : ℕ → R) :
    (powerSeriesEquivSeq R).symm a = mk a := rfl

/-- Coefficient formula for the sum of two formal power series. -/
theorem coeff_add_eq {R : Type*} [Semiring R] (f g : PowerSeries R) (k : ℕ) :
    coeff k (f + g) = coeff k f + coeff k g :=
  map_add (coeff k) f g

/-- Cauchy-product formula for the `k`-th coefficient of a product of formal power series. -/
theorem coeff_mul_eq_sum_range {R : Type*} [Semiring R] (f g : PowerSeries R) (k : ℕ) :
    coeff k (f * g) = ∑ i ∈ Finset.range (k + 1), coeff i f * coeff (k - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g) k]

/-- The multiplicative identity `1 : PowerSeries R` corresponds to the sequence `(1, 0, 0, ...)`. -/
theorem powerSeriesEquivSeq_one (R : Type*) [CommRing R] :
    powerSeriesEquivSeq R 1 = fun k ↦ if k = 0 then 1 else 0 := by
  funext k
  simp

/-- A formal power series over a commutative ring is a unit if and only if its constant
coefficient is a unit. -/
theorem isUnit_iff_coeff_zero {R : Type*} [CommRing R] (f : PowerSeries R) :
    IsUnit f ↔ IsUnit (coeff 0 f) := by
  simpa [coeff_zero_eq_constantCoeff_apply] using isUnit_iff_constantCoeff (φ := f)

/-- Constant coefficient of the multiplicative inverse of a formal power series. -/
theorem coeff_zero_of_mul_eq_one {R : Type*} [CommRing R] {f g : PowerSeries R} (hfg : f * g = 1)
    (u : Rˣ) (hu : (u : R) = coeff 0 f) : coeff 0 g = ↑u⁻¹ := by
  have h0 : coeff 0 (f * g) = coeff 0 (1 : PowerSeries R) := congrArg (coeff 0) hfg
  rw [coeff_mul_eq_sum_range, Finset.sum_range_one, Nat.sub_zero, ← hu, coeff_zero_one] at h0
  have hmul := congrArg ((↑u⁻¹ : R) * ·) h0
  simpa [← mul_assoc] using hmul

/-- Recursive formula for higher coefficients of the inverse of a formal power series. -/
theorem coeff_of_mul_eq_one_of_one_le {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hfg : f * g = 1) (u : Rˣ) (hu : (u : R) = coeff 0 f) {n : ℕ} (hn : 1 ≤ n) :
    coeff n g = -↑u⁻¹ * ∑ k ∈ Finset.Icc 1 n, coeff k f * coeff (n - k) g := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hcoef : coeff n (f * g) = coeff n (1 : PowerSeries R) := congrArg (coeff n) hfg
  have hico : Finset.Ico (0 + 1) n.succ = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [coeff_mul_eq_sum_range, coeff_one, ite_eq_right (fun h ↦ absurd h hn0), Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ n), Nat.sub_zero, hico, ← hu] at hcoef
  have hneg : (u : R) * coeff n g = -∑ k ∈ Finset.Icc 1 n, coeff k f * coeff (n - k) g :=
    eq_neg_of_add_eq_zero_left hcoef
  have hmul := congrArg ((↑u⁻¹ : R) * ·) hneg
  simpa [← mul_assoc, mul_neg, neg_mul] using hmul

/-- The indeterminate `X` is not invertible in `PowerSeries R` over any nontrivial commutative
ring `R`. -/
theorem not_isUnit_X_series {R : Type*} [CommRing R] [Nontrivial R] : ¬IsUnit (X : PowerSeries R) :=
  fun h ↦ by simp [isUnit_iff_coeff_zero] at h

/-! ### 3. Translation, multiplication, postfix group actions, shift, and geometric series -/

/-- Additive left translation `g ↦ f + g` on `PowerSeries R`. -/
def alphaSeries {R : Type*} [CommRing R] (f g : PowerSeries R) : PowerSeries R := f + g

/-- Definitional formula for `PowerSeries.alphaSeries`. -/
theorem alphaSeries_def {R : Type*} [CommRing R] (f : PowerSeries R) :
    alphaSeries f = fun g ↦ f + g := rfl

@[simp, grind =]
theorem alphaSeries_apply {R : Type*} [CommRing R] (f g : PowerSeries R) :
    alphaSeries f g = f + g := rfl

/-- Multiplicative left scaling `g ↦ f * g` on `PowerSeries R`. -/
def muSeries {R : Type*} [CommRing R] (f g : PowerSeries R) : PowerSeries R := f * g

/-- Definitional formula for `PowerSeries.muSeries`. -/
theorem muSeries_def {R : Type*} [CommRing R] (f : PowerSeries R) :
    muSeries f = fun g ↦ f * g := rfl

@[simp, grind =]
theorem muSeries_apply {R : Type*} [CommRing R] (f g : PowerSeries R) :
    muSeries f g = f * g := rfl

/-- Additive translation `g ↦ f + g` packaged in the postfix permutation group
`(Equiv.Perm (PowerSeries R))ᵐᵒᵖ`. -/
def alphaPerm {R : Type*} [CommRing R] (f : PowerSeries R) : (Equiv.Perm (PowerSeries R))ᵐᵒᵖ :=
  MulOpposite.op (Equiv.addLeft f)

/-- Definitional formula for `PowerSeries.alphaPerm`. -/
theorem alphaPerm_def {R : Type*} [CommRing R] (f : PowerSeries R) :
    alphaPerm f = MulOpposite.op (Equiv.addLeft f) := rfl

@[simp, grind =]
theorem unop_alphaPerm_apply {R : Type*} [CommRing R] (f g : PowerSeries R) :
    (MulOpposite.unop (alphaPerm f)) g = f + g := rfl

@[simp, grind =]
theorem alphaPerm_zero {R : Type*} [CommRing R] : alphaPerm (0 : PowerSeries R) = 1 := by
  refine MulOpposite.unop_injective (Equiv.ext fun g ↦ ?_)
  simp

@[simp, grind =]
theorem alphaPerm_add {R : Type*} [CommRing R] (f h : PowerSeries R) :
    alphaPerm (f + h) = alphaPerm f * alphaPerm h := by
  refine MulOpposite.unop_injective (Equiv.ext fun g ↦ ?_)
  simp [Equiv.Perm.mul_apply, add_assoc, add_left_comm]

@[simp, grind =]
theorem alphaPerm_neg {R : Type*} [CommRing R] (f : PowerSeries R) :
    (alphaPerm f)⁻¹ = alphaPerm (-f) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← alphaPerm_add, neg_add_cancel, alphaPerm_zero]

/-- The map `f ↦ alphaPerm f` is injective. -/
theorem alphaPerm_injective {R : Type*} [CommRing R] :
    Function.Injective (alphaPerm (R := R)) := by
  intro f h hfh
  have := congrArg (fun p ↦ (MulOpposite.unop p) 0) hfh
  simpa using this

/-- Left multiplication by a unit `u : (PowerSeries R)ˣ` packaged in the postfix permutation
group `(Equiv.Perm (PowerSeries R))ᵐᵒᵖ`. -/
def muPerm {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ) : (Equiv.Perm (PowerSeries R))ᵐᵒᵖ :=
  MulOpposite.op
    { toFun := fun g ↦ (u : PowerSeries R) * g
      invFun := fun g ↦ (↑u⁻¹ : PowerSeries R) * g
      left_inv := fun g ↦ by simp [← mul_assoc]
      right_inv := fun g ↦ by simp [← mul_assoc] }

/-- Definitional formula for `PowerSeries.muPerm` applied to a series. -/
theorem muPerm_def {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ) (g : PowerSeries R) :
    (MulOpposite.unop (muPerm u)) g = (u : PowerSeries R) * g := rfl

@[simp, grind =]
theorem unop_muPerm_apply {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ) (g : PowerSeries R) :
    (MulOpposite.unop (muPerm u)) g = (u : PowerSeries R) * g := rfl

@[simp, grind =]
theorem muPerm_one {R : Type*} [CommRing R] : muPerm (1 : (PowerSeries R)ˣ) = 1 := by
  refine MulOpposite.unop_injective (Equiv.ext fun g ↦ ?_)
  simp

@[simp, grind =]
theorem muPerm_mul {R : Type*} [CommRing R] (u₁ u₂ : (PowerSeries R)ˣ) :
    muPerm (u₁ * u₂) = muPerm u₁ * muPerm u₂ := by
  refine MulOpposite.unop_injective (Equiv.ext fun g ↦ ?_)
  simp [Equiv.Perm.mul_apply, mul_assoc, mul_left_comm]

@[simp, grind =]
theorem muPerm_inv {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ) :
    (muPerm u)⁻¹ = muPerm u⁻¹ := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← muPerm_mul, inv_mul_cancel, muPerm_one]

@[simp, grind =]
theorem muPerm_zpow {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ) (m : ℤ) :
    (muPerm u) ^ m = muPerm (u ^ m) := by
  let φ : (PowerSeries R)ˣ →* (Equiv.Perm (PowerSeries R))ᵐᵒᵖ :=
    { toFun := muPerm
      map_one' := muPerm_one
      map_mul' := muPerm_mul }
  exact (φ.map_zpow u m).symm

/-- The map `u ↦ muPerm u` is injective. -/
theorem muPerm_injective {R : Type*} [CommRing R] : Function.Injective (muPerm (R := R)) := by
  intro u₁ u₂ hu
  have h1 := congrArg (fun p ↦ (MulOpposite.unop p) 1) hu
  simp only [unop_muPerm_apply, mul_one] at h1
  exact Units.ext h1

/-- Additive translation `alphaSeries f` on `PowerSeries R` is bijective. -/
theorem bijective_alphaSeries {R : Type*} [CommRing R] (f : PowerSeries R) :
    Function.Bijective (alphaSeries f) :=
  (Equiv.addLeft f).bijective

/-- Multiplication `muSeries f` on `PowerSeries R` is bijective whenever `f` is a unit. -/
theorem bijective_muSeries_of_isUnit {R : Type*} [CommRing R] {f : PowerSeries R} (hf : IsUnit f) :
    Function.Bijective (muSeries f) :=
  Ring.bijective_mulLeft_of_isUnit hf

/-- Inverse of `muSeries f` for a unit `f` is `muSeries (↑hf.unit⁻¹)`. -/
theorem invFun_muSeries_of_isUnit {R : Type*} [CommRing R] {f : PowerSeries R} (hf : IsUnit f) :
    ⇑(Equiv.ofBijective (muSeries f) (bijective_muSeries_of_isUnit hf)).symm =
      muSeries (↑hf.unit⁻¹ : PowerSeries R) := by
  funext g
  apply (Equiv.ofBijective (muSeries f) (bijective_muSeries_of_isUnit hf)).injective
  simp only [Equiv.apply_symm_apply, Equiv.ofBijective_apply, muSeries_apply]
  rw [← mul_assoc]
  nth_rw 1 [← hf.unit_spec]
  rw [Units.mul_inv, one_mul]

/-- Conjugation of an additive translation permutation by a unit multiplication permutation. -/
@[simp, grind =]
theorem muPerm_inv_mul_alphaPerm_mul_muPerm {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ)
    (h : PowerSeries R) :
    muPerm u⁻¹ * alphaPerm h * muPerm u = alphaPerm ((u : PowerSeries R) * h) := by
  refine MulOpposite.unop_injective (Equiv.ext fun g ↦ ?_)
  simp [Equiv.Perm.mul_apply, mul_add, ← mul_assoc]

/-- Conjugation of `alphaPerm h` by `muPerm hf.unit` for a unit `hf : IsUnit f`. -/
theorem muPerm_inv_mul_alphaPerm_mul_muPerm_of_isUnit {R : Type*} [CommRing R]
    {f : PowerSeries R} (hf : IsUnit f) (h : PowerSeries R) :
    muPerm hf.unit⁻¹ * alphaPerm h * muPerm hf.unit = alphaPerm (f * h) := by
  simp

/-- The shift operator `σ(f)` on formal power series, dropping the constant term and shifting all
higher coefficients down by one index. -/
def shiftSeries {R : Type*} [Semiring R] (f : PowerSeries R) : PowerSeries R :=
  mk fun k ↦ coeff (k + 1) f

/-- Definitional formula for `PowerSeries.shiftSeries`. -/
theorem shiftSeries_def {R : Type*} [Semiring R] (f : PowerSeries R) :
    shiftSeries f = mk fun k ↦ coeff (k + 1) f := rfl

@[simp, grind =]
theorem coeff_shiftSeries {R : Type*} [Semiring R] (f : PowerSeries R) (k : ℕ) :
    coeff k (shiftSeries f) = coeff (k + 1) f := by
  rw [shiftSeries_def, coeff_mk]

/-- Decomposition `f = C (coeff 0 f) + shiftSeries f * X`. -/
theorem eq_C_coeff_zero_add_shiftSeries_mul_X {R : Type*} [CommRing R] (f : PowerSeries R) :
    f = C (coeff 0 f) + shiftSeries f * X := by
  ext (_ | n)
  · simp
  · simp

/-- The geometric formal power series `∑ k, a ^ k * X ^ k`. -/
def geomSeriesOf {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  mk fun k ↦ a ^ k

/-- Definitional formula for `PowerSeries.geomSeriesOf`. -/
theorem geomSeriesOf_def {R : Type*} [CommRing R] (a : R) :
    geomSeriesOf a = mk fun k ↦ a ^ k := rfl

@[simp, grind =]
theorem coeff_geomSeriesOf {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    coeff k (geomSeriesOf a) = a ^ k := by
  rw [geomSeriesOf_def, coeff_mk]

/-- Product identity `(1 - C a * X) * geomSeriesOf a = 1`. -/
theorem one_sub_C_mul_X_mul_geomSeriesOf {R : Type*} [CommRing R] (a : R) :
    (1 - C a * X) * geomSeriesOf a = 1 := by
  ext (_ | n)
  · simp only [coeff_zero_eq_constantCoeff, map_mul, map_sub, constantCoeff_one, constantCoeff_C,
      constantCoeff_X, mul_zero, sub_zero, one_mul, coeff_one, ↓reduceIte]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_geomSeriesOf, pow_zero]
  · simp [sub_mul, mul_assoc, pow_succ']

/-- The geometric series `geomSeriesOf a` bundled as a unit of `PowerSeries R` with inverse
`1 - C a * X`. -/
def geomUnitOf {R : Type*} [CommRing R] (a : R) : (PowerSeries R)ˣ where
  val := geomSeriesOf a
  inv := 1 - C a * X
  val_inv := by rw [mul_comm]; exact one_sub_C_mul_X_mul_geomSeriesOf a
  inv_val := one_sub_C_mul_X_mul_geomSeriesOf a

@[simp, grind =]
theorem geomUnitOf_val {R : Type*} [CommRing R] (a : R) :
    (geomUnitOf a : PowerSeries R) = geomSeriesOf a := rfl

@[simp, grind =]
theorem geomUnitOf_inv {R : Type*} [CommRing R] (a : R) :
    (↑(geomUnitOf a)⁻¹ : PowerSeries R) = 1 - C a * X := rfl

/-- The linear factor `1 - C a * X` is a unit in `PowerSeries R`. -/
theorem isUnit_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) :
    IsUnit (1 - C a * X : PowerSeries R) :=
  ⟨(geomUnitOf a)⁻¹, rfl⟩

/-- Shift identity `σ(geomSeriesOf a) = C a * geomSeriesOf a`. -/
theorem shiftSeries_geomSeriesOf {R : Type*} [CommRing R] (a : R) :
    shiftSeries (geomSeriesOf a) = C a * geomSeriesOf a := by
  ext k
  simp [pow_succ']

/-- The geometric power series `∑ k, X ^ k = (1 - X)⁻¹` over `R`. -/
abbrev geomSeries (R : Type*) [CommRing R] : PowerSeries R := geomSeriesOf (1 : R)

/-- The geometric power series `(1 - X)⁻¹` bundled as a unit of `PowerSeries R`. -/
abbrev geomUnit (R : Type*) [CommRing R] : (PowerSeries R)ˣ := geomUnitOf (1 : R)

/-- Shift-recurrence identity for left multiplication by `(1 - X)⁻¹` on `C s + g`. -/
theorem geomSeries_mul_C_add {R : Type*} [CommRing R] (s : R) (g : PowerSeries R) :
    geomSeries R * (C s + g) =
      C (s + coeff 0 g) + geomSeries R * (C (s + coeff 0 g) + shiftSeries g) * X := by
  have hf : geomSeries R = 1 + geomSeries R * X := by
    have h1 : (1 - C (1 : R) * X) * geomSeries R = 1 := one_sub_C_mul_X_mul_geomSeriesOf 1
    rw [map_one, one_mul, sub_mul, one_mul, mul_comm X] at h1
    exact eq_add_of_sub_eq h1
  conv_lhs => rw [eq_C_coeff_zero_add_shiftSeries_mul_X g]
  calc
    geomSeries R * (C s + (C (coeff 0 g) + shiftSeries g * X))
      = geomSeries R * C (s + coeff 0 g) + geomSeries R * (shiftSeries g * X) := by
        rw [← add_assoc, ← map_add, mul_add]
    _ = (1 + geomSeries R * X) * C (s + coeff 0 g) + geomSeries R * (shiftSeries g * X) := by
        conv_lhs => arg 1; arg 1; rw [hf]
    _ = C (s + coeff 0 g) + geomSeries R * C (s + coeff 0 g) * X +
          geomSeries R * shiftSeries g * X := by ring
    _ = C (s + coeff 0 g) + geomSeries R * (C (s + coeff 0 g) + shiftSeries g) * X := by ring

/-! ### 4. Subgroups K, L, N, GF(2) linear independence, non-normality, and conjugation -/

/-- Postfix generator `α[C s] μ[(1 - X)⁻¹]` in `(Equiv.Perm (PowerSeries R))ᵐᵒᵖ`. -/
def alphaMuPerm (R : Type*) [CommRing R] (s : R) : (Equiv.Perm (PowerSeries R))ᵐᵒᵖ :=
  alphaPerm (C s) * muPerm (geomUnit R)

/-- Definitional formula for `PowerSeries.alphaMuPerm`. -/
theorem alphaMuPerm_def (R : Type*) [CommRing R] (s : R) :
    alphaMuPerm R s = alphaPerm (C s) * muPerm (geomUnit R) := rfl

@[simp, grind =]
theorem unop_alphaMuPerm_apply {R : Type*} [CommRing R] (s : R) (g : PowerSeries R) :
    (MulOpposite.unop (alphaMuPerm R s)) g = geomSeries R * (C s + g) := by
  rw [alphaMuPerm_def]
  simp [Equiv.Perm.mul_apply]

/-- The map `s ↦ alphaMuPerm R s` is injective. -/
theorem alphaMuPerm_injective (R : Type*) [CommRing R] : Function.Injective (alphaMuPerm R) := by
  intro s₁ s₂ hs
  rw [alphaMuPerm_def, alphaMuPerm_def] at hs
  exact C_injective (alphaPerm_injective (mul_right_cancel hs))

/-- Subgroup generated by `μ[(1 - X)⁻¹]` and `α[C s * (1 - X)⁻¹]` for `s : R`. -/
def geomGroupK (R : Type*) [CommRing R] : Subgroup (Equiv.Perm (PowerSeries R))ᵐᵒᵖ :=
  Subgroup.closure
    ({muPerm (geomUnit R)} ∪ Set.range fun s : R ↦ alphaPerm (C s * geomSeries R))

/-- Definitional formula for `PowerSeries.geomGroupK`. -/
theorem geomGroupK_def (R : Type*) [CommRing R] :
    geomGroupK R = Subgroup.closure
      ({muPerm (geomUnit R)} ∪ Set.range fun s : R ↦ alphaPerm (C s * geomSeries R)) := rfl

/-- Subgroup generated by `{α[C s] μ[(1 - X)⁻¹] | s : R}`. -/
def geomGroupL (R : Type*) [CommRing R] : Subgroup (Equiv.Perm (PowerSeries R))ᵐᵒᵖ :=
  Subgroup.closure (Set.range (alphaMuPerm R))

/-- Definitional formula for `PowerSeries.geomGroupL`. -/
theorem geomGroupL_def (R : Type*) [CommRing R] :
    geomGroupL R = Subgroup.closure (Set.range (alphaMuPerm R)) := rfl

private theorem muPerm_geomUnit_eq_alphaMuPerm_zero (R : Type*) [CommRing R] :
    muPerm (geomUnit R) = alphaMuPerm R 0 := by
  rw [alphaMuPerm_def, map_zero, alphaPerm_zero, one_mul]

private theorem muPerm_mul_alphaPerm_C_mul_geomSeries (R : Type*) [CommRing R] (s : R) :
    muPerm (geomUnit R) * alphaPerm (C s * geomSeries R) = alphaMuPerm R s := by
  have hval : geomSeries R = (geomUnit R : PowerSeries R) := rfl
  rw [alphaMuPerm_def, mul_comm (C s) (geomSeries R), hval,
    ← muPerm_inv_mul_alphaPerm_mul_muPerm, ← muPerm_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul]

/-- The subgroups generated by `{μ[f], α[sf]}` and `{α[s]μ[f]}` coincide. -/
theorem geomGroupK_eq_geomGroupL (R : Type*) [CommRing R] : geomGroupK R = geomGroupL R := by
  refine le_antisymm ?_ ?_
  · rw [geomGroupK_def, Subgroup.closure_le]
    rintro g (rfl | ⟨s, rfl⟩)
    · rw [muPerm_geomUnit_eq_alphaMuPerm_zero]
      exact Subgroup.subset_closure ⟨0, rfl⟩
    · have hmem : (muPerm (geomUnit R))⁻¹ * alphaMuPerm R s ∈ geomGroupL R :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (by
          rw [muPerm_geomUnit_eq_alphaMuPerm_zero]
          exact Subgroup.subset_closure ⟨0, rfl⟩)) (Subgroup.subset_closure ⟨s, rfl⟩)
      have heq : (muPerm (geomUnit R))⁻¹ * alphaMuPerm R s = alphaPerm (C s * geomSeries R) := by
        rw [← muPerm_mul_alphaPerm_C_mul_geomSeries, ← mul_assoc, inv_mul_cancel, one_mul]
      dsimp only
      exact heq ▸ hmem
  · rw [geomGroupL_def, Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    rw [← muPerm_mul_alphaPerm_C_mul_geomSeries]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl rfl))
      (Subgroup.subset_closure (Or.inr ⟨s, rfl⟩))

/-- Composition law for left-multiplication operators on `PowerSeries R`. -/
theorem muSeries_mul {R : Type*} [CommRing R] (h₁ h₂ : PowerSeries R) :
    muSeries (h₁ * h₂) = muSeries h₂ ∘ muSeries h₁ := by
  funext g
  simp [mul_assoc, mul_left_comm]

/-- Integer powers of `(1 - X)⁻¹` in `PowerSeries (ZMod 2)` are linearly independent over
`ZMod 2`. -/
theorem linearIndependent_geomUnit_zpow :
    LinearIndependent (ZMod 2)
      (fun m : ℤ ↦ ((geomUnit (ZMod 2) ^ m : (PowerSeries (ZMod 2))ˣ) : PowerSeries (ZMod 2))) := by
  classical
  let v : ℤ → PowerSeries (ZMod 2) :=
    fun m ↦ ((geomUnit (ZMod 2) ^ m : (PowerSeries (ZMod 2))ˣ) : PowerSeries (ZMod 2))
  rw [linearIndependent_iffₛ]
  intro l₁ l₂ hsum
  set l : ℤ →₀ ZMod 2 := l₁ - l₂
  have hl : Finsupp.linearCombination (ZMod 2) v l = 0 := by
    dsimp [l]
    rw [map_sub, hsum, sub_self]
  by_contra hne
  have hne0 : l ≠ 0 := sub_ne_zero.mpr hne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne0
  set mMax : ℤ := l.support.max' hsupp
  have hmMax : mMax ∈ l.support := Finset.max'_mem l.support hsupp
  have hl_expand : ∑ m ∈ l.support, l m • v m = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have hmul :
      ∑ m ∈ l.support, l m • ((1 - PowerSeries.X : PowerSeries (ZMod 2)) ^ (mMax - m).toNat) =
        0 := by
    have h0 := congrArg ((↑(geomUnit (ZMod 2) ^ (-mMax)) : PowerSeries (ZMod 2)) * ·) hl_expand
    rw [mul_zero, Finset.mul_sum] at h0
    refine (Finset.sum_congr rfl fun m hm ↦ ?_).symm.trans h0
    have hle : m ≤ mMax := Finset.le_max' l.support m hm
    have hk : ((mMax - m).toNat : ℤ) = mMax - m := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hpow : (↑(geomUnit (ZMod 2) ^ (-mMax)) : PowerSeries (ZMod 2)) * v m =
        (1 - PowerSeries.X : PowerSeries (ZMod 2)) ^ (mMax - m).toNat := by
      dsimp [v]
      rw [← Units.val_mul, ← zpow_add, show -mMax + m = -((mMax - m).toNat : ℤ) by omega,
        zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, geomUnitOf_inv, map_one,
        one_mul]
    rw [smul_eq_C_mul, smul_eq_C_mul, mul_left_comm, hpow]
  let P : Polynomial (ZMod 2) :=
    ∑ m ∈ l.support, Polynomial.C (l m) * (1 - Polynomial.X) ^ (mMax - m).toNat
  have hP_coe : (P : PowerSeries (ZMod 2)) = 0 := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [P, map_sum, map_mul, map_pow, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    simpa [smul_eq_C_mul] using hmul
  have hP : P = 0 := Polynomial.coe_eq_zero_iff.mp hP_coe
  have heval : Polynomial.eval 1 P = 0 := by rw [hP, Polynomial.eval_zero]
  have heval_eq : Polynomial.eval 1 P = l mMax := by
    rw [← Polynomial.coe_evalRingHom (1 : ZMod 2)]
    simp only [P, map_sum, map_mul, map_pow, map_sub, map_one, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, sub_self]
    rw [Finset.sum_eq_single mMax]
    · simp
    · intro m hm hm_ne
      have hlt : m < mMax := lt_of_le_of_ne (Finset.le_max' l.support m hm) hm_ne
      have hpos : (mMax - m).toNat ≠ 0 := by omega
      simp [zero_pow hpos]
    · exact fun hm ↦ absurd hmMax hm
  have hzero : l mMax = 0 := heval_eq.symm.trans heval
  exact Finsupp.mem_support_iff.mp hmMax hzero

/-- The map `m ↦ (muPerm (geomUnit (ZMod 2))) ^ m` is injective. -/
theorem zpow_muPerm_geomUnit_injective :
    Function.Injective (fun m : ℤ ↦ (muPerm (geomUnit (ZMod 2))) ^ m) := by
  intro m n hmn
  dsimp only at hmn
  rw [muPerm_zpow, muPerm_zpow] at hmn
  have hu : geomUnit (ZMod 2) ^ m = geomUnit (ZMod 2) ^ n := muPerm_injective hmn
  exact linearIndependent_geomUnit_zpow.injective (congrArg Units.val hu)

/-- Group isomorphism between `⟨μ[(1 - X)⁻¹]⟩` over `ZMod 2` and `Multiplicative ℤ`. -/
def zpowersMuPermGeomUnitMulEquiv :
    Subgroup.zpowers (muPerm (geomUnit (ZMod 2))) ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective
    ({ toFun := fun m ↦
        ⟨(muPerm (geomUnit (ZMod 2))) ^ Multiplicative.toAdd m, Subgroup.zpow_mem_zpowers _ _⟩
       map_one' := Subtype.ext (zpow_zero _)
       map_mul' := fun m₁ m₂ ↦ Subtype.ext (zpow_add _ _ _) } :
      Multiplicative ℤ →* Subgroup.zpowers (muPerm (geomUnit (ZMod 2))))
    ⟨fun m₁ m₂ h ↦ by
      have hm := zpow_muPerm_geomUnit_injective (congrArg Subtype.val h)
      exact Multiplicative.toAdd.injective hm,
     fun ⟨g, m, hm⟩ ↦ ⟨Multiplicative.ofAdd m, Subtype.ext hm⟩⟩).symm

/-- Value of `zpowersMuPermGeomUnitMulEquiv` on an explicit power of the generator. -/
theorem zpowersMuPermGeomUnitMulEquiv_apply_zpow (m : ℤ) :
    zpowersMuPermGeomUnitMulEquiv
      ⟨(muPerm (geomUnit (ZMod 2))) ^ m, Subgroup.zpow_mem_zpowers _ m⟩ =
      Multiplicative.ofAdd m := by
  rw [zpowersMuPermGeomUnitMulEquiv, MulEquiv.symm_apply_eq]
  rfl

@[simp, grind =]
theorem zpowersMuPermGeomUnitMulEquiv_apply_muPerm_zpow (m : ℤ) :
    zpowersMuPermGeomUnitMulEquiv
      ⟨muPerm (geomUnit (ZMod 2) ^ m),
        muPerm_zpow (geomUnit (ZMod 2)) m ▸ Subgroup.zpow_mem_zpowers _ m⟩ =
      Multiplicative.ofAdd m := by
  have := zpowersMuPermGeomUnitMulEquiv_apply_zpow m
  simpa [muPerm_zpow] using this

@[simp, grind =]
theorem zpowersMuPermGeomUnitMulEquiv_symm_apply (m : Multiplicative ℤ) :
    zpowersMuPermGeomUnitMulEquiv.symm m =
      ⟨(muPerm (geomUnit (ZMod 2))) ^ Multiplicative.toAdd m, Subgroup.zpow_mem_zpowers _ _⟩ :=
  rfl

/-- Product `α[f^{m₁}] ⋯ α[f^{m_j}]` in `(Equiv.Perm (PowerSeries R))ᵐᵒᵖ` for a list of integer
exponents `ms : List ℤ`, where `f = (1 - X)⁻¹`. -/
def alphaGeomProd {R : Type*} [CommRing R] (ms : List ℤ) :
    (Equiv.Perm (PowerSeries R))ᵐᵒᵖ :=
  (ms.map fun m ↦ alphaPerm ↑(geomUnit R ^ m)).prod

/-- Definitional formula for `PowerSeries.alphaGeomProd`. -/
theorem alphaGeomProd_def {R : Type*} [CommRing R] (ms : List ℤ) :
    alphaGeomProd (R := R) ms = (ms.map fun m ↦ alphaPerm ↑(geomUnit R ^ m)).prod := rfl

@[simp, grind =]
theorem alphaGeomProd_nil {R : Type*} [CommRing R] :
    alphaGeomProd (R := R) [] = 1 := rfl

@[simp, grind =]
theorem alphaGeomProd_cons {R : Type*} [CommRing R] (m : ℤ) (ms : List ℤ) :
    alphaGeomProd (R := R) (m :: ms) = alphaPerm ↑(geomUnit R ^ m) * alphaGeomProd ms := rfl

@[simp, grind =]
theorem alphaGeomProd_append {R : Type*} [CommRing R] (ms ns : List ℤ) :
    alphaGeomProd (R := R) (ms ++ ns) = alphaGeomProd ms * alphaGeomProd ns := by
  simp [alphaGeomProd_def]

/-- Evaluating `alphaGeomProd ms` as a single additive translation by the sum of powers. -/
theorem alphaGeomProd_eq_alphaPerm_sum {R : Type*} [CommRing R] (ms : List ℤ) :
    alphaGeomProd (R := R) ms =
      alphaPerm (ms.map fun m ↦ (↑(geomUnit R ^ m) : PowerSeries R)).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih => simp [ih]

private theorem list_eq_of_pairwise_lt_of_mem_iff {ms ns : List ℤ}
    (hms : ms.Pairwise (· < ·)) (hns : ns.Pairwise (· < ·))
    (hmem : ∀ x : ℤ, x ∈ ms ↔ x ∈ ns) : ms = ns := by
  induction ms generalizing ns with
  | nil =>
    cases ns with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List ℤ) := (hmem b).mpr List.mem_cons_self
      simp at this
  | cons a as ih =>
    cases ns with
    | nil =>
      have : a ∈ ([] : List ℤ) := (hmem a).mp List.mem_cons_self
      simp at this
    | cons b bs =>
      have ha_lt : ∀ x ∈ as, a < x := (List.pairwise_cons.mp hms).1
      have hb_lt : ∀ y ∈ bs, b < y := (List.pairwise_cons.mp hns).1
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with h | h
        · exact h
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with h' | h'
          · exact h'.symm
          · exact absurd ((hb_lt a h).trans (ha_lt b h')) (lt_irrefl b)
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp hms).2 (List.pairwise_cons.mp hns).2 fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        rcases hx.mp (Or.inr hxa) with rfl | hxb
        · exact absurd (ha_lt x hxa) (lt_irrefl x)
        · exact hxb
      · intro hxb
        rcases hx.mpr (Or.inr hxb) with rfl | hxa
        · exact absurd (hb_lt x hxb) (lt_irrefl x)
        · exact hxa

/-- Distinct strictly increasing lists of integer exponents give distinct products
`alphaGeomProd (R := ZMod 2) ms`. -/
theorem alphaGeomProd_ne_of_pairwise_lt {ms ns : List ℤ}
    (hms : ms.Pairwise (· < ·)) (hns : ns.Pairwise (· < ·)) (hne : ms ≠ ns) :
    alphaGeomProd (R := ZMod 2) ms ≠ alphaGeomProd (R := ZMod 2) ns := by
  classical
  intro heq
  rw [alphaGeomProd_eq_alphaPerm_sum, alphaGeomProd_eq_alphaPerm_sum] at heq
  have hsum := alphaPerm_injective heq
  let v : ℤ → PowerSeries (ZMod 2) :=
    fun m ↦ ((geomUnit (ZMod 2) ^ m : (PowerSeries (ZMod 2))ˣ) : PowerSeries (ZMod 2))
  have hnodup_m : ms.Nodup := hms.imp ne_of_lt |>.nodup
  have hnodup_n : ns.Nodup := hns.imp ne_of_lt |>.nodup
  have hsum_fin : ∑ m ∈ ms.toFinset, v m = ∑ n ∈ ns.toFinset, v n := by
    have hsum' : (ms.map v).sum = (ns.map v).sum := hsum
    rw [← List.sum_toFinset v hnodup_m, ← List.sum_toFinset v hnodup_n] at hsum'
    exact hsum'
  have hcomb :
      Finsupp.linearCombination (ZMod 2) v (∑ m ∈ ms.toFinset, Finsupp.single m (1 : ZMod 2)) =
        Finsupp.linearCombination (ZMod 2) v
          (∑ n ∈ ns.toFinset, Finsupp.single n (1 : ZMod 2)) := by
    simpa [map_sum, Finsupp.linearCombination_single] using hsum_fin
  have hfs := linearIndependent_geomUnit_zpow hcomb
  have hmem : ∀ x : ℤ, x ∈ ms ↔ x ∈ ns := by
    intro x
    have hx := congrArg (Finsupp.lapply x : (ℤ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) hfs
    simp only [map_sum, Finsupp.lapply_apply, Finsupp.single_apply, Finset.sum_ite_eq',
      List.mem_toFinset] at hx
    by_cases h1 : x ∈ ms <;> by_cases h2 : x ∈ ns <;> simp_all
  exact hne (list_eq_of_pairwise_lt_of_mem_iff hms hns hmem)

/-- Unordered exponent tuples yield equal products in `alphaGeomProd (R := ZMod 2)`. -/
theorem alphaGeomProd_counterexample_swap :
    ([0, 1] : List ℤ) ≠ [1, 0] ∧
      alphaGeomProd (R := ZMod 2) [0, 1] = alphaGeomProd (R := ZMod 2) [1, 0] := by
  refine ⟨by decide, ?_⟩
  simp [alphaGeomProd_eq_alphaPerm_sum, add_comm]

/-- Duplicate exponents cancel in `alphaGeomProd (R := ZMod 2)`. -/
theorem alphaGeomProd_counterexample_dup :
    ([0, 0, 1] : List ℤ) ≠ [1] ∧
      alphaGeomProd (R := ZMod 2) [0, 0, 1] = alphaGeomProd (R := ZMod 2) [1] := by
  refine ⟨by decide, ?_⟩
  rw [alphaGeomProd_eq_alphaPerm_sum, alphaGeomProd_eq_alphaPerm_sum]
  have htwo : (1 : PowerSeries (ZMod 2)) + 1 = 0 := by
    rw [← two_smul (ZMod 2)]
    simp [show (2 : ZMod 2) = 0 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zpow_zero, Units.val_one,
    zpow_one, add_zero, ← add_assoc, htwo, zero_add]

/-- The subgroup `N` of `(Equiv.Perm (PowerSeries (ZMod 2)))ᵐᵒᵖ` generated by
`{α[s f^m] | s : ZMod 2, m : ℤ}` with `f = (1 - X)⁻¹`. -/
def geomNormalSubgroup : Subgroup (Equiv.Perm (PowerSeries (ZMod 2)))ᵐᵒᵖ :=
  Subgroup.closure
    {g | ∃ (s : ZMod 2) (m : ℤ),
      alphaPerm (C s * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) = g}

/-- Definitional formula for `PowerSeries.geomNormalSubgroup`. -/
theorem geomNormalSubgroup_def :
    geomNormalSubgroup = Subgroup.closure
      {g | ∃ (s : ZMod 2) (m : ℤ),
        alphaPerm (C s * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) = g} := rfl

/-- Each generator `α[f^m]` belongs to `geomNormalSubgroup`. -/
theorem alphaPerm_zpow_mem_geomNormalSubgroup (m : ℤ) :
    alphaPerm ↑(geomUnit (ZMod 2) ^ m) ∈ geomNormalSubgroup :=
  Subgroup.subset_closure ⟨1, m, by simp⟩

/-- Every product `alphaGeomProd (R := ZMod 2) ms` belongs to `geomNormalSubgroup`. -/
theorem alphaGeomProd_mem_geomNormalSubgroup (ms : List ℤ) :
    alphaGeomProd (R := ZMod 2) ms ∈ geomNormalSubgroup := by
  induction ms with
  | nil => simp [geomNormalSubgroup.one_mem]
  | cons m ms ih =>
    rw [alphaGeomProd_cons]
    exact geomNormalSubgroup.mul_mem (alphaPerm_zpow_mem_geomNormalSubgroup m) ih

/-- Explicit injective monoid homomorphism `Multiplicative (ℤ →₀ ZMod 2) →*
(Equiv.Perm (PowerSeries (ZMod 2)))ᵐᵒᵖ` sending `x` to `α[∑_m x_m f^m]`. -/
def finsuppToAlphaPerm :
    Multiplicative (ℤ →₀ ZMod 2) →* (Equiv.Perm (PowerSeries (ZMod 2)))ᵐᵒᵖ where
  toFun x :=
    alphaPerm ((Multiplicative.toAdd x).sum fun m c ↦
      C c * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2)))
  map_one' := by simp
  map_mul' x y := by
    have hsum :
        ((Multiplicative.toAdd (x * y)).sum fun m c ↦
            C c * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) =
          ((Multiplicative.toAdd x).sum fun m c ↦
              C c * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) +
            ((Multiplicative.toAdd y).sum fun m c ↦
              C c * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) := by
      rw [toAdd_mul]
      exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])
    rw [hsum, alphaPerm_add]

/-- Definitional formula for `PowerSeries.finsuppToAlphaPerm`. -/
theorem finsuppToAlphaPerm_def (x : Multiplicative (ℤ →₀ ZMod 2)) :
    finsuppToAlphaPerm x =
      alphaPerm ((Multiplicative.toAdd x).sum fun m c ↦
        C c * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) := rfl

@[simp, grind =]
theorem finsuppToAlphaPerm_apply (x : ℤ →₀ ZMod 2) :
    finsuppToAlphaPerm (Multiplicative.ofAdd x) =
      alphaPerm (x.sum fun m c ↦ C c * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) := rfl

/-- The homomorphism `finsuppToAlphaPerm` is injective. -/
theorem finsuppToAlphaPerm_injective : Function.Injective finsuppToAlphaPerm := by
  intro x y hxy
  have hsum :
      ((Multiplicative.toAdd x).sum fun m c ↦
          C c * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) =
        ((Multiplicative.toAdd y).sum fun m c ↦
          C c * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) :=
    alphaPerm_injective hxy
  have hcomb :
      Finsupp.linearCombination (ZMod 2)
          (fun m : ℤ ↦ ((geomUnit (ZMod 2) ^ m : (PowerSeries (ZMod 2))ˣ) : PowerSeries (ZMod 2)))
          (Multiplicative.toAdd x) =
        Finsupp.linearCombination (ZMod 2)
          (fun m : ℤ ↦ ((geomUnit (ZMod 2) ^ m : (PowerSeries (ZMod 2))ˣ) : PowerSeries (ZMod 2)))
          (Multiplicative.toAdd y) := by
    simpa [Finsupp.linearCombination_apply, smul_eq_C_mul] using hsum
  exact Multiplicative.toAdd.injective (linearIndependent_geomUnit_zpow hcomb)

/-- The range of `finsuppToAlphaPerm` equals `geomNormalSubgroup`. -/
theorem finsuppToAlphaPerm_range : finsuppToAlphaPerm.range = geomNormalSubgroup := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
    rw [hx]
    set y := Multiplicative.toAdd x
    induction y using Finsupp.induction with
    | zero =>
      change finsuppToAlphaPerm 1 ∈ geomNormalSubgroup
      rw [map_one]
      exact geomNormalSubgroup.one_mem
    | @single_add m c f _ _ ih =>
      rw [ofAdd_add, map_mul]
      refine geomNormalSubgroup.mul_mem ?_ ih
      rw [finsuppToAlphaPerm_apply, Finsupp.sum_single_index (by simp)]
      exact Subgroup.subset_closure ⟨c, m, rfl⟩
  · rw [geomNormalSubgroup_def, Subgroup.closure_le]
    rintro g ⟨s, m, rfl⟩
    refine ⟨Multiplicative.ofAdd (Finsupp.single m s), ?_⟩
    rw [finsuppToAlphaPerm_apply, Finsupp.sum_single_index (by simp)]

/-- Group isomorphism `N ≃* Multiplicative (ℤ →₀ ZMod 2)`. -/
def geomNormalSubgroupMulEquiv :
    geomNormalSubgroup ≃* Multiplicative (ℤ →₀ ZMod 2) :=
  ((MulEquiv.ofBijective finsuppToAlphaPerm.rangeRestrict
    ⟨fun _ _ h ↦ finsuppToAlphaPerm_injective (congrArg Subtype.val h),
      finsuppToAlphaPerm.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr finsuppToAlphaPerm_range)).symm

@[simp, grind =]
theorem coe_geomNormalSubgroupMulEquiv_symm (x : Multiplicative (ℤ →₀ ZMod 2)) :
    (geomNormalSubgroupMulEquiv.symm x : (Equiv.Perm (PowerSeries (ZMod 2)))ᵐᵒᵖ) =
      finsuppToAlphaPerm x := rfl

@[simp, grind =]
theorem geomNormalSubgroupMulEquiv_symm_single_one (m : ℤ) :
    geomNormalSubgroupMulEquiv.symm (Multiplicative.ofAdd (Finsupp.single m (1 : ZMod 2))) =
      ⟨alphaPerm ↑(geomUnit (ZMod 2) ^ m), alphaPerm_zpow_mem_geomNormalSubgroup m⟩ := by
  ext
  simp [Finsupp.sum_single_index]

@[simp, grind =]
theorem geomNormalSubgroupMulEquiv_alphaPerm_zpow (m : ℤ) :
    geomNormalSubgroupMulEquiv
      ⟨alphaPerm ↑(geomUnit (ZMod 2) ^ m), alphaPerm_zpow_mem_geomNormalSubgroup m⟩ =
      Multiplicative.ofAdd (Finsupp.single m (1 : ZMod 2)) := by
  rw [← geomNormalSubgroupMulEquiv_symm_single_one m, MulEquiv.apply_symm_apply]

/-- Image of `alphaGeomProd ms` under `geomNormalSubgroupMulEquiv` as a list sum of basis vectors.
-/
theorem geomNormalSubgroupMulEquiv_alphaGeomProd (ms : List ℤ) :
    geomNormalSubgroupMulEquiv
      ⟨alphaGeomProd (R := ZMod 2) ms, alphaGeomProd_mem_geomNormalSubgroup ms⟩ =
      Multiplicative.ofAdd (ms.map fun m ↦ Finsupp.single m (1 : ZMod 2)).sum := by
  induction ms with
  | nil =>
    change geomNormalSubgroupMulEquiv 1 = 1
    exact map_one _
  | cons m ms ih =>
    have hmul :
        (⟨alphaGeomProd (R := ZMod 2) (m :: ms),
          alphaGeomProd_mem_geomNormalSubgroup (m :: ms)⟩ : geomNormalSubgroup) =
          ⟨alphaPerm ↑(geomUnit (ZMod 2) ^ m), alphaPerm_zpow_mem_geomNormalSubgroup m⟩ *
            ⟨alphaGeomProd (R := ZMod 2) ms, alphaGeomProd_mem_geomNormalSubgroup ms⟩ :=
      Subtype.ext (alphaGeomProd_cons m ms)
    rw [hmul, map_mul, geomNormalSubgroupMulEquiv_alphaPerm_zpow, ih, List.map_cons, List.sum_cons,
      ofAdd_add]

@[simp]
theorem geomNormalSubgroupMulEquiv_alphaGeomProd_of_pairwise_lt {ms : List ℤ}
    (hms : ms.Pairwise (· < ·)) :
    geomNormalSubgroupMulEquiv
      ⟨alphaGeomProd (R := ZMod 2) ms, alphaGeomProd_mem_geomNormalSubgroup ms⟩ =
      Multiplicative.ofAdd (∑ m ∈ ms.toFinset, Finsupp.single m (1 : ZMod 2)) := by
  classical
  have hnodup : ms.Nodup := hms.imp ne_of_lt |>.nodup
  rw [geomNormalSubgroupMulEquiv_alphaGeomProd,
    List.sum_toFinset (fun m ↦ Finsupp.single m (1 : ZMod 2)) hnodup]

/-- Conjugate presentation of `geomNormalSubgroup`. -/
theorem geomNormalSubgroup_eq_closure_conj :
    geomNormalSubgroup = Subgroup.closure
      {g | ∃ (s : ZMod 2) (m : ℤ),
        (muPerm (geomUnit (ZMod 2))) ^ (-m) * alphaPerm (C s * geomSeries (ZMod 2)) *
          (muPerm (geomUnit (ZMod 2))) ^ m = g} := by
  rw [geomNormalSubgroup_def]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, m, rfl⟩
    refine ⟨s, m - 1, ?_⟩
    rw [muPerm_zpow, muPerm_zpow, zpow_neg, muPerm_inv_mul_alphaPerm_mul_muPerm]
    congr 1
    have hval : geomSeries (ZMod 2) = (geomUnit (ZMod 2) : PowerSeries (ZMod 2)) := rfl
    rw [hval, mul_left_comm, ← Units.val_mul, ← zpow_add_one]
    simp
  · rintro ⟨s, m, rfl⟩
    refine ⟨s, m + 1, ?_⟩
    rw [muPerm_zpow, muPerm_zpow, zpow_neg, muPerm_inv_mul_alphaPerm_mul_muPerm]
    congr 1
    have hval : geomSeries (ZMod 2) = (geomUnit (ZMod 2) : PowerSeries (ZMod 2)) := rfl
    rw [hval, mul_left_comm, ← Units.val_mul, ← zpow_add_one]

/-- `geomNormalSubgroup` is contained in `geomGroupL (ZMod 2)`. -/
theorem geomNormalSubgroup_le_geomGroupL : geomNormalSubgroup ≤ geomGroupL (ZMod 2) := by
  rw [← geomGroupK_eq_geomGroupL, geomNormalSubgroup_eq_closure_conj, Subgroup.closure_le]
  rintro g ⟨s, m, rfl⟩
  have hmu : muPerm (geomUnit (ZMod 2)) ∈ geomGroupK (ZMod 2) :=
    Subgroup.subset_closure (Or.inl rfl)
  have ha : alphaPerm (C s * geomSeries (ZMod 2)) ∈ geomGroupK (ZMod 2) :=
    Subgroup.subset_closure (Or.inr ⟨s, rfl⟩)
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hmu (-m)) ha)
    (Subgroup.zpow_mem _ hmu m)

private theorem muPerm_mul_alphaPerm_mul_muPerm_inv {R : Type*} [CommRing R]
    (u : (PowerSeries R)ˣ) (h : PowerSeries R) :
    muPerm u * alphaPerm h * (muPerm u)⁻¹ = alphaPerm ((↑u⁻¹ : PowerSeries R) * h) := by
  rw [muPerm_inv]
  simpa only [inv_inv] using muPerm_inv_mul_alphaPerm_mul_muPerm u⁻¹ h

/-- `geomNormalSubgroup` is a normal subgroup of `geomGroupL (ZMod 2)`. -/
instance instNormalGeomNormalSubgroupOf :
    (geomNormalSubgroup.subgroupOf (geomGroupL (ZMod 2))).Normal := by
  rw [Subgroup.normal_subgroupOf_iff geomNormalSubgroup_le_geomGroupL]
  intro h k hh hk
  rw [← geomGroupK_eq_geomGroupL, geomGroupK_def] at hk
  have hconj :
      ∀ k ∈ Subgroup.closure
        ({muPerm (geomUnit (ZMod 2))} ∪
          Set.range fun s : ZMod 2 ↦ alphaPerm (C s * geomSeries (ZMod 2))),
        (∀ x ∈ geomNormalSubgroup, k * x * k⁻¹ ∈ geomNormalSubgroup) ∧
          (∀ x ∈ geomNormalSubgroup, k⁻¹ * x * k ∈ geomNormalSubgroup) := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | ⟨s, rfl⟩
      · constructor
        · intro x hx
          induction hx using Subgroup.closure_induction with
          | mem y hy =>
            rcases hy with ⟨s, m, rfl⟩
            have hstep :
                muPerm (geomUnit (ZMod 2)) *
                    alphaPerm (C s * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) *
                    (muPerm (geomUnit (ZMod 2)))⁻¹ =
                  alphaPerm (C s * (↑(geomUnit (ZMod 2) ^ (m - 1)) : PowerSeries (ZMod 2))) := by
              rw [muPerm_mul_alphaPerm_mul_muPerm_inv, mul_left_comm, ← Units.val_mul,
                ← zpow_neg_one, ← zpow_add, neg_add_eq_sub]
            rw [hstep]
            exact Subgroup.subset_closure ⟨s, m - 1, rfl⟩
          | one =>
            rw [mul_one, mul_inv_cancel]
            exact geomNormalSubgroup.one_mem
          | mul a b _ _ ha hb =>
            have hmul :
                muPerm (geomUnit (ZMod 2)) * (a * b) * (muPerm (geomUnit (ZMod 2)))⁻¹ =
                  (muPerm (geomUnit (ZMod 2)) * a * (muPerm (geomUnit (ZMod 2)))⁻¹) *
                    (muPerm (geomUnit (ZMod 2)) * b * (muPerm (geomUnit (ZMod 2)))⁻¹) := by
              simp only [mul_assoc, inv_mul_cancel_left]
            rw [hmul]
            exact geomNormalSubgroup.mul_mem ha hb
          | inv a _ ha =>
            have hinv :
                muPerm (geomUnit (ZMod 2)) * a⁻¹ * (muPerm (geomUnit (ZMod 2)))⁻¹ =
                  (muPerm (geomUnit (ZMod 2)) * a * (muPerm (geomUnit (ZMod 2)))⁻¹)⁻¹ := by
              simp only [mul_inv_rev, inv_inv, mul_assoc]
            rw [hinv]
            exact geomNormalSubgroup.inv_mem ha
        · intro x hx
          induction hx using Subgroup.closure_induction with
          | mem y hy =>
            rcases hy with ⟨s, m, rfl⟩
            have hstep :
                (muPerm (geomUnit (ZMod 2)))⁻¹ *
                    alphaPerm (C s * (↑(geomUnit (ZMod 2) ^ m) : PowerSeries (ZMod 2))) *
                    muPerm (geomUnit (ZMod 2)) =
                  alphaPerm (C s * (↑(geomUnit (ZMod 2) ^ (m + 1)) : PowerSeries (ZMod 2))) := by
              rw [muPerm_inv, muPerm_inv_mul_alphaPerm_mul_muPerm, mul_left_comm, ← Units.val_mul,
                ← zpow_one_add, add_comm 1 m]
            rw [hstep]
            exact Subgroup.subset_closure ⟨s, m + 1, rfl⟩
          | one =>
            rw [mul_one, inv_mul_cancel]
            exact geomNormalSubgroup.one_mem
          | mul a b _ _ ha hb =>
            have hmul :
                (muPerm (geomUnit (ZMod 2)))⁻¹ * (a * b) * muPerm (geomUnit (ZMod 2)) =
                  ((muPerm (geomUnit (ZMod 2)))⁻¹ * a * muPerm (geomUnit (ZMod 2))) *
                    ((muPerm (geomUnit (ZMod 2)))⁻¹ * b * muPerm (geomUnit (ZMod 2))) := by
              simp only [mul_assoc, mul_inv_cancel_left]
            rw [hmul]
            exact geomNormalSubgroup.mul_mem ha hb
          | inv a _ ha =>
            have hinv :
                (muPerm (geomUnit (ZMod 2)))⁻¹ * a⁻¹ * muPerm (geomUnit (ZMod 2)) =
                  ((muPerm (geomUnit (ZMod 2)))⁻¹ * a * muPerm (geomUnit (ZMod 2)))⁻¹ := by
              simp only [mul_inv_rev, inv_inv, mul_assoc]
            rw [hinv]
            exact geomNormalSubgroup.inv_mem ha
      · have hs : alphaPerm (C s * geomSeries (ZMod 2)) ∈ geomNormalSubgroup :=
          Subgroup.subset_closure ⟨s, 1, by simp⟩
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · exact geomNormalSubgroup.mul_mem (geomNormalSubgroup.mul_mem hs hx)
            (geomNormalSubgroup.inv_mem hs)
        · exact geomNormalSubgroup.mul_mem (geomNormalSubgroup.mul_mem
            (geomNormalSubgroup.inv_mem hs) hx) hs
    | one =>
      exact ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
    | mul a b _ _ ha hb =>
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have : a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by
          simp only [mul_inv_rev, mul_assoc]
        rw [this]
        exact ha.1 _ (hb.1 _ hx)
      · have : (a * b)⁻¹ * x * (a * b) = b⁻¹ * (a⁻¹ * x * a) * b := by
          simp only [mul_inv_rev, mul_assoc]
        rw [this]
        exact hb.2 _ (ha.2 _ hx)
    | inv a _ ha =>
      exact ⟨fun x hx ↦ by simpa using ha.2 x hx, fun x hx ↦ by simpa using ha.1 x hx⟩
  exact (hconj k hk).1 h hh

/-- The cyclic subgroup `⟨μ[(1 - X)⁻¹]⟩` is contained in `geomGroupL (ZMod 2)`. -/
theorem zpowers_muPerm_le_geomGroupL :
    Subgroup.zpowers (muPerm (geomUnit (ZMod 2))) ≤ geomGroupL (ZMod 2) := by
  rw [Subgroup.zpowers_le, muPerm_geomUnit_eq_alphaMuPerm_zero]
  exact Subgroup.subset_closure ⟨0, rfl⟩

/-- The cyclic subgroup `⟨μ[(1 - X)⁻¹]⟩` is not normal in `geomGroupL (ZMod 2)`. -/
theorem not_normal_zpowers_muPerm_subgroupOf :
    ¬((Subgroup.zpowers (muPerm (geomUnit (ZMod 2)))).subgroupOf (geomGroupL (ZMod 2))).Normal := by
  intro hnorm
  have hmem_f : alphaPerm (geomSeries (ZMod 2)) ∈ geomGroupL (ZMod 2) := by
    rw [← geomGroupK_eq_geomGroupL]
    have h1 : alphaPerm (C (1 : ZMod 2) * geomSeries (ZMod 2)) ∈ geomGroupK (ZMod 2) :=
      Subgroup.subset_closure (Or.inr ⟨1, rfl⟩)
    simpa using h1
  have hconj :
      alphaPerm (geomSeries (ZMod 2)) * muPerm (geomUnit (ZMod 2)) *
          (alphaPerm (geomSeries (ZMod 2)))⁻¹ ∈
        Subgroup.zpowers (muPerm (geomUnit (ZMod 2))) :=
    (Subgroup.normal_subgroupOf_iff zpowers_muPerm_le_geomGroupL).mp hnorm
      (muPerm (geomUnit (ZMod 2))) (alphaPerm (geomSeries (ZMod 2)))
      (Subgroup.mem_zpowers _) hmem_f
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
  have h0 := congrArg (fun p ↦ (MulOpposite.unop p) 0) hk
  rw [muPerm_zpow] at h0
  simp only [unop_muPerm_apply, mul_zero, Equiv.Perm.mul_apply, MulOpposite.unop_mul,
    alphaPerm_neg, unop_alphaPerm_apply, add_zero] at h0
  have hcoeff1 := congrArg (coeff 1) h0
  have hbad : (0 : ZMod 2) = -1 + (1 * 1 + 1 * 1) := by
    simpa [map_zero, coeff_add_eq, map_neg, coeff_one_mul, ← coeff_zero_eq_constantCoeff_apply,
      geomUnitOf_val, coeff_geomSeriesOf] using hcoeff1
  revert hbad
  decide

/-- Conjugation of `alphaPerm h` by integer powers of `μ[(1 - X)⁻¹]`. -/
theorem muPerm_zpow_mul_alphaPerm_mul_neg {R : Type*} [CommRing R] (n : ℤ) (h : PowerSeries R) :
    muPerm (geomUnit R ^ n) * alphaPerm h * muPerm (geomUnit R ^ (-n)) =
      alphaPerm ((↑(geomUnit R ^ (-n)) : PowerSeries R) * h) := by
  have heq : muPerm (geomUnit R ^ n) = muPerm ((geomUnit R ^ (-n))⁻¹) := by
    rw [← zpow_neg, neg_neg]
  rw [heq, muPerm_inv_mul_alphaPerm_mul_muPerm]

/-- Conjugation of `alphaGeomProd ns` by `μ[(1 - X)⁻¹]^κ` shifts every exponent by `-κ`. -/
theorem muPerm_zpow_mul_alphaGeomProd_mul_neg {R : Type*} [CommRing R] (κ : ℤ) (ns : List ℤ) :
    muPerm (geomUnit R ^ κ) * alphaGeomProd (R := R) ns * muPerm (geomUnit R ^ (-κ)) =
      alphaGeomProd (R := R) (ns.map (· - κ)) := by
  induction ns with
  | nil =>
    simp [← muPerm_mul]
  | cons n ns ih =>
    calc
      muPerm (geomUnit R ^ κ) * alphaGeomProd (R := R) (n :: ns) * muPerm (geomUnit R ^ (-κ))
        = (muPerm (geomUnit R ^ κ) * alphaPerm ↑(geomUnit R ^ n) * muPerm (geomUnit R ^ (-κ))) *
            (muPerm (geomUnit R ^ κ) * alphaGeomProd (R := R) ns *
              muPerm (geomUnit R ^ (-κ))) := by
          rw [alphaGeomProd_cons]
          have hmid : muPerm (geomUnit R ^ (-κ)) * muPerm (geomUnit R ^ κ) = 1 := by
            rw [← muPerm_mul, ← zpow_add, neg_add_cancel, zpow_zero, muPerm_one]
          calc
            muPerm (geomUnit R ^ κ) * (alphaPerm ↑(geomUnit R ^ n) * alphaGeomProd (R := R) ns) *
                muPerm (geomUnit R ^ (-κ))
              = muPerm (geomUnit R ^ κ) * alphaPerm ↑(geomUnit R ^ n) *
                  (muPerm (geomUnit R ^ (-κ)) * muPerm (geomUnit R ^ κ)) *
                  alphaGeomProd (R := R) ns * muPerm (geomUnit R ^ (-κ)) := by
                simp only [hmid, mul_one, mul_assoc]
            _ = (muPerm (geomUnit R ^ κ) * alphaPerm ↑(geomUnit R ^ n) *
                    muPerm (geomUnit R ^ (-κ))) *
                  (muPerm (geomUnit R ^ κ) * alphaGeomProd (R := R) ns *
                    muPerm (geomUnit R ^ (-κ))) := by
                simp only [mul_assoc]
      _ = alphaPerm ↑(geomUnit R ^ (n - κ)) * alphaGeomProd (R := R) (ns.map (· - κ)) := by
          rw [muPerm_zpow_mul_alphaPerm_mul_neg, ih, ← Units.val_mul, ← zpow_add, neg_add_eq_sub]
      _ = alphaGeomProd (R := R) ((n :: ns).map (· - κ)) := by
          simp

end PowerSeries

end Papers.arxiv_2202_04107
