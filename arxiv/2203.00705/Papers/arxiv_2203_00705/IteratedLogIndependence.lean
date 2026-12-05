module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy R. Magid, "The Complete Picard Vessiot
   Closure", arXiv:2203.00705 (arXiv:2203.00705v1), https://arxiv.org/abs/2203.00705. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00705.IteratedPicardVessiot
public import PaperLib.FieldTheory.RatFunc.Derivative

import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Canonical Rational Function Derivation and Full Algebraic Independence

Formalization of the canonical derivation $t' = 1$ on $F = C(t)$ (`ratFuncDeriv`), its
algebraically closed constant subfield $C$, and the Kolchin--Ostrowski-style full algebraic
independence of $(y, \{z_a \mid a \in C\})$ satisfying $y' = t^{-1}$ and
$z_a' = ((y + a) t)^{-1}$ over $C(t)$ in any no-new-constants differential extension, in Lean with
standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».ratFuncDeriv`, `Papers.«arxiv-2203.00705».ratFuncConstEquiv`,
  `Papers.«arxiv-2203.00705».isAlgClosed_constantSubfield_ratFuncDeriv`: canonical `ℤ`-derivation
  on `RatFunc C` with `t' = 1`, isomorphism of its constant subfield with `C`, and algebraic
  closure when `IsAlgClosed C`.
- `Papers.«arxiv-2203.00705».transcendental_of_deriv_eq_inv_X`: transcendence of any primitive
  element `y` with `D y = t⁻¹` over `RatFunc C`.
- `Papers.«arxiv-2203.00705».algebraicIndependent_log_iterated`: full algebraic independence of
  `Option.elim y z : Option C → Ω` over `RatFunc C` whenever `D y = t⁻¹` and
  `D (z a) = ((y + a) * t)⁻¹` in a no-new-constants extension.

## Source correspondence

Corresponds to the rational-function differential base and full algebraic independence backbone of
Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`), Section 4
(`\label{S:example}`).
-/

@[expose] public section

open scoped Polynomial IntermediateField

namespace Papers.arxiv_2203_00705

attribute [local instance 2000] Ring.toIntAlgebra

/-! ### Part 1: Canonical derivation `t' = 1` on `RatFunc C` and its constant subfield -/

section RatFuncDeriv

/-- The canonical `ℤ`-derivation on `RatFunc C` extending `0` on `C` with `t' = 1`, defined from
`RatFunc.deriv` with `Ring.toIntAlgebra (RatFunc C)` scalars so it unifies directly with generic
`Derivation ℤ F F` differential-field APIs. -/
noncomputable def ratFuncDeriv (C : Type*) [Field C] : Derivation ℤ (RatFunc C) (RatFunc C) where
  toFun := RatFunc.deriv
  map_add' := RatFunc.deriv_add
  map_smul' n f := by
    change RatFunc.deriv (n • f) = n • RatFunc.deriv f
    exact RatFunc.deriv_zsmul n f
  map_one_eq_zero' := RatFunc.deriv_one
  leibniz' f g := by
    change RatFunc.deriv (f * g) = f * RatFunc.deriv g + g * RatFunc.deriv f
    rw [RatFunc.deriv_mul]; ring

/-- Definitional evaluation formula for `ratFuncDeriv C`. -/
@[simp, grind =]
theorem ratFuncDeriv_apply {C : Type*} [Field C] (f : RatFunc C) :
    ratFuncDeriv C f = RatFunc.deriv f := rfl

/-- `ratFuncDeriv C` sends `RatFunc.X` to `1`. -/
theorem ratFuncDeriv_X (C : Type*) [Field C] :
    ratFuncDeriv C (RatFunc.X : RatFunc C) = 1 :=
  RatFunc.deriv_X

/-- `ratFuncDeriv C` annihilates constant rational functions `RatFunc.C c`. -/
theorem ratFuncDeriv_C {C : Type*} [Field C] (c : C) :
    ratFuncDeriv C (RatFunc.C c) = 0 :=
  RatFunc.deriv_C c

/-- Over a characteristic-zero field `C`, the constant subfield of `ratFuncDeriv C` consists
precisely of the image of `RatFunc.C`. -/
theorem mem_constantSubfield_ratFuncDeriv_iff {C : Type*} [Field C] [CharZero C]
    {f : RatFunc C} :
    f ∈ (ratFuncDeriv C).constantSubfield ↔ ∃ c : C, f = RatFunc.C c := by
  rw [Derivation.mem_constantSubfield_iff, ratFuncDeriv_apply]
  exact RatFunc.deriv_eq_zero_iff f

/-- Canonical ring equivalence `C ≃+* (ratFuncDeriv C).constantSubfield` over char-0. -/
noncomputable def ratFuncConstEquiv (C : Type*) [Field C] [CharZero C] :
    C ≃+* (ratFuncDeriv C).constantSubfield :=
  RingEquiv.ofBijective
    (RingHom.codRestrict RatFunc.C (ratFuncDeriv C).constantSubfield fun c =>
      mem_constantSubfield_ratFuncDeriv_iff.mpr ⟨c, rfl⟩)
    ⟨fun _ _ h => RatFunc.C_injective (congrArg Subtype.val h), fun x => by
      obtain ⟨c, hc⟩ := mem_constantSubfield_ratFuncDeriv_iff.mp x.2
      exact ⟨c, Subtype.ext hc.symm⟩⟩

/-- Coercion of `ratFuncConstEquiv C c` to `RatFunc C` is `RatFunc.C c`. -/
@[simp, grind =]
theorem coe_ratFuncConstEquiv {C : Type*} [Field C] [CharZero C] (c : C) :
    (ratFuncConstEquiv C c : RatFunc C) = RatFunc.C c := rfl

/-- If `C` is algebraically closed of characteristic zero, then `(ratFuncDeriv C).constantSubfield`
is algebraically closed. -/
theorem isAlgClosed_constantSubfield_ratFuncDeriv (C : Type*) [Field C] [CharZero C]
    [IsAlgClosed C] : IsAlgClosed (ratFuncDeriv C).constantSubfield := by
  let e := ratFuncConstEquiv C
  exact ⟨fun p => by
    simpa [Polynomial.map_map] using
      IsAlgClosed.splits_domain (f := e.toRingHom) (p.map e.symm.toRingHom)⟩

end RatFuncDeriv

/-! ### Part 2: Algebraic independence of `(y, {z_a | a ∈ C})` via Kolchin--Ostrowski -/

section AlgebraicIndependenceSection

private lemma ratFunc_inv_X_ne_deriv {C : Type*} [Field C] [CharZero C] (u : RatFunc C) :
    ratFuncDeriv C u ≠ (RatFunc.X : RatFunc C)⁻¹ := by
  intro h
  have h1 : RatFunc.deriv (RatFunc.X : RatFunc C) / RatFunc.X = RatFunc.deriv u := by
    rw [RatFunc.deriv_X, one_div, ← ratFuncDeriv_apply, h]
  obtain ⟨c, rfl⟩ := RatFunc.exists_C_of_deriv_div_eq_deriv RatFunc.X_ne_zero h1
  rw [ratFuncDeriv_C] at h
  exact inv_ne_zero RatFunc.X_ne_zero h.symm

/-- Generic primitive transcendence criterion: in any differential extension `(Ω, D_Ω)`
of a characteristic-zero differential field `(K, D_K)`, if `D_Ω x ∈ K` is not in the range of `D_K`,
then `x` is transcendental over `K`. -/
private lemma transcendental_of_deriv_mem_not_range {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] {D_K : Derivation ℤ K K} {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension D_K D_Ω) {x : Ω} {α : K}
    (hx : D_Ω x = algebraMap K Ω α) (hα : α ∉ Set.range D_K) :
    Transcendental K x := by
  intro halg
  let p := minpoly K x
  have hp_ne : p ≠ 0 := minpoly.ne_zero halg.isIntegral
  have hp_irred : Irreducible p := minpoly.irreducible halg.isIntegral
  have hp_deg : 0 < p.natDegree := minpoly.natDegree_pos halg.isIntegral
  have hp_monic : p.Monic := minpoly.monic halg.isIntegral
  have hsep : p.Separable := PerfectField.separable_of_irreducible hp_irred
  have hev := Derivation.apply_aeval_eq_polyMapCoeffs D_K D_Ω h_ext x p
  rw [minpoly.aeval, map_zero, hx] at hev
  have hdeg_map : (D_K.polyMapCoeffs p).degree < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp_ne, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Derivation.coeff_polyMapCoeffs]
    rcases lt_or_eq_of_le hm with hgt | rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    · rw [show p.coeff p.natDegree = 1 from hp_monic.leadingCoeff, Derivation.map_one_eq_zero]
  let q : K[X] := D_K.polyMapCoeffs p + Polynomial.C α * Polynomial.derivative p
  have hq_aeval : Polynomial.aeval x q = 0 := by
    simp only [q, map_add, map_mul, Polynomial.aeval_C]
    rw [mul_comm (algebraMap K Ω α), ← hev]
  have hq_deg : q.degree < p.degree := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hdeg_map ?_)
    have h1 : (Polynomial.C α * Polynomial.derivative p).degree ≤
        (Polynomial.C α).degree + (Polynomial.derivative p).degree := Polynomial.degree_mul_le _ _
    have h2 : (Polynomial.C α).degree + (Polynomial.derivative p).degree ≤
        (Polynomial.derivative p).degree := add_le_of_nonpos_left Polynomial.degree_C_le
    exact (h1.trans h2).trans_lt (Polynomial.degree_derivative_lt hp_ne)
  have hq_zero : q = 0 := by
    by_contra hq_ne
    have hdvd : p ∣ q := minpoly.dvd K x hq_aeval
    have hle := Polynomial.degree_le_of_dvd hdvd hq_ne
    exact not_lt_of_ge hle hq_deg
  have hcoeff := congrArg (fun f : K[X] => f.coeff (p.natDegree - 1)) hq_zero
  simp only [q, Polynomial.coeff_add, Derivation.coeff_polyMapCoeffs, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega,
    show p.coeff p.natDegree = 1 from hp_monic.leadingCoeff,
    Polynomial.coeff_zero] at hcoeff
  have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
    have h1 : (p.natDegree - 1 + 1 : ℕ) = p.natDegree := by omega
    exact_mod_cast h1
  have hd_ne : (p.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_deg.ne'
  refine hα ⟨-p.coeff (p.natDegree - 1) / (p.natDegree : K), ?_⟩
  rw [D_K.leibniz_div_const _ _ (D_K.map_natCast p.natDegree), map_neg, smul_eq_mul,
    show D_K (p.coeff (p.natDegree - 1)) = -(α * (p.natDegree : K)) by
      rw [hcast] at hcoeff; linear_combination hcoeff]
  field_simp [hd_ne]

/-- Any element `y : Ω` with `D_Ω y = t_Ω⁻¹` in a differential extension of
`(RatFunc C, ratFuncDeriv C)` (over characteristic zero) is transcendental over `RatFunc C`. -/
theorem transcendental_of_deriv_eq_inv_X {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) :
    Transcendental (RatFunc C) y := by
  refine transcendental_of_deriv_mem_not_range h_ext (hx := by rw [hy, map_inv₀]) ?_
  rintro ⟨u, hu⟩
  exact ratFunc_inv_X_ne_deriv u hu

/-- In a differential extension `(Ω, D_Ω)` of a characteristic-zero differential field `(K, D_K)`,
any primitive element `x` with `D_Ω x = algebraMap K Ω α` satisfies: if `x` is algebraic over `K`,
then `α ∈ Set.range D_K` (contrapositive of `transcendental_of_deriv_mem_not_range`). -/
private lemma exists_deriv_eq_of_isAlgebraic_primitive {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] {D_K : Derivation ℤ K K} {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension D_K D_Ω) {x : Ω} {α : K}
    (hx : D_Ω x = algebraMap K Ω α) (halg : IsAlgebraic K x) :
    ∃ u : K, D_K u = α := by
  by_contra hnot
  exact transcendental_of_deriv_mem_not_range h_ext hx hnot halg

/-- Single-step primitive descent in `RatFunc M`: if `(M, D_M)` is a characteristic-zero
differential field, `D_R : Derivation ℤ (RatFunc M) (RatFunc M)` extends `D_M` with
`D_R RatFunc.X = algebraMap M (RatFunc M) β` (`β : M`), and `(RatFunc M, D_R)` has no new
constants over `(M, D_M)`, then whenever `u : RatFunc M` satisfies
`D_R u = algebraMap M (RatFunc M) γ` (`γ : M`), there exist `c : D_M.constantSubfield` and
`v : M` such that `D_M v + (c : M) * β = γ`. -/
private lemma primRatFunc_deriv_mem_base {M : Type*} [Field M] [CharZero M]
    {D_M : Derivation ℤ M M} {D_R : Derivation ℤ (RatFunc M) (RatFunc M)}
    (h_ext : IsDiffExtension D_M D_R)
    (h_nnc : Derivation.HasNoNewConstants D_M D_R)
    {β γ : M} (hX : D_R RatFunc.X = algebraMap M (RatFunc M) β)
    {u : RatFunc M} (hu : D_R u = algebraMap M (RatFunc M) γ) :
    ∃ c : D_M.constantSubfield, ∃ v : M, D_M v + (c : M) * β = γ := by
  have hβ_not_range : ∀ v : M, D_M v ≠ β := by
    intro v hv
    let w : RatFunc M := RatFunc.X - algebraMap M (RatFunc M) v
    have hw : w ∈ D_R.constantSubring := by
      rw [Derivation.mem_constantSubring_iff]
      dsimp [w]
      rw [map_sub, hX, ← RatFunc.algebraMap_eq_C, h_ext, hv, sub_self]
    obtain ⟨c₀, _, hc₀⟩ := h_nnc w hw
    have hX_eq : (RatFunc.X : RatFunc M) = RatFunc.C (c₀ + v) := by
      have hc₀' : RatFunc.C c₀ = RatFunc.X - RatFunc.C v := by
        simpa [w, RatFunc.algebraMap_eq_C] using hc₀
      rw [map_add, hc₀', sub_add_cancel]
    have hdeg := congrArg (fun f : RatFunc M => f.num.natDegree) hX_eq
    rw [RatFunc.num_X, RatFunc.num_C, Polynomial.natDegree_X, Polynomial.natDegree_C] at hdeg
    exact one_ne_zero hdeg
  have hDR_alg : ∀ p : M[X], D_R (algebraMap M[X] (RatFunc M) p) =
      algebraMap M[X] (RatFunc M) (D_M.primPolyDerivation β p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, hp₁, hp₂]
    | monomial n m =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, D_R.leibniz,
        D_R.leibniz_pow, nsmul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hC : D_R (algebraMap M[X] (RatFunc M) (Polynomial.C m)) =
          algebraMap M[X] (RatFunc M) (Polynomial.C (D_M m)) := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply M M[X] (RatFunc M),
          h_ext, IsScalarTower.algebraMap_apply M M[X] (RatFunc M), Polynomial.algebraMap_eq]
      rw [RatFunc.algebraMap_X, hX, hC]
      have h1 : D_M.primPolyDerivation β (Polynomial.C m * Polynomial.X ^ n) =
          Polynomial.C (D_M m) * Polynomial.X ^ n +
            Polynomial.C m * ((n : M[X]) * Polynomial.X ^ (n - 1) * Polynomial.C β) := by
        rw [(D_M.primPolyDerivation β).leibniz, (D_M.primPolyDerivation β).leibniz_pow,
          Derivation.primPolyDerivation_C, Derivation.primPolyDerivation_X,
          smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
        ring
      rw [h1]
      simp only [map_add, map_mul, map_pow, map_natCast, RatFunc.algebraMap_X,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply M M[X] (RatFunc M)]
      ring
  let p : M[X] := u.num
  let q : M[X] := u.denom
  have hq_ne : q ≠ 0 := u.denom_ne_zero
  have hq_monic : q.Monic := u.monic_denom
  have hpq : IsCoprime p q := u.isCoprime_num_denom
  have hquot : algebraMap M[X] (RatFunc M)
      ((D_M.primPolyDerivation β p) * q - p * (D_M.primPolyDerivation β q)) =
      algebraMap M[X] (RatFunc M) (Polynomial.C γ * q ^ 2) := by
    have hD_div := congrArg D_R u.num_div_denom.symm
    rw [D_R.leibniz_div, smul_eq_mul, smul_eq_mul, hDR_alg p, hDR_alg q, hu] at hD_div
    have hq_rf : algebraMap M[X] (RatFunc M) q ≠ 0 := RatFunc.algebraMap_ne_zero hq_ne
    have hmul := congrArg (· * (algebraMap M[X] (RatFunc M) q) ^ 2) hD_div
    have hL : (algebraMap M (RatFunc M) γ) * (algebraMap M[X] (RatFunc M) q) ^ 2 =
        algebraMap M[X] (RatFunc M) (Polynomial.C γ * q ^ 2) := by
      rw [map_mul, map_pow, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply M M[X] (RatFunc M)]
    have hR : ((algebraMap M[X] (RatFunc M) q)⁻¹ ^ 2 *
          (algebraMap M[X] (RatFunc M) q *
            algebraMap M[X] (RatFunc M) (D_M.primPolyDerivation β p) -
          algebraMap M[X] (RatFunc M) p *
            algebraMap M[X] (RatFunc M) (D_M.primPolyDerivation β q))) *
          (algebraMap M[X] (RatFunc M) q) ^ 2 =
        algebraMap M[X] (RatFunc M)
          ((D_M.primPolyDerivation β p) * q - p * (D_M.primPolyDerivation β q)) := by
      have hq2 : (algebraMap M[X] (RatFunc M) q) ^ 2 ≠ 0 := pow_ne_zero 2 hq_rf
      field_simp [hq2]
      rw [map_sub, map_mul, map_mul]
      ring
    have hmul' : algebraMap M[X] (RatFunc M) (Polynomial.C γ * q ^ 2) =
        ((algebraMap M[X] (RatFunc M) q)⁻¹ ^ 2 *
          (algebraMap M[X] (RatFunc M) q *
            algebraMap M[X] (RatFunc M) (D_M.primPolyDerivation β p) -
          algebraMap M[X] (RatFunc M) p *
            algebraMap M[X] (RatFunc M) (D_M.primPolyDerivation β q))) *
          (algebraMap M[X] (RatFunc M) q) ^ 2 := by
      simpa only [smul_eq_mul, hL] using hmul
    exact (hmul'.trans hR).symm
  have hpoly : (D_M.primPolyDerivation β p) * q - p * (D_M.primPolyDerivation β q) =
      Polynomial.C γ * q ^ 2 :=
    RatFunc.algebraMap_injective M hquot
  have hq_dvd_q' : q ∣ D_M.primPolyDerivation β q := by
    have hq_dvd_mul : q ∣ p * D_M.primPolyDerivation β q := by
      have hsub : p * D_M.primPolyDerivation β q =
          (D_M.primPolyDerivation β p - Polynomial.C γ * q) * q := by
        linear_combination -hpoly
      rw [hsub]
      exact dvd_mul_left q _
    exact hpq.symm.dvd_of_dvd_mul_left hq_dvd_mul
  have hsimp : (D_M.primPolyDerivation β).IsSimpleDifferentialRing :=
    ((Derivation.primPoly_tfae D_M β).out 2 1).mp hβ_not_range
  let I : Ideal M[X] := Ideal.span {q}
  have hI_diff : I.IsDifferential (D_M.primPolyDerivation β) := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [(D_M.primPolyDerivation β).leibniz, smul_eq_mul, smul_eq_mul]
    obtain ⟨s, hs⟩ := hq_dvd_q'
    refine Ideal.mem_span_singleton.mpr ⟨D_M.primPolyDerivation β r + r * s, ?_⟩
    rw [hs]
    ring
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have hq_mem : q ∈ (⊥ : Ideal M[X]) := hbot ▸ Ideal.subset_span (Set.mem_singleton q)
    exact hq_ne (Ideal.mem_bot.mp hq_mem)
  have hI_top : I = ⊤ := (hsimp.eq_bot_or_eq_top hI_diff).resolve_left hI_ne_bot
  have h1_mem : (1 : M[X]) ∈ I := hI_top ▸ Submodule.mem_top
  have hq_dvd_one : q ∣ 1 := Ideal.mem_span_singleton.mp h1_mem
  have hq_unit : IsUnit q := isUnit_of_dvd_one hq_dvd_one
  have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic
    (Polynomial.natDegree_eq_zero_of_isUnit hq_unit)
  have hp_deriv : D_M.primPolyDerivation β p = Polynomial.C γ := by
    simpa [hq_one] using hpoly
  have hp_deg : p.natDegree ≤ 1 := by
    by_contra hgt
    let d := p.natDegree
    have hd2 : 2 ≤ d := by omega
    have hlead : p.coeff d ≠ 0 := by
      have hp_ne : p ≠ 0 := fun hp0 => by
        have : p.natDegree = 0 := by rw [hp0, Polynomial.natDegree_zero]
        omega
      exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    have hcd := congrArg (fun f : M[X] => f.coeff d) hp_deriv
    simp only [Derivation.coeff_primPolyDerivation,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d), mul_zero, add_zero,
      Polynomial.coeff_C, show d ≠ 0 by omega, ↓reduceIte] at hcd
    have hcd1 := congrArg (fun f : M[X] => f.coeff (d - 1)) hp_deriv
    simp only [Derivation.coeff_primPolyDerivation, show d - 1 + 1 = d by omega,
      Polynomial.coeff_C, show d - 1 ≠ 0 by omega, ↓reduceIte] at hcd1
    have hd_ne : (d : M) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : D_M ((d : M) * p.coeff d) = 0 := by
      rw [D_M.leibniz, D_M.map_natCast, hcd, smul_eq_mul, smul_eq_mul]
      simp
    refine hβ_not_range (-p.coeff (d - 1) / ((d : M) * p.coeff d)) ?_
    rw [D_M.leibniz_div_const _ _ h1, map_neg, smul_eq_mul,
      show D_M (p.coeff (d - 1)) = -(β * (d : M) * p.coeff d) by linear_combination hcd1]
    field_simp [hd_ne, hlead]
  have hc1 : D_M (p.coeff 1) = 0 := by
    have h := congrArg (fun f : M[X] => f.coeff 1) hp_deriv
    have h2 : p.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simpa [Derivation.coeff_primPolyDerivation, h2] using h
  refine ⟨⟨p.coeff 1, Derivation.mem_constantSubfield_iff.mpr hc1⟩, p.coeff 0, ?_⟩
  have h0 := congrArg (fun f : M[X] => f.coeff 0) hp_deriv
  simp only [Derivation.coeff_primPolyDerivation, zero_add, Nat.cast_one, mul_one,
    Polynomial.coeff_C_zero] at h0
  linear_combination h0

/-- Transporting `primRatFunc_deriv_mem_base` to any transcendental primitive extension
`K⟮x⟯` of a characteristic-zero differential field `(K, D_K)` inside `(Ω, D_Ω)`. -/
private lemma deriv_mem_base_of_transcendental_primitive {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] {D_K : Derivation ℤ K K} {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension D_K D_Ω) (h_nnc : Derivation.HasNoNewConstants D_K D_Ω)
    {x : Ω} (hx_tr : Transcendental K x) {β : K}
    (hx_der : D_Ω x = algebraMap K Ω β) {γ : K} {w : Ω} (hw_mem : w ∈ K⟮x⟯)
    (hw_der : D_Ω w = algebraMap K Ω γ) :
    ∃ c : D_K.constantSubfield, ∃ v : K, D_K v + (c : K) * β = γ := by
  let e : RatFunc K ≃ₐ[K] K⟮x⟯ := RatFunc.algEquivOfTranscendental x hx_tr
  have hbot : (⊥ : IntermediateField K Ω).IsDifferentialIntermediateField D_Ω :=
    IntermediateField.isDifferentialIntermediateField_bot h_ext
  have hKx_eq : K⟮x⟯ =
      IntermediateField.adjoin K (((⊥ : IntermediateField K Ω) : Set Ω) ∪ {x}) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.subset_adjoin K _ (Or.inr rfl)
    · rintro z (hz | hzx)
      · obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp hz
        exact K⟮x⟯.algebraMap_mem k
      · rw [hzx]
        exact IntermediateField.mem_adjoin_simple_self K x
  have hKx_diff : K⟮x⟯.IsDifferentialIntermediateField D_Ω := by
    rw [hKx_eq]
    exact Derivation.isDifferential_adjoin_of_isPrimitive hbot
      ⟨algebraMap K (⊥ : IntermediateField K Ω) β, by
        change algebraMap (⊥ : IntermediateField K Ω) Ω
            (algebraMap K (⊥ : IntermediateField K Ω) β) = D_Ω x
        rw [← IsScalarTower.algebraMap_apply K (⊥ : IntermediateField K Ω) Ω]
        exact hx_der.symm⟩
  let D_Kx : Derivation ℤ K⟮x⟯ K⟮x⟯ := hKx_diff.restrictDerivation
  let D_R : Derivation ℤ (RatFunc K) (RatFunc K) :=
    @Derivation.mk ℤ (RatFunc K) (RatFunc K) _ _ _ (Ring.toIntAlgebra (RatFunc K))
      Semiring.toModule (AddCommGroup.toIntModule (RatFunc K))
      { toFun := fun f => e.symm (D_Kx (e f))
        map_add' := fun f g => by rw [map_add, D_Kx.map_add, map_add]
        map_smul' := fun n f => by
          change e.symm (D_Kx (e (n • f))) = n • e.symm (D_Kx (e f))
          rw [map_zsmul, D_Kx.map_smul, map_zsmul] }
      (by simp [D_Kx.map_one_eq_zero])
      (fun f g => by
        change e.symm (D_Kx (e (f * g))) = f * e.symm (D_Kx (e g)) + g * e.symm (D_Kx (e f))
        rw [map_mul, D_Kx.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          e.symm_apply_apply, e.symm_apply_apply])
  have hR_ext : IsDiffExtension D_K D_R := fun k => by
    change e.symm (D_Kx (e (algebraMap K (RatFunc K) k))) = algebraMap K (RatFunc K) (D_K k)
    rw [e.commutes]
    apply e.injective
    rw [e.apply_symm_apply, e.commutes]
    exact Subtype.ext (h_ext k)
  have hR_nnc : Derivation.HasNoNewConstants D_K D_R := by
    intro c hc
    have hc' : (e c : Ω) ∈ D_Ω.constantSubring := by
      rw [Derivation.mem_constantSubring_iff]
      have h0 : D_R c = 0 := Derivation.mem_constantSubring_iff.mp hc
      have h1 : e (D_R c) = 0 := by rw [h0, map_zero]
      have h1' : (e (e.symm (D_Kx (e c))) : Ω) = 0 := congrArg (fun z : K⟮x⟯ => (z : Ω)) h1
      rwa [e.apply_symm_apply] at h1'
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc (e c : Ω) hc'
    refine ⟨c₀, hc₀, e.injective ?_⟩
    rw [e.commutes]
    exact Subtype.ext hc₀_eq
  have hX : D_R RatFunc.X = algebraMap K (RatFunc K) β := by
    change e.symm (D_Kx (e RatFunc.X)) = algebraMap K (RatFunc K) β
    apply e.injective
    rw [e.apply_symm_apply, e.commutes]
    exact Subtype.ext (by simp [e, D_Kx, hx_der])
  have hu : D_R (e.symm ⟨w, hw_mem⟩) = algebraMap K (RatFunc K) γ := by
    change e.symm (D_Kx (e (e.symm ⟨w, hw_mem⟩))) = algebraMap K (RatFunc K) γ
    apply e.injective
    rw [e.apply_symm_apply, e.apply_symm_apply, e.commutes]
    exact Subtype.ext hw_der
  exact primRatFunc_deriv_mem_base hR_ext hR_nnc hX hu

/-- **Linear Independence of Logarithmic Primitives over `F(y)` (Kolchin--Ostrowski Criterion)**:
inside a differential extension `(Ω, D_Ω)` of `(RatFunc C, ratFuncDeriv C)` with no new constants
(over characteristic zero), if `y : Ω` satisfies `D_Ω y = t⁻¹` and `{z_a | a ∈ s}` (`s : Finset C`)
satisfies `D_Ω (z a) = ((y + a) * t)⁻¹`, then no nonzero `C`-linear combination of `z_a` (`a ∈ s`)
has derivative lying in `D_Ω (F⟮y⟯)`. -/
private lemma kolchin_ostrowski_prim_linear_indep {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) :
    let F := RatFunc C
    ∀ (s : Finset C) (c : C → C) (z : C → Ω),
      (∀ a : C, D_Ω (z a) =
        ((y + algebraMap F Ω (RatFunc.C a)) * algebraMap F Ω RatFunc.X)⁻¹) →
      (∃ u : F⟮y⟯, D_Ω (∑ a ∈ s, algebraMap F Ω (RatFunc.C (c a)) * z a) = D_Ω (u : Ω)) →
      ∀ a ∈ s, c a = 0 := by
  classical
  intro F s c z hz ⟨u, hu⟩
  have hy_tr : Transcendental F y := transcendental_of_deriv_eq_inv_X h_ext hy
  let e : RatFunc F ≃ₐ[F] F⟮y⟯ := RatFunc.algEquivOfTranscendental y hy_tr
  have hFy_diff : F⟮y⟯.IsDifferentialIntermediateField D_Ω := by
    have hbot : (⊥ : IntermediateField F Ω).IsDifferentialIntermediateField D_Ω :=
      IntermediateField.isDifferentialIntermediateField_bot h_ext
    have hEq : F⟮y⟯ = IntermediateField.adjoin F (((⊥ : IntermediateField F Ω) : Set Ω) ∪ {y}) := by
      refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact IntermediateField.subset_adjoin F _ (Or.inr rfl)
      · rintro w (hw | hwy)
        · obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp hw
          exact F⟮y⟯.algebraMap_mem k
        · rw [hwy]
          exact IntermediateField.mem_adjoin_simple_self F y
    rw [hEq]
    exact Derivation.isDifferential_adjoin_of_isPrimitive hbot
      ⟨algebraMap F (⊥ : IntermediateField F Ω) (RatFunc.X : F)⁻¹, by
        change algebraMap (⊥ : IntermediateField F Ω) Ω
            (algebraMap F (⊥ : IntermediateField F Ω) (RatFunc.X : F)⁻¹) = D_Ω y
        rw [← IsScalarTower.algebraMap_apply F (⊥ : IntermediateField F Ω) Ω, map_inv₀]
        exact hy.symm⟩
  let D_Fy : Derivation ℤ F⟮y⟯ F⟮y⟯ := hFy_diff.restrictDerivation
  let D_R : Derivation ℤ (RatFunc F) (RatFunc F) :=
    @Derivation.mk ℤ (RatFunc F) (RatFunc F) _ _ _ (Ring.toIntAlgebra (RatFunc F))
      Semiring.toModule (AddCommGroup.toIntModule (RatFunc F))
      { toFun := fun g => e.symm (D_Fy (e g))
        map_add' := fun f g => by rw [map_add, D_Fy.map_add, map_add]
        map_smul' := fun n g => by
          change e.symm (D_Fy (e (n • g))) = n • e.symm (D_Fy (e g))
          rw [map_zsmul, D_Fy.map_smul, map_zsmul] }
      (by simp [D_Fy.map_one_eq_zero])
      (fun f g => by
        change e.symm (D_Fy (e (f * g))) = f * e.symm (D_Fy (e g)) + g * e.symm (D_Fy (e f))
        rw [map_mul, D_Fy.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          e.symm_apply_apply, e.symm_apply_apply])
  have heX : (e RatFunc.X : Ω) = y := by
    have h1 := RatFunc.algEquivOfTranscendental_X (K := F) (f := y) hy_tr
    rw [h1]
  have hDR_X : D_R RatFunc.X = algebraMap F (RatFunc F) (RatFunc.X : F)⁻¹ := by
    apply e.injective
    change e (e.symm (D_Fy (e RatFunc.X))) = e (algebraMap F (RatFunc F) (RatFunc.X : F)⁻¹)
    rw [e.apply_symm_apply, e.commutes]
    refine Subtype.ext ?_
    change D_Ω (e RatFunc.X : Ω) = (algebraMap F F⟮y⟯ (RatFunc.X : F)⁻¹ : Ω)
    rw [heX, hy]
    change (algebraMap F Ω RatFunc.X)⁻¹ = algebraMap F Ω (RatFunc.X : F)⁻¹
    rw [map_inv₀]
  have hDR_ext : IsDiffExtension (ratFuncDeriv C) D_R := fun k => by
    apply e.injective
    change e (e.symm (D_Fy (e (algebraMap F (RatFunc F) k)))) =
      e (algebraMap F (RatFunc F) (ratFuncDeriv C k))
    rw [e.apply_symm_apply, e.commutes, e.commutes]
    exact Subtype.ext (h_ext k)
  have hDR_alg : ∀ p : F[X], D_R (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) ((ratFuncDeriv C).primPolyDerivation (RatFunc.X : F)⁻¹ p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | monomial n k =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, D_R.leibniz,
        D_R.leibniz_pow, nsmul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hC : D_R (algebraMap F[X] (RatFunc F) (Polynomial.C k)) =
          algebraMap F[X] (RatFunc F) (Polynomial.C (ratFuncDeriv C k)) := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
          hDR_ext, IsScalarTower.algebraMap_apply F F[X] (RatFunc F), Polynomial.algebraMap_eq]
      rw [RatFunc.algebraMap_X, hDR_X, hC]
      have h1 : (ratFuncDeriv C).primPolyDerivation (RatFunc.X : F)⁻¹
            (Polynomial.C k * Polynomial.X ^ n) =
          Polynomial.C (ratFuncDeriv C k) * Polynomial.X ^ n +
            Polynomial.C k * ((n : F[X]) * Polynomial.X ^ (n - 1) *
              Polynomial.C (RatFunc.X : F)⁻¹) := by
        rw [((ratFuncDeriv C).primPolyDerivation _).leibniz,
          ((ratFuncDeriv C).primPolyDerivation _).leibniz_pow,
          Derivation.primPolyDerivation_C, Derivation.primPolyDerivation_X,
          smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
        ring
      rw [h1]
      simp only [map_add, map_mul, map_pow, map_natCast, RatFunc.algebraMap_X]
      have hC_eq : ∀ u : F,
          algebraMap F[X] (RatFunc F) (Polynomial.C u) = algebraMap F (RatFunc F) u :=
        fun u => by
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
      rw [hC_eq (ratFuncDeriv C k), hC_eq (RatFunc.X : F)⁻¹]
      ring
  let β : F := (RatFunc.X : F)⁻¹
  have hβ_ne : β ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  let f : RatFunc F := e.symm u
  have hf_eq : e f = u := e.apply_symm_apply u
  have hD_u : (D_Fy u : Ω) = (e (D_R f) : Ω) := by
    have : D_R f = e.symm (D_Fy (e f)) := rfl
    rw [this, e.apply_symm_apply, hf_eq]
  have hLHS_eq : D_Ω (∑ a ∈ s, algebraMap F Ω (RatFunc.C (c a)) * z a) =
      (e (RatFunc.C β * ∑ a ∈ s,
        RatFunc.C (RatFunc.C (c a)) / (RatFunc.X + RatFunc.C (RatFunc.C a))) : Ω) := by
    have hsum_deriv_term : D_Ω (∑ a ∈ s, algebraMap F Ω (RatFunc.C (c a)) * z a) =
        ∑ a ∈ s, algebraMap F Ω (RatFunc.C (c a)) * D_Ω (z a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [D_Ω.leibniz, smul_eq_mul, smul_eq_mul, h_ext, ratFuncDeriv_C, map_zero, mul_zero,
        add_zero]
    rw [hsum_deriv_term]
    have hmap_sum : (e (RatFunc.C β * ∑ a ∈ s,
          RatFunc.C (RatFunc.C (c a)) / (RatFunc.X + RatFunc.C (RatFunc.C a))) : Ω) =
        ∑ a ∈ s, algebraMap F Ω (RatFunc.C (c a)) *
          ((y + algebraMap F Ω (RatFunc.C a)) * algebraMap F Ω RatFunc.X)⁻¹ := by
      rw [map_mul, map_sum, F⟮y⟯.coe_mul]
      rw [show ((∑ x ∈ s, e (RatFunc.C (RatFunc.C (c x)) /
            (RatFunc.X + RatFunc.C (RatFunc.C x))) : F⟮y⟯) : Ω) =
          ∑ x ∈ s, (e (RatFunc.C (RatFunc.C (c x)) /
            (RatFunc.X + RatFunc.C (RatFunc.C x))) : Ω) from
        map_sum F⟮y⟯.val _ s]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (e (RatFunc.C β) : Ω) * (e (RatFunc.C (RatFunc.C (c a)) /
          (RatFunc.X + RatFunc.C (RatFunc.C a))) : Ω) = _
      have he_F : ∀ x : F, (e (RatFunc.C x) : Ω) = algebraMap F Ω x := fun x => by
        change (e (algebraMap F (RatFunc F) x) : Ω) = _
        rw [e.commutes]
        rfl
      rw [map_div₀, F⟮y⟯.coe_div, he_F β, map_add, F⟮y⟯.coe_add, heX,
        he_F (RatFunc.C (c a)), he_F (RatFunc.C a)]
      have hcomm_β : algebraMap F Ω β = (algebraMap F Ω RatFunc.X)⁻¹ := map_inv₀ _ _
      rw [hcomm_β, div_eq_mul_inv, mul_inv]
      ring
    rw [hmap_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hz a]
  have hDR_f_eq : D_R f = RatFunc.C β * ∑ a ∈ s,
      RatFunc.C (RatFunc.C (c a)) / (RatFunc.X + RatFunc.C (RatFunc.C a)) := by
    apply e.injective
    apply Subtype.ext
    rw [← hD_u, ← hLHS_eq]
    exact hu.symm
  let p : F[X] := f.num
  let q : F[X] := f.denom
  have hq_ne : q ≠ 0 := f.denom_ne_zero
  have hpq : IsCoprime p q := f.isCoprime_num_denom
  let L : C → F[X] := fun a => Polynomial.X + Polynomial.C (RatFunc.C a)
  let P_s : F[X] := ∏ a ∈ s, L a
  let N_s : F[X] := ∑ a ∈ s, Polynomial.C (RatFunc.C (c a)) * ∏ b ∈ s.erase a, L b
  have hP_ne : P_s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => Polynomial.X_add_C_ne_zero _
  have hsum_eq_div : (∑ a ∈ s,
        RatFunc.C (RatFunc.C (c a)) / (RatFunc.X + RatFunc.C (RatFunc.C a))) =
      algebraMap F[X] (RatFunc F) N_s / algebraMap F[X] (RatFunc F) P_s := by
    have hPs_alg : algebraMap F[X] (RatFunc F) P_s =
        ∏ b ∈ s, (RatFunc.X + RatFunc.C (RatFunc.C b)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun b _ => ?_
      simp [L, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [hPs_alg]
    have hmul_eq : (∑ a ∈ s,
          RatFunc.C (RatFunc.C (c a)) / (RatFunc.X + RatFunc.C (RatFunc.C a))) *
          (∏ b ∈ s, (RatFunc.X + RatFunc.C (RatFunc.C b))) =
        algebraMap F[X] (RatFunc F) N_s := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hLa_ne : (RatFunc.X + RatFunc.C (RatFunc.C a) : RatFunc F) ≠ 0 := by
        rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
        exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero _)
      rw [← Finset.mul_prod_erase s (fun b => (RatFunc.X + RatFunc.C (RatFunc.C b) : RatFunc F))
        ha]
      have hdiv : (RatFunc.C (RatFunc.C (c a)) / (RatFunc.X + RatFunc.C (RatFunc.C a))) *
          ((RatFunc.X + RatFunc.C (RatFunc.C a)) *
            ∏ b ∈ s.erase a, (RatFunc.X + RatFunc.C (RatFunc.C b))) =
          RatFunc.C (RatFunc.C (c a)) *
            ∏ b ∈ s.erase a, (RatFunc.X + RatFunc.C (RatFunc.C b)) := by
        field_simp [hLa_ne]
      rw [hdiv, map_mul, map_prod, RatFunc.algebraMap_C]
      congr 1
      refine Finset.prod_congr rfl fun b _ => ?_
      simp [L, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have hprod_ne : (∏ b ∈ s, (RatFunc.X + RatFunc.C (RatFunc.C b) : RatFunc F)) ≠ 0 := by
      rw [← hPs_alg]
      exact RatFunc.algebraMap_ne_zero hP_ne
    exact eq_div_of_mul_eq hprod_ne hmul_eq
  have hDR_f_lhs : D_R f =
      algebraMap F[X] (RatFunc F) ((ratFuncDeriv C).primPolyDerivation β p * q -
        p * (ratFuncDeriv C).primPolyDerivation β q) /
      algebraMap F[X] (RatFunc F) (q ^ 2) := by
    have hD_div := congrArg D_R f.num_div_denom.symm
    rw [D_R.leibniz_div, smul_eq_mul, smul_eq_mul, hDR_alg p, hDR_alg q] at hD_div
    rw [hD_div, map_sub, map_mul, map_mul, map_pow]
    ring
  have hpoly_cross :
      ((ratFuncDeriv C).primPolyDerivation β p * q -
        p * (ratFuncDeriv C).primPolyDerivation β q) * P_s =
      Polynomial.C β * N_s * q ^ 2 := by
    apply RatFunc.algebraMap_injective F
    have hDR' : algebraMap F[X] (RatFunc F) ((ratFuncDeriv C).primPolyDerivation β p * q -
          p * (ratFuncDeriv C).primPolyDerivation β q) /
        algebraMap F[X] (RatFunc F) (q ^ 2) =
        algebraMap F[X] (RatFunc F) (Polynomial.C β) *
          (algebraMap F[X] (RatFunc F) N_s / algebraMap F[X] (RatFunc F) P_s) := by
      rw [← hDR_f_lhs, hDR_f_eq, hsum_eq_div, RatFunc.algebraMap_C]
    have hq2_ne : algebraMap F[X] (RatFunc F) (q ^ 2) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq_ne)
    have hPs_ne : algebraMap F[X] (RatFunc F) P_s ≠ 0 := RatFunc.algebraMap_ne_zero hP_ne
    have h1 := congrArg (· * (algebraMap F[X] (RatFunc F) (q ^ 2) *
      algebraMap F[X] (RatFunc F) P_s)) hDR'
    have hL : (algebraMap F[X] (RatFunc F) ((ratFuncDeriv C).primPolyDerivation β p * q -
          p * (ratFuncDeriv C).primPolyDerivation β q) /
        algebraMap F[X] (RatFunc F) (q ^ 2)) *
        (algebraMap F[X] (RatFunc F) (q ^ 2) * algebraMap F[X] (RatFunc F) P_s) =
        algebraMap F[X] (RatFunc F) (((ratFuncDeriv C).primPolyDerivation β p * q -
          p * (ratFuncDeriv C).primPolyDerivation β q) * P_s) := by
      rw [map_mul]; field_simp [hq2_ne]
    have hR : (algebraMap F[X] (RatFunc F) (Polynomial.C β) *
          (algebraMap F[X] (RatFunc F) N_s / algebraMap F[X] (RatFunc F) P_s)) *
        (algebraMap F[X] (RatFunc F) (q ^ 2) * algebraMap F[X] (RatFunc F) P_s) =
        algebraMap F[X] (RatFunc F) (Polynomial.C β * N_s * q ^ 2) := by
      rw [map_mul, map_mul]; field_simp [hPs_ne]
    rw [← hL, ← hR, h1]
  intro a ha
  let α : F := -RatFunc.C a
  have hL_eq : L a = Polynomial.X - Polynomial.C α := by simp [L, α, sub_eq_add_neg]
  have hprod_erase_eval : (∏ b ∈ s.erase a, L b).eval α ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro b hb
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    simp only [L, α, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ne_eq]
    intro h0
    have hC0 : RatFunc.C (-a + b) = 0 := by simpa [map_add, map_neg] using h0
    have hab : -a + b = 0 := RatFunc.C_injective (hC0.trans (map_zero RatFunc.C).symm)
    exact hba (by linear_combination hab)
  by_cases hqa : q.IsRoot α
  · exfalso
    obtain ⟨r, hr_eq, hr_ndvd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq_ne α
    set k : ℕ := q.rootMultiplicity α
    have hk_pos : 0 < k := (Polynomial.rootMultiplicity_pos hq_ne).mpr hqa
    have hL_deriv : (ratFuncDeriv C).primPolyDerivation β (Polynomial.X - Polynomial.C α) =
        Polynomial.C β := by
      rw [map_sub, Derivation.primPolyDerivation_X, Derivation.primPolyDerivation_C,
        show ratFuncDeriv C α = 0 from by
          rw [show α = -RatFunc.C a from rfl, map_neg, ratFuncDeriv_C, neg_zero],
        map_zero, sub_zero]
    have hq_deriv : (ratFuncDeriv C).primPolyDerivation β q =
        (k : F[X]) * (Polynomial.X - Polynomial.C α) ^ (k - 1) * Polynomial.C β * r +
          (Polynomial.X - Polynomial.C α) ^ k * (ratFuncDeriv C).primPolyDerivation β r := by
      rw [hr_eq, ((ratFuncDeriv C).primPolyDerivation β).leibniz,
        ((ratFuncDeriv C).primPolyDerivation β).leibniz_pow, hL_deriv]
      simp only [nsmul_eq_mul, smul_eq_mul]
      ring
    have hpow_k : (Polynomial.X - Polynomial.C α) ^ k =
        (Polynomial.X - Polynomial.C α) ^ (k - 1) * (Polynomial.X - Polynomial.C α) := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    let M : F[X] := (Polynomial.X - Polynomial.C α) *
        (ratFuncDeriv C).primPolyDerivation β p * r -
      p * ((k : F[X]) * Polynomial.C β * r +
        (Polynomial.X - Polynomial.C α) * (ratFuncDeriv C).primPolyDerivation β r)
    have hnum_factor : (ratFuncDeriv C).primPolyDerivation β p * q -
        p * (ratFuncDeriv C).primPolyDerivation β q =
        (Polynomial.X - Polynomial.C α) ^ (k - 1) * M := by
      rw [hq_deriv]
      conv_lhs => rw [hr_eq, hpow_k]
      simp only [M]
      ring
    have hPs_factor : P_s = (Polynomial.X - Polynomial.C α) * ∏ b ∈ s.erase a, L b := by
      rw [← hL_eq]
      exact (Finset.mul_prod_erase s L ha).symm
    have hcross_factor :
        (Polynomial.X - Polynomial.C α) ^ k * (M * ∏ b ∈ s.erase a, L b) =
        (Polynomial.X - Polynomial.C α) ^ k *
          ((Polynomial.X - Polynomial.C α) ^ k * (Polynomial.C β * N_s * r ^ 2)) := by
      calc (Polynomial.X - Polynomial.C α) ^ k * (M * ∏ b ∈ s.erase a, L b)
          = ((Polynomial.X - Polynomial.C α) ^ (k - 1) * M) *
              ((Polynomial.X - Polynomial.C α) * ∏ b ∈ s.erase a, L b) := by
              rw [hpow_k]; ring
        _ = ((ratFuncDeriv C).primPolyDerivation β p * q -
              p * (ratFuncDeriv C).primPolyDerivation β q) * P_s := by
              rw [← hnum_factor, ← hPs_factor]
        _ = Polynomial.C β * N_s * q ^ 2 := hpoly_cross
        _ = (Polynomial.X - Polynomial.C α) ^ k *
              ((Polynomial.X - Polynomial.C α) ^ k * (Polynomial.C β * N_s * r ^ 2)) := by
              rw [hr_eq]; ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero k (Polynomial.X_sub_C_ne_zero α)) hcross_factor
    have hval := congrArg (Polynomial.eval α) hcancel
    have hr_eval : r.eval α ≠ 0 := by
      intro hr0
      exact hr_ndvd (Polynomial.dvd_iff_isRoot.mpr hr0)
    have hp_eval : p.eval α ≠ 0 := by
      intro hp0
      have hLdvd_p : Polynomial.X - Polynomial.C α ∣ p := Polynomial.dvd_iff_isRoot.mpr hp0
      have hLdvd_q : Polynomial.X - Polynomial.C α ∣ q := Polynomial.dvd_iff_isRoot.mpr hqa
      exact Polynomial.not_isUnit_X_sub_C α (hpq.isUnit_of_dvd' hLdvd_p hLdvd_q)
    have hk_ne : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hM_eval : M.eval α = -(p.eval α * ((k : F) * β * r.eval α)) := by
      simp [M]
    have hL_pow_eval : ((Polynomial.X - Polynomial.C α) ^ k *
        (Polynomial.C β * N_s * r ^ 2)).eval α = 0 := by
      simp [hk_pos.ne']
    rw [Polynomial.eval_mul, hM_eval, hL_pow_eval] at hval
    have hM_ne : -(p.eval α * ((k : F) * β * r.eval α)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hp_eval (mul_ne_zero (mul_ne_zero hk_ne hβ_ne) hr_eval))
    exact mul_ne_zero hM_ne hprod_erase_eval hval
  · have hval := congrArg (Polynomial.eval α) hpoly_cross
    have hPs_eval : P_s.eval α = 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero ha ?_
      simp [L, α]
    have hNs_eval : N_s.eval α = RatFunc.C (c a) * (∏ b ∈ s.erase a, L b).eval α := by
      have heval_sum : N_s.eval α =
          ∑ b ∈ s, (Polynomial.C (RatFunc.C (c b)) * ∏ d ∈ s.erase b, L d).eval α := by
        change (Polynomial.evalRingHom α)
            (∑ b ∈ s, Polynomial.C (RatFunc.C (c b)) * ∏ d ∈ s.erase b, L d) =
          ∑ b ∈ s, (Polynomial.evalRingHom α)
            (Polynomial.C (RatFunc.C (c b)) * ∏ d ∈ s.erase b, L d)
        exact map_sum (Polynomial.evalRingHom α) _ s
      rw [heval_sum, Finset.sum_eq_single a
        (fun b _ hba => by
          rw [Polynomial.eval_mul, Polynomial.eval_C]
          have ha_erase : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hba.symm, ha⟩
          have hprod0 : (∏ d ∈ s.erase b, L d).eval α = 0 := by
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero ha_erase (by simp [L, α])
          rw [hprod0, mul_zero])
        (fun hnot => absurd ha hnot), Polynomial.eval_mul, Polynomial.eval_C]
    rw [Polynomial.eval_mul, hPs_eval, mul_zero, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, hNs_eval, Polynomial.eval_pow] at hval
    have hq_eval : q.eval α ≠ 0 := hqa
    have hca : RatFunc.C (c a) = 0 := by
      by_contra hca_ne
      exact mul_ne_zero
        (mul_ne_zero hβ_ne (mul_ne_zero hca_ne hprod_erase_eval))
        (pow_ne_zero 2 hq_eval) hval.symm
    exact RatFunc.C_injective (hca.trans (map_zero RatFunc.C).symm)

private lemma isAlgebraic_algebra_adjoin_of_intermediateField {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] (S : Set Ω) {x : Ω}
    (hx : IsAlgebraic (IntermediateField.adjoin K S) x) :
    IsAlgebraic (Algebra.adjoin K S) x := by
  classical
  obtain ⟨p, hp0, hpa⟩ := hx
  let R := Algebra.adjoin K S
  have hrep : ∀ i : ℕ, ∃ n d : R, (d : Ω) ≠ 0 ∧
      ((p.coeff i : IntermediateField.adjoin K S) : Ω) * (d : Ω) = (n : Ω) := by
    intro i
    obtain ⟨n, hn, d, hd, hnd⟩ :=
      IntermediateField.mem_adjoin_iff_div.mp (p.coeff i).2
    by_cases hd0 : d = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      have hpc0 : ((p.coeff i : IntermediateField.adjoin K S) : Ω) = 0 := by
        rw [hnd, hd0, div_zero]
      rw [hpc0, zero_mul, ZeroMemClass.coe_zero]
    · refine ⟨⟨n, hn⟩, ⟨d, hd⟩, hd0, ?_⟩
      rw [hnd]
      exact div_mul_cancel₀ n hd0
  choose n d hd_ne hnd using hrep
  let D : R := ∏ i ∈ p.support, d i
  have hD_ne : (D : Ω) ≠ 0 := by
    change (R.subtype (∏ i ∈ p.support, d i)) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i
  let q_coeff : ℕ → R := fun i =>
    if hi : i ∈ p.support then n i * ∏ j ∈ p.support.erase i, d j else 0
  have hq_coeff_eq : ∀ i, (q_coeff i : Ω) =
      (D : Ω) * ((p.coeff i : IntermediateField.adjoin K S) : Ω) := by
    intro i
    by_cases hi : i ∈ p.support
    · simp only [q_coeff, hi, ↓reduceDIte]
      have hD_prod : (D : Ω) = ∏ j ∈ p.support, (d j : Ω) := by
        change R.subtype (∏ j ∈ p.support, d j) = _
        rw [map_prod]
        rfl
      have hE_prod : ((∏ j ∈ p.support.erase i, d j : R) : Ω) =
          ∏ j ∈ p.support.erase i, (d j : Ω) := by
        change R.subtype (∏ j ∈ p.support.erase i, d j) = _
        rw [map_prod]
        rfl
      change (n i : Ω) * ((∏ j ∈ p.support.erase i, d j : R) : Ω) = _
      rw [hD_prod, hE_prod, ← Finset.mul_prod_erase p.support (fun j => (d j : Ω)) hi, ← hnd i]
      ring
    · simp only [q_coeff, hi, ↓reduceDIte, ZeroMemClass.coe_zero]
      have hp0i : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hp0i]
  let q : R[X] := ∑ i ∈ p.support, Polynomial.monomial i (q_coeff i)
  have hq_ne : q ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hp0
    intro hq0
    have h0 := congrArg (fun f : R[X] => f.coeff i₀) hq0
    have hcoeff_q : q.coeff i₀ = q_coeff i₀ := by
      have hsum : (∑ i ∈ p.support, Polynomial.monomial i (q_coeff i)).coeff i₀ =
          ∑ i ∈ p.support, (Polynomial.monomial i (q_coeff i)).coeff i₀ :=
        map_sum (Polynomial.lcoeff R i₀) _ p.support
      change (∑ i ∈ p.support, Polynomial.monomial i (q_coeff i)).coeff i₀ = q_coeff i₀
      rw [hsum, Finset.sum_eq_single i₀
        (fun j _ hji => by simp [Polynomial.coeff_monomial, hji])
        (fun hnot => absurd hi₀ hnot)]
      simp [Polynomial.coeff_monomial]
    rw [hcoeff_q, Polynomial.coeff_zero] at h0
    have hval := congrArg Subtype.val h0
    rw [ZeroMemClass.coe_zero, hq_coeff_eq i₀] at hval
    have hp_i0 : ((p.coeff i₀ : IntermediateField.adjoin K S) : Ω) ≠ 0 := by
      intro h0'
      exact Polynomial.mem_support_iff.mp hi₀ (Subtype.ext h0')
    exact mul_ne_zero hD_ne hp_i0 hval
  refine ⟨q, hq_ne, ?_⟩
  have hqa : Polynomial.aeval x q = (D : Ω) * Polynomial.aeval x p := by
    simp only [q, map_sum, Polynomial.aeval_monomial]
    have hp_sum : Polynomial.aeval x p =
        ∑ i ∈ p.support, ((p.coeff i : IntermediateField.adjoin K S) : Ω) * x ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      refine Finset.sum_congr rfl fun i _ => rfl
    rw [hp_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (q_coeff i : Ω) * x ^ i =
      (D : Ω) * (((p.coeff i : IntermediateField.adjoin K S) : Ω) * x ^ i)
    rw [hq_coeff_eq i, mul_assoc]
  rw [hqa, hpa, mul_zero]

private lemma algebraicIndependent_log_z_insert_step {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} {z : C → Ω}
    (hFy_diff : (RatFunc C)⟮y⟯.IsDifferentialIntermediateField D_Ω)
    (hFy_nnc : Derivation.HasNoNewConstants hFy_diff.restrictDerivation D_Ω)
    (hdz_mem : ∀ b : C, D_Ω (z b) ∈ (RatFunc C)⟮y⟯)
    {b : C} {t : Finset C} (hb : b ∉ t)
    (h_ind : AlgebraicIndependent (RatFunc C)⟮y⟯
      (fun d : {x : C // x ∈ t ∨ x = b} => z d.1))
    (hM_diff : (IntermediateField.adjoin (RatFunc C)⟮y⟯
      (z '' (t : Set C))).IsDifferentialIntermediateField D_Ω)
    (ih_desc : ∀ {γ : (RatFunc C)⟮y⟯} {w : Ω},
      w ∈ IntermediateField.adjoin (RatFunc C)⟮y⟯ (z '' (t : Set C)) →
      D_Ω w = (γ : Ω) →
      ∃ (c : C → C) (u : (RatFunc C)⟮y⟯), D_Ω (u : Ω) +
        ∑ d ∈ t, algebraMap (RatFunc C) Ω (RatFunc.C (c d)) * D_Ω (z d) = (γ : Ω)) :
    (IntermediateField.adjoin (RatFunc C)⟮y⟯
      (insert (z b) (z '' (t : Set C)))).IsDifferentialIntermediateField D_Ω ∧
    (∀ {γ : (RatFunc C)⟮y⟯} {w : Ω},
      w ∈ IntermediateField.adjoin (RatFunc C)⟮y⟯ (insert (z b) (z '' (t : Set C))) →
      D_Ω w = (γ : Ω) →
      ∃ (c : C → C) (u : (RatFunc C)⟮y⟯), D_Ω (u : Ω) +
        (algebraMap (RatFunc C) Ω (RatFunc.C (c b)) * D_Ω (z b) +
          ∑ d ∈ t, algebraMap (RatFunc C) Ω (RatFunc.C (c d)) * D_Ω (z d)) = (γ : Ω)) := by
  classical
  let F := RatFunc C
  have hFy_ext : IsDiffExtension hFy_diff.restrictDerivation D_Ω :=
    isDiffExtension_restrictDerivation_right hFy_diff
  have _ : CharZero F⟮y⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮y⟯).injective
  let M : IntermediateField F⟮y⟯ Ω := IntermediateField.adjoin F⟮y⟯ (z '' (t : Set C))
  have hM_ext : IsDiffExtension hM_diff.restrictDerivation D_Ω :=
    isDiffExtension_restrictDerivation_right hM_diff
  have hM_nnc : Derivation.HasNoNewConstants hM_diff.restrictDerivation D_Ω :=
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left hFy_ext hM_diff)
      hM_ext hFy_nnc).2
  have hMb_eq : IntermediateField.adjoin F⟮y⟯ (insert (z b) (z '' (t : Set C))) =
      IntermediateField.adjoin F⟮y⟯ ((M : Set Ω) ∪ {z b}) := by
    have hins : insert (z b) (z '' (t : Set C)) = {z b} ∪ z '' (t : Set C) := rfl
    rw [hins, IntermediateField.adjoin_union, sup_comm]
    refine le_antisymm ?_ ?_
    · rw [sup_le_iff]
      refine ⟨IntermediateField.adjoin_le_iff.mpr fun x hx =>
        IntermediateField.subset_adjoin F⟮y⟯ _
          (Or.inl (IntermediateField.subset_adjoin F⟮y⟯ _ hx)),
        IntermediateField.adjoin_le_iff.mpr fun x hx =>
          IntermediateField.subset_adjoin F⟮y⟯ _ (Or.inr hx)⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · exact (@le_sup_left (IntermediateField F⟮y⟯ Ω) _ M _) hx
      · exact (@le_sup_right (IntermediateField F⟮y⟯ Ω) _ M _)
          (IntermediateField.subset_adjoin F⟮y⟯ _ hx)
  let β_Fy : F⟮y⟯ := ⟨D_Ω (z b), hdz_mem b⟩
  let β : M := algebraMap F⟮y⟯ M β_Fy
  have hβ : D_Ω (z b) = algebraMap M Ω β := rfl
  have hMb_diff : (IntermediateField.adjoin F⟮y⟯
      (insert (z b) (z '' (t : Set C)))).IsDifferentialIntermediateField D_Ω := by
    rw [hMb_eq]
    exact Derivation.isDifferential_adjoin_of_isPrimitive hM_diff ⟨β, hβ.symm⟩
  refine ⟨hMb_diff, ?_⟩
  intro γ w hw hDw
  have hw_M : w ∈ M⟮z b⟯ := by
    have hsub : IntermediateField.adjoin F⟮y⟯ ((M : Set Ω) ∪ {z b}) =
        M⟮z b⟯.restrictScalars F⟮y⟯ :=
      (IntermediateField.restrictScalars_adjoin F⟮y⟯ M {z b}).symm
    rw [hMb_eq, hsub] at hw
    exact hw
  have hzb_tr : Transcendental M (z b) := by
    intro halg
    have halg_R := isAlgebraic_algebra_adjoin_of_intermediateField (z '' (t : Set C)) halg
    have hb_not_t : (⟨b, Or.inr rfl⟩ : {x : C // x ∈ t ∨ x = b}) ∉
        {d : {x : C // x ∈ t ∨ x = b} | d.1 ∈ t} := by simp [hb]
    have htr := h_ind.transcendental_adjoin
      (s := {d : {x : C // x ∈ t ∨ x = b} | d.1 ∈ t}) hb_not_t
    have himg_eq : ((fun d : {x : C // x ∈ t ∨ x = b} => z d.1) ''
        {d : {x : C // x ∈ t ∨ x = b} | d.1 ∈ t}) = z '' (t : Set C) := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Subtype.exists]
      exact ⟨fun ⟨d, _, hd, hx⟩ => ⟨d, hd, hx⟩,
        fun ⟨d, hd, hx⟩ => ⟨d, Or.inl hd, hd, hx⟩⟩
    rw [himg_eq] at htr
    exact htr halg_R
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap F⟮y⟯ M).injective
  obtain ⟨c_M, v, hv_eq⟩ := deriv_mem_base_of_transcendental_primitive hM_ext hM_nnc
    hzb_tr hβ (γ := algebraMap F⟮y⟯ M γ) hw_M hDw
  have hc_const : ((c_M : M) : Ω) ∈ D_Ω.constantSubring := by
    rw [Derivation.mem_constantSubring_iff]
    exact congrArg Subtype.val (Derivation.mem_constantSubfield_iff.mp c_M.2)
  obtain ⟨c_0, hc_0, hc0_eq⟩ := h_nnc ((c_M : M) : Ω) hc_const
  obtain ⟨c₀, hc₀_eq⟩ := mem_constantSubfield_ratFuncDeriv_iff.mp hc_0
  let γ' : F⟮y⟯ := γ - algebraMap F F⟮y⟯ (RatFunc.C c₀) * β_Fy
  have hv_der : D_Ω (v : Ω) = (γ' : Ω) := by
    have h1 := congrArg Subtype.val hv_eq
    change D_Ω (v : Ω) + ((c_M : M) : Ω) * (β : Ω) = (γ : Ω) at h1
    have hβ_coe : (β : Ω) = D_Ω (z b) := rfl
    rw [← hc0_eq, hc₀_eq, hβ_coe] at h1
    have hγ' : (γ' : Ω) = (γ : Ω) - algebraMap F Ω (RatFunc.C c₀) * D_Ω (z b) := by
      simp only [γ', F⟮y⟯.coe_sub, F⟮y⟯.coe_mul]
      rfl
    rw [hγ']
    linear_combination h1
  obtain ⟨c_t, u, hu⟩ := ih_desc v.2 hv_der
  refine ⟨Function.update c_t b c₀, u, ?_⟩
  rw [Function.update_self]
  have hsum_eq : ∑ d ∈ t, algebraMap F Ω (RatFunc.C (Function.update c_t b c₀ d)) * D_Ω (z d) =
      ∑ d ∈ t, algebraMap F Ω (RatFunc.C (c_t d)) * D_Ω (z d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdb : d ≠ b := fun h => hb (h ▸ hd)
    rw [Function.update_of_ne hdb]
  rw [hsum_eq]
  have hγ' : (γ' : Ω) = (γ : Ω) - algebraMap F Ω (RatFunc.C c₀) * D_Ω (z b) := by
    simp only [γ', F⟮y⟯.coe_sub, F⟮y⟯.coe_mul]
    rfl
  rw [hγ'] at hu
  linear_combination hu

private lemma algebraicIndependent_log_z_family {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} {z : C → Ω}
    (hFy_diff : (RatFunc C)⟮y⟯.IsDifferentialIntermediateField D_Ω)
    (hFy_nnc : Derivation.HasNoNewConstants hFy_diff.restrictDerivation D_Ω)
    (hdz_mem : ∀ b : C, D_Ω (z b) ∈ (RatFunc C)⟮y⟯)
    (n : ℕ) (t : Finset C) (hn : t.card = n) :
    AlgebraicIndependent (RatFunc C)⟮y⟯ (fun b : t => z b) →
    (IntermediateField.adjoin (RatFunc C)⟮y⟯ (z '' (t : Set C))).IsDifferentialIntermediateField
      D_Ω ∧
    (∀ {γ : (RatFunc C)⟮y⟯} {w : Ω},
      w ∈ IntermediateField.adjoin (RatFunc C)⟮y⟯ (z '' (t : Set C)) →
      D_Ω w = (γ : Ω) →
      ∃ (c : C → C) (u : (RatFunc C)⟮y⟯), D_Ω (u : Ω) +
        ∑ b ∈ t, algebraMap (RatFunc C) Ω (RatFunc.C (c b)) * D_Ω (z b) = (γ : Ω)) := by
  classical
  have hFy_ext : IsDiffExtension hFy_diff.restrictDerivation D_Ω :=
    isDiffExtension_restrictDerivation_right hFy_diff
  induction n generalizing t with
  | zero =>
    intro _
    have ht_empty : t = ∅ := Finset.card_eq_zero.mp hn
    subst ht_empty
    have hbot_eq : IntermediateField.adjoin (RatFunc C)⟮y⟯
        (z '' ((∅ : Finset C) : Set C)) = ⊥ := by
      simp
    refine ⟨hbot_eq ▸ IntermediateField.isDifferentialIntermediateField_bot hFy_ext, ?_⟩
    intro γ w hw hDw
    rw [hbot_eq] at hw
    obtain ⟨u, rfl⟩ := IntermediateField.mem_bot.mp hw
    refine ⟨fun _ => 0, u, ?_⟩
    simp only [Finset.sum_empty, add_zero]
    exact hDw
  | succ n ih =>
    intro h_ind
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    let t' : Finset C := t.erase b
    have hb : b ∉ t' := Finset.notMem_erase b t
    have ht_eq : insert b t' = t := Finset.insert_erase hb_mem
    have ht'_card : t'.card = n := by
      rw [Finset.card_erase_of_mem hb_mem, hn, Nat.add_sub_cancel]
    let g₁ : ↥t' → ↥t := fun d => ⟨d.1, Finset.mem_of_mem_erase d.2⟩
    have hg₁ : Function.Injective g₁ := fun d₁ d₂ hd =>
      Subtype.ext (congrArg (fun x : ↥t => x.1) hd)
    have ht'_ind : AlgebraicIndependent (RatFunc C)⟮y⟯ (fun d : t' => z d) :=
      h_ind.comp g₁ hg₁
    obtain ⟨hM_diff, ih_desc⟩ := ih t' ht'_card ht'_ind
    let g₂ : {x : C // x ∈ t' ∨ x = b} → ↥t := fun d => ⟨d.1, by
      rcases d.2 with h | h
      · exact Finset.mem_of_mem_erase h
      · rw [h]; exact hb_mem⟩
    have hg₂ : Function.Injective g₂ := fun d₁ d₂ hd =>
      Subtype.ext (congrArg (fun x : ↥t => x.1) hd)
    have h_ind' : AlgebraicIndependent (RatFunc C)⟮y⟯
        (fun d : {x : C // x ∈ t' ∨ x = b} => z d.1) :=
      h_ind.comp g₂ hg₂
    obtain ⟨h1, h2⟩ := algebraicIndependent_log_z_insert_step h_nnc hFy_diff hFy_nnc hdz_mem
      hb h_ind' hM_diff ih_desc
    have himg : z '' (t : Set C) = insert (z b) (z '' (t' : Set C)) := by
      rw [← ht_eq]
      simp [Set.image_insert_eq]
    refine ⟨himg ▸ h1, fun hw hDw => ?_⟩
    obtain ⟨c, u, hu⟩ := h2 (himg ▸ hw) hDw
    refine ⟨c, u, ?_⟩
    rw [← ht_eq, Finset.sum_insert hb]
    exact hu

private lemma deriv_finset_sum_ratFunc_C {C Ω : Type*} [Field C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (c : C → C) (z : C → Ω) (t : Finset C) :
    D_Ω (∑ b ∈ t, algebraMap (RatFunc C) Ω (RatFunc.C (c b)) * z b) =
      ∑ b ∈ t, algebraMap (RatFunc C) Ω (RatFunc.C (c b)) * D_Ω (z b) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [D_Ω.leibniz, smul_eq_mul, smul_eq_mul, h_ext, ratFuncDeriv_C, map_zero, mul_zero, add_zero]

private lemma algebraicIndependent_log_z_over_Fy {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hFy_diff : (RatFunc C)⟮y⟯.IsDifferentialIntermediateField D_Ω)
    (hFy_nnc : Derivation.HasNoNewConstants hFy_diff.restrictDerivation D_Ω) :
    AlgebraicIndependent (RatFunc C)⟮y⟯ z := by
  classical
  have _ : CharZero (RatFunc C)⟮y⟯ :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc C) (RatFunc C)⟮y⟯).injective
  have hdz_mem : ∀ b : C, D_Ω (z b) ∈ (RatFunc C)⟮y⟯ := fun b => by
    rw [hz b]
    refine (RatFunc C)⟮y⟯.inv_mem ((RatFunc C)⟮y⟯.mul_mem
      ((RatFunc C)⟮y⟯.add_mem (IntermediateField.mem_adjoin_simple_self (RatFunc C) y)
        ((RatFunc C)⟮y⟯.algebraMap_mem _))
      ((RatFunc C)⟮y⟯.algebraMap_mem _))
  refine algebraicIndependent_of_finite_type' (algebraMap (RatFunc C)⟮y⟯ Ω).injective ?_
  intro s hs_fin hs_indep a ha_not_s
  by_contra hnot_tr
  have halg : IsAlgebraic (Algebra.adjoin (RatFunc C)⟮y⟯ (z '' s)) (z a) := by
    change ¬Transcendental (Algebra.adjoin (RatFunc C)⟮y⟯ (z '' s)) (z a) at hnot_tr
    rw [Transcendental] at hnot_tr
    exact not_not.mp hnot_tr
  let sFin : Finset C := hs_fin.toFinset
  have hs_coe : (sFin : Set C) = s := hs_fin.coe_toFinset
  have hsFin_ind : AlgebraicIndependent (RatFunc C)⟮y⟯ (fun b : sFin => z b) :=
    hs_indep.comp (fun b : sFin => (⟨b.1, hs_coe ▸ b.2⟩ : s))
      (fun b₁ b₂ hb => Subtype.ext (congrArg (fun x : s => x.1) hb))
  obtain ⟨hM_diff, h_desc⟩ := algebraicIndependent_log_z_family h_nnc hFy_diff
    hFy_nnc hdz_mem sFin.card sFin rfl hsFin_ind
  let M : IntermediateField (RatFunc C)⟮y⟯ Ω :=
    IntermediateField.adjoin (RatFunc C)⟮y⟯ (z '' (sFin : Set C))
  have hM_eq : Algebra.adjoin (RatFunc C)⟮y⟯ (z '' s) ≤ M.toSubalgebra := by
    rw [← hs_coe]
    exact Algebra.adjoin_le_iff.mpr fun _ hx =>
      IntermediateField.subset_adjoin (RatFunc C)⟮y⟯ _ hx
  have halg_M : IsAlgebraic M (z a) :=
    halg.tower_top_of_subalgebra_le hM_eq
  let β_Fy : (RatFunc C)⟮y⟯ := ⟨D_Ω (z a), hdz_mem a⟩
  let β : M := algebraMap (RatFunc C)⟮y⟯ M β_Fy
  have hβ_eq : D_Ω (z a) = algebraMap M Ω β := rfl
  have _ : CharZero M :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc C)⟮y⟯ M).injective
  obtain ⟨w, hw⟩ := exists_deriv_eq_of_isAlgebraic_primitive
    (isDiffExtension_restrictDerivation_right hM_diff) hβ_eq halg_M
  have hw_coe : D_Ω (w : Ω) = (β_Fy : Ω) := congrArg Subtype.val hw
  obtain ⟨c, u, hu⟩ := h_desc w.2 hw_coe
  let c' : C → C := Function.update c a (-1)
  have hu' : D_Ω (∑ b ∈ insert a sFin,
        algebraMap (RatFunc C) Ω (RatFunc.C (c' b)) * z b) =
      D_Ω ((-u : (RatFunc C)⟮y⟯) : Ω) := by
    have ha_not_fin : a ∉ sFin := by simpa [sFin] using ha_not_s
    rw [deriv_finset_sum_ratFunc_C h_ext c' z (insert a sFin), Finset.sum_insert ha_not_fin]
    have hc'a : c' a = -1 := Function.update_self a (-1) c
    have hsum_c : ∑ b ∈ sFin, algebraMap (RatFunc C) Ω (RatFunc.C (c' b)) * D_Ω (z b) =
        ∑ b ∈ sFin, algebraMap (RatFunc C) Ω (RatFunc.C (c b)) * D_Ω (z b) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha_not_fin (h ▸ hb)
      change algebraMap (RatFunc C) Ω (RatFunc.C (Function.update c a (-1) b)) * D_Ω (z b) = _
      rw [Function.update_of_ne hba]
    rw [hc'a, hsum_c, map_neg, map_one, map_neg, map_one, neg_one_mul, (RatFunc C)⟮y⟯.coe_neg,
      map_neg]
    have hβ_val : (β_Fy : Ω) = D_Ω (z a) := rfl
    rw [hβ_val] at hu
    linear_combination hu
  have hzero := kolchin_ostrowski_prim_linear_indep h_ext hy (insert a sFin) c' z hz ⟨-u, hu'⟩
    a (Finset.mem_insert_self a sFin)
  have hc'a : c' a = -1 := Function.update_self a (-1) c
  rw [hc'a] at hzero
  exact neg_ne_zero.mpr one_ne_zero hzero

/-- **Full Algebraic Independence of `(y, {z_a | a ∈ C})`** over `F = RatFunc C`:
in any differential extension `(Ω, D_Ω)` of `(RatFunc C, ratFuncDeriv C)` with no new constants
(over characteristic zero), if `y : Ω` satisfies `D_Ω y = t_Ω⁻¹` and `z : C → Ω` satisfies
`D_Ω (z a) = ((y + a) * t_Ω)⁻¹`, then the indexed family `Option.elim y z : Option C → Ω`
is algebraically independent over `RatFunc C`. -/
theorem algebraicIndependent_log_iterated {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) :
    AlgebraicIndependent (RatFunc C) (fun o : Option C => o.elim y z) := by
  classical
  have hy_tr : Transcendental (RatFunc C) y := transcendental_of_deriv_eq_inv_X h_ext hy
  have hFy_diff : (RatFunc C)⟮y⟯.IsDifferentialIntermediateField D_Ω := by
    have hbot : (⊥ : IntermediateField (RatFunc C) Ω).IsDifferentialIntermediateField D_Ω :=
      IntermediateField.isDifferentialIntermediateField_bot h_ext
    have hEq : (RatFunc C)⟮y⟯ = IntermediateField.adjoin (RatFunc C)
        (((⊥ : IntermediateField (RatFunc C) Ω) : Set Ω) ∪ {y}) := by
      refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)
      · rintro w (hw | hwy)
        · obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp hw
          exact (RatFunc C)⟮y⟯.algebraMap_mem k
        · rw [hwy]
          exact IntermediateField.mem_adjoin_simple_self (RatFunc C) y
    rw [hEq]
    exact Derivation.isDifferential_adjoin_of_isPrimitive hbot
      ⟨algebraMap (RatFunc C) (⊥ : IntermediateField (RatFunc C) Ω) (RatFunc.X : RatFunc C)⁻¹, by
        change algebraMap (⊥ : IntermediateField (RatFunc C) Ω) Ω
            (algebraMap (RatFunc C) (⊥ : IntermediateField (RatFunc C) Ω)
              (RatFunc.X : RatFunc C)⁻¹) = D_Ω y
        rw [← IsScalarTower.algebraMap_apply (RatFunc C) (⊥ : IntermediateField (RatFunc C) Ω) Ω,
          map_inv₀]
        exact hy.symm⟩
  have hFy_ext : IsDiffExtension hFy_diff.restrictDerivation D_Ω :=
    isDiffExtension_restrictDerivation_right hFy_diff
  have hFy_nnc : Derivation.HasNoNewConstants hFy_diff.restrictDerivation D_Ω :=
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hFy_diff)
      hFy_ext h_nnc).2
  have hz_indep : AlgebraicIndependent (RatFunc C)⟮y⟯ z :=
    algebraicIndependent_log_z_over_Fy h_ext h_nnc hy hz hFy_diff hFy_nnc
  have hy_indep : AlgebraicIndependent (RatFunc C) (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy_tr
  have hsum : AlgebraicIndependent (RatFunc C) (Sum.elim z (fun _ : Unit => y)) := by
    refine hy_indep.sumElim_of_tower (S := (RatFunc C)⟮y⟯) ?_ hz_indep
    rintro _ ⟨_, rfl⟩
    exact ⟨⟨y, IntermediateField.mem_adjoin_simple_self (RatFunc C) y⟩, rfl⟩
  let eOpt : Option C ≃ C ⊕ Unit :=
    { toFun := fun o => Option.elim o (Sum.inr ()) Sum.inl
      invFun := Sum.elim some (fun _ => none)
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun s => by rcases s with c | ⟨⟩ <;> rfl }
  have hcomp : Sum.elim z (fun _ : Unit => y) ∘ eOpt = fun o : Option C => o.elim y z := by
    ext o; cases o <;> rfl
  exact (algebraicIndependent_equiv' eOpt hcomp).mpr hsum

end AlgebraicIndependenceSection

end Papers.arxiv_2203_00705
